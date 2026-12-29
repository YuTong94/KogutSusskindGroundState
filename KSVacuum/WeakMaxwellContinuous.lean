import KSVacuum.WeakMaxwellLetter

/-!
# Continuity and quadratic scaling of the angular cell energy
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))
variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c γ J K B β : ℝ} {D : Responses g f c}

omit [NeZero n] in
private def temporalLinear (j : Fin n) (v : Site) :
    Coordinates.Space hl (Fin n) →ₗ[ℝ] ℍ where
  toFun z := Coordinates.temporal hl z j v
  map_add' x y := by
    unfold Coordinates.temporal Coordinates.rootFill
    split
    · simp
    ext <;> simp [Coordinates.angle]
  map_smul' c x := by
    unfold Coordinates.temporal Coordinates.rootFill
    split
    · simp
    ext <;> simp [Coordinates.angle]

def letterLinear (e : Index) : Coordinates.Space hl (Fin n) →ₗ[ℝ] ℍ where
  toFun y := letter hl Ω y e
  map_add' x y := by
    have a : Coordinates.spatial hl (x+y) (layer n e.1) =
        Coordinates.spatial hl x (layer n e.1) + Coordinates.spatial hl y (layer n e.1) :=
      map_add (spatialMap hl _) _ _
    have b : Coordinates.temporal hl (x+y) (layer n e.1) e.2.2 =
        Coordinates.temporal hl x (layer n e.1) e.2.2 +
        Coordinates.temporal hl y (layer n e.1) e.2.2 :=
      map_add (temporalLinear hl _ _) _ _
    rw [letter,letter,letter,a,b,← map_add]
    rcases e with ⟨t,i,v⟩
    fin_cases i <;> rfl
  map_smul' c x := by
    have a : Coordinates.spatial hl (c • x) (layer n e.1) =
        c • Coordinates.spatial hl x (layer n e.1) := map_smul (spatialMap hl _) _ _
    have b : Coordinates.temporal hl (c • x) (layer n e.1) e.2.2 =
        c • Coordinates.temporal hl x (layer n e.1) e.2.2 :=
      map_smul (temporalLinear hl _ _) _ _
    rw [letter,letter,a,b,RingHom.id_apply,← map_smul]
    rcases e with ⟨t,i,v⟩
    fin_cases i <;> rfl

theorem data_cont (a : Fin 3) (i : Index) : Continuous
    (fun y : Coordinates.Space hl (Fin n) => data hl Ω y a i) :=
  Complex.continuous_ofReal.comp
    ((coord a).continuous.comp ((letterLinear hl Ω i).continuous_of_finiteDimensional))

theorem data_mul (a : Fin 3) (r : ℝ) : data hl Ω (r • z) a = r • data hl Ω z a := by
  funext i
  have h : letter hl Ω (r • z) i = r • letter hl Ω z i := map_smul (letterLinear hl Ω i) r z
  simp [data,h,Complex.real_smul]

def cell (hl : 0 < L) (D : Responses g f c) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))
    (v : Energy.Lattice) := ∑ a, D.value v (data hl Ω z a)

theorem cell_cont (s : Assignment D γ J K) (p : 0 < γ) (v : Energy.Lattice) :
    Continuous (fun w : Coordinates.Space hl (Fin n) => cell hl D Ω w v) := by
  refine continuous_finsetSum _ fun a _ => continuous_iff_continuousAt.2 fun y => ?_
  have m : ∀ᶠ w in 𝓝 y, ∀ i, ‖data hl Ω w a i‖ ≤ (‖y‖+1)*exp (γ/2*rootDist v i) := by
    have u : ∀ᶠ w in 𝓝 y, ‖w‖ < ‖y‖+1 :=
      (continuous_norm.tendsto y).eventually (gt_mem_nhds (by linarith))
    filter_upwards [u] with w hw i
    exact ((data_bound hl Ω w a i).trans hw.le).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg (half_pos p).le (root_nonneg _ _))))
  exact ((s.weight v).pair_tendsto (b := fun w => data hl Ω w a)
    p (A := ‖y‖+1) (by positivity) (fun i => (data_cont hl Ω a i).tendsto y) m).re

theorem cell_scale (D : Responses g f c) (r : ℝ) (v : Energy.Lattice) :
    cell hl D Ω (r • z) v = r^2 * cell hl D Ω z v := by
  simp only [cell,data_mul,scale_value,mul_sum]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
