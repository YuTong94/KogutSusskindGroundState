import KSVacuum.RectTensorMatrix

/-!
# The colour diagonal tensor evaluates the real part of each cover term
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Finset Real
variable {d L : ℕ} {α C : ℝ}
variable {V W : Edge N M T → GroupQ} (I : Slots d) {F : Coefficient d}
variable (w : Index × Index) (Y : Responses g f c)
variable (s : Assignment D γ J K) (p : 0 < γ)
variable (V : Edge N M T → GroupQ)
omit [NeZero N] [NeZero M] [NeZero T]

theorem datum_bounded : BoundedData (datum v V a) := by
  have b := logCost_pos
  refine ⟨logCost*2,by positivity,fun i => ?_⟩
  rw [datum,Complex.norm_real]
  refine (norm_le_pi_norm _ _).trans ?_
  unfold chi
  have q (g : GroupQ) : ‖angle g‖ ≤ logCost*2 := by
    have p := angle_bound g 1
    rw [inv_one,mul_one] at p
    exact p.trans (mul_le_mul_of_nonneg_left (dist_max g 1) b.le)
  exact q _

theorem component_tree (q : tree v e) : component v V (e,a) = 0 := by
  simp only [component,zero_tree _ _ _ _ q,Pi.zero_apply]

theorem pair_eval :
    contribution (tensor Y) v V (encode (a,w)) =
      (Energy.Flow.term (Y.matrix v) (datum v V a) (datum v V a) w).re := by
  have e (i : Index) : datum v V a i = (component v V (i,a) : ℂ) := rfl
  rw [contribution,encoded]
  simp only [monomial,Fin.prod_univ_two,encode,Matrix.cons_val_zero,
    Matrix.cons_val_one,Energy.Flow.term,e,pair]
  split
  next h =>
    rcases h with h | h
    · rw [component_tree v _ a V h]
      simp
    rw [component_tree v _ a V h]
    simp
  simp
  ring

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
