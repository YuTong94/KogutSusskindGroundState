import KSVacuum.VarianceSymmetryParityGeometry

/-!
# Compact support for the regular conditional integrals
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open MeasureTheory.Measure
open scoped ENNReal
variable {k N M T n m l : ℕ} {δ : ℝ} (P : Mesh k N M T n m l)

open Set
variable [NeZero N] [NeZero M] [NeZero T]
variable {V : Edge N M T → GroupQ} {r : ℝ}

theorem regular_interior (h : Curvature V δ) (e : δ < r) :
    V ∈ _root_.interior (regular N M T r) := by
  rw [mem_interior_iff_mem_nhds]
  have a (x : Vert N M T) (i j : Fin 3) :
      ∀ᶠ W in 𝓝 V, dist (W (x,i) * W (x+step i,j)) (W (x,j) * W (x+step j,i)) < r := by
    have c : Continuous fun W : Edge N M T → GroupQ =>
        dist (W (x,i) * W (x+step i,j)) (W (x,j) * W (x+step j,i)) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds ((h.face x i j).trans_lt e))
  have b := eventually_all.mpr fun x => eventually_all.mpr fun i => eventually_all.mpr (a x i)
  exact b.mono fun _ q => ⟨h.nonneg.trans e.le,fun x i j => (q x i j).le⟩

theorem layer_cutoff (h : δ < r) :
    ∃ χ : (Edge N M T → GroupQ) → ℝ≥0, Continuous χ ∧
      (∀ V, Curvature V δ → χ V = 1) ∧ (∀ V, ¬ Curvature V r → χ V = 0) := by
  have t : Disjoint (_root_.interior (regular N M T r))ᶜ (regular N M T δ) :=
    Set.disjoint_left.mpr fun _ x y => x (regular_interior y h)
  obtain ⟨f,a,b,_⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl (regular_closed δ) t
  refine ⟨fun V => (f V).toNNReal,continuous_real_toNNReal.comp f.continuous,fun V c => ?_,fun V c => ?_⟩
  · change (f V).toNNReal = 1
    rw [show f V = 1 from b c,Real.toNNReal_one]
  change (f V).toNNReal = 0
  rw [show f V = 0 from a (fun i => c (interior_subset i)),Real.toNNReal_zero]

variable [NeZero n] [NeZero m] [NeZero l] (w : Window k)

def residualBall := closedBall (0 : P.Residual → Color) (angleCost k * w.child)

theorem residual_subset : P.residualBall w ⊆ coords w.free P.Residual := by
  intro y hy
  have a := mem_closedBall_zero_iff.mp hy
  exact (mem_coords _).mpr fun i =>
    ((norm_le_pi_norm y i).trans a).trans_lt w.small.residual

theorem residual_support (H : P.Internal → GroupQ) (B : Edge n m l → GroupQ)
    (y : P.Residual → Color) (b : Curvature B w.parent) (g : y ∈ coords w.free P.Residual)
    (h : Curvature (P.fiber H w.star P.pivot P.origin (B,y)) w.child) :
    y ∈ P.residualBall w := by
  have e : P.residualLog (P.fiber H w.star P.pivot P.origin (B,y)) = y :=
    congrArg (fun z => z.2.2) (P.sheet_back H w (z := (B,y)) ⟨b,g⟩)
  have a : 0 ≤ angleCost k * w.child := mul_nonneg (angleCost_pos k).le w.child_pos.le
  apply mem_closedBall_zero_iff.mpr
  rw [← e]
  exact (pi_norm_le_iff_of_nonneg a).mpr (P.free_log h)

end KSVacuum.Haar.Forest.Rect.Mesh
