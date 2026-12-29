import KSVacuum.RectTensorEvaluation

/-!
# Absolute convergence and a volume-independent curvature estimate for every rooted entry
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

def contribution (F : Coefficient d) (v : Energy.Lattice) (V : Edge N M T → GroupQ)
    (I : Slots d) := F v I * monomial v V I

def evaluate (F : Coefficient d) (v : Energy.Lattice) (V : Edge N M T → GroupQ) :=
  ∑' I, contribution F v V I

omit [NeZero N] [NeZero M] [NeZero T]
variable (hF : Controlled F α C) (p : 0 < α)

include p in
theorem majorant (b : Curvature V δ) :
    ‖contribution F v V I‖ ≤ cost α d * δ^d * (weight α v I * |F v I|) := by
  rw [contribution,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (monomial_bound v I b p) (abs_nonneg _)).trans_eq (by ring)

include p hF

theorem Controlled.absolute (V : Edge N M T → GroupQ) :
    Summable (fun I => ‖contribution F v V I‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun I => majorant v I p (full_curvature V)) ((hF v).1.mul_left _)

theorem Controlled.estimate (b : Curvature V δ) :
    |evaluate F v V| ≤ cost α d * δ^d * C := by
  have a := hF.absolute v p V
  have u := (cost_pos (d := d) p).le
  have w := b.nonneg
  rw [evaluate,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm a).trans ?_
  refine (a.tsum_le_tsum (fun I => majorant v I p b) ((hF v).1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hF v).2 (by positivity)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
