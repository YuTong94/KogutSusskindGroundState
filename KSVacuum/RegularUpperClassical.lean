import KSVacuum.RegularUpperCorrections

/-!
# Upper bounds for the complete classical action at any curvature scale
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T d k j : ℕ} {α C b ρ δ γ J K c : ℝ}
  {G : Entries} {F : Coefficient d} {g f : Uneven.AxisMap k} {D : Responses g f c}
  {V : Edge N M T → GroupQ}
variable [NeZero N] [NeZero M] [NeZero T]

def classicalPrice (α C γ J : ℝ) :=
  degreePrice γ (3 * exp γ * J) 4 2 + ∑ d ∈ Icc 3 10, degreePrice α C 4 d

def upperPrice (α C γ J : ℝ) := classicalPrice α C γ J + correctionPrice α C

theorem classicalPrice_nonneg (α C γ J : ℝ) : 0 ≤ classicalPrice α C γ J :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem upperPrice_nonneg (α C γ J : ℝ) : 0 ≤ upperPrice α C γ J :=
  add_nonneg (classicalPrice_nonneg ..) (correctionPrice_nonneg ..)

variable (p : 0 < α) (s : Series.Admissible G α C) (q : 0 < γ) (a : Assignment D γ J K)
  {t : ℝ} (r : 0 ≤ t) (u : t ≤ 1) (h : Curvature V (4*t))
include p r u h

theorem scaled_term (g : Controlled F α C) (l : 2 ≤ d) :
    |Series.term F V| ≤ degreePrice α C 4 d * Fintype.card (Vert N M T) * t^2 := by
  refine (term_estimate p g h).trans ?_
  have e : degreePrice α C (4*t) d = degreePrice α C 4 d * t^d := by
    rw [degreePrice,degreePrice,mul_pow,
      show Series.cost α d * (4^d * t^d) * C = (Series.cost α d * 4^d * C) * t^d by ring,
      abs_mul,abs_of_nonneg (pow_nonneg r d)]
  rw [e,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r u l)
    (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

include s q a in
theorem classical_upper :
    |classicalEnergy D G 1 V| ≤ classicalPrice α C γ J * Fintype.card (Vert N M T) * t^2 := by
  rw [classicalEnergy,one_mul,← tensor_term a q,classicalPrice,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (scaled_term q r u h (tensor_bound a q) le_rfl) ?_)
  rw [higher,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨x,y⟩ := mem_Icc.mp hd
  exact scaled_term p r u h (s 0 d (by unfold Local.Listed; omega) (by simp; omega)) (by omega)

end KSVacuum.Haar.Forest.Rect.Mesh
