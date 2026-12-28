import KSVacuum.EllipticElectric
import KSVacuum.SlabForcing

/-!
# Weighted pointwise control of the physical force by the coarse multiplier
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}

omit [NeZero N] in
theorem profile_mono (k : ℕ) (z x : Site N) (l : α ≤ β) :
    profile k α z x ≤ profile k β z x :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l (Nat.cast_nonneg _))
    ((PlaneGrid N).nonneg _ _)

theorem weighted_component (k : ℕ) (z : Site N) (u : Fields N) (l : α ≤ β) (a : Fin 3) :
    ‖scaleMap (profile k α z) (component a N u)‖ ≤
    ‖scaleMap (fun j : Link N => profile k β z j.2) u‖ := by
  apply le_trans _ (component_norm a _)
  change _ ≤ ‖scaleMap (profile k β z) (component a N u)‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← scaled_norm,← scaled_norm]
  exact sum_le_sum fun x _ => pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (profile_mono k z x l)) (norm_nonneg _)) _

omit [NeZero m] in
theorem weighted_stencil (hp : 0 ≤ α) (l : α ≤ β) (b d : Bool) (a : Fin 3)
    (u : Fields m) (v : ∀ j : Link m,
      exp (coarseProfile g f β z j.2)*‖u j‖ ≤ H)
    (x : Site N) (j : Site m) :
    exp (profile k α z x) * (kernel2 g f b d j x * ‖u (a,j)‖) ≤
    kernel2 g f b d j x * (exp (4*α)*H) := by
  by_cases q : kernel2 g f b d j x = 0
  · simp [q]
  have e := profile_across g f z hp j x (kernel2_support q)
  have w : profile k α z x ≤ 4*α + coarseProfile g f β z j := by
    have t : coarseProfile g f α z j ≤ coarseProfile g f β z j :=
      profile_mono k z _ l
    linarith [neg_le_abs (coarseProfile g f α z j - profile k α z x)]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (kernel2_nonneg ..)
  apply (mul_le_mul_of_nonneg_right (exp_le_exp.mpr w) (norm_nonneg _)).trans
  rw [exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (v (a,j)) (exp_pos _).le

theorem force_decay (hp : 0 ≤ α) (l : α ≤ β) (d : ColumnMass g m N)
    (b : ColumnMass f m N) (u : Fields m) (e : 0 ≤ H)
    (v : ∀ j : Link m, exp (coarseProfile g f β z j.2)*‖u j‖ ≤ H) (a : Fin 3) :
    Fine (component a N (physicalForce g f N m u)) k α (exp (4*α)*H) z := by
  have hk : 0 < (k:ℝ) := by have := g.large; positivity
  intro x
  change exp _ * ‖physicalForce g f N m u (a,x)‖ ≤ _
  apply (mul_le_mul_of_nonneg_left (force_norm g f u a x) (exp_pos _).le).trans
  rw [mul_sum]
  apply (sum_le_sum (fun j _ => weighted_stencil hp l _ _ a u v x j)).trans
  rw [← sum_mul,le_div_iff₀' hk,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (d.plane b _ _ x)

end KSVacuum.Uneven.Slab.Elliptic
