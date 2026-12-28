import KSVacuum.SaddleMinimum

/-!
# The physical constrained minimum as a linear map of the coarse field
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

def minimizer (h : g.Regular m N) (p' : f.Regular m N) (a : Parameters D c t B) :
    Fields m →ₗ[ℂ] Fields N where
  toFun b := (solve h p' a (0,b,0)).1
  map_add' b d := by
    have e := map_add (solve h p' a) (0,b,0) (0,d,0)
    simpa only [Prod.mk_add_mk,zero_add,add_zero,Prod.fst_add] using congrArg Prod.fst e
  map_smul' r b := by
    have e := map_smul (solve h p' a) r (0,b,0)
    simpa only [Prod.smul_mk,smul_zero,Prod.smul_fst,RingHom.id_apply] using congrArg Prod.fst e

include h p' a

theorem feasible (b : Fields m) : L g f N m (minimizer h p' a b) = b :=
  (equations (Y := (solve h p' a (0,b,0)).1)
    (l := (solve h p' a (0,b,0)).2.1) (u := (solve h p' a (0,b,0)).2.2)
      (solve_eq h p' a (0,b,0))).2.1

theorem minimizer_bound (b : Fields m) :
    W k D c t (minimizer h p' a b) ≤ inverseBound B * ‖b‖ := by
  let s := solve h p' a (0,b,0)
  have w := solve_bound h p' a 0 b 0 le_rfl dual_zero
  change W k D c t s.1 + ‖s.2.1‖ + ‖s.2.2‖ ≤ _ at w
  rw [norm_zero,zero_add,add_zero] at w
  exact le_trans ((le_add_of_nonneg_right (norm_nonneg s.2.1)).trans
    (le_add_of_nonneg_right (norm_nonneg s.2.2))) w

theorem minimizes (b : Fields m) (Z : Fields N) (e : L g f N m Z = b) :
    let Y := minimizer h p' a b
    ‖A k D c t N Y‖^2 ≤ ‖A k D c t N Z‖^2 ∧
      (‖A k D c t N Z‖^2 = ‖A k D c t N Y‖^2 ↔
        ∃ v : Nodes N, M g f N m v = 0 ∧ Z = Y + G k D N v) := by
  let s := solve h p' a (0,b,0)
  have r : saddle g f D c t N m (s.1,s.2.1,s.2.2) = (0,b,0) := solve_eq h p' a _
  refine ⟨?_,equality_case h p' a r Z e⟩
  rw [minimum_identity h p' r Z e]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem minimum_gradient (v : Nodes m) :
    A k D c t N (minimizer h p' a (G 1 D m v)) = 0 := by
  have d := (minimizes h p' a (G 1 D m v) (G k D N (R₀ g f m N v))
    (by rw [LG h p',MR h p'])).1
  rw [AG,norm_zero] at d
  exact norm_eq_zero.mp (by nlinarith only [d])

end KSVacuum.Uneven.Slab
