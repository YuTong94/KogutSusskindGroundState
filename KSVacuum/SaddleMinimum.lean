import KSVacuum.SaddleInverse

/-!
# The last penalty vanishes and all minimizers differ by admissible gradients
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

variable {Y : Fields N} {l : Fields m} {u : Nodes m} {X : ℝ}

variable {b : Fields m} (s : saddle g f D c t N m (Y,l,u) = (0,b,0))

include s
theorem equations : row g f D c t Y l u = 0 ∧ L g f N m Y = b ∧
    M g f N m (residual g f D Y u) = 0 := by
  change (row g f D c t Y l u,L g f N m Y,-M g f N m (residual g f D Y u)) = _ at s
  simpa only [Prod.mk.injEq,neg_eq_zero] using s

include h p'
theorem no_penalty : residual g f D Y u = 0 := by
  let d := residual g f D Y u
  have q : M g f N m d = 0 := (equations s).2.2
  have r := row_pair (g := g) (f := f) (D := D) (c := c) (t := t) Y (G k D N d) l u
  rw [(equations s).1,inner_zero_right,AG,inner_zero_left,LG h p',q,map_zero,inner_zero_left,
    zero_add,add_zero,adjoint_inner_left] at r
  have j : G k D N d = 0 := inner_self_eq_zero.mp r.symm
  have e := scalar_control h p' D d q
  rw [j,norm_zero,mul_zero] at e
  exact norm_le_zero_iff.mp e

theorem minimum_identity (Z : Fields N) (e : L g f N m Z = b) :
    ‖A k D c t N Z‖^2 =
      ‖A k D c t N Y‖^2 + ‖A k D c t N (Z-Y)‖^2 := by
  have q := row_pair (g := g) (f := f) (D := D) (c := c) (t := t) Y (Z-Y) l u
  rw [(equations s).1,no_penalty h p' s,inner_zero_right,inner_zero_right,map_sub (L g f N m),
    (equations s).2.1,e,sub_self,inner_zero_left,add_zero,add_zero] at q
  have z := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_eq_zero_symm.mp q.symm)
  rw [← map_add,add_sub_cancel] at z
  simpa only [sq] using z

include a in
theorem equality_case (Z : Fields N) (e : L g f N m Z = b) :
    ‖A k D c t N Z‖^2 = ‖A k D c t N Y‖^2 ↔
      ∃ v : Nodes N, M g f N m v = 0 ∧ Z = Y + G k D N v := by
  constructor
  · intro r
    have q := minimum_identity h p' s Z e
    have w : ‖A k D c t N (Z-Y)‖ = 0 := by nlinarith only [q,r]
    obtain ⟨v,mv,pv⟩ := gauge_control h p' a (Z-Y) (by
      rw [map_sub,e,(equations s).2.1,sub_self])
    rw [w,mul_zero,norm_le_zero_iff,sub_eq_zero] at pv
    exact ⟨v,mv,by rw [← pv,add_sub_cancel]⟩
  rintro ⟨v,_,rfl⟩
  rw [map_add,AG,add_zero]

end KSVacuum.Uneven.Slab
