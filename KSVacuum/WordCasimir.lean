import KSVacuum.PolynomialWords

/-!
# The Casimir on polynomial words

The diagonal part is the sum of j(j+1) with twice-spin equal to the
link degree. Every other term has shorter length and no larger degree
at any link. This works before imposing gauge invariance.
-/

noncomputable section
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Test
open Haar

variable {N : ℕ} (hn : 0 < N) (p : Letter N)

theorem smul_zero_left (f : Functions N) : (0:ℂ) • f = 0 := by
  ext1 U
  simp

theorem cross_lower (w : Word N) :
    cross hn (atom p) (word w) + ((degree w p.1:ℂ)/4) • word (p::w) ∈ lower (p::w) := by
  induction w with
  | nil => simp [degree,word,smul_zero_left]
  | cons q w ih =>
    have h := lower_mul q _ ih
    rw [lower_swap q p w] at h
    erw [word,cross_mul hn _ (coord_smooth hn q.1 q.2) (word_smooth hn w)]
    change cross hn (coord p.1 p.2) (coord q.1 q.2) * word w + _ + _ ∈ _
    rw [cross_coord,degree]
    by_cases he : p.1 = q.1
    · rw [ite_eq_left he,ite_eq_left he.symm]
      have h' := (lower (p::q::w)).smul_mem ((⟪p.2,q.2⟫_ℝ:ℂ)/4) (lower_word p q w)
      refine Eq.mpr (congrArg (fun f => f ∈ lower (p::q::w)) ?_)
        ((lower (p::q::w)).add_mem h' h)
      ext1 U
      simp only [word,atom,add_apply,sub_apply,
        smul_apply,mul_apply,one_apply,
        smul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
      refine Eq.mpr (congrArg (fun f => f ∈ lower (p::q::w)) ?_) h
      ext1 U
      simp only [word,atom,add_apply,smul_apply,mul_apply,
        zero_apply,smul_eq_mul,Nat.cast_add,Nat.cast_zero]
      ring

theorem laplace_lower (w : Word N) :
    laplace hn (word w) - (value w:ℂ) • word w ∈ lower w := by
  induction w with
  | nil => simp [word,value,degree,weight,smul_zero_left]
  | cons p w ih =>
    have h := lower_mul p w ih
    have h' := (lower (p::w)).smul_mem (2:ℂ) (cross_lower hn p w)
    erw [word,laplace_mul (coord_smooth hn p.1 p.2) (word_smooth hn _),laplace_coord,value_cons]
    refine Eq.mpr (congrArg (fun f => f ∈ lower (p::w)) ?_) ((lower (p::w)).sub_mem h h')
    ext1 U
    simp only [word,atom,add_apply,sub_apply,
      smul_apply,mul_apply,smul_eq_mul,Complex.ofReal_add,
      Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast]
    rw [show (2 : Functions N) U = (2:ℂ) by rfl]
    ring

end KSVacuum.Physical.Test
