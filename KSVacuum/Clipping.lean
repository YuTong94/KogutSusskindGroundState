import KSVacuum.BottomSpace

/-!
# Reflections and the clipped deficit of a nonnegative state

For f ≥ 0 the test is (1-f)₊. Its doubled increment reflects f
about height one wherever f is below that height. The reflected
wave has no larger electric energy.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} {hn : 0 < N} {j : Sector}

def ones (hn : 0 < N) (j : Sector) : States hn j := by
  cases j
  · exact forget hn (constant hn)
  · exact constant hn

theorem ones_val (hn : 0 < N) (j : Sector) : (ones hn j).val = one N := by cases j <;> rfl

theorem ones_value (hn : 0 < N) (j : Sector) :
    ∀ᵐ U ∂law N, (ones hn j).val U = 1 := by
  rw [ones_val]
  exact wave_value (1 : Functions N)

theorem ones_d (hn : 0 < N) (j : Sector) (i : Generator N) :
    partialD hn j i (ones hn j) = 0 := by cases j <;> exact constant_d _ _

def Nonnegative (v : States hn j) :=
  ∀ᵐ U ∂law N, v.val U = (‖v.val U‖:ℂ)

theorem abs_positive (v : States hn j) : Nonnegative (modulus.act v) := by
  filter_upwards [modulus.act_value v] with U e
  rw [e]
  simp [modulus]

theorem Nonnegative.scale {v : States hn j} (h : Nonnegative v) (n : ℕ) :
    Nonnegative ((n:ℂ) • v) := by
  unfold Nonnegative
  rw [Submodule.coe_smul_of_tower]
  filter_upwards [h,Lp.coeFn_smul (n:ℂ) v.val] with U e k
  rw [k,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_natCast,
    Complex.ofReal_mul,Complex.ofReal_natCast,← e]

def deficit (v : States hn j) :=
  (2:ℂ)⁻¹ • (ones hn j + modulus.act (v - ones hn j) - v)

theorem deficit_at (v : States hn j) :
    ∀ᵐ U ∂law N, (deficit v).val U =
      (2:ℂ)⁻¹ * (1 + (‖v.val U - 1‖:ℂ) - v.val U) := by
  let c := ones hn j
  let w := modulus.act (v-c)
  have eq : (deficit v).val = (2:ℂ)⁻¹ • (c.val + w.val - v.val) := rfl
  rw [eq]
  have f : ∀ᵐ U ∂law N, w.val U = (‖(v.val-c.val) U‖:ℂ) := modulus.act_value _
  filter_upwards [Lp.coeFn_smul (2:ℂ)⁻¹ (c.val+w.val-v.val),Lp.coeFn_sub (c.val+w.val) v.val,
    Lp.coeFn_add c.val w.val,f,Lp.coeFn_sub v.val c.val,ones_value hn j] with U a b d e l k
  change c.val U = _ at k
  simp only [a,b,d,e,l,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,k,smul_eq_mul]

theorem Nonnegative.deficit_value {v : States hn j} (h : Nonnegative v) :
    ∀ᵐ U ∂law N, (deficit v).val U = (max 0 (1-‖v.val U‖):ℝ) := by
  filter_upwards [h,deficit_at v] with U e k
  rw [k]
  nth_rw 1 2 [e]
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total ‖v.val U‖ 1 with f|f
  · rw [abs_of_nonpos (sub_nonpos.mpr f),max_eq_right (sub_nonneg.mpr f)]
    push_cast
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr f),max_eq_left (sub_nonpos.mpr f)]
    push_cast
    ring

theorem deficit_energy (v : States hn j) :
    casimir (v + (2:ℂ) • deficit v) ≤ casimir v := by
  let c := ones hn j
  have e : v + (2:ℂ) • deficit v = c + modulus.act (v-c) := by
    rw [deficit,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0),add_sub_cancel]
  rw [e]
  have f := modulus.bound (v-c)
  simp only [casimir,c,map_add,map_sub,ones_d,zero_add,sub_zero] at f ⊢
  exact f

theorem deficit_dissipation (v : States hn j) :
    casimir (deficit v) ≤ -(electric (deficit v) v).re := by
  let w := deficit v
  have k : (electric (v+(2:ℂ) • w) (v+(2:ℂ) • w)).re ≤ casimir v := by
    rw [electric_diag,Complex.ofReal_re]
    exact deficit_energy v
  have e (z : States hn j) : electric ((2:ℂ) • w) z = 2 * electric w z := by
    rw [← electric_flip,electric_smul,map_mul,electric_flip]
    simp [show (2:ℂ) = 1+1 by norm_num]
  rw [electric_add,electric_sum,electric_sum,electric_smul,electric_diag,e,e,electric_smul,
    electric_diag,← electric_flip w v] at k
  simp [show (2:ℂ) = 1+1 by norm_num,add_mul,one_mul] at k
  change casimir w ≤ -(electric w v).re
  linarith

end KSVacuum.Physical
