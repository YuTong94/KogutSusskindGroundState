import KSVacuum.TopSpin

/-!
# The two affine ramps in operator norm

The electric and potential operators are independent of the coupling
on the first ramp. Keeping their coefficients separate distinguishes
a bound on the full speed from a bound on transitions out of the ground.
-/

noncomputable section
open Module
open scoped InnerProductSpace
namespace KSVacuum.Physical.Ramp
open Poly

variable {N m n : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j) (hm : 1 < m)
local instance complete : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

def electricOp := (kinetic U).toContinuousLinearMap

def raw (u : ℝ) := sandwich (inclusion U) (magneticOp hn + (u:ℂ) • pinOp hn hm)

def H (x u : ℝ) := (x/2) • electricOp U + x⁻¹ • raw U hm u

theorem H_apply (x u : ℝ) (v : E) : H U hm x u v = compressed U hm x u v := by
  simp only [H,compressed,LinearMap.add_apply,LinearMap.smul_apply,
    add_apply,smul_apply,
    electricOp,ContinuousLinearMap.coe_coe]
  have e : (x:ℂ)/2 = ((x/2:ℝ):ℂ) := by push_cast; rfl
  rw [e,Complex.coe_smul]
  congr 1
  unfold raw sandwich
  simp only [ContinuousLinearMap.comp_apply,multiplier,smul_apply]
  rw [map_smul,← Complex.ofReal_inv,Complex.coe_smul]

theorem raw_bound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ‖raw U hm u‖ ≤ 8*(N:ℝ)^4+16 := by
  apply (sandwich_bound _ _).trans
  apply (norm_add_le _ _).trans
  apply add_le_add (magneticOp_norm _)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hu]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans (pinOp_norm _ _)

theorem electric_floor (hn : 0 < N) (hN : 2 ≤ N) (h : 1 ≤ n) :
    Test.weight n ≤ ‖electricOp (embed hn .physical n)‖ := by
  obtain ⟨v,ne,hv⟩ := top_spin hn hN h
  let L := electricOp (embed hn .physical n)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr ne))
  apply hv.trans
  have e : ⟪v,L v⟫_ℂ = (casimir (embed hn .physical n v):ℂ) := kinetic_form _ _
  have k := (norm_inner_le_norm (𝕜 := ℂ) v (L v)).trans
    (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg v))
  rw [e,Complex.norm_real,Real.norm_of_nonneg (casimir_nonneg _)] at k
  exact k.trans_eq (by unfold L; ring)

def affine (a b t : ℝ) := a + (b-a)*t

theorem affine_deriv (a b t : ℝ) : HasDerivAt (affine a b) (b-a) t := by
  simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (b-a)).const_add a)

def velocity (a b t : ℝ) :=
  ((b-a)/2) • electricOp U - ((b-a)/affine a b t ^ 2) • raw U hm 1

theorem first_deriv {a b t : ℝ} (h : 0 < affine a b t) :
    HasDerivAt (fun r => H U hm (affine a b r) 1) (velocity U hm a b t) t := by
  have e := affine_deriv a b t
  have k := ((e.div_const 2).smul_const (electricOp U)).add
    ((e.inv h.ne').smul_const (raw U hm 1))
  rw [neg_div,neg_smul,← sub_eq_add_neg] at k
  exact k

end KSVacuum.Physical.Ramp
