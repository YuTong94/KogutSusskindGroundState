import KSVacuum.RampSpeed

/-!
# Relative derivatives of the two compressed ramps

Write H′ = r H + V. On the first ramp, r is the logarithmic
derivative of x. Both V and its derivative are independent of the
kinetic cutoff except for the norm-one compressions of the potential.
-/

noncomputable section
open Module Set
namespace KSVacuum.Physical.Ramp

variable {N m : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j) (hm : 1 < m)
  {a X t : ℝ}
attribute [local instance] complete

def rate (a X t : ℝ) := (X-a)/affine a X t

def firstV (a X t : ℝ) := (-2*(X-a)/affine a X t^2) • raw U hm 1

def firstV' (a X t : ℝ) := (4*(X-a)^2/affine a X t^3) • raw U hm 1

theorem relative_first (h : 0 < affine a X t) :
    HasDerivAt (fun s => H U hm (affine a X s) 1)
      (rate a X t • H U hm (affine a X t) 1 + firstV U hm a X t) t := by
  have k := first_deriv U hm h
  convert k using 1
  rw [rate,H,firstV,velocity,smul_add,smul_smul,smul_smul,add_assoc,← add_smul,
    sub_eq_add_neg _ ((_ : ℝ) • raw U hm 1),← neg_smul]
  congr 2 <;> field_simp
  ring

theorem firstV_deriv (h : 0 < affine a X t) :
    HasDerivAt (firstV U hm a X) (firstV' U hm a X t) t := by
  have k := ((hasDerivAt_const t (-2*(X-a))).div ((affine_deriv a X t).fun_pow 2)
    (by change affine a X t ^ 2 ≠ 0; positivity)).smul_const (raw U hm 1)
  convert k using 1
  · rfl
  unfold firstV'
  congr 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

def pinnedOp := sandwich (inclusion U) (pinOp hn hm)

theorem split_raw (u : ℝ) : raw U hm u = raw U hm 0 + u • pinnedOp U hm := by
  ext1 w
  simp only [raw,pinnedOp,sandwich,ContinuousLinearMap.comp_apply,add_apply,
    smul_apply,Complex.ofReal_zero,zero_smul,add_zero,map_add,map_smul]
  rw [Complex.coe_smul]

def secondV (X : ℝ) := (-X⁻¹) • pinnedOp U hm

theorem relative_second (X t : ℝ) :
    HasDerivAt (fun s => H U hm X (1-s))
      ((0:ℝ) • H U hm X (1-t) + secondV U hm X) t := by
  have e := ((((hasDerivAt_id' t).const_sub 1).smul_const (pinnedOp U hm)).const_add
    (raw U hm 0)).const_smul X⁻¹
  have k := e.const_add ((X/2) • electricOp U)
  simp only [neg_smul,one_smul,smul_neg] at k
  simp only [H,split_raw U hm (1-_),secondV,zero_smul,zero_add,neg_smul]
  exact k

theorem affine_range (ha : a ≤ X) (ht : t ∈ Icc (0:ℝ) 1) :
    a ≤ affine a X t ∧ affine a X t ≤ X := by
  rw [affine]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) ht.1),
    by linarith only [mul_le_of_le_one_right (sub_nonneg.mpr ha) ht.2]⟩

end KSVacuum.Physical.Ramp
