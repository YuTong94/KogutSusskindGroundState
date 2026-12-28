import KSVacuum.GroundTrack
import KSVacuum.DysonEvolution

/-!
# Adjoint evolution and preservation of inner products

The adjoint is real linear. Applying it to the forward equation
gives the backward equation, and their product has derivative zero.
-/

noncomputable section
open Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H U : ℝ → E →L[ℂ] E} {T t : ℝ}

def adjointReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) where
  toFun A := adjoint A
  map_add' _ _ := map_add adjoint _ _
  map_smul' r A := by
    rw [RingHom.id_apply,← Complex.coe_smul,← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal]
  cont := adjoint.continuous

def back (U : ℝ → E →L[ℂ] E) := fun s => adjoint (U s)

theorem self_adjoint {A : E →L[ℂ] E} (h : A.toLinearMap.IsSymmetric) :
    adjoint A = A := by
  ext1 v
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right]
  exact h _ _

theorem back_deriv (h : (H t).toLinearMap.IsSymmetric)
    (hu : HasDerivAt U ((-phase T) • (H t * U t)) t) :
    HasDerivAt (back U) (phase T • (back U t * H t)) t := by
  have k : HasDerivAt (back U) (adjoint ((-phase T) • (H t * U t))) t :=
    (adjointReal E).hasFDerivAt.comp_hasDerivAt _ hu
  have e : conj (-phase T) = phase T := by simp [phase]
  rw [map_smulₛₗ,e,ContinuousLinearMap.mul_def,adjoint_comp,self_adjoint h] at k
  exact k

theorem maintains (h : ∀ s ∈ interval, (H s).toLinearMap.IsSymmetric)
    (hu : ∀ s ∈ interval, HasDerivAt U ((-phase T) • (H s * U s)) s)
    (hi : U 0 = 1) (ht : t ∈ interval) : back U t * U t = 1 := by
  let F (s : ℝ) := back U s * U s
  have k (s : ℝ) (hs : s ∈ interval) : HasDerivWithinAt F 0 interval s := by
    have p := (back_deriv (h s hs) (hu s hs)).fun_mul (hu s hs)
    rw [smul_mul_assoc,mul_smul_comm,neg_smul,mul_assoc,add_neg_cancel] at p
    exact p.hasDerivWithinAt
  have p := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) k (fun _ _ => (norm_zero).le) (left_mem_Icc.mpr zero_le_one) ht
  have e : F t = F 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (p.trans_eq (zero_mul _))
    (norm_nonneg _)))
  simpa only [F,back,hi,adjoint_one,mul_one] using e

theorem isometry_of_adjoint {A : E →L[ℂ] E} (h : adjoint A * A = 1) (v : E) :
    ‖A v‖ = ‖v‖ := by
  have e : ⟪A v,A v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [← adjoint_inner_right]
    change ⟪v,(adjoint A * A) v⟫_ℂ = _
    rw [h]
    rfl
  have k := congrArg Complex.re e
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at k
  change ((‖A v‖:ℂ)^2).re = ((‖v‖:ℂ)^2).re at k
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at k
  nlinarith [norm_nonneg (A v),norm_nonneg v]

end KSVacuum.Adiabatic
