import KSVacuum.AmplificationError

/-!
# Including all work registers in the simulation error

The overlap identity controls the full vector by the error on the
successful block. Telescoping permits reuse of the same work space
with no intermediate projections.
-/

noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace
namespace KSVacuum.LCU

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {U : E →L[ℂ] E} {V W : F →L[ℂ] F} {a b : ℝ} (J : E →ₗᵢ[ℂ] F)

theorem norm_unitary (hu : U ∈ unitary (E →L[ℂ] E)) (v : E) : ‖U v‖ = ‖v‖ :=
  Adiabatic.isometry_of_adjoint (by rw [← star_eq_adjoint]; exact hu.1) v

theorem leakage_sq (hu : U ∈ unitary (E →L[ℂ] E)) (hv : V ∈ unitary (F →L[ℂ] F))
    (h : ‖sandwich J V-U‖ ≤ b) (v : E) :
    ‖V (J v)-J (U v)‖^2 ≤ 2*b*‖v‖^2 := by
  have l : ‖(U-sandwich J V) v‖ ≤ b*‖v‖ := by
    apply ((U-sandwich J V).le_opNorm v).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have t := (RCLike.re_le_norm ⟪U v,(U-sandwich J V) v⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left l (norm_nonneg _)))
  rw [sub_apply,inner_sub_right,map_sub,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,
    RCLike.ofReal_re,norm_unitary hu,sandwich_right] at t
  rw [norm_sub_sq (𝕜 := ℂ),norm_unitary hv,J.norm_map,J.norm_map,norm_unitary hu,inner_re_symm]
  linarith only [t]

theorem leakage (hu : U ∈ unitary (E →L[ℂ] E)) (hv : V ∈ unitary (F →L[ℂ] F))
    (h : ‖sandwich J V-U‖ ≤ b) (v : E) :
    ‖V (J v)-J (U v)‖ ≤ Real.sqrt (2*b)*‖v‖ := by
  have hb := (norm_nonneg _).trans h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact leakage_sq J hu hv h v

theorem segment_error (hu : U ∈ unitary (E →L[ℂ] E)) (hv : V ∈ unitary (F →L[ℂ] F))
    (h : ‖sandwich J V-U‖ ≤ b) (e : ‖W-V‖ ≤ a) (v : E) :
    ‖W (J v)-J (U v)‖ ≤ (a+Real.sqrt (2*b))*‖v‖ := by
  rw [add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V (J v)) _).trans
  rw [← sub_apply]
  exact add_le_add (((W-V).le_opNorm _).trans (by rw [J.norm_map]; gcongr))
    (leakage J hu hv h v)

omit [CompleteSpace F] in
theorem repeated (hu : U ∈ unitary (E →L[ℂ] E)) (hw : ‖W‖ ≤ 1)
    (h : ∀ v, ‖W (J v)-J (U v)‖ ≤ b*‖v‖) (n : ℕ) (v : E) :
    ‖(W^n) (J v)-J ((U^n) v)‖ ≤ (n:ℝ)*b*‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',product_apply,product_apply]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (W (J ((U^n) v))) _).trans
    rw [← map_sub]
    have p := (W.le_opNorm ((W^n) (J v)-J ((U^n) v))).trans (mul_le_of_le_one_left (norm_nonneg _) hw)
    apply (add_le_add (p.trans ih) (h _)).trans_eq
    rw [norm_unitary ((unitary _).pow_mem hu n),Nat.cast_succ]
    ring

end KSVacuum.LCU
