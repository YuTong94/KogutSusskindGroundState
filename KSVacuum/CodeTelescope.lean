import KSVacuum.ReflectedStep

/-!
# Telescoping on code inputs without intermediate projections
-/

noncomputable section
namespace KSVacuum.Simulation

set_option maxRecDepth 8000

open Adiabatic ContinuousLinearMap
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {K V : E →L[ℂ] E} {D : F →L[ℂ] F} {h A B ξ η : ℝ}
  {J : E →ₗᵢ[ℂ] F}
variable {n i : ℕ} {T M L : ℝ} {H U : ℝ → E →L[ℂ] E} {G : ℕ → F →L[ℂ] F}

omit [CompleteSpace E] [CompleteSpace F] in
theorem code_telescope {V : ℕ → E →L[ℂ] F} {e : ℝ}
    (hi : V 0 = J.toContinuousLinearMap) (c : ∀ i < n, ‖G i‖ ≤ 1)
    (k : ∀ i < n, ‖(G i).comp (V i) - V (i+1)‖ ≤ e) :
    ‖(chain G n).comp J.toContinuousLinearMap - V n‖ ≤ n*e := by
  suffices h : ∀ i ≤ n, ‖(chain G i).comp J.toContinuousLinearMap - V i‖ ≤ i*e from h _ le_rfl
  intro i h
  induction i with
  | zero =>
    rw [hi,chain,Nat.cast_zero,zero_mul]
    change ‖J.toContinuousLinearMap - J.toContinuousLinearMap‖ ≤ _
    simp
  | succ i ih =>
    rw [chain,Nat.cast_succ,add_mul,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((G i).comp (V i)) _).trans
    refine add_le_add ?_ (k i h)
    change ‖(G i).comp ((chain G i).comp J.toContinuousLinearMap) - _‖ ≤ _
    rw [← comp_sub]
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (c i h)).trans
      (ih (by omega)))

structure CodeGate (J : E →ₗᵢ[ℂ] F) (H : ℝ → E →L[ℂ] E) (G : ℕ → F →L[ℂ] F)
    (T M ξ η : ℝ) (n : ℕ) : Prop where
  contract : ∀ i < n, ‖G i‖ ≤ 1
  approx : ∀ i < n, ‖(G i).comp J.toContinuousLinearMap -
    J.toContinuousLinearMap.comp (linear (T/n) (H (clock n i)))‖ ≤
      (T/n*M)^2 + T/n*ξ + η

omit [CompleteSpace F] in
theorem code_local (hn : 0 < n) (hT : 0 ≤ T) (u : UnitaryPath H T U)
    (b : Bounds H M L) (a : CodeGate J H G T M ξ η n) (hi : i < n) :
    ‖(G i).comp (J.toContinuousLinearMap.comp (U (clock n i))) -
      J.toContinuousLinearMap.comp (U (clock n (i+1)))‖ ≤
      ((T/n*M)^2 + T/n*ξ + η) + (T*L + (T*M)^2)*(1/(n:ℝ))^2 := by
  have h₁ := clock_mem hn hi.le
  have h₂ := clock_mem hn hi
  have k : clock n i ≤ clock n (i+1) :=
    sub_nonneg.mp (by rw [clock_next]; positivity)
  have h := path_error u b hT h₁ h₂ k
  rw [clock_next,mul_one_div,norm_sub_rev] at h
  let P := linear (T/n) (H (clock n i))
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (J.toContinuousLinearMap.comp (P * U (clock n i))) _).trans
  refine add_le_add ?_ ?_
  · change ‖((G i).comp J.toContinuousLinearMap).comp (U (clock n i)) -
      (J.toContinuousLinearMap.comp P).comp (U (clock n i))‖ ≤ _
    rw [← sub_comp]
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (u.norm h₁)).trans (a.approx i hi))
  rw [← comp_sub]
  exact (norm_code_left J _).trans h

omit [CompleteSpace F] in
theorem code_ramp_error (hn : 0 < n) (hT : 0 ≤ T) (u : UnitaryPath H T U)
    (b : Bounds H M L) (a : CodeGate J H G T M ξ η n) :
    ‖(chain G n).comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp (U 1)‖ ≤
      error T M L ξ η n := by
  have k : U (clock n 0) = 1 := by simpa [clock] using u.initial
  have p := code_telescope (J := J) (V := fun i => J.toContinuousLinearMap.comp (U (clock n i)))
    (by rw [k]; rfl) a.contract (fun i hi => code_local hn hT u b a hi)
  rw [show clock n n = 1 from div_self (by positivity : (n:ℝ) ≠ 0)] at p
  exact p.trans_eq (by unfold error; field_simp; ring)

end KSVacuum.Simulation
