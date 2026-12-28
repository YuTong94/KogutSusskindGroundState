import KSVacuum.SynthesizedSteps
import KSVacuum.FullRamps

/-!
# Error after conditioning on the successful flags

Keep the state unnormalized throughout the circuit. Both the original
preparation error and each simulated ramp enter linearly. A final
normalization costs at most a factor two in the vector error.
-/

noncomputable section
open Module
namespace KSVacuum.Simulation
open Adiabatic Physical Physical.Poly Physical.Ramp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x y : E} {a b δ : ℝ}

theorem flags (hy : ‖y‖ = 1) (h : ‖x-y‖ ≤ δ) (hd : δ < 1) :
    1-2*δ ≤ ‖x‖^2 ∧ x ≠ 0 ∧ ‖unitVector x-y‖ ≤ 2*δ := by
  have l : |‖x‖-1| ≤ δ := by rw [← hy]; exact (abs_norm_sub_norm_le _ _).trans h
  have p : 0 < ‖x‖ := by linarith only [(abs_le.mp l).1,hd]
  have e : ‖unitVector x-x‖ ≤ δ := by
    unfold unitVector
    nth_rw 3 [← one_smul ℂ x]
    rw [← sub_smul,norm_smul,← Complex.ofReal_inv,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      ← abs_of_pos p,← abs_mul,sub_mul,abs_of_pos p,inv_mul_cancel₀ p.ne',one_mul,abs_sub_comm]
    exact l
  refine ⟨by nlinarith only [(abs_le.mp l).1,sq_nonneg (‖x‖-1)],norm_pos_iff.mp p,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    ((add_le_add e h).trans_eq (two_mul δ).symm)

theorem flag_distance (hy : ‖y‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (h : ‖x-z • y‖ ≤ δ)
    (hd : δ < 1) : 1-2*δ ≤ ‖x‖^2 ∧ x ≠ 0 ∧ pureDistance y (unitVector x) ≤ 2*δ := by
  have k : ‖z • y‖ = 1 := by rw [norm_smul,hz,hy,one_mul]
  obtain ⟨p,q,r⟩ := flags k h hd
  rw [← pureDistance_phase y _ hz]
  exact ⟨p,q,(pureDistance_le_norm k (unitVector_unit q)).trans ((norm_sub_rev _ _).le.trans r)⟩

variable {N m n : ℕ} {hn : 0 < N} {hm : 1 < m} {X T e : ℝ}
  {hd : 2 ≤ finrank ℂ (band hn .physical n)}
  {P Q : band hn .full n →L[ℂ] band hn .full n}
attribute [local instance] Physical.Ramp.complete

theorem simulated_output (f : FullFollows hn hm hd a X T δ)
    (p : ‖P‖ ≤ 1) (q : ‖Q‖ ≤ 1)
    (h₁ : ∀ F, UnitaryPath (up (embed hn .full n) hm a X) T F → ‖P-F 1‖ ≤ b)
    (h₂ : ∀ G, UnitaryPath (down (embed hn .full n) hm X) T G → ‖Q-G 1‖ ≤ b)
    {w : band hn .full n} (hw : ‖w-target hn hm hd a 1‖ ≤ e)
    (small : e + 2*b + δ < 1) :
    1-2*(e+2*b+δ) ≤ ‖Q (P w)‖^2 ∧ Q (P w) ≠ 0 ∧
      pureDistance (target hn hm hd X 0) (unitVector (Q (P w))) ≤ 2*(e+2*b+δ) := by
  obtain ⟨F,G,u,v,c,hc,he⟩ := f.phases
  have d := step_state p (h₁ F u) hw (target_unit hd hm a 1)
  have l := step_state q (h₂ G v) d
    ((u.isometry ⟨zero_le_one,le_rfl⟩ _).trans (target_unit hd hm a 1))
  apply flag_distance (target_unit hd hm X 0) hc _ small
  rw [two_mul,← add_assoc e]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add l ((norm_sub_rev _ _).le.trans he))

end KSVacuum.Simulation
