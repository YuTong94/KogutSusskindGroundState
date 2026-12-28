import KSVacuum.FilterProtocol

/-!
# Returning to the original Hilbert space

The final state is the conditional ensemble with the internal records
discarded. Every binary effect on the original space has outcome
probability within ε of its probability on the uncut vacuum.
-/

noncomputable section
namespace KSVacuum.Measurement.Protocol

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {ι α : Type} [Fintype ι] [Fintype α] {T : E →ₗ[ℂ] E}
  {a g B d ε : ℝ} {M p : ℕ} {hm : 0 < M}
  {s : Spectrum ι T a g B} {w : Ensemble α E} (r : Protocol s w hm p ε)

theorem pass_independent (D D' : Effect E) (d : ℝ) :
    (r.report d D).pass = (r.report d D').pass := rfl

theorem output (hb : 0 < B) (hd : 0 < d) (hd' : d ≤ B) (hM : 200*B^2/d^2 ≤ M)
    (hg : 4*d < g) (h : 9/10 ≤ w.overlap (s.basis s.o))
    (he : (1/2:ℝ)^p ≤ ε) (he' : ε ≤ 1) (U : E →ₗᵢ[ℂ] F)
    {v : F} (hv : ‖v‖ = 1) (hc : pureDistance v (U (s.basis s.o)) ≤ ε/8) (D : Effect F) :
    2/3 ≤ (r.report d (D.restrictTo U)).pass ∧
    |(r.report d (D.restrictTo U)).conditional - D.value v| ≤ ε := by
  obtain ⟨k,l⟩ := r.filter hb hd hd' hM hg h he he' (D.restrictTo U)
  rw [D.restrict_value] at l
  have t : ‖U (s.basis s.o)‖ = 1 := by rw [U.norm_map,s.unit]
  have b := D.phase_close t hv (PhaseClose.of_pure hv t hc).symm
  have e : 0 ≤ ε := le_trans (by positivity) he
  exact ⟨k,(abs_sub_le _ _ _).trans ((add_le_add l b).trans (by linarith))⟩

end KSVacuum.Measurement.Protocol
