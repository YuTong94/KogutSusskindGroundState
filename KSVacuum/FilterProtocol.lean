import KSVacuum.EnergySamples

/-!
# The median and coherent filter protocol, §8.2

The implementation may perturb the sampling law by 1/200 on each
event and the final successful block by ε/100 at each threshold.
The ideal specification has a realization using the finite Fourier
readout defined here. No value of the ground energy is an input to
the median rule or the threshold circuit.
-/

noncomputable section
namespace KSVacuum.Measurement
open KSVacuum.Measurement.Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι α : Type} [Fintype ι] [Fintype α] {T : E →ₗ[ℂ] E}
  {a g B d ε : ℝ} {M p : ℕ} {hm : 0 < M}
  {s : Spectrum ι T a g B} {w : Ensemble α E}

structure Protocol (s : Spectrum ι T a g B) (w : Ensemble α E) (hm : 0 < M)
    (p : ℕ) (ε : ℝ) where
  record : Law (Fin M)
  samples : ∀ P, (s.samples w (detector hm B) ⟨0,hm⟩).prob P - 1/200 ≤ record.prob P
  test : ℝ → E →L[ℂ] E
  contract : ∀ t, ‖test t‖ ≤ 1
  accuracy : ∀ t, ‖test t - s.block hm p t‖ ≤ ε/100

namespace Protocol

def ideal (s : Spectrum ι T a g B) (w : Ensemble α E) (hm : 0 < M)
    (p : ℕ) (he : 0 ≤ ε) : Protocol s w hm p ε where
  record := s.samples w (detector hm B) ⟨0,hm⟩
  samples _ := sub_le_self _ (by norm_num)
  test := s.block hm p
  contract := s.block_contract hm p
  accuracy _ := by rw [sub_self,norm_zero]; positivity

variable (r : Protocol s w hm p ε)

def estimate (B : ℝ) (y : Fin (rounds p) → Fin M) := median p (read B ∘ y)

def report (d : ℝ) (D : Effect E) : Report :=
  Report.average (r.record.iid (rounds p)) fun y =>
    (w.attempt D (r.test (estimate B y + 2*d)) (r.contract _)).retry

theorem location (hb : 0 < B) (hd : 0 < d) (hd' : d ≤ B) (hM : 200*B^2/d^2 ≤ M)
    (h : 9/10 ≤ w.overlap (s.basis s.o)) (he : (1/2:ℝ)^p ≤ ε) :
    1-ε/100 ≤ (r.record.iid (rounds p)).prob (fun y => |estimate B y - a| ≤ d) := by
  have k := s.bounds s.o
  rw [s.bottom] at k
  have l := s.sample_lower w (detector hm B) ⟨0,hm⟩ h
    (Fourier.accuracy hm hb hd hd' hM k.1 k.2)
  apply median_estimate r.record (read B) _ he
  apply le_trans _ (r.samples _)
  exact (by norm_num : (29:ℝ)/50 ≤ 147/250-1/200).trans (sub_le_sub l le_rfl)

theorem filter (hb : 0 < B) (hd : 0 < d) (hd' : d ≤ B) (hM : 200*B^2/d^2 ≤ M)
    (hg : 4*d < g) (h : 9/10 ≤ w.overlap (s.basis s.o))
    (he : (1/2:ℝ)^p ≤ ε) (he' : ε ≤ 1) (D : Effect E) :
    2/3 ≤ (r.report d D).pass ∧
    |(r.report d D).conditional - D.value (s.basis s.o)| ≤ ε/4 := by
  have u : 0 ≤ ε := le_trans (by positivity) he
  have e := r.location hb hd hd' hM h he
  exact w.conditional_filter D _ _ u he' (s.unit _) h e
    (fun y => r.test (estimate B y + 2*d)) (fun _ => r.contract _)
    (fun y hy => s.implementation hm hb hd hd' hM hg hy he (r.accuracy _))

end Protocol
end KSVacuum.Measurement
