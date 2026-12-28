import KSVacuum.EnergyCoordinates
import KSVacuum.PhaseResolution

/-!
# The ideal spectral test and an implementation error budget

The ideal operator is defined by compressing the coherent test.
For any implementation with an additional ε/100 error in operator
norm the total distance to the ground line is at most ε/50.
-/

noncomputable section
open Module
namespace KSVacuum.Measurement.Spectrum
open KSVacuum.Measurement.Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} [Fintype ι] {T : E →ₗ[ℂ] E} {a g B d t ε : ℝ} {p M : ℕ}
  (s : Spectrum ι T a g B)

def block (hm : 0 < M) (p : ℕ) (t : ℝ) : E →L[ℂ] E :=
  sandwich s.basis.repr.toLinearIsometry ((detector hm B).test s.energy p t)

theorem block_contract (hm : 0 < M) (p : ℕ) (t : ℝ) :
    ‖s.block hm p t‖ ≤ 1 := (sandwich_bound _ _).trans (Detector.test_contract _ _ _ _)

theorem filter_error (hm : 0 < M) (hb : 0 < B) (hd : 0 < d) (hd' : d ≤ B)
    (hM : 200*B^2/d^2 ≤ M) (h : 4*d < g)
    (ht : |t-a| ≤ d) (he : (1/2:ℝ)^p ≤ ε) :
    ‖s.block hm p (t+2*d) - Adiabatic.line (s.basis s.o)‖ ≤ ε/100 := by
  rw [block,← s.pick_eq]
  apply (sandwich_lipschitz _ _ _).trans
  apply Detector.test_accuracy _ _ s.gap _ h he
  · exact fun i => accuracy hm hb hd hd' hM (s.bounds i).1 (s.bounds i).2
  · rwa [s.bottom]

theorem implementation (hm : 0 < M) (hb : 0 < B) (hd : 0 < d) (hd' : d ≤ B)
    (hM : 200*B^2/d^2 ≤ M) (h : 4*d < g)
    (ht : |t-a| ≤ d) (he : (1/2:ℝ)^p ≤ ε) {A : E →L[ℂ] E}
    (hA : ‖A - s.block hm p (t+2*d)‖ ≤ ε/100) :
    ‖A - Adiabatic.line (s.basis s.o)‖ ≤ ε/50 := by
  exact (norm_sub_le_norm_sub_add_norm_sub A _ _).trans
    ((add_le_add hA (s.filter_error hm hb hd hd' hM h ht he)).trans_eq (by ring))

end KSVacuum.Measurement.Spectrum
