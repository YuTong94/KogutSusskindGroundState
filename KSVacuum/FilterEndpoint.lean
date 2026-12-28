import KSVacuum.FilterDistance
import KSVacuum.EndpointVacuum
import KSVacuum.UniformCandidate

/-!
# The endpoint Hamiltonian as a finite spectral filter input

The bandwidth follows from the actual kinetic and potential bounds.
The comparison uses the unrestricted endpoint gap. The eigenbasis is
a proof device for the controlled evolution and measurements.
-/

noncomputable section
open Module
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Measurement
attribute [local instance] Physical.complete

variable {N m n : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}

def bandwidth (N n : ℕ) (x : ℝ) := 1+x/2*ceiling N n+budget N x

theorem bandwidth_one (N n : ℕ) (hx : 0 < x) : 1 ≤ bandwidth N n x := by
  unfold bandwidth ceiling Test.weight budget
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem band_energy (hn : 0 < N) (hm : 1 < m) (hx : 0 < x)
    (w : band hn .full n) (h : ‖w‖ = 1) :
    0 ≤ energy (embed hn .full n) hm x 0 w ∧
      energy (embed hn .full n) hm x 0 w ≤ bandwidth N n x := by
  refine ⟨nonnegative hn hm hx le_rfl _,(upper hn hm hx zero_le_one _).trans ?_⟩
  have a := embed_bound w
  rw [h,one_pow,mul_one] at a
  rw [LinearIsometry.norm_map,h,one_pow,mul_one,bandwidth]
  exact add_le_add ((mul_le_mul_of_nonneg_left a (half_pos hx).le).trans
    (le_add_of_nonneg_left zero_le_one)) le_rfl

abbrev EndSpectrum (hn : 0 < N) (hm : 1 < m) (x g : ℝ) (n : ℕ) :=
  Spectrum (Fin (finrank ℂ (band hn .full n))) (compressed (embed hn .full n) hm x 0)
    (Variational.first (energy (embed hn .full n) hm x 0)) (g/2) (bandwidth N n x)

structure Endpoint (hn : 0 < N) (hm : 1 < m) (x g ε : ℝ) (n : ℕ) where
  spectrum : EndSpectrum hn hm x g n
  vacuum : States hn .full
  unit : ‖vacuum‖ = 1
  physical : vacuum.val ∈ invariant hn
  bottom : form hn hm .full x 0 vacuum = Variational.first (form hn hm .physical x 0)
  cutoff : pureDistance vacuum.val (spectrum.basis spectrum.o).val ≤ ε/8

theorem endpoint_exists (hN : 2 ≤ N) (hx : 0 < x) (h : 1 ≤ n)
    (f : FinalVacuum hn hm x g ε n) : Nonempty (Endpoint hn hm x g ε n) := by
  let U := embed hn .full n
  have he (w : band hn .full n) :
      energy U hm x 0 w = (⟪w,compressed U hm x 0 w⟫_ℂ).re := by
    rw [compressed_form,Complex.ofReal_re]
  obtain ⟨s⟩ := spectrum_exists (compressed_symmetric U hm x 0) (two_dim hn hN .full h)
    he (band_energy hn hm hx) f.separation
  obtain ⟨v,w,hv,hp,hb,_,_,_,hd,hu⟩ := f.states
  obtain ⟨c,hc,e⟩ := hu (s.basis s.o) (s.unit s.o) (s.ground_energy he)
  refine ⟨⟨s,v,hv,hp,hb,?_⟩⟩
  rw [← e]
  change pureDistance v.val (c • w.val) ≤ _
  rw [pureDistance_phase_right _ _ hc]
  exact hd

end KSVacuum.Physical.Poly
