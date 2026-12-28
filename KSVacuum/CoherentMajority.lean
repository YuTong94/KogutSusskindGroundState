import KSVacuum.CoherentReadout

/-!
# Coherent majority filtering in energy coordinates

The work registers use independent amplitude factors conditional on
the energy label. The successful block approximates the projector onto
the unique ground coordinate in operator norm.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement
open Quadrature

variable {ι α : Type} [Fintype ι] [Fintype α]

namespace Detector
variable (D : Detector α) (E : ι → ℝ)

def parallel (n : ℕ) : Readout ι (Fin n → α) where
  f i w := ∏ j, D.amplitude (E i) (w j)
  unit i := by
    simp only [norm_prod,← prod_pow]
    exact ((D.law (E i)).iid n).total

omit [Fintype ι] in
theorem parallel_law (n : ℕ) (i : ι) :
    (D.parallel E n).law i = (D.law (E i)).iid n := by
  have h : ((D.parallel E n).law i).weight = ((D.law (E i)).iid n).weight := by
    funext w
    simp only [Readout.law,parallel,norm_prod,← prod_pow,law,Law.iid]
  generalize (D.parallel E n).law i = p at *
  generalize (D.law (E i)).iid n = q at *
  cases p
  cases q
  congr

def test (p : ℕ) (t : ℝ) : Ket ι →L[ℂ] Ket ι :=
  (D.parallel E (rounds p)).filterBlock (D.passes p t)

theorem test_eq (p : ℕ) (t : ℝ) :
    D.test E p t = diagonal (fun i => (D.response p t (E i):ℂ)) := by
  rw [test,Readout.response]
  simp only [parallel_law,response]

theorem test_contract (p : ℕ) (t : ℝ) : ‖D.test E p t‖ ≤ 1 := by
  rw [test_eq]
  apply diagonal_bound zero_le_one
  intro i
  obtain ⟨a,b⟩ := D.response_bounds p t (E i)
  rw [Complex.norm_real,Real.norm_of_nonneg a]
  exact b

end Detector

def pick (o : ι) : Ket ι →L[ℂ] Ket ι := diagonal (fun i => if i = o then 1 else 0)

theorem Detector.test_accuracy (D : Detector α) {E : ι → ℝ} {p : ℕ} {d t g ε : ℝ} {o : ι}
    (h : ∀ i, D.Accurate (E i) d) (hs : ∀ i, i ≠ o → E o + g ≤ E i)
    (ht : |t-E o| ≤ d) (hd : 4*d < g) (he : (1/2:ℝ)^p ≤ ε) :
    ‖D.test E p (t+2*d) - pick o‖ ≤ ε/100 := by
  have a : 0 ≤ ε := le_trans (by positivity) he
  rw [Detector.test_eq,pick]
  apply diagonal_diff (by positivity)
  intro i
  by_cases b : i = o
  · subst i
    rw [ite_eq_left rfl,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact D.ground_response (h o) ht he
  · rw [ite_eq_right b,sub_zero,Complex.norm_real,Real.norm_eq_abs]
    exact D.excited_response (h i) ht hd (hs i b) he

end KSVacuum.Measurement
