import KSVacuum.MonomialDerivative

/-!
# Gaussian pairings and one attached derivative with no integrability assumptions
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

namespace Potential
variable (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) (hu : z ≤ 1)
include h b hz hu


theorem recurrence [DecidableEq J] {D : (I → ℝ) → ℝ} (d : Direction i V D)
    (c : Continuous D) {B : ℝ} (q : ∀ x, |D x| ≤ B) (r : Finset J) (f : J → I) :
    expectation z v V (fun x => x i * mono r f x) =
      z * (∑ j ∈ r, if f j = i then expectation z v V (mono (r.erase j) f) else 0) -
        z*v*expectation z v V (fun x => mono r f x * D x) := by
  obtain ⟨m,e⟩ := h.pairing_integral b hz hu r f i
  rw [← e]
  exact integration_by_parts (mono_derivative r f i) d (mono_cont r f)
    (pairings_cont r f i) h.cont c hz (h.mono_integrable b hz hu r f)
    m (h.leading b hz hu r f i) (h.mono_insert b hz hu r f c q)

omit hu in
theorem normalization : 0 < mass z V v := by
  rw [mass_eq]
  exact (h.scale b).positive hz

theorem mixed_bound (p : r.Nonempty) (f : J → I) :
    expectation z v V (fun x => |mono r f x|) ≤
      r.card * (2*r.card.factorial*exp (1/2+L)*(√z)^r.card) := by
  rw [expectation,div_le_iff₀ (h.normalization b hz),mul_assoc]
  exact (h.mono_moment b hz hu p f).2

end Potential

end KSVacuum.Perturbed
