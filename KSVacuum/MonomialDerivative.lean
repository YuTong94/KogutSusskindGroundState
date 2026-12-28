import KSVacuum.MonomialIntegral

/-!
# Removing one labeled factor at a time in the Gaussian pairing term
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

variable [DecidableEq J]

def pairings (r : Finset J) (f : J → I) (i : I) (x : I → ℝ) :=
  ∑ j ∈ r, if f j = i then mono (r.erase j) f x else 0

omit [Fintype I] in
theorem mono_derivative (r : Finset J) (f : J → I) (i : I) :
    Direction i (mono r f) (pairings r f i) := by
  intro x t
  have h (j : J) (_ : j ∈ r) :
      HasDerivAt (fun s : ℝ => (x + Pi.single i s : I → ℝ) (f j))
        (if f j = i then (1:ℝ) else 0) t := by
    by_cases p : f j = i
    · simpa [p] using (hasDerivAt_id' t).const_add (x i)
    · simpa [p] using hasDerivAt_const t (x (f j))
  have w := HasDerivAt.fun_finsetProd h
  unfold pairings mono
  convert w using 1
  apply sum_congr rfl
  intro j _
  by_cases p : f j = i <;> simp [p]

omit [Fintype I] in
theorem pairings_cont (r : Finset J) (f : J → I) (i : I) :
    Continuous (pairings r f i) := by
  apply continuous_finsetSum
  intro j _
  by_cases p : f j = i
  · simpa [p] using mono_cont (r.erase j) f
  · simp [p,continuous_const]

namespace Potential
variable (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) (hu : z ≤ 1)
include h b hz hu


theorem pairing_integral (r : Finset J) (f : J → I) (i : I) :
    Integrable (evaluated z V (pairings r f i) v) ∧
    expectation z v V (pairings r f i) =
      ∑ j ∈ r, if f j = i then expectation z v V (mono (r.erase j) f) else 0 := by
  let F (j : J) (x : I → ℝ) :=
    if f j = i then evaluated z V (mono (r.erase j) f) v x else 0
  have q (j : J) (_ : j ∈ r) : Integrable (F j) := by
    by_cases p : f j = i
    · simpa [F,p] using h.mono_integrable b hz hu (r.erase j) f
    · simp [F,p]
  have d : evaluated z V (pairings r f i) v = fun x => ∑ j ∈ r, F j x := by
    funext x
    simp [F,evaluated,pairings,sum_mul,ite_mul]
  unfold expectation moment
  rw [d,integral_finsetSum r q,Finset.sum_div]
  refine ⟨integrable_finsetSum r q,sum_congr rfl ?_⟩
  intro j _
  by_cases p : f j = i <;> simp [F,p]

end Potential

end KSVacuum.Perturbed
