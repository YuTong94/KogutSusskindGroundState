import KSVacuum.WeakGaussianMatch
import KSVacuum.WeakGaussianShift
import KSVacuum.WeakGaussianObserve

/-!
# Elimination of the based temporal variables from the microscopic action
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar
variable {N M n k K m : ℕ} {hn : 0 < N} {r : Plan N M}
  {σ δ α x a : ℝ} {Ω : GroupQ}
  {F : Coordinates.Space hn (Fin (n*K)) → ℝ}

theorem Matches.decomposition (h : Matches hn r x σ a Ω F) (hx : 0 < x)
    (p : 0 < K) (α δ : ℝ) (z : Coordinates.Space hn (Fin (n*K))) :
    insertPin hn r p α δ x F z =
      transverse hn r Ω p σ δ α (history hn r (n*K) hx z).1 +
        ∑ i, gaugeEnergy hn a (shifted hn r Ω hx z i) := by
  rw [insertPin,h z (history hn r (n*K) hx z).1 (shifted hn r Ω hx z)
    (history_spatial hn r hx z) (shifted_time hn r Ω hx z),pin_history hn r hx]
  unfold gaugeEnergy transverse
  exact add_right_comm _ _ _

theorem Matches.integral (h : Matches hn r x σ a Ω F) (hx : 0 < x)
    (p : 0 < K) (α δ : ℝ) :
    mass (insertPin hn r p α δ x F) =
    treeJacobian hn r x ^ (n*K) *
      (mass (transverse (n := n) hn r Ω p σ δ α) * mass (gaugeEnergy hn a) ^ (n*K)) := by
  rw [← longitudinal]
  refine split_integral (pow_nonneg (treeJacobian_pos hn r hx).le (n*K))
    (history hn r (n*K) hx) (history_volume hn r (n*K) hx) (shift hn r Ω x)
    (continuous_shift hn r Ω (n*K) x).measurable
    (fun z => exp (-insertPin hn r p α δ x F z))
    (fun y => exp (-transverse hn r Ω p σ δ α y))
    (fun u => exp (-(∑ i, gaugeEnergy hn a (u i)))) ?_
  intro z
  rw [h.decomposition hx,neg_add,Real.exp_add]
  rfl

end KSVacuum.Weak.Gaussian
