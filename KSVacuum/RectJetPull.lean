import KSVacuum.RectJetRooted
import KSVacuum.RectJetTransfer
import KSVacuum.RectJetFields

/-!
# Uniform estimates for the local pullback of the infinite series
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
open Atlas
variable {U V : E → GroupQ}
open TreeChart
variable {N M T : ℕ} {W : E → Edge N M T → GroupQ}
  (h : ∀ e, Link n (fun t => W t e) D)
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow TreeChart.Series
variable {d : ℕ} (v : Energy.Lattice) (I : Slots d)
  {α β R : ℝ} {P : Coefficient d} (b : LogBound n C) (p : 0 < α)
variable (s : Controlled P α R)
variable {u : E} (t : ∀ e, AtLink n u (fun z => W z e) D)
variable {I : Type} [Fintype I] {V : E → I → GroupQ}
  (q : ∀ i, AtLink n u (fun t => V t i) D)

include q

theorem input_rate (e : 0 ≤ D) : At n u (input V u) 1 D := by
  refine assemble zero_le_one e fun i => ?_
  have a := (q i).mul (AtLink.const (V u i)⁻¹ le_rfl)
  rw [add_zero] at a
  exact a

theorem recovers :
    V =ᶠ[𝓝 u] (fun t => chart (V u) (input V u t)) := by
  have p : ∀ᶠ t in 𝓝 u, ∀ i, gap (V t i * (V u i)⁻¹) < Chart.width/4 := by
    refine eventually_all.mpr fun i => ?_
    have r := ((q i).mul (AtLink.const (V u i)⁻¹ le_rfl)).smooth.continuousAt
    have l : ‖input V u u i - 1‖ < Chart.width/4 := by simp [input,Chart.width_pos]
    exact (r.sub continuousAt_const).norm.eventually (gt_mem_nhds l)
  filter_upwards [p] with t ht
  funext i
  rw [chart,input,retract_exact _ (ht i),inv_mul_cancel_right]

theorem pull_estimate {H : (I → GroupQ) → ℝ} (e : 0 ≤ D) (k : 0 ≤ K)
    (v : ContDiff ℝ n (fun X => H (chart (V u) X)))
    (a : ∀ j : ℕ, j ≤ n → ∀ X,
      ‖iteratedFDeriv ℝ j (fun X => H (chart (V u) X)) X‖ ≤ K) :
    At n u (fun t => H (V t)) (n.factorial*K) D := by
  have w := (input_rate q e).compose v.contDiffAt k (fun i p => a i p _)
  have r : (fun t => H (V t)) =ᶠ[𝓝 u] (fun t => H (chart (V u) (input V u t))) := by
    filter_upwards [recovers q] with t ht
    exact congrArg H ht
  refine ⟨w.smooth.congr_of_eventuallyEq r,w.size,w.scale,fun j u => ?_⟩
  rw [(r.iteratedFDeriv ℝ j).eq_of_nhds]
  exact w.bound j u

end KSVacuum.Haar.Forest.Rect.Jets
