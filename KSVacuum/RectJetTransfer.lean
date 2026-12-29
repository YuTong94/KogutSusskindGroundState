import KSVacuum.RectJetExtension

/-!
# Recovering any analytic link family by the uniformly bounded extension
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
variable {I : Type} [Fintype I] {u : E} {W : E → I → GroupQ}
    (h : ∀ i, FamilyAt u (fun t => W t i))

def input (W : E → I → GroupQ) (u t : E) (i : I) :=
  reprQ (W t i * (W u i)⁻¹)

include h

theorem input_smooth : ContDiffAt ℝ ω (input W u) u :=
  contDiffAt_pi.mpr fun i => (h i).mul (.const _)

theorem family_recovers :
    W =ᶠ[𝓝 u] (fun t => chart (W u) (input W u t)) := by
  have p : ∀ᶠ t in 𝓝 u, ∀ i, gap (W t i * (W u i)⁻¹) < Chart.width/4 := by
    refine eventually_all.mpr fun i => ?_
    have r := (contDiffAt_pi.mp (input_smooth h) i).continuousAt
    have l : ‖input W u u i - 1‖ < Chart.width/4 := by simp [input,Chart.width_pos]
    exact (r.sub continuousAt_const).norm.eventually (gt_mem_nhds l)
  filter_upwards [p] with t ht
  funext i
  rw [chart,input,retract_exact _ (ht i),inv_mul_cancel_right]

theorem transfer {H : (I → GroupQ) → F}
    (p : ContDiff ℝ n (fun X => H (chart (W u) X))) :
    ContDiffAt ℝ n (fun t => H (W t)) u := by
  refine (p.contDiffAt.comp u ((input_smooth h).of_le (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [family_recovers h] with t ht
  exact congrArg H ht

end KSVacuum.Haar.Forest.Rect.Jets
