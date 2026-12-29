import KSVacuum.RectJetPath

/-!
# Uniform derivative controls for the cutoff logarithm at every unit quaternion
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

def LogBound (n : ℕ) (C : ℝ) := 1 ≤ C ∧
  ∀ (i : Fin 3) (j : ℕ), j ≤ n → ∀ g : GroupQ, ‖iteratedFDeriv ℝ j
    (Atlas.component i) (reprQ g)‖ ≤ C

theorem logs (n : ℕ) : ∃ C, LogBound n C := by
  choose M b h using fun i => compact_bound (isCompact_closedBall (0:ℍ) 1)
    (component_smooth i n)
  have p (i : Fin 3) : M i ≤ ∑ j, M j :=
    single_le_sum (f := M) (fun j _ => zero_le_one.trans (b j)) (mem_univ i)
  refine ⟨_,(b 0).trans (p 0),fun i j a g => ?_⟩
  exact (h i _ a _ (by simp [Metric.mem_closedBall,repr_unit])).trans (p _)

theorem Link.log (l : Link n U D) (b : LogBound n C) (i : Fin 3) :
    Control n (fun x => angle (U x) i) (n.factorial*C) D := by
  exact Control.compose l (component_smooth i n) (zero_le_one.trans b.1)
    (fun j a t => b.2 i j a (U t))

include h in
theorem chi_bound (u : Size z i r) (b : LogBound n C) (a : Fin 3) :
    Control n (fun t => chi x z i (W t) a) (n.factorial*C) ((6*r+1)*D) :=
  (loop_bound h x z i u).log b a

end KSVacuum.Haar.Forest.Rect.Jets
