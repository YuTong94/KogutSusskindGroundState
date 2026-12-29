import KSVacuum.MorseSample

/-!
# Smooth functions whose translated germs are represented on one compact set
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def CompactRange (p : (I → ℝ) → I → ℝ) :=
  ∃ R, ∀ x, p x ∈ closedBall 0 R

structure Regular (p : (I → ℝ) → I → ℝ) (f : (I → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  local_eq (x : I → ℝ) : (fun y => f (x+y)) =ᶠ[𝓝 0] fun y => f (p x+y)

theorem Regular.bounded (h : Regular p f) (v : CompactRange p) :
    ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨r,q⟩ := v
  obtain ⟨B,a⟩ := (isCompact_closedBall _ r).exists_bound_of_continuousOn
    h.smooth.continuous.continuousOn
  refine ⟨|B|,abs_nonneg _,fun x => ?_⟩
  have e : f x = f (p x) := by simpa using (h.local_eq x).eq_of_nhds
  rw [e,← Real.norm_eq_abs]
  exact (a _ (q x)).trans (le_abs_self _)

theorem Regular.const (b : ℝ) : Regular p (fun _ => b) :=
  ⟨contDiff_const,fun _ => EventuallyEq.rfl⟩

theorem Regular.add (a : Regular p f) (b : Regular p g) : Regular p (fun x => f x + g x) :=
  ⟨a.smooth.add b.smooth,fun x => (a.local_eq x).add (b.local_eq x)⟩

theorem Regular.sub (a : Regular p f) (b : Regular p g) : Regular p (fun x => f x - g x) :=
  ⟨a.smooth.sub b.smooth,fun x => (a.local_eq x).sub (b.local_eq x)⟩

theorem Regular.mul (a : Regular p f) (b : Regular p g) : Regular p (fun x => f x * g x) :=
  ⟨a.smooth.mul b.smooth,fun x => (a.local_eq x).mul (b.local_eq x)⟩

theorem Regular.scale (a : Regular p f) (b : ℝ) : Regular p (fun x => b * f x) :=
  (Regular.const b).mul a

theorem Regular.sum {J : Type} {s : Finset J} {A : J → (I → ℝ) → ℝ}
    (h : ∀ i ∈ s, Regular p (A i)) :
    Regular p (fun x => ∑ i ∈ s, A i x) := by
  refine ⟨ContDiff.sum fun i hi => (h i hi).smooth,fun x => ?_⟩
  have q := (eventually_all_finset s).mpr (fun i hi => (h i hi).local_eq x)
  filter_upwards [q] with y hy
  exact sum_congr rfl hy

end KSVacuum.Perturbed.Variance
