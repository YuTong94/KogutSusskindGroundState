import KSVacuum.RectHessianShort

/-!
# Summing finite-range factors and transporting their derivatives on the chart
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
variable {S : Type} [Fintype S]

def shortCost (α B R : ℝ) := B * Real.exp (96*α) * R

theorem short_sum [NeZero r] (p : 0 < α) {z : S → Vert n m l}
    {G : S → (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
    (h : ∀ t, P.Short (z t) w r B (G t)) (c : 0 ≤ B) (e : 0 ≤ R)
    (d : ∀ a, ∑ t, Real.exp (-α*P.siteDist (z t) a) ≤ R) :
    P.Decays w r α (shortCost α B R) (fun V y => ∑ t, G t V y) := by
  have f {V u} (b : Curvature V w.parent) (t : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (fun y => ∑ i, G i V y) u j = ∑ i, entry (G i V) u j :=
    entry_total j (F := fun i => G i V) (fun i => (h i).smooth b t)
  refine ⟨by unfold shortCost; positivity,fun b hu =>
    ContDiffAt.sum (fun i _ => (h i).smooth b hu),?_,?_⟩
  · intro V u b hu j
    rw [f b hu j,shortCost,mul_right_comm]
    exact sum_entries (by positivity) (d (j 0)) (fun t => (h t).paid p b hu j 0)
  intro V W u b b' hu j i L a
  rw [f b hu j,f b' hu j,← sum_sub_distrib,shortCost,← mul_assoc,mul_right_comm]
  exact sum_entries (by positivity) (d (j i)) (fun t => (h t).outside p b hu j i L b' a)

variable {P} in
theorem Decays.congr (h : P.Decays w r α B F)
    (e : ∀ {V u}, Curvature V w.parent → ‖u‖ ≤ w.core → H V =ᶠ[𝓝 u] F V) :
    P.Decays w r α B H := by
  have a {V u} (b : Curvature V w.parent) (t : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (H V) u j = entry (F V) u j := by
    rw [entry,((e b t).iteratedFDeriv (𝕜 := ℝ) r).eq_of_nhds]
    rfl
  refine ⟨h.nonneg,fun b t => (h.smooth b t).congr_of_eventuallyEq (e b t),?_,?_⟩
  · intro V u b t j
    rw [a b t j]
    exact h.bound b t j
  intro V W u b b' t j i L s
  rw [a b t j,a b' t j]
  exact h.exterior b b' t j i L s

end KSVacuum.Haar.Forest.Rect.Mesh
