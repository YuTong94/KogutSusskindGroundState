import KSVacuum.RectNeumannChart

/-!
# The physical one-window comparison at all sufficiently small spacings
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open Hessian Hessian.Coordinates Real
variable {X Y k r R pad : ℕ} [NeZero X] [NeZero Y]
  {c B β α A ρ z a d : ℝ} {U V : GridLevel X Y c B β} {h : GridMove U V}
  {G F : Entries} {S W W' : ℝ} {x y u : V.Links}

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
  cubeRadius freeRadius zLimit variationBound rowCost extractionDepth marginDepth

theorem window_bands (w : Window k) (p : 0 < α) (b : 0 < B)
    (g : 0 < β) (l : RatioOK k (ratePrice B β)) (A : ℝ) :
    WindowBands w α A B β := by
  obtain ⟨a,d,h₁,h₂,e⟩ := Band.budget_at w p g b A
  apply e.mono
  intro ρ v _ budget _
  refine ⟨2*a,Band.price w α A B β,d,mul_nonneg zero_le_two h₁,
    Band.price_nonneg ..,h₂,?_⟩
  apply ((uniform_ready w zero_lt_one α A B β b).and
    ((uniform_ready w v α A B β b).and budget)).mono
  rintro z hz _ ⟨m,n,q⟩ X Y _ _ c U V P f o h u t G F S W W' s sym
    target source r R pad j dep x hx y hy i hi e₁ e₂
  have β₀ := f.input.exponent P
  have cell := f.input.assignment P U.D
  have E := P.rate_positive w s p β₀ cell b
  have M : 0 ≤ rowCost w α A (rateOf β) (matrixPrice B β) := by
    unfold rowCost
    have r := P.effective_decay s p cell β₀ (jetBound w 2) (z := 1) (by simp) one_ne_zero
    exact matrixCost_nonneg k (lt_min p β₀) r.nonneg
  rw [mul_assoc] at dep
  obtain ⟨u₀⟩ := GridMove.band_data (h := h) s p sym l v t (m E) (n E)
    (q M) target source j dep hx hy hi e₁ e₂
  exact u₀.comparison target source hz u j hx hy hi e₁ e₂

end KSVacuum.Haar.Forest.Rect.Mesh
