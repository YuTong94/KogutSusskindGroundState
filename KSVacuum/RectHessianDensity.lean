import KSVacuum.RectHessianJacobian

/-!
# Logarithmic volume derivatives including every star and residual link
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
variable (q : Bounds w r C) (p : 0 < α)

def logVolume (w : Window k) (V : Edge n m l → GroupQ) (u : P.Scalar → ℝ) :=
  Real.log (P.jacobi w.star P.pivot P.origin (V,P.bundle u))

theorem volume_eq (b : Curvature V w.parent) (h : P.bundle u ∈ coords w.free P.Residual) :
    P.logVolume w V u = (∑ s, starLog w (P.parameters s V (P.bundle u))) +
      ∑ e, singleLog (P.bundle u e) := by
  have t := (P.sheet_positive w (z := (V,P.bundle u)) ⟨b,h⟩).ne'
  rw [jacobi_factors,mul_ne_zero_iff] at t
  rw [logVolume,jacobi_factors,Real.log_mul t.1 t.2,Real.log_prod (prod_ne_zero_iff.mp t.1),
    Real.log_prod (prod_ne_zero_iff.mp t.2)]
  rfl

def volumeCost (k r : ℕ) (α C : ℝ) :=
  shortCost α (logCost k r C) (price 8 (2*α) 3) +
  shortCost α (r.factorial*C) (3 * cellCost k α)

include q p in
theorem volume_decay [NeZero r] : P.Decays w r α (volumeCost k r α C) (P.logVolume w) := by
  have c : 0 ≤ C := zero_le_one.trans q.log.large
  have a : 0 ≤ price 8 (2*α) 3 := price_nonneg (by norm_num) (by positivity) _
  have t := parameter_nonneg k (prefactor_pos r C).le
  have x := P.short_sum p (z := fun s : P.Star => s.val)
    (G := fun s V u => starLog w (P.parameters s V (P.bundle u))) (P.star_short q)
    (by unfold logCost; positivity) a (P.star_sum p)
  have y := P.short_sum p (z := P.address) (G := fun e _ u => singleLog (P.bundle u e))
    (P.single_short q) (by positivity) (by unfold cellCost; positivity) (P.free_sum p)
  apply (x.add y).congr
  intro V u b h
  have e : ∀ᶠ y in 𝓝 u, P.bundle y ∈ coords w.free P.Residual :=
    P.bundle.continuous.continuousAt ((coords_open _ _).mem_nhds (P.in_cube w h))
  exact e.mono fun _ l => P.volume_eq b l

end KSVacuum.Haar.Forest.Rect.Mesh
