import KSVacuum.RectFiberReadback

/-!
# Positive real branch density as a product of local factors
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Set
variable (A : (Edge n m l → GroupQ) → P.Slot → GroupQ)
  {S : Set (Edge n m l → GroupQ)}
open Atlas.ArrayChart
open scoped ENNReal
variable {D : Set ((Edge n m l → GroupQ) × (P.Residual → GroupQ))}
variable {F : ((P.Slot → GroupQ) × (P.Residual → GroupQ)) → ℝ≥0∞}
variable {d : ℝ} (Z : (Edge n m l → GroupQ) → P.Residual → GroupQ)
  {T₀ : Set ((Edge n m l → GroupQ) × (P.Residual → Color))}
variable {φ : (Edge N M T → GroupQ) → ℝ≥0∞}

def volumeFactor (d : ℝ) (z : (Edge n m l → GroupQ) × (P.Residual → Color)) :=
  ArrayChart.jac d z.2 * P.detWeight L A (expand Z z)

theorem detWeight_pos (h : P.Fits L A (D := D))
    {v : (Edge n m l → GroupQ) × (P.Residual → GroupQ)} (hv : v ∈ D) :
    0 < P.detWeight L A v := by
  rw [detWeight_prod]
  exact Finset.prod_pos fun s _ => factorOn_pos _ L (h v hv s)

theorem volume_positive (u : LinkBox d) (h : P.Admissible L A Z d T₀)
    {z : (Edge n m l → GroupQ) × (P.Residual → Color)} (e : z ∈ T₀) :
    0 < P.volumeFactor L A Z d z ∧
    P.density L A Z d z = ENNReal.ofReal (P.volumeFactor L A Z d z) := by
  have a := ArrayChart.jac_pos u z.2 (h.1 _ e)
  have b := P.detWeight_pos L A h.2 (v := expand Z z) ⟨z,e,rfl⟩
  refine ⟨mul_pos a b,?_⟩
  rw [volumeFactor,density,weight_eq u _ (h.1 _ e),ENNReal.ofReal_mul a.le]

theorem volume_log (u : LinkBox d) (h : P.Admissible L A Z d T₀)
    {z : (Edge n m l → GroupQ) × (P.Residual → Color)} (e : z ∈ T₀) :
    Real.log (P.volumeFactor L A Z d z) =
      (∑ r, Real.log (haarJac d (z.2 r))) +
      ∑ s, Real.log (factorOn L (P.coefficients z.1 (A z.1) (put (Z z.1) z.2) s)) := by
  have a := ArrayChart.jac_pos u z.2 (h.1 _ e)
  have b := P.detWeight_pos L A h.2 (v := expand Z z) ⟨z,e,rfl⟩
  have t := h.2 (expand Z z) ⟨z,e,rfl⟩
  rw [volumeFactor,Real.log_mul a.ne' b.ne',ArrayChart.jac,detWeight_prod,
    Real.log_prod (fun r _ => (u.jac_pos ((mem_coords z.2).mp (h.1 z e) r)).ne'),
    Real.log_prod (fun s _ => (factorOn_pos _ L (t s)).ne')]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh
