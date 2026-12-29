import KSVacuum.RectFiberSections

/-!
# Reserved change of variables under integration of the unreserved coordinates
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

def jointLaw :=
  (product probability P.Slot).prod (product probability P.Residual)

def parentLaw :=
  (product probability (Edge n m l)).prod (product probability P.Residual)

theorem insert_integral (a : Continuous A) (hd : MeasurableSet D)
    (h : P.Fits L A (D := D)) (f : Measurable F) :
    (∫⁻ z in P.insertReserved L A '' D, F z ∂P.jointLaw) =
      ∫⁻ v in D, P.weighted L A F v ∂P.parentLaw := by
  rw [jointLaw,parentLaw,across_integral (P.insert_image L A a hd h) f.aemeasurable,
    across_integral hd (P.weighted_meas L A a hd h f)]
  apply lintegral_congr
  intro R
  rw [insert_across]
  exact P.reserved_substitution R L A (across_meas hd R) a.continuousOn
    (P.across_fits R L A h) (fun X => F (X,R))

end KSVacuum.Haar.Forest.Rect.Mesh
