import KSVacuum.RectFiberProduct

/-!
# Measurable joint inverse and its fixed-residual sections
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

theorem across_fits (h : P.Fits L A (D := D)) :
    ∀ B ∈ ArrayChart.across D R, P.Nearby B (A B) R L :=
  fun B e => h (B,R) e

theorem insert_inj (h : P.Fits L A (D := D)) :
    InjOn (P.insertReserved L A) D := by
  rintro ⟨B,R⟩ u ⟨C,T⟩ v e
  change (P.inverseBranch R L A B,R) = (P.inverseBranch T L A C,T) at e
  rw [Prod.mk.injEq] at e
  rcases e with ⟨w,rfl⟩
  exact Prod.ext (P.inverse_branch_inj _ L A (P.across_fits _ L A h) u v w) rfl

theorem polish_pair (I J : Type) [Fintype I] [Fintype J] :
    PolishSpace ((I → GroupQ) × (J → GroupQ)) := by infer_instance

theorem insert_image (a : Continuous A) (hd : MeasurableSet D) (h : P.Fits L A (D := D)) :
    MeasurableSet (P.insertReserved L A '' D) := by
  have := polish_pair (Edge n m l) P.Residual
  exact hd.image_of_continuousOn_injOn (P.insert_cont L A a h) (P.insert_inj L A h)

theorem insert_across :
    ArrayChart.across (P.insertReserved L A '' D) R =
      P.inverseBranch R L A '' ArrayChart.across D R := by
  ext X
  constructor
  · rintro ⟨⟨B,T⟩,u,e⟩
    change (P.inverseBranch T L A B,T) = (X,R) at e
    rw [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    exact ⟨B,u,rfl⟩
  rintro ⟨B,u,rfl⟩
  exact ⟨(B,R),u,rfl⟩

def weighted (F : ((P.Slot → GroupQ) × (P.Residual → GroupQ)) → ℝ≥0∞)
    (v : (Edge n m l → GroupQ) × (P.Residual → GroupQ)) :=
  ENNReal.ofReal (P.detWeight L A v) * F (P.insertReserved L A v)

theorem weighted_meas {F : ((P.Slot → GroupQ) × (P.Residual → GroupQ)) → ℝ≥0∞}
    {μ : Measure ((Edge n m l → GroupQ) × (P.Residual → GroupQ))}
    (a : Continuous A) (hd : MeasurableSet D) (h : P.Fits L A (D := D)) (f : Measurable F) :
    AEMeasurable (P.weighted L A F) (μ.restrict D) :=
  ((P.detWeight_cont L A a h).aemeasurable hd).ennreal_ofReal.mul
    (f.comp_aemeasurable ((P.insert_cont L A a h).aemeasurable hd))

end KSVacuum.Haar.Forest.Rect.Mesh
