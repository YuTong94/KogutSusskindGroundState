import KSVacuum.RectFiberSubstitution
import KSVacuum.RectStarDensity
import KSVacuum.ArrayChartExpansion

/-!
# The triangular change at fixed unreserved link values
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

def insertReserved (v : (Edge n m l → GroupQ) × (P.Residual → GroupQ)) :=
  (P.inverseBranch v.2 L A v.1,v.2)

def detWeight (v : (Edge n m l → GroupQ) × (P.Residual → GroupQ)) :=
  P.reservedDensity v.1 (A v.1) v.2 L

def Fits := ∀ v ∈ D, P.Nearby v.1 (A v.1) v.2 L

theorem detWeight_prod (v : (Edge n m l → GroupQ) × (P.Residual → GroupQ)) :
    P.detWeight L A v = ∏ s, factorOn L (P.coefficients v.1 (A v.1) v.2 s) := rfl

theorem insert_cont (a : Continuous A) (h : P.Fits L A (D := D)) :
    ContinuousOn (P.insertReserved L A) D := by
  intro p hp
  have c : Continuous (fun v : (Edge n m l → GroupQ) × (P.Residual → GroupQ) =>
      (v.1,A v.1,v.2)) := continuous_fst.prodMk ((a.comp continuous_fst).prodMk continuous_snd)
  have t := (P.restored_cont _ _ _ L (h p hp)).comp
    (f := fun v : (Edge n m l → GroupQ) × (P.Residual → GroupQ) => (v.1,A v.1,v.2))
    (x := p) c.continuousAt
  exact (t.prodMk continuousAt_snd).continuousWithinAt

theorem prod_at {I E : Type} [Fintype I] [TopologicalSpace E] {p : E}
    (f : I → E → ℝ) (h : ∀ i, ContinuousAt (f i) p) :
    ContinuousAt (fun v => ∏ i, f i v) p :=
  tendsto_finsetProd (f := f) (a := fun i => f i p) _ fun i _ => h i

theorem detWeight_cont (a : Continuous A) (h : P.Fits L A (D := D)) :
    ContinuousOn (P.detWeight L A) D := by
  intro p hp
  let C (s : P.Star) (v : (Edge n m l → GroupQ) × (P.Residual → GroupQ)) :=
    P.coefficients v.1 (A v.1) v.2 s
  have c : Continuous (fun v : (Edge n m l → GroupQ) × (P.Residual → GroupQ) =>
      (v.1,A v.1,v.2)) := continuous_fst.prodMk ((a.comp continuous_fst).prodMk continuous_snd)
  have w (s : P.Star) : Continuous (C s) := by
    have m := (P.coefficients_cont s).comp c
    simp only [Function.comp_def] at m
    exact m
  have t (s : P.Star) : ContinuousAt (factorOn L ∘ C s) p :=
    (factorOn_cont (C s p) L (h p hp s)).comp (f := C s) (x := p) (w s).continuousAt
  have d : P.detWeight L A = (fun v => ∏ s, (factorOn L ∘ C s) v) :=
    funext (P.detWeight_prod L A)
  rw [d]
  exact (prod_at (fun s => factorOn L ∘ C s) t).continuousWithinAt

end KSVacuum.Haar.Forest.Rect.Mesh
