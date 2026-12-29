import KSVacuum.RectFiberCoverage
import KSVacuum.RectFillGauge
import KSVacuum.ForestRestoreFrame

/-!
# Removing independent internal gauges from invariant integrands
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
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}
open scoped ENNReal
open Set
variable (w : Window k) {φ : (Edge N M T → GroupQ) → ℝ≥0∞}
variable {U : Edge N M T → GroupQ}

def Invariant (φ : (Edge N M T → GroupQ) → ℝ≥0∞) :=
  ∀ U H, φ (changeFrame U H) = φ U

omit [NeZero N] [NeZero M] [NeZero T] in
theorem Invariant.restrict (v : Invariant φ) (δ : ℝ) :
    Invariant ((regular N M T δ).indicator φ) := by
  intro U H
  simp only [indicator,regular,mem_ofPred_eq,curvature_frame,v U H]
  split <;> simp_all

def fields (B : Edge n m l → GroupQ) (y : P.Residual → Color) :=
  P.fiber 1 w.star P.pivot P.origin (B,y)

theorem separate_restore (q : (P.Slot → GroupQ) × (P.Residual → GroupQ)) :
    P.separate.symm (H,q) =
      P.routing.restore (H,(selected P.starLink P.starLink_inj (fun s => !s.2.2)).symm q) := rfl

theorem separate_frame (q : (P.Slot → GroupQ) × (P.Residual → GroupQ)) :
    P.separate.symm (H,q) =
      changeFrame (P.separate.symm (1,q)) (fun v => (P.forest.extend H v)⁻¹) :=
  by
    rw [P.separate_restore,P.separate_restore,P.routing.restore_act H]
    rfl

theorem from_fields (y : P.Residual → Color) :
    P.fiber H w.star P.pivot P.origin (B,y) =
      changeFrame (P.fields w B y) (fun v => (P.forest.extend H v)⁻¹) :=
  P.separate_frame H _

theorem fields_block (c : Curvature B w.parent) (h : y ∈ coords w.free P.Residual) :
    P.block (P.fields w B y) = B :=
  P.fiber_block 1 w.star P.pivot P.origin (P.domain_fits w) (z := (B,y)) ⟨c,h⟩

theorem invariant_integral (v : Invariant φ) (f : Measurable φ) :
    (∫⁻ U in P.sheet w, φ U ∂product probability (Edge N M T)) =
      ∫⁻ B in regular n m l w.parent, ∫⁻ y in coords w.free P.Residual,
        ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (B,y)) * φ (P.fields w B y)
          ∂volume ∂product probability (Edge n m l) := by
  rw [P.sheet_integral w f]
  simp_rw [from_fields,v _ _]
  simp

end KSVacuum.Haar.Forest.Rect.Mesh
