import KSVacuum.RectFiberGauged

/-!
# Measurable slices of the cube which reconstruct regular children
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

def good (B : Edge n m l → GroupQ) (δ : ℝ) :=
  coords w.free P.Residual ∩ P.fields w B ⁻¹' regular N M T δ

theorem fields_meas (b : Curvature B w.parent) :
    Measurable (fun y : coords w.free P.Residual => P.fields w B y.val) := by
  let F (y : coords w.free P.Residual) := expand P.origin (B,y.val)
  have m : Measurable F := (expand_meas P.origin P.origin_cont.measurable).comp
    (measurable_const.prodMk measurable_subtypeVal)
  have d (y : coords w.free P.Residual) : F y ∈ expand P.origin '' P.domain w :=
    ⟨(B,y),⟨b,y.property⟩,rfl⟩
  have u := (P.insert_cont _ _ P.pivot_cont (P.domain_fits w).2).domRestrict.measurable.comp
    (m.subtype_mk (h := d))
  exact P.measurable_restore.comp (measurable_const.prodMk u)

theorem good_meas (b : Curvature B w.parent) (δ : ℝ) : MeasurableSet (P.good w B δ) := by
  have r := (coords_open w.free P.Residual).measurableSet.subtype_image
    (P.fields_meas B w b (regular_closed δ).measurableSet)
  have e : P.good w B δ = Subtype.val ''
      ((fun y : coords w.free P.Residual => P.fields w B y.val) ⁻¹' regular N M T δ) := by
    ext y
    exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨z,h,rfl⟩; exact ⟨z.property,h⟩⟩
  rwa [e]

theorem good_integral (b : Curvature B w.parent) (δ : ℝ) :
    (∫⁻ y in coords w.free P.Residual, ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (B,y)) *
      (regular N M T δ).indicator φ (P.fields w B y) ∂volume) =
    ∫⁻ y in P.good w B δ, ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (B,y)) *
      φ (P.fields w B y) ∂volume := by
  have s : P.good w B δ ⊆ coords w.free P.Residual := inter_subset_left
  rw [← inter_eq_left.mpr s,← setLIntegral_indicator (P.good_meas B w b δ)]
  apply setLIntegral_congr_fun (coords_open _ _).measurableSet
  intro y hy
  dsimp only
  by_cases a : P.fields w B y ∈ regular N M T δ
  · rw [indicator_of_mem a,indicator_of_mem (show y ∈ P.good w B δ from ⟨hy,a⟩)]
  rw [indicator_of_notMem a,mul_zero,indicator_of_notMem (show y ∉ P.good w B δ from fun q => a q.2)]

end KSVacuum.Haar.Forest.Rect.Mesh
