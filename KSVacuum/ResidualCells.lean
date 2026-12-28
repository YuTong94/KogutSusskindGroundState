import KSVacuum.CellWaves
import KSVacuum.RootMeanSquare

/-!
# Residual boxes, their volumes and the exact digit law
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

def region (p : Clean N S) : Set (Residual N) :=
  {x | ∀ i, (fun j => x (i,j)) ∈ cell (p i)}

def encode (x : Residual N) : Record N S := fun i => (chartGrid hS).digit (x i)

theorem encode_meas : Measurable (encode (N := N) hS) :=
  Measurable.of_eval fun _ => (chartGrid hS).label.comp (by fun_prop)

theorem region_iff (p : Clean N S) (x : Residual N) :
    x ∈ region p ↔ encode hS x = store p := by
  simp only [region,mem_ofPred_eq,cell_iff hS,funext_iff,encode,store,Prod.forall]

include hS in
theorem region_meas (p : Clean N S) : MeasurableSet (region p) := by
  rw [show region p = encode hS ⁻¹' {store p} by ext x; exact region_iff hS p x]
  exact encode_meas hS (measurableSet_singleton _)

variable (T : Residual N →ₗ[ℝ] Residual N)

theorem region_mass (p : Clean N S) :
    ((chartGrid hS).rounded T).mass (store p) = (normal T).real (region p) := by
  change ((normal T).map (encode hS)).real {store p} = _
  rw [Measure.real,Measure.map_apply (encode_meas hS) (measurableSet_singleton _),
    show encode hS ⁻¹' {store p} = region p by ext; exact (region_iff hS p _).symm]
  rfl

def width (S N : ℕ) := weight S ^ Fintype.card (Free N)

theorem region_vol (p : Clean N S) :
    volume (region p) = ENNReal.ofReal (mesh S) ^ Fintype.card (Label N) := by
  let B := (Set.univ : Set (Label N)).pi (fun i => Ico
    (start (p i.1 i.2)) (start (p i.1 i.2) + mesh S))
  have t : region p = WithLp.ofLp ⁻¹' B := by
    ext x
    simp [region,cell,B,Prod.forall]
  rw [t,(PiLp.volume_preserving_ofLp (Label N)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet]
  simp [volume_pi_pi,Real.volume_Ico]

theorem region_finite (p : Clean N S) : volume (region p) ≠ ∞ := by rw [region_vol]; finiteness

include hS in
theorem width_eq (p : Clean N S) : volume.real (region p) * (width S N)^2 = 1 := by
  have hp := mesh_pos hS
  rw [Measure.real,region_vol,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp.le,
    width,weight,← pow_mul,pow_mul',inv_pow,Real.sq_sqrt (by positivity)]
  rw [show Fintype.card (Label N) = 3 * Fintype.card (Free N) by simp [Label,mul_comm],
    pow_mul,← mul_pow,mul_inv_cancel₀ (by positivity),one_pow]

end KSVacuum.Atlas
