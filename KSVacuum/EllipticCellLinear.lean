import KSVacuum.EllipticSliceModule

/-!
# Sesquilinearity of the polarized cell integrals
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}

omit [NeZero N] in
theorem cut_smul (Z : Finset (Site N)) (a : ℂ) (u : Nodes N) :
    cut Z (a • u) = a • cut Z u := map_smul (restrict Z) a u

theorem cellPair_add (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (Q' U' Q U P V : Slice N) :
    cellPair k c Z Q' U' (Q+P) (U+V) =
      cellPair k c Z Q' U' Q U + cellPair k c Z Q' U' P V := by
  have d (t : ℝ) : cellDensity k c t Z Q' U' (Q+P) (U+V) =
      cellDensity k c t Z Q' U' Q U + cellDensity k c t Z Q' U' P V := by
    simp only [cellDensity,restrictedPair,speed_add,mag_add,cut_add,inner_add_right]
    ring
  simp only [cellPair,d]
  rw [intervalIntegral.integral_add ((cellDensity_continuous ..).intervalIntegrable _ _)
    ((cellDensity_continuous ..).intervalIntegrable _ _),mul_add]

theorem cellPair_smul (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (a : ℂ) (Q' U' Q U : Slice N) :
    cellPair k c Z Q' U' (a • Q) (a • U) = a * cellPair k c Z Q' U' Q U := by
  have d (t : ℝ) : cellDensity k c t Z Q' U' (a • Q) (a • U) =
      a * cellDensity k c t Z Q' U' Q U := by
    simp only [cellDensity,restrictedPair,speed_smul,mag_smul,cut_smul,inner_smul_right]
    ring
  simp only [cellPair,d,intervalIntegral.integral_const_mul]
  ring

theorem cellPair_conj (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (Q' U' Q U : Slice N) :
    conj (cellPair k c Z Q' U' Q U) = cellPair k c Z Q U Q' U' := by
  simp only [cellPair,intervalIntegral.integral_of_le zero_le_one,map_mul,map_div₀,map_one,
    map_ofNat,← integral_conj,cellDensity,restrictedPair,map_add,map_inv₀,Complex.conj_ofReal,
    inner_conj_symm]

variable {T : ℕ} [NeZero T]

def cellLinear (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (d : Fin T) (S : Fin T → Slice N) :
    (Fin T → Slice N) →ₗ[ℂ] ℂ where
  toFun W := cellPair k c Z (S d) (S (d-1)) (W d) (W (d-1))
  map_add' _ _ := cellPair_add ..
  map_smul' _ _ := cellPair_smul ..

theorem cellLinear_conj (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (d : Fin T)
    (S S' : Fin T → Slice N) :
    conj (cellLinear k c Z d S S') = cellLinear k c Z d S' S := cellPair_conj ..

def ringLinear (k : ℕ) (c : ℝ) (S : Fin T → Slice N) :=
  ∑ d, cellLinear k c univ d S

theorem ringLinear_apply (k : ℕ) (c : ℝ) (S S' : Fin T → Slice N) :
    ringLinear k c S S' = ringPair k c S S' := by
  rw [ringLinear,LinearMap.sum_apply,ringPair]
  exact sum_congr rfl fun _ _ => cell_full ..

theorem ring_conj (k : ℕ) (c : ℝ) (S S' : Fin T → Slice N) :
    conj (ringPair k c S S') = ringPair k c S' S := by
  simp only [← ringLinear_apply,ringLinear,LinearMap.sum_apply,map_sum,cellLinear_conj]

end KSVacuum.Uneven.Slab.Elliptic
