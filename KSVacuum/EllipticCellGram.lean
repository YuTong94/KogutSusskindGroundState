import KSVacuum.EllipticAssignment
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Positive semidefiniteness of every matrix of cell polarizations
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
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} (A B : I → Slice N)

def cellMatrix (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (A B : I → Slice N) :=
  Matrix.of fun i j => cellPair k c Z (A i) (B i) (A j) (B j)

def gramAt (k : ℕ) (c t : ℝ) (Z : Finset (Site N)) (A B : I → Slice N) :=
  Matrix.of fun i j => cellDensity k c t Z (A i) (B i) (A j) (B j)

theorem gramAt_positive (k : ℕ) (hc : 0 < c) (t : ℝ) (Z : Finset (Site N)) :
    (gramAt k c t Z A B).PosSemidef := by
  let v := fun a i => cut Z (slabVelocity k c t a (A i) (B i))
  let w := fun i => cut Z (magnetic k c t (A i) (B i))
  have e : gramAt k c t Z A B =
      c⁻¹ • (Matrix.gram ℂ (v 0) + Matrix.gram ℂ (v 1)) + c • Matrix.gram ℂ w := by
    ext i j
    simp only [gramAt,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.gram_apply,
      Complex.real_smul,Complex.ofReal_inv]
    rfl
  rw [e]
  exact (((Matrix.posSemidef_gram ℂ (v 0)).add (Matrix.posSemidef_gram ℂ (v 1))).smul
    (inv_nonneg.mpr hc.le)).add ((Matrix.posSemidef_gram ℂ w).smul hc.le)

variable [Fintype I] [DecidableEq I]

theorem cellMatrix_eq (k : ℕ) (c : ℝ) (Z : Finset (Site N)) :
    cellMatrix k c Z A B = (1/2:ℝ) • ∫ t in (0:ℝ)..1, gramAt k c t Z A B := by
  have h : Continuous (fun t => gramAt k c t Z A B) :=
    continuous_matrix fun i j => cellDensity_continuous k c Z (A i) (B i) (A j) (B j)
  ext i j
  have e := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.intervalIntegral_comp_comm
    (h.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  change (∫ t in (0:ℝ)..1, cellDensity k c t Z (A i) (B i) (A j) (B j)) =
    (∫ t in (0:ℝ)..1, gramAt k c t Z A B) i j at e
  rw [cellMatrix,Matrix.of_apply,cellPair,Matrix.smul_apply,Complex.real_smul,e,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

theorem cellMatrix_positive (k : ℕ) (hc : 0 < c) (Z : Finset (Site N)) :
    (cellMatrix k c Z A B).PosSemidef := by
  rw [cellMatrix_eq,intervalIntegral.integral_of_le zero_le_one]
  apply Matrix.PosSemidef.smul _ (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← Matrix.nonneg_iff_posSemidef]
  exact MeasureTheory.integral_nonneg (fun t =>
    Matrix.nonneg_iff_posSemidef.mpr (gramAt_positive A B k hc t Z))

end KSVacuum.Uneven.Slab.Elliptic
