import KSVacuum.EllipticCoverEnergyFlowDensity

/-!
# Positive semidefinite matrices indexed by the entire link lattice
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {c B H P t : ℝ} {F G : ℝ → Fin 3 → E}
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable (A : I → ℝ → Fin 3 → E)

def instantaneous (c t : ℝ) (A : I → ℝ → Fin 3 → E) :=
  Matrix.of fun i j => density c (A i t) (A j t)

def gram (c : ℝ) (A : I → ℝ → Fin 3 → E) :=
  Matrix.of fun i j => integralPair c (A i) (A j)

theorem instantaneous_psd (hc : 0 < c) (t : ℝ) : (instantaneous c t A).PosSemidef := by
  let v := fun a i => A i t a
  have e : instantaneous c t A =
      c⁻¹ • (Matrix.gram ℂ (v 0) + Matrix.gram ℂ (v 1)) + c • Matrix.gram ℂ (v 2) := by
    ext i j
    simp only [instantaneous,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.gram_apply,
      Complex.real_smul,Complex.ofReal_inv]
    rfl
  rw [e]
  exact (((Matrix.posSemidef_gram ℂ (v 0)).add (Matrix.posSemidef_gram ℂ (v 1))).smul
    (inv_nonneg.mpr hc.le)).add ((Matrix.posSemidef_gram ℂ (v 2)).smul hc.le)

theorem gram_finite [Fintype I] [DecidableEq I] (hc : 0 < c) (h : ∀ i, Continuous (A i)) :
    (gram c A).PosSemidef := by
  have b : Continuous (fun t => instantaneous c t A) :=
    continuous_matrix fun i j => density_cont _ (h i) (h j)
  have a : gram c A = (1/2:ℝ) • ∫ t in (0:ℝ)..1, instantaneous c t A := by
    ext i j
    have e := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.intervalIntegral_comp_comm
      (b.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    change (∫ t in (0:ℝ)..1, density c (A i t) (A j t)) =
      (∫ t in (0:ℝ)..1, instantaneous c t A) i j at e
    rw [gram,Matrix.of_apply,integralPair,Matrix.smul_apply,Complex.real_smul,e,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [a,intervalIntegral.integral_of_le zero_le_one]
  apply Matrix.PosSemidef.smul _ (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← Matrix.nonneg_iff_posSemidef]
  exact MeasureTheory.integral_nonneg (fun t =>
    Matrix.nonneg_iff_posSemidef.mpr (instantaneous_psd A hc t))

theorem gram_psd (hc : 0 < c) (h : ∀ i, Continuous (A i)) :
    (gram c A).PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_submatrix_finset.mpr
  intro s
  exact gram_finite (fun i : ↥s => A i) hc (fun i => h i)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
