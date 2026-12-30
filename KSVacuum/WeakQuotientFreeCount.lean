import KSVacuum.WeakQuotientScalar
import KSVacuum.FreeKernel

/-!
# Multiplicity of the particle modes in the free oscillator
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

theorem freq_eigenvalue (i : Index N) :
    freq hn r 0 i ^ 2 = (symmetric hn r 0).eigenvalues rfl i := by
  have h := (symmetric hn r 0).apply_eigenvectorBasis rfl i
  rw [RCLike.ofReal_real_eq_id,id_eq] at h
  change stiffnessMap hn r 0 (basis hn r 0 i) =
    (symmetric hn r 0).eigenvalues rfl i • basis hn r 0 i at h
  rw [eigen hn r le_rfl] at h
  have ne : basis hn r 0 i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [basis_norm]; exact one_ne_zero)
  exact smul_left_injective ℝ ne h

/-- The constant subspace accounts for exactly six factors in the product Cᵥ. -/
theorem six_zero :
    (univ.filter fun i : Index N => freq hn r 0 i = 0).card = 6 := by
  have h := (symmetric hn r 0).card_filter_eigenvalues_eq rfl (0:ℝ)
  rw [Module.End.eigenspace_zero,free_nullity] at h
  simp only [RCLike.ofReal_real_eq_id,id_eq] at h
  apply Eq.trans _ h
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,← freq_eigenvalue,sq_eq_zero_iff]

theorem nonzero_count :
    (univ.filter fun i : Index N => freq hn r 0 i ≠ 0).card = longitudinal N := by
  have e := card_filter_add_card_filter_not (s := univ) (fun i : Index N => freq hn r 0 i = 0)
  rw [six_zero,card_univ,transverse_count hn,transverseCount] at e
  unfold longitudinal
  change (univ.filter fun i : Index N => ¬ freq hn r 0 i = 0).card = _
  omega

end KSVacuum.Weak.Gaussian.Spatial
