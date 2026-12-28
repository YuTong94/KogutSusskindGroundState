import KSVacuum.OscillatorSpace

/-!
# Normal frequencies of the actual lattice Hessian

No assumptions about an eigenbasis or about multiplicities are needed.
The finite-dimensional spectral theorem supplies both the indexed modes
and the diagonalization identity.
-/

noncomputable section
open scoped Quaternion
open Real Finset Module
namespace KSVacuum.Oscillator
open Axis Hodge

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M) (α : ℝ)

abbrev Index (N : ℕ) := Fin (finrank ℝ (Space N))

def basis : OrthonormalBasis (Index N) ℝ (Space N) :=
  (symmetric hn r α).eigenvectorBasis rfl

def fieldMode (i : Index N) := field hn (basis hn r α i)

def freq (i : Index N) := sqrt (stiffness r α (fieldMode hn r α i))

theorem freq_nonneg (i : Index N) : 0 ≤ freq hn r α i := sqrt_nonneg _

theorem basis_norm (i : Index N) : ‖basis hn r α i‖ = 1 :=
  (basis hn r α).orthonormal.norm_eq_one _

theorem mode_norm (i : Index N) : totalMass N (fieldMode hn r α i) = 1 := by
  rw [fieldMode, field_norm,basis_norm,one_pow]

theorem pinMass_nonneg (r : Plan N M) (A : Links) : 0 ≤ pinMass r A :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem stiffness_nonneg {α : ℝ} (ha : 0 ≤ α) (A : Links) :
    0 ≤ stiffness r α A :=
  add_nonneg (mul_nonneg (sq_nonneg _) (mass_nonneg _ _)) (mul_nonneg ha (pinMass_nonneg _ _))

variable {α}

theorem freq_sq (ha : 0 ≤ α) (i : Index N) :
    freq hn r α i ^ 2 = stiffness r α (fieldMode hn r α i) :=
  sq_sqrt (stiffness_nonneg r ha _)

theorem eigen (ha : 0 ≤ α) (i : Index N) :
    stiffnessMap hn r α (basis hn r α i) =
      (freq hn r α i)^2 • basis hn r α i := by
  let u := basis hn r α i
  let value := (symmetric hn r α).eigenvalues rfl i
  have h : stiffnessMap hn r α u = value • u := by
    have hv := (symmetric hn r α).apply_eigenvectorBasis rfl i
    rw [RCLike.ofReal_real_eq_id,id_eq] at hv
    exact hv
  have e := form hn r α u
  erw [h,real_inner_smul_right u u value,real_inner_self_eq_norm_sq,show ‖u‖ = 1 from basis_norm hn r α i,
    one_pow,mul_one] at e
  rw [freq_sq hn r ha,fieldMode,← e]
  exact h

theorem diagonal_form {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ) {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) (he : ∀ i, T (b i) = (w i)^2 • b i) (v : E) :
    inner ℝ v (T v) = ∑ i, (w i)^2 * inner ℝ v (b i)^2 := by
  rw [← b.sum_inner_mul_inner v (T v)]
  refine sum_congr rfl fun i _ => ?_
  rw [← hT, he, real_inner_smul_left,real_inner_comm v]
  ring

theorem diagonal (ha : 0 ≤ α) (v : Space N) :
    stiffness r α (field hn v) =
      ∑ i, (freq hn r α i)^2 * (inner ℝ v (basis hn r α i))^2 :=
  (form hn r α v).symm.trans (diagonal_form (basis hn r α) (freq hn r α)
    (symmetric hn r α) (eigen hn r ha) v)

def normal (ha : 0 ≤ α) : Modes N (freq hn r α) where
  A := fieldMode hn r α
  periodic _ := field_periodic hn _
  transverse _ := field_orthogonal hn _
  orthonormal := by
    simp only [fieldMode,field_sample]
    exact (basis hn r α).orthonormal.comp_linearIsometry (transverse N).subtypeₗᵢ
  nonneg := freq_nonneg hn r α
  stiff i := by
    rw [freq_sq hn r ha,stiffness]
    exact le_add_of_nonneg_right (mul_nonneg ha (pinMass_nonneg _ _))

theorem squared_lower (ha : 0 ≤ α) (hu : α ≤ 1) (i : Index N) :
    5*α/6 ≤ (freq hn r α i)^2 := by
  rw [freq_sq hn r ha]
  have e := coercive r hn (field_periodic hn (basis hn r α i))
    (field_orthogonal hn _) ha hu
  rw [field_norm,basis_norm,one_pow,mul_one] at e
  exact e

theorem positive_floor (ha : 1/4 ≤ α) (hu : α ≤ 1) (i : Index N) :
    2/5 ≤ freq hn r α i := by
  have e := squared_lower hn r (by linarith : 0 ≤ α) hu i
  have hp := freq_nonneg hn r α i
  generalize freq hn r α i = w at hp e ⊢
  nlinarith

theorem pinned_partition {a t : ℝ} (ha : 1/4 ≤ α) (hu : α ≤ 1)
    (ht : 0 < a) (ht' : a ≤ t) :
    partition (freq hn r α) t ≤ envelope a (2/5) t := by
  have h : 0 ≤ α := by linarith
  exact Modes.partition_bound (normal hn r h) hn ht (by norm_num : (0:ℝ) < 2/5) ht'
    (positive_floor hn r ha hu)

theorem pinned_shifted {a t : ℝ} (ha : 1/4 ≤ α) (hu : α ≤ 1)
    (ht : 0 < a) (ht' : a ≤ t) {S : HeatSpectrum} (h : Dominated S (freq hn r α)) :
    S.Q t ≤ envelope a (2/5) t := by
  have hp := positive_floor hn r ha hu
  exact (h.bound (fun i => lt_of_lt_of_le (by norm_num) (hp i)) (ht.trans_le ht')).trans
    (pinned_partition hn r ha hu ht ht')

end KSVacuum.Oscillator
