import KSVacuum.MehlerFloor

/-!
# Normal modes of the exact discrete oscillator transfer
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

def modes (δ α : ℝ) : OrthonormalBasis (Index N) ℝ (Space N) :=
  (step_symm hn r δ α).eigenvectorBasis rfl

def value (δ α : ℝ) (i : Index N) :=
  ⟪modes hn r δ α i,step hn r δ α (modes hn r δ α i)⟫_ℝ

def rate (δ α : ℝ) (i : Index N) := arcosh (value hn r δ α i) / δ

theorem mode_norm (δ α : ℝ) (i : Index N) : ‖modes hn r δ α i‖ = 1 :=
  (modes hn r δ α).orthonormal.norm_eq_one _

theorem value_ge (δ : ℝ) (ha : 0 ≤ α) (i : Index N) : 1 ≤ value hn r δ α i := by
  have k := (free_ge hn r δ (modes hn r δ α i)).trans (step_ge hn r δ ha _)
  rwa [mode_norm,one_pow] at k

theorem rate_nonneg (hd : 0 < δ) (ha : 0 ≤ α) (i : Index N) : 0 ≤ rate hn r δ α i :=
  div_nonneg (arcosh_nonneg (value_ge hn r δ ha i)) hd.le

theorem cosh_rate (hd : 0 < δ) (ha : 0 ≤ α) (i : Index N) :
    cosh (δ * rate hn r δ α i) = value hn r δ α i := by
  rw [rate,mul_div_cancel₀ _ hd.ne',cosh_arcosh (value_ge hn r δ ha i)]

theorem mode_eigen (hd : 0 < δ) (ha : 0 ≤ α) (i : Index N) :
    step hn r δ α (modes hn r δ α i) =
      cosh (δ*rate hn r δ α i) • modes hn r δ α i := by
  let u := modes hn r δ α i
  let z := (step_symm hn r δ α).eigenvalues rfl i
  have h : step hn r δ α u = z • u := by
    have k := (step_symm hn r δ α).apply_eigenvectorBasis rfl i
    rw [RCLike.ofReal_real_eq_id,id_eq] at k
    exact k
  rw [cosh_rate hn r hd ha,value]
  change step hn r δ α u = ⟪u,step hn r δ α u⟫_ℝ • u
  erw [h,real_inner_smul_right u u z,real_inner_self_eq_norm_sq,
    show ‖u‖ = 1 from mode_norm hn r δ α i,one_pow,mul_one]

theorem floor_of_lower (hd : 0 < δ) (ha' : 0 ≤ α)
    (low : ∀ v, cosh (δ*(2/5))*‖v‖^2 ≤ ⟪v,step hn r δ α v⟫_ℝ) (i : Index N) :
    2/5 ≤ rate hn r δ α i := by
  have k : cosh (δ*(2/5)) ≤ cosh (δ*rate hn r δ α i) := by
    rw [cosh_rate hn r hd ha', value]
    have h := low (modes hn r δ α i)
    rwa [mode_norm,one_pow,mul_one] at h
  rw [cosh_le_cosh,abs_of_nonneg (by positivity : 0 ≤ δ*(2/5)),
    abs_of_nonneg (mul_nonneg hd.le (rate_nonneg hn r hd ha' i))] at k
  exact le_of_mul_le_mul_left k hd

theorem floor (hm : 1 < m) (hd : 0 < δ) (hf : Fine m δ)
    (ha : 1/2 ≤ α) (hu : α ≤ 1) (i : Index N) :
    2/5 ≤ rate hn (Plan.manuscript m hm N).2 δ α i := by
  exact floor_of_lower hn _ hd (by linarith : 0 ≤ α) (lower_form hn hm hd hf ha hu) i

theorem stiff_le (hd : 0 < δ) (ha : 0 ≤ α) (i : Index N) :
    stiffness r 0 (field hn (modes hn r δ α i)) ≤ rate hn r δ α i ^ 2 := by
  let u := modes hn r δ α i
  have h := step_ge hn r δ ha u
  rw [free_form] at h
  have k := cosh_average _ _ (mode_norm hn r δ α i)
    (h.trans_eq (cosh_rate hn r hd ha i).symm)
  rw [diagonal hn r le_rfl]
  simp only [length,mul_pow,mul_assoc,← Finset.mul_sum] at k
  exact le_of_mul_le_mul_left k (sq_pos_of_pos hd)

def family (hd : 0 < δ) (ha : 0 ≤ α) : Modes N (rate hn r δ α) where
  A i := field hn (modes hn r δ α i)
  periodic _ := field_periodic hn _
  transverse _ := field_orthogonal hn _
  orthonormal := by
    simp only [field_sample]
    exact (modes hn r δ α).orthonormal.comp_linearIsometry (transverse N).subtypeₗᵢ
  nonneg := rate_nonneg hn r hd ha
  stiff i := by simpa only [stiffness,zero_mul,add_zero] using stiff_le hn r hd ha i

theorem partition_le (hm : 1 < m) (hd : 0 < δ) (hf : Fine m δ)
    (ha : 1/2 ≤ α) (hu : α ≤ 1) {t : ℝ} (ht : 1 ≤ t) :
    partition (rate hn (Plan.manuscript m hm N).2 δ α) t ≤ envelope 1 (2/5) t :=
  Modes.partition_bound (family hn _ hd (by linarith : 0 ≤ α)) hn zero_lt_one
    (by norm_num : (0:ℝ) < 2/5) ht (floor hn hm hd hf ha hu)

end KSVacuum.Oscillator.Mesh
