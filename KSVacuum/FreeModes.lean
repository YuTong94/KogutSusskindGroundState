import KSVacuum.FreeKernel

/-!
# Nonconstant part of the free oscillator

Orthogonality to the six constant modes kills the average in the
real-space Poincaré inequality. This gives a uniform positive floor
for every mode outside the kernel.
-/

noncomputable section
open scoped Quaternion
open Finset Real
namespace KSVacuum.Oscillator
open Hodge Axis
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

def total (N : ℕ) (f : Site → ℍ) := ∑ v : Sites N, f (liftSite v)

theorem mean_total (N : ℕ) (f : Site → ℍ) :
    Cycle.mean N (rowTotal N f x) = (N:ℝ)⁻¹ • total N f := by
  simp only [Cycle.mean,Cycle.sum,rowTotal,slice,point_x,total,
    Fintype.sum_prod_type_right,liftSite]

theorem field_sum_zero (u : Space N) (h : ∀ z, inner ℝ (embed hn z) u = 0) (i : Axis) :
    total N (component (field hn u) i) = 0 := by
  let A := field hn u
  let q (j : Axis) := total N (component A j)
  obtain ⟨z,hz⟩ := realize_const hn (q := fun j => (q j).im) (fun _ => rfl)
  have e : inner ℝ (sampleSpace N (field hn (embed hn z))) (sampleSpace N A) = 0 := by
    rw [field_sample,show sampleSpace N A = u.val from field_sample hn u]
    exact h z
  have k (j : Axis) :
      pairing N (component (fun _ k => (q k).im) j) (component A j) = ‖q j‖^2 := by
    rw [pairing, siteSum]
    have he (v : Sites N) : inner ℝ (component (fun _ k => (q k).im) j (liftSite v))
        (component A j (liftSite v)) = inner ℝ (q j) (component A j (liftSite v)) :=
      inner_im_left (field_angular hn u _ _) _
    simp_rw [he]
    rw [← inner_sum, ← real_inner_self_eq_norm_sq]
    rfl
  rw [hz,sample_inner,k,k] at e
  have ht := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp e
  cases i
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht.1)
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht.2)

theorem free_poincare (u : Space N) (h : ∀ z, inner ℝ (embed hn z) u = 0) :
    12 * ‖u‖^2 ≤ stiffness r 0 (field hn u) := by
  have e (i : Axis) :=
    square_variance hn (periodic_component (field_periodic hn u) i) x
  have k := add_le_add (e x) (e y)
  simp only [mean_total,field_sum_zero hn u h,smul_zero,norm_zero,zero_pow
    (by decide : 2 ≠ 0),zero_add] at k
  rw [← field_norm hn,totalMass,stiffness,zero_mul,add_zero,
    ← orthogonal_energy hn (field_periodic hn _) (field_orthogonal hn _)]
  linarith

theorem free_floor (i : Index N) (hi : 0 < freq hn r 0 i) : 3 ≤ freq hn r 0 i := by
  have he (z : Six) : inner ℝ (embed hn z) (basis hn r 0 i) = 0 := by
    have hz : stiffnessMap hn r 0 (embed hn z) = 0 := by
      rw [← LinearMap.mem_ker,free_ker]
      exact ⟨_,rfl⟩
    have h := symmetric hn r 0 (embed hn z) (basis hn r 0 i)
    rw [hz,inner_zero_left,eigen hn r le_rfl] at h
    have k := (real_inner_smul_right (embed hn z) (basis hn r 0 i) (freq hn r 0 i ^ 2))
    exact (mul_eq_zero.mp (k.symm.trans h.symm)).resolve_left (by positivity)
  have e := free_poincare hn r (basis hn r 0 i) he
  rw [basis_norm,one_pow,mul_one,← fieldMode,← freq_sq hn r le_rfl] at e
  generalize freq hn r 0 i = w at e hi ⊢
  nlinarith

abbrev Positive := {i : Index N // 0 < freq hn r 0 i}

def freeFreq (i : Positive hn r) : ℝ := freq hn r 0 i.val

def freeModes : Modes N (freeFreq hn r) where
  A i := fieldMode hn r 0 i.val
  periodic _ := field_periodic hn _
  transverse _ := field_orthogonal hn _
  orthonormal := (normal hn r (α := 0) le_rfl).orthonormal.comp _ Subtype.val_injective
  nonneg i := i.property.le
  stiff i := (normal hn r (α := 0) le_rfl).stiff i.val

theorem free_partition {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    partition (freeFreq hn r) t ≤ envelope a 3 a :=
  ((freeModes hn r).partition_bound hn ha (by norm_num : (0:ℝ) < 3) ht
    (fun i => free_floor hn r i.val i.property)).trans (envelope_mono ha (by norm_num) ht)

end KSVacuum.Oscillator
