import KSVacuum.MicroQuadraticColor

/-!
# Uniqueness for the linearized spatial boundary problem in the short-time range
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {r c : ℝ}

theorem planeCurl_bound (p : Plane N M) (x : SpatialSite N M) :
    ‖planeCurl p x‖ ≤ 4*‖p‖ := by
  have j (e f : SpatialEdge N M) : ‖p e + p f‖ ≤ ‖p‖ + ‖p‖ :=
    (norm_add_le ..).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
  unfold planeCurl
  refine (norm_sub_le ..).trans ((add_le_add (j _ _) (j _ _)).trans_eq ?_)
  ring

omit [NeZero N] [NeZero M] in
theorem curlForce_sub (c : ℝ) (p q : Plane N M) (e : SpatialEdge N M) :
    curlForce c p e - curlForce c q e = curlForce c (p-q) e := by
  rcases e with ⟨x,i⟩
  cases i <;> simp only [curlForce,planeCurl,Pi.sub_apply,← smul_sub] <;>
    congr 1 <;> abel

theorem curlForce_bound (c : ℝ) (p : Plane N M) (e : SpatialEdge N M) :
    ‖curlForce c p e‖ ≤ c^2 * (8*‖p‖) := by
  have j (x y : SpatialSite N M) :
      ‖planeCurl p x - planeCurl p y‖ ≤ 8*‖p‖ :=
    (norm_sub_le ..).trans ((add_le_add (planeCurl_bound _ _) (planeCurl_bound _ _)).trans_eq
      (by ring))
  rcases e with ⟨x,i⟩
  cases i <;> simp only [curlForce,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg c)] <;>
    exact mul_le_mul_of_nonneg_left (j _ _) (sq_nonneg _)

abbrev PlanePath (N M : ℕ) := C(I,Plane N M)

structure LinearBoundary (c : ℝ) (a b : Plane N M) (P W Z : PlanePath N M) : Prop where
  first : P 0 = a
  last : P 1 = b
  path : Rate P W
  equation : Rate W Z
  balance : ∀ t e, Z t e = curlForce c (P t) e

variable {a b : Plane N M} {P W Z Q V Y : PlanePath N M}
  (h : LinearBoundary c a b P W Z) (k : LinearBoundary c a b Q V Y)
include h k

theorem LinearBoundary.force_bound : ‖Z-Y‖ ≤ c^2 * (8*‖P-Q‖) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
  rw [_root_.sub_apply,Pi.sub_apply,h.balance,k.balance,curlForce_sub]
  exact (curlForce_bound ..).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((P-Q).norm_coe_le_norm t) (by norm_num)) (sq_nonneg c))

theorem LinearBoundary.unique (u : Short r) (p : 0 < c) (d : c < r) :
    P = Q ∧ W = V := by
  have j : 16*c^2 < 1 := by
    linarith only [u.radial,sq_nonneg (‖projectQ‖*r),pow_lt_pow_left₀ d p.le (by norm_num : 2 ≠ 0)]
  have s : ‖P-Q‖ ≤ ‖W-V‖ := by
    rw [h.path.recover,k.path.recover,h.first,k.first]
    exact position_sub ..
  have y : ‖W-V‖ ≤ 2*‖Z-Y‖ := by
    rw [h.path.boundary h.equation h.first h.last,k.path.boundary k.equation k.first k.last]
    exact velocity_sub ..
  have e : ‖P-Q‖ ≤ 0 := by
    by_contra! m
    linarith only [s,y,h.force_bound k,mul_lt_mul_of_pos_right j m]
  have q : P = Q := sub_eq_zero.mp (norm_le_zero_iff.mp e)
  have v := h.force_bound k
  rw [q,sub_self,norm_zero,mul_zero,mul_zero] at v
  exact ⟨q,sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [y,v]))⟩

end KSVacuum.Physical.MicroEuler
