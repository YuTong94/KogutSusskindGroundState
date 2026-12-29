import KSVacuum.MicroLocalFringe

/-!
# Summability of the derivative over all possible roots
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ}
open Finset
variable {a b c : SpatialSite N M} {m n : ℕ}
variable [NeZero N] [NeZero M] {C q : ℝ} {f : SpatialEdge N M → ℝ}
  {S : Finset (SpatialEdge N M)}

theorem Decay.far (d : Decay a q C f) (p : ∀ e ∈ S, ¬NearSite a n e.1) :
    ∑ e ∈ S, f e ≤ 36*C*(9*q)^n := by
  have h : Tendsto (fun k : ℕ => q^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one d.pos.le (by linarith [d.small])
  have t := ((h.const_mul (q^n)).const_mul ((Fintype.card (SpatialEdge N M):ℝ)*C)).const_add
    (36*C*(9*q)^n)
  simp only [mul_zero,add_zero] at t
  apply ge_of_tendsto t
  exact Eventually.of_forall fun k => by simpa only [pow_add] using d.horizon p k

theorem Decay.total (d : Decay a q C f) : ∑ e, f e ≤ 38*C := by
  rw [← sum_filter_add_sum_filter_not univ (NearSite a 0 ·.1) f]
  have b := d.local_sum (S := univ) 0
  have t := d.far (n := 0) (S := univ.filter (fun e => ¬NearSite a 0 e.1))
    fun _ he => (mem_filter.mp he).2
  exact (add_le_add b t).trans (by simp; linarith)

theorem Decay.split (d : Decay a q C f)
    (p : ∀ e : SpatialEdge N M, NearSite a n e.1 → f e ≤ C*q^n) :
    ∑ e, f e ≤ 38*C*(9*q)^n := by
  rw [← sum_filter_add_sum_filter_not univ (NearSite a n ·.1) f]
  have b : ∑ e ∈ univ.filter (NearSite a n ·.1), f e ≤ 9^n*2*(C*q^n) :=
    near_sum (a := a) (mul_nonneg d.nonneg (pow_nonneg d.pos.le _))
      (fun _ he => (mem_filter.mp he).2) fun e he => p e (mem_filter.mp he).2
  have t := d.far (n := n) (S := univ.filter (fun e => ¬NearSite a n e.1))
    fun _ he => (mem_filter.mp he).2
  exact (add_le_add b t).trans_eq (by rw [mul_pow]; ring)

end KSVacuum.Physical.MicroEuler.Locality
