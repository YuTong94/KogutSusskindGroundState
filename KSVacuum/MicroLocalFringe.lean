import KSVacuum.MicroLocalWindow

/-!
# A geometric tail estimate for arbitrary subsets of a periodic lattice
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

theorem near_sum (hc : 0 ≤ C) (p : ∀ e ∈ S, NearSite a n e.1)
    (h : ∀ e ∈ S, f e ≤ C) :
    ∑ e ∈ S, f e ≤ 9^n*2*C := by
  have b : S ⊆ edgesAt a n := fun e he => edgesAt_iff.mpr (p e he)
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast (card_le_card b).trans (edgesAt_card a n)

structure Decay (a : SpatialSite N M) (q C : ℝ) (f : SpatialEdge N M → ℝ) : Prop where
  pos : 0 < q
  small : 9*q ≤ 1/2
  nonneg : 0 ≤ C
  size : ∀ e, f e ≤ C
  tail : ∀ n e, ¬NearSite a n e.1 → f e ≤ C*q^n

theorem Decay.local_sum (d : Decay a q C f) (n : ℕ) :
    ∑ e ∈ S.filter (NearSite a n ·.1), f e ≤ 9^n*2*C :=
  near_sum d.nonneg (fun _ he => (mem_filter.mp he).2) fun e _ => d.size e

theorem Decay.horizon (d : Decay a q C f) (p : ∀ e ∈ S, ¬NearSite a n e.1)
    (k : ℕ) : ∑ e ∈ S, f e ≤
      36*C*(9*q)^n + (Fintype.card (SpatialEdge N M):ℝ)*C*q^(n+k) := by
  have h := d.pos
  have b := d.nonneg
  induction k generalizing n S with
  | zero =>
    refine (sum_le_card_nsmul _ _ _ (fun e he => d.tail n e (p e he))).trans ?_
    rw [nsmul_eq_mul,Nat.add_zero,← mul_assoc]
    exact le_add_of_nonneg_of_le (by positivity) (by
      have v : (S.card:ℝ) ≤ Fintype.card (SpatialEdge N M) := by exact_mod_cast card_le_univ S
      gcongr)
  | succ k ih =>
    let P := fun e : SpatialEdge N M => NearSite a (n+1) e.1
    rw [← sum_filter_add_sum_filter_not S P f]
    have t : ∑ e ∈ S.filter P, f e ≤ 9^(n+1)*2*(C*q^n) :=
      near_sum (a := a) (by positivity) (fun _ he => (mem_filter.mp he).2)
        fun e he => d.tail n e (p e (mem_filter.mp he).1)
    have z := ih (n := n+1) (S := S.filter (fun e => ¬P e))
      (fun _ he => (mem_filter.mp he).2)
    rw [show n+1+k = n+(k+1) by omega] at z
    refine (add_le_add t z).trans ?_
    rw [pow_succ,pow_succ,← add_assoc]
    apply add_le_add_left
    have u := mul_le_mul_of_nonneg_left d.small (show 0 ≤ 36*C*(9*q)^n by positivity)
    rw [mul_pow] at u ⊢
    linarith only [u]

end KSVacuum.Physical.MicroEuler.Locality
