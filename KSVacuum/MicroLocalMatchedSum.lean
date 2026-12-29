import KSVacuum.MicroLocalInject
import KSVacuum.MicroLocalTail
import KSVacuum.MicroLocalRate

/-!
# Comparison of two sums with exponentially controlled unmatched tails
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] {h : ParentTiling n m l N M T}
open Locality Finset
variable {x : Input n m} {a : SpatialSite N M} {j : ℕ} {k z p q C D : ℝ}
  {f g : Source n m} {F G : Source N M}
variable {u : SpatialEdge n m → ℂ} {v : SpatialEdge N M → ℂ}

theorem paired_inner (w : FitsWindow n m l (4*j)) (t : 0 ≤ D) (a : SpatialSite N M)
    (d : ∀ e : SpatialEdge N M, NearSite a j e.1 → ‖u (downEdge h e) - v e‖ ≤ D) :
    ‖(∑ e ∈ univ.filter (NearSite (downSite h a) j ·.1), u e) -
      ∑ e ∈ univ.filter (NearSite a j ·.1), v e‖ ≤ 9^j*2*D := by
  rw [← sum_near h w a,← sum_sub_distrib]
  exact (norm_sum_le ..).trans (near_sum (a := a) t (fun _ b => (mem_filter.mp b).2)
    (fun e b => d e (mem_filter.mp b).2))

theorem paired_whole (w : FitsWindow n m l (4*j)) (b : Level p)
    (t : Decay (downSite h a) (faster p) C (fun i => ‖u i‖))
    (z : Decay a (faster p) C (fun i => ‖v i‖))
    (d : ∀ e : SpatialEdge N M, NearSite a j e.1 →
      ‖u (downEdge h e) - v e‖ ≤ C*(faster p)^j) :
    ‖(∑ i, u i) - ∑ i, v i‖ ≤ (38*(2*C)/p)*p^j := by
  have hc := t.nonneg
  have hp := b.pos
  have hq := t.pos
  have y := paired_inner w (mul_nonneg hc (pow_nonneg hq.le _)) a d
  let A (e : SpatialEdge n m) := NearSite (downSite h a) j e.1
  let B (e : SpatialEdge N M) := NearSite a j e.1
  have far₁ := t.far (S := univ.filter (fun i => ¬A i)) (n := j)
    (fun _ e => (mem_filter.mp e).2)
  have far₂ := z.far (S := univ.filter (fun i => ¬B i)) (n := j)
    (fun _ e => (mem_filter.mp e).2)
  rw [← sum_filter_add_sum_filter_not univ A u,← sum_filter_add_sum_filter_not univ B v,
    add_sub_add_comm]
  refine (norm_add_le ..).trans ((add_le_add y ((norm_sub_le ..).trans (add_le_add
    ((norm_sum_le ..).trans far₁) ((norm_sum_le ..).trans far₂)))).trans ?_)
  calc
    _ = 74*C*(9*faster p)^j := by rw [mul_pow]; ring
    _ ≤ 38*(2*C)/p*p^j := by
      have h₁ : 9*faster p ≤ p := b.shrink.trans (by nlinarith [b.top])
      exact mul_le_mul ((le_div_iff₀ hp).mpr (by
        linarith only [mul_le_of_le_one_right hc b.top.le,hc]))
        (pow_le_pow_left₀ (by positivity) h₁ j) (by positivity) (by positivity)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
