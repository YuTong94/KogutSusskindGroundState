import KSVacuum.MicroLocalStep

/-!
# Rapid convergence of the truncated Euler iterations as the time window shrinks
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {v w : Path N M} {a : SpatialSite N M} {m n : ℕ}

def ratio (r : ℝ) := 2*forcePrice outer*r

theorem small_ratio (h : 0 < q) : ∀ᶠ r in 𝓝[>] (0:ℝ), ratio r ≤ q := by
  have d : Continuous ratio := by unfold ratio; fun_prop
  exact ((d.continuousAt.eventually
    (gt_mem_nhds (show ratio 0 < q by simpa [ratio] using h))).filter_mono
    nhdsWithin_le_nhds).mono fun _ t => le_of_lt t

variable (s : Small r) (b : x ∈ admissibleSet N M r)
include s b

attribute [local irreducible] force

theorem fast_iteration (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖iteration x v - iteration x w‖ ≤ ratio r*‖v-w‖ := by
  have z := s.pos
  have a : ‖x.1‖ + r ≤ outer := by linarith only [b.1,s.unit]
  have u : ‖force x.2.2 (position x.1 v) v - force x.2.2 (position x.1 w) w‖ ≤
      forcePrice outer*r^2*(‖v-w‖/r) := by
    apply path_bound (by have := forcePrice_nonneg; positivity)
    intro e
    rw [split,map_sub]
    exact (force_pair x.2.2 b.2.2.le z a hv hw e).change
  unfold iteration update
  refine (velocity_sub x.1 x.2.1 (force x.2.2 (position x.1 v) v)
    (force x.2.2 (position x.1 w) w)).trans ((mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  unfold ratio
  field_simp

theorem approx_bound (n : ℕ) : ‖approx x n‖ ≤ r := by
  induction n with
  | zero => simpa [approx] using s.pos.le
  | succ n ih =>
    rw [approx,Function.iterate_succ_apply']
    exact ((iteration_inside s b).bound _ ih).trans (half_le_self s.pos.le)

theorem approx_error (u : ratio r ≤ q) (n : ℕ) :
    ‖motion r x - approx x n‖ ≤ r*q^n := by
  have z := s.pos
  have y : 0 ≤ ratio r := by have := forcePrice_nonneg; unfold ratio; positivity
  induction n with
  | zero => simpa [approx] using (motion_bound s b).le
  | succ n ih =>
    have t := fast_iteration s b (motion_bound s b).le (approx_bound s b n)
    have g : iteration x (motion r x) = motion r x := (iteration_inside s b).spec.2
    rw [g] at t
    rw [approx,Function.iterate_succ_apply']
    exact t.trans ((mul_le_mul u ih (norm_nonneg _) (y.trans u)).trans_eq
      (by rw [pow_succ]; ring))

end KSVacuum.Physical.MicroEuler.Locality
