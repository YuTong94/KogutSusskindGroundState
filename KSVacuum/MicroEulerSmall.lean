import KSVacuum.MicroEulerLinks

/-!
# Volume-independent short-time scales for the magnetic Euler equation
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

def outer := ‖embedL‖ + 2

theorem one_le_outer : 1 ≤ outer := by unfold outer; linarith [norm_nonneg embedL]

theorem outer_pos : 0 < outer := zero_lt_one.trans_le one_le_outer

theorem staplePrice_nonneg : 0 ≤ staplePrice outer := by
  unfold staplePrice
  have := outer_pos
  positivity

theorem magneticPrice_nonneg : 0 ≤ magneticPrice outer := by
  unfold magneticPrice
  have := outer_pos
  have := staplePrice_nonneg
  positivity

theorem forcePrice_nonneg : 0 ≤ forcePrice outer := by
  unfold forcePrice
  have := outer_pos
  have := magneticPrice_nonneg
  positivity

structure Small (r : ℝ) : Prop where
  pos : 0 < r
  unit : r ≤ 1
  force : forcePrice outer*r ≤ 1/8

theorem small_eventually : ∀ᶠ r in 𝓝[>] (0:ℝ), Small r := by
  have a : Continuous (fun r : ℝ => forcePrice outer*r) := by fun_prop
  have b : ∀ᶠ r in 𝓝 (0:ℝ), forcePrice outer*r < 1/8 :=
    a.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    b.filter_mono nhdsWithin_le_nhds] with x hx hy hz
  exact ⟨hx,le_of_lt hy,hz.le⟩

variable {A B : Field N M} {ν : Weight N M} {r : ℝ}

theorem Small.budget (s : Small r) : forcePrice outer*r^2 ≤ r/8 := by
  linarith only [mul_le_mul_of_nonneg_right s.force s.pos.le]

theorem force_admissible (s : Small r) (h : ‖ν‖ ≤ r^2) (a : ‖A‖ ≤ outer-1) :
    Admissible A (force ν) r := by
  have m : ‖A‖ + r ≤ outer := by linarith only [s.unit,a]
  have q := s.pos
  constructor
  · intro w b
    exact path_bound (by positivity) fun e =>
      (force_pair ν h q m b b e).left.trans s.budget
  intro w z b c
  apply path_bound (by positivity)
  intro e
  rw [split,map_sub]
  refine (force_pair ν h q m b c e).change.trans ?_
  refine (mul_le_mul_of_nonneg_right s.budget (by positivity : 0 ≤ ‖w-z‖/r)).trans ?_
  rw [show r/8 * (‖w-z‖/r) = ‖w-z‖/8 by field_simp]
  linarith [norm_nonneg (w-z)]

theorem inside_force (s : Small r) (h : ‖ν‖ ≤ r^2) (a : ‖A‖ ≤ outer-1)
    (b : ‖B-A‖ ≤ r/4) : Inside (update A B (force ν)) r :=
  (force_admissible s h a).inside s.pos b

end KSVacuum.Physical.MicroEuler
