import KSVacuum.MicroEulerSmall

/-!
# Lipschitz control of the selected path relative to the free geodesic branch
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {A B : Field N M} {ν : Weight N M} {p w : Path N M} {r : ℝ}

theorem pair_self {x : Line} {R : ℝ} (h : ‖x‖ ≤ R) : Pair 0 x x R :=
  ⟨h,h,by simp⟩

theorem force_free (ν : Weight N M) (p w : Path N M) (e : SpatialEdge N M) :
    split (force ν p w - force 0 p w) e = magnetic (split p e) (staple ν (split p) e) := by
  change (acceleration ν (split p) (split w) e - acceleration 0 (split p) (split w) e) = _
  have z : staple 0 (split p) e = 0 := by
    unfold staple
    dsimp only [Pi.zero_apply]
    rw [zero_smul ℂ (forward (split p) e.1 e.2),
      zero_smul ℂ (backward (split p) (e.1 - spatialStep e.2.other) e.2),add_zero]
  simp [acceleration,z,magnetic,dot]

theorem force_perturb (ν : Weight N M) (a : ‖p‖ ≤ outer) (w : Path N M) :
    ‖force ν p w - force 0 p w‖ ≤ magneticPrice outer * ‖ν‖ := by
  refine path_bound (mul_nonneg magneticPrice_nonneg (norm_nonneg _)) fun e => ?_
  rw [force_free]
  have h : ∀ i, Pair 0 (split p i) (split p i) outer :=
    fun i => pair_self ((unpack_norm _ _).trans a)
  exact (magnetic_pair h e ν (norm_le_pi_norm ν)).left

variable (s : Small r) (a : ‖A‖ ≤ outer-1) (b : ‖B-A‖ ≤ r/4)
include s a b

theorem free_inside : Inside (update A B (force 0)) r :=
  inside_force s (by rw [norm_zero]; exact sq_nonneg _) a b

theorem free_bound : ‖arc A B (force 0) r‖ ≤ outer :=
  position_bound (by linarith only [s.unit,a]) (selected_norm (free_inside s a b)).le

variable (h : ‖ν‖ ≤ r^2)
include h

theorem speed_perturb :
    ‖speed A B (force ν) r - speed A B (force 0) r‖ ≤ 4 * (magneticPrice outer * ‖ν‖) :=
  speed_stability (inside_force s h a b) (selected_solves (free_inside s a b))
    (selected_norm (free_inside s a b)).le (force_perturb ν (free_bound s a b) _)

theorem orbit_perturb (t : I) :
    ‖arc A B (force ν) r t - arc A B (force 0) r t‖ ≤
      8 * (magneticPrice outer * ‖ν‖) * (t:ℝ) * (1-t) :=
  arc_stability (inside_force s h a b) (selected_solves (free_inside s a b))
    (selected_norm (free_inside s a b)).le (force_perturb ν (free_bound s a b) _) t

end KSVacuum.Physical.MicroEuler
