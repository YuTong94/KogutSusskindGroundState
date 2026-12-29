import KSVacuum.MicroEulerStaple

/-!
# Uniform linkwise and pathwise bounds on the rectangular torus
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

def split (p : Path N M) : Lines N M := fun e => unpack e p

def force (ν : Weight N M) (p w : Path N M) : Path N M :=
  pack (acceleration ν (split p) (split w))

variable {p w z : Path N M} {A : Field N M} {r L d : ℝ}

theorem path_bound (b : 0 ≤ L) (h : ∀ e, ‖split p e‖ ≤ L) : ‖p‖ ≤ L :=
  (ContinuousMap.norm_le _ b).mpr fun t => (pi_norm_le_iff_of_nonneg b).mpr fun e =>
    ((split p e).norm_coe_le_norm t).trans (h e)

theorem position_bound (a : ‖A‖ + r ≤ L) (b : ‖w‖ ≤ r) :
    ‖position A w‖ ≤ L := by
  refine (norm_add_le ..).trans ((add_le_add ?_ ((primitive_norm w).trans b)).trans a)
  rw [constant_norm]

theorem velocity_pair (q : 0 < r) (b : ‖w‖ ≤ r) (c : ‖z‖ ≤ r) (e : SpatialEdge N M) :
    Pair (‖w-z‖/r) (split w e) (split z e) r := by
  refine ⟨(unpack_norm w e).trans b,(unpack_norm z e).trans c,?_⟩
  rw [mul_div_cancel₀ _ q.ne',split,split,← map_sub]
  exact unpack_norm ..

theorem position_pair (q : 0 < r) (a : ‖A‖ + r ≤ L) (b : ‖w‖ ≤ r)
    (c : ‖z‖ ≤ r) (e : SpatialEdge N M) :
    Pair (‖w-z‖/r) (split (position A w) e) (split (position A z) e) L := by
  refine ⟨(unpack_norm _ e).trans (position_bound a b),
    (unpack_norm _ e).trans (position_bound a c),?_⟩
  rw [split,split,← map_sub]
  refine (unpack_norm ..).trans ((position_sub ..).trans ?_)
  have hr : r ≤ L := (le_add_of_nonneg_left (norm_nonneg A)).trans a
  calc
    _ = r * (‖w-z‖ / r) := (mul_div_cancel₀ _ q.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)

theorem force_pair (ν : Weight N M) (h : ‖ν‖ ≤ r^2)
    (q : 0 < r) (a : ‖A‖ + r ≤ L) (b : ‖w‖ ≤ r)
    (c : ‖z‖ ≤ r) (e : SpatialEdge N M) :
    Pair (‖w-z‖/r) (split (force ν (position A w) w) e)
      (split (force ν (position A z) z) e) (forcePrice L*r^2) :=
  acceleration_pair (position_pair q a b c) e ν
    (fun x => (norm_le_pi_norm ν x).trans h) (velocity_pair q b c)

end KSVacuum.Physical.MicroEuler
