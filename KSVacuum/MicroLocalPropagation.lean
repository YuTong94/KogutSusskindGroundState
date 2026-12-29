import KSVacuum.MicroLocalPicard

/-!
# Exponential locality of velocity and position for the analytic branch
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

variable (s : Small r) (b : x ∈ admissibleSet N M r) (c : y ∈ admissibleSet N M r)
    (u : ratio r ≤ q) (p : Agree a (m+n) x y)
    {e : SpatialEdge N M} (d : NearSite a m e.1)
include s b c u p d

theorem motion_line :
    ‖split (motion r x) e - split (motion r y) e‖ ≤ 2*r*q^n := by
  have h (z : Input N M) (hz : z ∈ admissibleSet N M r) :
      ‖split (motion r z) e - split (approx z n) e‖ ≤ r*q^n := by
    rw [split,split,← map_sub]
    exact (unpack_norm ..).trans (approx_error s hz u n)
  have j := norm_sub_le_norm_sub_add_norm_sub (split (motion r x) e)
    (split (approx x n) e) (split (motion r y) e)
  refine j.trans ?_
  rw [norm_sub_rev (split (approx x n) e) (split (motion r y) e)]
  have z := h x b
  rw [p.approx e d] at z ⊢
  linarith only [z,h y c]

theorem motion_site (t : I) : ‖motion r x t e - motion r y t e‖ ≤ 2*r*q^n :=
  ((split (motion r x) e - split (motion r y) e).norm_coe_le_norm t).trans
    (motion_line s b c u p d)

theorem orbit_site (t : I) : ‖orbit r x t e - orbit r y t e‖ ≤ 2*r*q^n := by
  have w : split (orbit r x) e = position (x.1 e) (split (motion r x) e) :=
    split_position e x.1 (motion r x)
  have v : split (orbit r y) e = position (y.1 e) (split (motion r y) e) :=
    split_position e y.1 (motion r y)
  refine ((split (orbit r x) e - split (orbit r y) e).norm_coe_le_norm t).trans ?_
  rw [w,v,p.left e (d.mono (Nat.le_add_right ..))]
  exact (position_sub ..).trans (motion_line s b c u p d)

end KSVacuum.Physical.MicroEuler.Locality
