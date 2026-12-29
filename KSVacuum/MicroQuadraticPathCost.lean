import KSVacuum.MicroQuadraticRoot
import KSVacuum.MicroLocalHigher
import KSVacuum.MicroLocalFamily
import KSVacuum.MicroLocalDomain

/-!
# Uniform derivative bounds on each real path from the complex Euler branch
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace Locality
open Perturbed.Variance.Roots

variable {r : ℝ} {x : Input N M}

def routePrice (r : ℝ) (n : ℕ) :=
  ‖projectQ‖ * higher n (margin r (1/2) (3/4)) outer

theorem orbit_norm (s : Small r) (b : x ∈ admissibleSet N M r) : ‖orbit r x‖ ≤ outer :=
  position_bound (by linarith only [b.1,s.unit]) (motion_bound s b).le

theorem motion_norm (s : Small r) (b : x ∈ admissibleSet N M r) : ‖motion r x‖ ≤ outer :=
  (motion_bound s b).le.trans (s.unit.trans one_le_outer)

theorem Box.route_mem (h : Box r (1/2) x) (s : Small r) {y : Input N M}
    (b : y ∈ ball x (margin r (1/2) (3/4))) : y ∈ admissibleSet N M r := by
  rw [mem_ball,dist_eq_norm_sub] at b
  have u := h.perturb s (show (1:ℝ)/2 < 3/4 by norm_num) b.le
  rw [add_comm,sub_add_cancel] at u
  exact u.admissible ⟨by norm_num,by norm_num⟩ s

theorem Box.route_cost (h : Box r (1/2) x) (s : Small r) (f : Input N M → Path N M)
    (a : ∀ {y}, y ∈ admissibleSet N M r → ContDiffAt ℂ ω f y)
    (v : ∀ {y}, y ∈ admissibleSet N M r → ‖f y‖ ≤ outer) :
    Costed (routePrice r) x ((post dropField) ∘ f) := by
  have u : Costed (fun n => higher n (margin r (1/2) (3/4)) outer) x f :=
    costed_complex (margin_pos s (by norm_num))
      (fun _ b => (a (h.route_mem s b)).of_le (by simp)) fun _ b => v (h.route_mem s b)
  exact cost_linear u _ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg projectQ) path_drop)

theorem Box.orbit_cost (h : Box r (1/2) x) (s : Small r) :
    Costed (routePrice r) x ((post dropField) ∘ orbit r) :=
  h.route_cost s _ (fun {_} b => orbit_smooth s b) (fun {_} b => orbit_norm s b)

theorem Box.motion_cost (h : Box r (1/2) x) (s : Small r) :
    Costed (routePrice r) x ((post dropField) ∘ motion r) :=
  h.route_cost s _ (fun {_} b => motion_smooth s b) (fun {_} b => motion_norm s b)

end Locality

end KSVacuum.Physical.MicroEuler
