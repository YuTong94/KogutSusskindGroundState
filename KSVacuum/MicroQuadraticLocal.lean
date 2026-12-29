import KSVacuum.MicroQuadraticLipschitz
import KSVacuum.MicroQuadraticPathCost
import KSVacuum.MicroQuadraticView
import KSVacuum.MicroLocalPropagation

/-!
# Finite propagation controls variation of the rooted classical action
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace Locality

variable {r q : ℝ} {a : SpatialSite N M} {x y : Input N M} {n : ℕ}

def tracePair (a : SpatialSite N M) (r : ℝ) (x : Input N M) : PairPath N M :=
  (view a (post dropField (orbit r x)),view a (post dropField (motion r x)))

def pathRadius := ‖projectQ‖ * outer

def based (a : SpatialSite N M) (r c : ℝ) (x : Input N M) : ℝ :=
  localFunctional c a (tracePair a r x)

theorem based_eq (a : SpatialSite N M) (r c : ℝ) (x : Input N M) :
    based a r c x =
      siteAction c (post dropField (orbit r x)) (post dropField (motion r x)) a :=
  view_site a c _ _

theorem trace_bound (s : Small r) (b : x ∈ admissibleSet N M r) (a : SpatialSite N M) :
    ‖tracePair a r x‖ ≤ pathRadius := by
  rw [Prod.norm_def]
  exact max_le ((view_norm ..).trans ((path_drop _).trans
    (mul_le_mul_of_nonneg_left (orbit_norm s b) (norm_nonneg projectQ))))
    ((view_norm ..).trans ((path_drop _).trans
      (mul_le_mul_of_nonneg_left (motion_norm s b) (norm_nonneg projectQ))))

theorem based_bound (s : Small r) (b : x ∈ admissibleSet N M r) (a : SpatialSite N M)
    (c : ℝ) : |based a r c x| ≤ siteConstant c pathRadius :=
  functional_bound c a (trace_bound s b a)

theorem projected_change (p : Level q) (s : Small r) {f g : Path N M}
    (u : ∀ e : SpatialEdge N M, NearSite a 1 e.1 →
      ∀ t, ‖f t e - g t e‖ ≤ 2*r*q^n) :
    ‖view a (post dropField f) - view a (post dropField g)‖ ≤
      ‖projectQ‖*(2*r*q^n) := by
  have v := p.pos
  have w := s.pos
  refine view_sub (by positivity) fun e he t => ?_
  change ‖projectQ (f t e) - projectQ (g t e)‖ ≤ _
  rw [← map_sub]
  exact (projectQ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (u e he t) (norm_nonneg projectQ))

theorem based_change (s : Small r) (b : x ∈ admissibleSet N M r)
    (d : y ∈ admissibleSet N M r) (p : Level q) (u : ratio r ≤ q)
    (v : Agree a (1+n) x y) (c : ℝ) :
    |based a r c x - based a r c y| ≤ siteConstant c pathRadius * (‖projectQ‖*(2*r*q^n)) := by
  refine (functional_change c a (trace_bound s b a) (trace_bound s d a)).trans
    (mul_le_mul_of_nonneg_left ?_ (siteConstant_nonneg _ _))
  rw [Prod.norm_def]
  exact max_le (projected_change p s (fun e he => orbit_site s b d u v (e := e) he))
    (projected_change p s (fun e he => motion_site s b d u v (e := e) he))

end Locality

end KSVacuum.Physical.MicroEuler
