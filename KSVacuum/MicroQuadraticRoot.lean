import KSVacuum.MicroEulerHamilton

/-!
# Classical action assigned to the starting vertex of each link and face
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The two outgoing velocities and the plaquette based at the same site.
The factor two converts ambient quaternion increments to the radius-two
metric. The parameter of the continuous trajectory lies in the unit interval. -/
def siteAction (c : ℝ) (p w : RealPath N M) (x : SpatialSite N M) :=
  (2 * (∑ i : Axis, total (squareTrack (coordinate (x,i) w))) +
    c^2 * (2 * total (squareTrack (squarePath x p)))) / c

theorem siteAction_sum (c : ℝ) (p w : RealPath N M) :
    ∑ x, siteAction c p w x = classicalAction c p (extend w) := by
  rw [classicalAction,action_total,kinetic,potential,two_smul,map_add,map_sum,
    Fintype.sum_prod_type (fun e : SpatialEdge N M => total (squareTrack (coordinate e w))),
    map_sum,← two_mul]
  simp only [siteAction,← sum_div,sum_add_distrib,← mul_sum]

def rootPrincipal (r c : ℝ) (A B : RealField N M) (x : SpatialSite N M) :=
  siteAction c (trajectory r A B (uniform N M (c^2))) (tangent r A B (uniform N M (c^2))) x

def rootEnergy (r c : ℝ) (A B : State N M) (x : SpatialSite N M) :=
  rootPrincipal r c (actual A) (actual B) x

theorem rootEnergy_sum (r c : ℝ) (A B : State N M) :
    ∑ x, rootEnergy r c A B x = energy r c A B :=
  siteAction_sum c (trajectory r (actual A) (actual B) (uniform N M (c^2)))
    (tangent r (actual A) (actual B) (uniform N M (c^2)))

end KSVacuum.Physical.MicroEuler
