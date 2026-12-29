import KSVacuum.MicroQuadraticRoot

/-!
# Joint regularity in the two endpoint fields of each assigned action
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {A B : RealField N M} {r c : ℝ}

abbrev Ends (N M : ℕ) := RealField N M × RealField N M

def initialPath (r c : ℝ) (u : Ends N M) :=
  trajectory r u.1 u.2 (uniform N M (c^2))

def initialSpeed (r c : ℝ) (u : Ends N M) :=
  tangent r u.1 u.2 (uniform N M (c^2))

theorem ends_smooth (c : ℝ) :
    ContDiff ℝ ω (fun y : Ends N M => physicalInput y.1 y.2 (uniform N M (c^2))) :=
  ((liftField (N := N) (M := M)).contDiff.comp contDiff_fst).prodMk
    (((liftField (N := N) (M := M)).contDiff.comp contDiff_snd).prodMk contDiff_const)

variable (h : Near r A B (uniform N M (c^2)))
include h

theorem Near.initialPath_smooth : ContDiffAt ℝ ω (initialPath r c) (A,B) := by
  have g := (orbit_smooth h.small h.domain).restrict_scalars ℝ
  have j := g.comp (A,B) (ends_smooth c).contDiffAt
  exact (post (dropField (N := N) (M := M))).contDiff.contDiffAt.comp (A,B) j

theorem Near.initialSpeed_smooth : ContDiffAt ℝ ω (initialSpeed r c) (A,B) := by
  have g := (motion_smooth h.small h.domain).restrict_scalars ℝ
  have j := g.comp (A,B) (ends_smooth c).contDiffAt
  exact (post (dropField (N := N) (M := M))).contDiff.contDiffAt.comp (A,B) j

theorem Near.root_smooth (x : SpatialSite N M) :
    ContDiffAt ℝ ω (fun u : RealField N M × RealField N M => rootPrincipal r c u.1 u.2 x)
      (A,B) := by
  have j := total.contDiff.comp squareTrack_smooth
  apply ContDiffAt.div_const
  refine ContDiffAt.add (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ?_))
    (contDiffAt_const.mul (contDiffAt_const.mul ?_))
  · exact (j.comp (coordinate (x,i)).contDiff).contDiffAt.comp (A,B) h.initialSpeed_smooth
  exact (j.comp (squarePath_smooth x)).contDiffAt.comp (A,B) h.initialPath_smooth

end KSVacuum.Physical.MicroEuler
