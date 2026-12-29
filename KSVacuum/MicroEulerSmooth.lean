import KSVacuum.MicroEulerFunctional

/-!
# Smooth dependence of the classical path and energy on real inputs
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

theorem physicalInput_smooth (A : RealField N M) :
    ContDiff ℝ ω (fun x : RealField N M × ℝ =>
      physicalInput A x.1 (uniform N M x.2)) := by
  refine contDiff_const.prodMk (((liftField (N := N) (M := M)).contDiff.comp
    contDiff_fst).prodMk ?_)
  apply contDiff_pi.mpr
  exact fun _ => Complex.ofRealCLM.contDiff.comp contDiff_snd

abbrev Endpoint (N M : ℕ) := RealField N M × ℝ

def pathAt (r : ℝ) (A : RealField N M) (x : Endpoint N M) :=
  trajectory r A x.1 (uniform N M x.2)

def speedAt (r : ℝ) (A : RealField N M) (x : Endpoint N M) :=
  tangent r A x.1 (uniform N M x.2)

def costAt (r : ℝ) (A : RealField N M) (x : Endpoint N M) :=
  cost r x.2 A x.1

def potentialAt (r : ℝ) (A : RealField N M) (x : Endpoint N M) :=
  total (potential (pathAt r A x))

variable (h : Near r A B (uniform N M m))
include h

theorem Near.path_smooth : ContDiffAt ℝ ω (pathAt r A) (B,m) := by
  have g := (orbit_smooth h.small h.domain).restrict_scalars ℝ
  have j := g.comp (B,m) (physicalInput_smooth A).contDiffAt
  exact (post (dropField (N := N) (M := M))).contDiff.contDiffAt.comp (B,m) j

theorem Near.speed_smooth : ContDiffAt ℝ ω (speedAt r A) (B,m) := by
  have g := (motion_smooth h.small h.domain).restrict_scalars ℝ
  have j := g.comp (B,m) (physicalInput_smooth A).contDiffAt
  exact (post (dropField (N := N) (M := M))).contDiff.contDiffAt.comp (B,m) j

theorem Near.potential_smooth : ContDiffAt ℝ ω (potentialAt r A) (B,m) :=
  (total.contDiff.comp (MicroEuler.potential_smooth (N := N) (M := M))).contDiffAt.comp
    (B,m) h.path_smooth

theorem Near.cost_smooth : ContDiffAt ℝ ω (costAt r A) (B,m) := by
  have d : costAt r A = fun x => 2 * total (kinetic (speedAt r A x)) +
      x.2 * potentialAt r A x := funext fun _ => action_total ..
  rw [d]
  exact (contDiffAt_const.mul ((total.contDiff.comp (kinetic_smooth (N := N)
    (M := M))).contDiffAt.comp (B,m) h.speed_smooth)).add
    (contDiffAt_snd.mul h.potential_smooth)

end KSVacuum.Physical.MicroEuler
