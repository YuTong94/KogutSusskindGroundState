import KSVacuum.MicroTransportPair

/-!
# A curve of initial data for the transport problem and its velocity
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}

def track (r : ℝ) (x : Input N M) : C(I,Input N M) :=
  zipL (constantL ℂ x.1,zipL (orbit r x,timesL (clockPow 2) (constantL ℂ x.2.2)))

def trackSpeed (r : ℝ) (x : Input N M) : C(I,Input N M) :=
  zipL (0,zipL (motion r x,timesL clockTwo (constantL ℂ x.2.2)))

theorem track_apply (r : ℝ) (x : Input N M) (t : I) :
    track r x t = (x.1,orbit r x t,((t:ℝ):ℂ)^2 • x.2.2) := rfl

theorem trackSpeed_apply (r : ℝ) (x : Input N M) (t : I) :
    trackSpeed r x t = (0,motion r x t,(2*((t:ℝ):ℂ)) • x.2.2) := rfl

variable (u : Small r) (h : x ∈ admissibleSet N M r)
include u h

theorem track_smooth : ContDiffAt ℂ ω (track r) x := by
  have k : ContDiffAt ℂ ω (fun q : Input N M => constantL ℂ q.2.2) x :=
    (constantL ℂ (E := Weight N M)).contDiff.contDiffAt.comp x
    (contDiffAt_snd.comp x contDiffAt_snd)
  have b := (timesL (clockPow 2)).contDiff.contDiffAt.comp x k
  have p := zipL.contDiff.contDiffAt.comp x ((orbit_smooth u h).prodMk b)
  exact zipL.contDiff.contDiffAt.comp x
    (((constantL ℂ (E := Field N M)).contDiff.contDiffAt.comp x contDiffAt_fst).prodMk p)

theorem trackSpeed_smooth : ContDiffAt ℂ ω (trackSpeed r) x := by
  have k : ContDiffAt ℂ ω (fun q : Input N M => constantL ℂ q.2.2) x :=
    (constantL ℂ (E := Weight N M)).contDiff.contDiffAt.comp x
    (contDiffAt_snd.comp x contDiffAt_snd)
  have b := (timesL clockTwo).contDiff.contDiffAt.comp x k
  have p := zipL.contDiff.contDiffAt.comp x ((motion_smooth u h).prodMk b)
  exact zipL.contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := (0 : Path N M))).prodMk p)

theorem track_start : track r x 0 = (x.1,x.1,0) := by
  rw [track_apply,(orbit_solves u h).first]
  simp

theorem track_finish : track r x 1 = x := by
  rw [track_apply,(orbit_solves u h).last]
  simp

end KSVacuum.Physical.MicroEuler
