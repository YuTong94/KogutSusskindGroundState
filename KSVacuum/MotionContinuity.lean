import KSVacuum.StrongTranslation

/-!
# Joint continuity of residual coordinates and their link derivatives
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 135000
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Tensor

theorem based_cont (v : Sites N) : Continuous (fun U => based hn U v) := by
  have e : (fun U => based hn U v) = ⇑(Haar.frame hn (fun i => Tensor.project i.val) v) :=
    funext fun U => (frame_eval hn v U).symm
  rw [e]
  exact ContinuousMap.continuous _

theorem fix_cont : Continuous (Haar.fix hn (G := GroupQ)) := by
  apply continuous_pi
  intro e
  rw [show (fun U : Config N => Haar.fix hn U e) = ⇑(residual hn e) from
    funext fun U => (residual_eval hn e U).symm]
  exact ContinuousMap.continuous _

theorem coord_cont : Continuous (coord hn) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Label N => ℝ)).symm
  have a : Continuous (fun U : Config N => (coord hn U).ofLp) := by
    apply continuous_pi
    intro j
    exact (continuous_apply j.2).comp (Atlas.continuous_angle.comp
      ((continuous_apply j.1).comp (fix_cont hn)))
  exact L.continuous.comp a

variable (i : Generator N)

theorem velocity_cont (v : Site) (j : Axis) :
    Continuous (fun U => velocity hn U i v j) := by
  have c : Continuous (fun U => reprQ (based hn U (lattice hn v))) :=
    continuous_subtypeVal.comp (based_cont hn _)
  exact (c.mul continuous_const).mul c.star

theorem drift_cont (v : Site) : Continuous (fun U => drift hn U i v) := by
  have c (w : Site) (j : Axis) (r : ℤ) :
      Continuous (fun U => Linear.line ((1/2:ℝ) • velocity hn U i) w j r) := by
    unfold Linear.line
    split
    · simp only [Linear.segment_sum,Pi.smul_apply]
      exact continuous_finsetSum _ fun _ _ => (velocity_cont hn i _ _).const_smul (1/2:ℝ)
    · simp only [Linear.segment_sum,Pi.smul_apply]
      apply Continuous.neg
      exact continuous_finsetSum _ fun _ _ => (velocity_cont hn i _ _).const_smul (1/2:ℝ)
  exact (c _ _ _).add (c _ _ _)

theorem logSpeed_cont (e : Free N) : Continuous (fun U => logSpeed hn U i e) := by
  let v := liftSite e.val.1
  let j := e.val.2
  have l : Continuous (fun U => left hn U i v j) :=
    (drift_cont hn i _).add ((velocity_cont hn i _ _).const_smul (1/2:ℝ))
  have r : Continuous (fun U => right hn U i v j) := (drift_cont hn i _).neg
  have q : Continuous (fun U => reprQ (Haar.fix hn U e)) :=
    continuous_subtypeVal.comp ((continuous_apply e).comp (fix_cont hn))
  exact (((read_smooth 1).continuous_fderiv (by norm_num)).comp q).clm_apply
    ((l.mul q).add (q.mul r))

theorem motion_cont : Continuous (fun U => motion hn U i) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Label N => ℝ)).symm
  have a : Continuous (fun U => (motion hn U i).ofLp) :=
    continuous_pi fun j => (continuous_apply j.2).comp (logSpeed_cont hn i j.1)
  exact L.continuous.comp a

end KSVacuum.Physical.Slice
