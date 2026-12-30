import KSVacuum.CoverKernelLayerSuffix
import KSVacuum.WeakGaussianObserve

/-!
# The canonical plan and the observed pin have the same first variation
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Uneven.Slab.Elliptic Uneven.Slab

variable {N l m n j i M L K : ℕ} {hm : 1 < m} {x : ℝ}
  {g : Weak.Split m hm N x} (a : ScheduledRun g l n j)

open Weak Weak.Gaussian Oscillator Hodge

theorem firstSuffix_B {A : Links} (h : Angular A) :
    Linear.B a.firstSuffix A = Linear.B (Plan.manuscript m hm N).2 A := by
  funext i
  have p := period_derivative a.firstSuffix Profile.exactRule h i
  simp only [Plan.period,a.firstSuffix_reduce] at p
  have e := p.unique (period_derivative (Plan.manuscript m hm N).2 Profile.exactRule h i)
  have b := congrArg (fun y : ℍ => (2:ℝ) • y) e
  simpa only [smul_smul,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul] using b

theorem first_pin {A : Links} (h : Angular A) :
    pinMass (Plan.manuscript m hm N).2 A = pinMass (a.suffix j) (Linear.block a.plan.initial A) := by
  rw [pinMass,← a.firstSuffix_B h]
  rfl

theorem suffix_pin {A : Links} :
    pinMass (a.suffix (i+1)) A =
      pinMass (a.suffix i) (Linear.block (a.parentGrid i) A) := by
  rw [pinMass,a.suffix_step]
  rfl

theorem fine_pin [NeZero N] (σ δ : ℝ)
    (z : Coordinates.Space (NeZero.pos N) (Fin (l*(n*m^j)))) :
    let p := Nat.mul_pos a.plan.n_pos (pow_pos a.plan.m_pos j)
    linearPin (Plan.manuscript m hm N).2 σ δ x (observed (NeZero.pos N) (n := l) p z) =
      linearPin (a.suffix j) σ δ x (fun i : Fin l =>
        Linear.block a.plan.initial (observed (NeZero.pos N) p z i)) := by
  dsimp only [linearPin]
  congr 1
  exact sum_congr rfl fun i _ => a.first_pin (Coordinates.spatial_angular _ _ _)

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
