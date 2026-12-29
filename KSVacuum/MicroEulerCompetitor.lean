import KSVacuum.MicroEulerSupport
import KSVacuum.MicroEulerFlux
import KSVacuum.MicroEulerSphere

/-!
# Finite-action unit quaternion competitors with weakly prescribed velocities
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

abbrev SpeedField (N M : ℕ) := ℝ → RealField N M

structure Competitor (A B : RealField N M) (p : RealPath N M) (w : SpeedField N M) :
    Prop where
  first : p 0 = A
  last : p 1 = B
  sphere : ∀ t e, ‖p t e‖ = 1
  regular : AbsolutelyContinuousOnInterval (extend p) 0 1
  rate : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1), HasDerivAt (extend p) (w t) t
  finite : IntervalIntegrable (fun t => mass (w t)) volume 0 1

def action (m : ℝ) (p : RealPath N M) (w : SpeedField N M) : ℝ :=
  ∫ t in (0:ℝ)..1, lagrangian m (extend p t) (w t)

theorem mass_continuous : Continuous (@mass N M _ _) := by
  unfold mass
  fun_prop

variable {A B : RealField N M} {p : RealPath N M} {w : SpeedField N M}

theorem Competitor.integrable (h : Competitor A B p w) (m : ℝ) :
    IntervalIntegrable (fun t => lagrangian m (extend p t) (w t)) volume 0 1 := by
  exact (h.finite.const_mul 2).add
    (((ambientPotential_continuous.comp (extend_cont p)).intervalIntegrable _ _).const_mul m)

theorem Rate.ae {v : RealPath N M} (h : Rate p v) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1),
      HasDerivAt (extend p) (extend v t) t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ m => h.interior m.1 m.2

theorem Near.competitor {m r : ℝ} (h : Near r A B (uniform N M m)) (u : Short r) :
    Competitor A B (trajectory r A B (uniform N M m))
      (extend (tangent r A B (uniform N M m))) :=
  ⟨h.solves.first,h.solves.last,h.sphere u,h.solves.path.absolute,h.solves.path.ae,
    (mass_continuous.comp (extend_cont _)).intervalIntegrable _ _⟩

end KSVacuum.Physical.MicroEuler
