import KSVacuum.MicroEulerWork

/-!
# Conservation of the mechanical energy along the magnetic path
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

def balance (m : ℝ) (p w : RealPath N M) (t : ℝ) :=
  2*mass (extend w t) - m*ambientPotential (extend p t)

theorem balance_cont (m : ℝ) (p w : RealPath N M) : Continuous (balance m p w) :=
  (continuous_const.mul (mass_continuous.comp (extend_cont w))).sub
    (continuous_const.mul (ambientPotential_continuous.comp (extend_cont p)))

variable (a : 0 ≤ m) (q : m ≤ 1/24)
  (d : Solves A B (realForce (uniform N M m)) p w)
  (b : ∀ t i, ‖p t i‖ = 1)
include a q d b

theorem Solves.conserved_at {t : ℝ} (l : 0 < t) (u : t < 1) :
    HasDerivAt (balance m p w) 0 t := by
  have v := d.path.interior l u
  have k : ∀ s i, ‖extend p s i‖ = 1 := fun s => b _
  have e := twice_mass_deriv (d.equation.interior l u)
  have y : extend (realForce (uniform N M m) p w) t =
      ambient (uniform N M m) (extend p t) (extend w t) := funext fun i => realForce_apply ..
  rw [y,momentum_acceleration v k] at e
  exact (e.sub (magnetic_work v k a q)).congr_deriv (sub_self _)

theorem Solves.conserved (t : I) :
    2*mass (w t) - m*ambientPotential (p t) =
      2*mass (w 1) - m*ambientPotential B := by
  have z : ∫ _ in (t:ℝ)..1, (0:ℝ) = balance m p w 1 - balance m p w t := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.2
      (balance_cont ..).continuousOn
    · intro x hx
      exact d.conserved_at a q b (t.2.1.trans_lt hx.1) hx.2
    exact intervalIntegrable_const
  have k : balance m p w ((1:I):ℝ) = balance m p w t :=
    sub_eq_zero.mp (z.symm.trans (by simp))
  simp only [balance,extend_val,d.last] at k
  exact k.symm

end KSVacuum.Physical.MicroEuler
