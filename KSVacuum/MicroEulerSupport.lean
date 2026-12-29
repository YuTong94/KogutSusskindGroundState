import KSVacuum.MicroEulerCalibration
import KSVacuum.MicroEulerLattice

/-!
# A global coercive supporting inequality for the physical Lagrangian
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset

def uniform (N M : ℕ) (m : ℝ) : Charges N M := fun _ => m

def mass (w : RealField N M) := ∑ e, ‖w e‖^2

def lagrangian (m : ℝ) (u w : RealField N M) :=
  2 * mass w + m * ambientPotential u

def comparison (t : ℝ) (u w a v z : RealField N M) :=
  ∑ e, fluxRate t (w e) (v e-u e) (a e) (z e-w e)

variable {u v : RealField N M} (a : ∀ e, ‖u e‖ = 1) (b : ∀ e, ‖v e‖ = 1)
  {m : ℝ} (p : 0 ≤ m) (q : m ≤ 1/24)

include a b p q

theorem magnetic_support :
    m*(ambientPotential u - ambientPotential v) ≤
      4 * (∑ e, ⟪incident (uniform N M m) u e,v e-u e⟫) + (1/2)*mass (v-u) := by
  have c := firstFace_sum u v (uniform N M m)
  unfold uniform at c ⊢
  rw [← c,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (potential_support u v a b) p).trans ?_
  unfold mass
  simp only [Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_right q
    (show 0 ≤ ∑ e, ‖v e-u e‖^2 from sum_nonneg fun _ _ => sq_nonneg _)]

theorem support (t : I) (w z : RealField N M)
    (l : ∀ e, |radial (uniform N M m) u w e| ≤ 1/8) :
    comparison t u w (ambient (uniform N M m) u w) v z +
      mass (z-w) + (1/4)*mass (v-u) ≤ lagrangian m v z - lagrangian m u w := by
  have c := sum_le_sum (s := univ) fun e _ => edge_support (a e) (b e) (l e) (w e) (z e)
    (incident (uniform N M m) u e) t
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at c
  have d := magnetic_support a b p q
  simp only [mass,Pi.sub_apply] at d
  simp only [comparison,ambient,lagrangian,mass,Pi.sub_apply]
  linarith only [c,d]

end KSVacuum.Physical.MicroEuler
