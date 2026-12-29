import KSVacuum.EllipticCoverEnergyFlowJump
import KSVacuum.EllipticTestWork

/-!
# Work along a test path in temporal gauge
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

variable (k : ℕ) {c t : ℝ} (X Y : Fields₂)
variable {F V : ℝ → Fields₂}

def powerPair (k : ℕ) (c t : ℝ) (X : Fields₂) (F V : Fields₂) :=
  tangentPair V (inside axes k c t X) +
    ((c^2:ℝ):ℂ)*⟪magnetic axes k F,inside axes k c t X 2⟫_ℂ

theorem pair_generator (c : ℝ) :
    tangentPair X (generator axes k c Y) =
      ((c^2:ℝ):ℂ)*⟪magnetic axes k X,Y 2⟫_ℂ := by
  rw [tangentPair,generator_x,generator_y,magnetic,inner_sub_left,grad_left,grad_left,
    inner_smul_right,inner_smul_right]
  ring

theorem work_deriv (c : ℝ) (h : HasDerivAt F (V t) t) :
    HasDerivAt (fun u => tangentPair (F u) (inside axes k c u X))
      (powerPair k c t X (F t) (V t)) t := by
  have z (i : Fin 3) := (hasDerivAt_pi.mp h i).inner ℂ
    (hasDerivAt_pi.mp (inside_deriv axes k c X t) i)
  rw [powerPair,← pair_generator]
  simp only [tangentPair]
  convert (z 0).fun_add (z 1) using 1
  ring

theorem work_re_deriv (c : ℝ) (h : HasDerivAt F (V t) t) :
    HasDerivAt (fun u => (tangentPair (F u) (inside axes k c u X)).re)
      (powerPair k c t X (F t) (V t)).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (work_deriv k X c h)

theorem abs_components (c : ℝ) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (fun t => inside axes k c t X i) 0 1 := by
  have h := ac_of_derivative (inside_deriv axes k c X)
    ((generator axes k c).continuous.comp (continuous_inside axes k c X))
  exact (axis i (p := 2) (G := Energy.Lattice)).lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem abs_work (c : ℝ) (h : AbsolutelyContinuousOnInterval F 0 1) :
    AbsolutelyContinuousOnInterval (fun u => (tangentPair (F u) (inside axes k c u X)).re) 0 1 := by
  have u (i : Fin 3) : AbsolutelyContinuousOnInterval (fun t => F t i) 0 1 :=
    (axis i (p := 2) (G := Energy.Lattice)).lipschitzWith.comp_absolutelyContinuousOnInterval h
  have z (i : Fin 3) := absolute_inner (u i) (abs_components k X c i)
  exact (z 0).add (z 1)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
