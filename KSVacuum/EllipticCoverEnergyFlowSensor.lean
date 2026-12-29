import KSVacuum.EllipticCoverEnergyFlowTrajectory
import KSVacuum.EllipticPeriodicFormLoop

/-!
# A continuous linear link sensor and its two telescoping identities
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

open PeriodicGrid.Forms
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)] {r : ℕ}
  (g f : AxisMap r) (x y τ : ℤ) (a b₀ : Bool) (U : Signal Energy.Lattice p)
  {R : ℝ} (s : Level k r R) (c t : ℝ) (X : VectorField Energy.Lattice p)

def reading (g f : AxisMap r) (a b : Bool) (x y τ : ℤ) : Signal Energy.Lattice p →L[ℂ] ℂ where
  toFun u := (r:ℂ) * readC g f a b (slice (AddMonoidHom.id Energy.Lattice) u τ) x y
  map_add' u v := by
    rw [← mul_add]
    apply congrArg ((r:ℂ)*·)
    refine (readC_sum ..).unique ?_
    exact ((readC_sum g f a b (slice (AddMonoidHom.id Energy.Lattice) u τ) x y).add
      (readC_sum g f a b (slice (AddMonoidHom.id Energy.Lattice) v τ) x y)).congr_fun
        (fun _ => mul_add _ _ _)
  map_smul' z u := by
    change _ = z * _
    rw [mul_left_comm z]
    apply congrArg ((r:ℂ)*·)
    refine (readC_sum ..).unique ?_
    exact ((readC_sum g f a b (slice (AddMonoidHom.id Energy.Lattice) u τ) x y).mul_left z).congr_fun
      (fun _ => mul_left_comm _ _ _)
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact tendsto_const_nhds.mul (read_limit g f a b x y (fun i j =>
      (lp.evalCLM ℂ (fun _ : Energy.Lattice => ℂ) p (τ,i,j)).continuous.continuousAt))

omit [Fact (p < ∞)] in
theorem reading_scan : reading g f a b₀ x y τ U = scan g f a b₀ x y 0 0 τ U := by
  simp only [scan,add_zero]
  rfl

theorem reading_x : reading g f true b₀ x y τ (grad r axes.x U) =
    reading g f false b₀ (x+1) y τ U - reading g f false b₀ x y τ U := by
  let P := AddMonoidHom.id Energy.Lattice
  change (r:ℂ)*readC g f true b₀ (slice P (grad r (Energy.image P axes).x U) τ) x y =
    r*readC g f false b₀ (slice P U τ) (x+1) y - r*readC g f false b₀ (slice P U τ) x y
  rw [grad_x,complex_east,mul_sub]

theorem reading_y : reading g f a true x y τ (grad r axes.y U) =
    reading g f a false x (y+1) τ U - reading g f a false x y τ U := by
  let P := AddMonoidHom.id Energy.Lattice
  change (r:ℂ)*readC g f a true (slice P (grad r (Energy.image P axes).y U) τ) x y =
    r*readC g f a false (slice P U τ) x (y+1) - r*readC g f a false (slice P U τ) x y
  rw [grad_y,complex_north,mul_sub]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
