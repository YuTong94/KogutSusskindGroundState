import KSVacuum.EllipticCoverEnergyFlowArrival

/-!
# Continuous dependence of the reconstructed links on the boundary fields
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

variable {G : Type} [AddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  (e : Frame G) (k : ℕ) (c t : ℝ) (X : VectorField G p) (a : Fin 3)

def propagation (e : Frame G) (k : ℕ) (c t : ℝ) : VectorField G p →L[ℝ] VectorField G p :=
  NormedSpace.exp (t • generator e k c)

theorem propagation_cont : Continuous (fun t => propagation (p := p) e k c t) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const (generator (p := p) e k c) t).continuousAt

def integrated (e : Frame G) (k : ℕ) (c t : ℝ) : VectorField G p →L[ℝ] VectorField G p :=
  ∫ w in (0:ℝ)..t, propagation e k c w

theorem integrated_eq :
    integral e k c t X a = integrated e k c t (initial e k c X) a := by
  let L := ((axis a (G := G) (p := p)).restrictScalars ℝ).comp
    (ContinuousLinearMap.apply ℝ (VectorField G p) (initial e k c X))
  exact L.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    ((propagation_cont e k c).intervalIntegrable 0 t)

theorem initial_cont : Continuous (initial (p := p) e k c) := by
  have h : Continuous (magnetic (p := p) e k) := by unfold magnetic grad; fun_prop
  have z : Continuous (initialPlate (p := p) e k c) := by unfold initialPlate; fun_prop
  apply continuous_pi
  intro i
  fin_cases i <;> simp [initial,electricX,electricY,grad] <;> fun_prop

theorem trajectory_cont : Continuous (fun V : VectorField G p => trajectory e k c t V a) := by
  by_cases h : a = 2
  · simp only [trajectory,h,ite_true]
    exact continuous_apply _
  simp only [trajectory,ite_eq_right h,integrated_eq]
  have h₀ := initial_cont (p := p) e k c
  unfold grad
  fun_prop

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
