import KSVacuum.EllipticCoverEnergyFlowFlux

/-!
# Summing the localized action and recovering the factor of two in the trace bound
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

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (g f : AxisMap k) (τ x y : ℤ) (X : Fields₂) (c t : ℝ)

def powerAt (v : Energy.Lattice) (t : ℝ) := localPower c (samples g f v c t X)

def energyAt (v : Energy.Lattice) := (∫ t in (0:ℝ)..1, powerAt g f X c v t)/2

theorem powerAt_cont (v : Energy.Lattice) : Continuous (powerAt g f X c v) := by
  have h := samples_cont g f v X c
  unfold powerAt localPower
  exact (continuous_const.mul (((h 0).norm.pow 2).add ((h 1).norm.pow 2))).add
    (continuous_const.mul ((h 2).norm.pow 2))

theorem energyAt_eq (v : Energy.Lattice) :
    (energyAt g f X c v : ℂ) =
      integralPair c (fun t => samples g f v c t X) (fun t => samples g f v c t X) := by
  simp only [energyAt,powerAt,integralPair,density_self,intervalIntegral.integral_ofReal,
    Complex.ofReal_div,Complex.ofReal_ofNat,one_div,inv_mul_eq_div]

def patchPower (t : ℝ) := ∑ z ∈ hood (τ,x,y), powerAt g f X c (τ,z) t

def patchEnergy := ∑ z ∈ hood (τ,x,y), energyAt g f X c (τ,z)

theorem patchPower_eq :
    patchPower g f τ x y X c t =
    c⁻¹*((tight g f τ x y X c t 0)^2+(tight g f τ x y X c t 1)^2) +
      c*(tight g f τ x y X c t 2)^2 := by
  have q (i : Fin 3) : tight g f τ x y X c t i ^ 2 =
      ∑ z ∈ hood (τ,x,y), ‖samples g f (τ,z) c t X i‖^2 := by
    rw [tight,patchNorm,sq_sqrt (by positivity)]
    rfl
  simp only [patchPower,powerAt,localPower,q,← sum_add_distrib,mul_sum]

theorem patch_trace {F : ℝ → ℂ} (hf : Continuous F)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖F t‖^2 ≤ 4096*B * patchPower g f τ x y X c t) :
    ‖∫ t in (0:ℝ)..1, F t‖^2 ≤ 8192*B * patchEnergy g f τ x y X c := by
  have r : Continuous (patchPower g f τ x y X c) :=
    continuous_finsetSum _ fun _ _ => powerAt_cont ..
  apply (unit_norm_sq hf).trans
  apply (intervalIntegral.integral_mono_on zero_le_one
    ((hf.norm.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul r).intervalIntegrable _ _) h).trans_eq
  simp only [Pi.mul_apply,intervalIntegral.integral_const_mul,patchPower,patchEnergy,energyAt]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (powerAt_cont g f X c (τ,i)).intervalIntegrable _ _),← Finset.sum_div]
  ring

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
