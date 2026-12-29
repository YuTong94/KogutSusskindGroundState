import KSVacuum.EllipticCoverEnergySource
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Bounded linear time evolution and its uniqueness on Banach spaces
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

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A : E →L[ℝ] E} {B : F →L[ℝ] F} {V : ℝ → E}

def solution (A : E →L[ℝ] E) (x : E) (t : ℝ) := NormedSpace.exp (t • A) x

def Evolves (A : E →L[ℝ] E) (V : ℝ → E) := ∀ t, HasDerivAt V (A (V t)) t

omit [CompleteSpace E] in
theorem start (A : E →L[ℝ] E) (x : E) : solution A x 0 = x := by
  simp [solution]

theorem evolution (A : E →L[ℝ] E) (x : E) : Evolves A (solution A x) := by
  intro t
  have h := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
  rw [map_zero,add_zero] at h
  exact h

theorem Evolves.unique (v : Evolves A V) (t : ℝ) : V t = solution A (V 0) t := by
  let f := fun s : ℝ => NormedSpace.exp ((t-s) • A) (V s)
  have d (s : ℝ) : HasDerivAt f 0 s := by
    have p := (hasDerivAt_exp_smul_const A (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    have h := p.clm_apply (v s)
    rw [neg_smul,one_smul] at h
    change HasDerivAt f (-NormedSpace.exp ((t-s) • A) (A (V s)) +
      NormedSpace.exp ((t-s) • A) (A (V s))) s at h
    rw [neg_add_cancel] at h
    exact h
  have r := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simp only [f,sub_self,sub_zero,zero_smul,NormedSpace.exp_zero] at r
  exact r

omit [CompleteSpace E] [CompleteSpace F] in
theorem Evolves.intertwine (v : Evolves A V) (P : E →L[ℝ] F) (h : ∀ x, P (A x) = B (P x)) :
    Evolves B (fun t => P (V t)) := by
  intro t
  rw [← h]
  exact P.hasFDerivAt.comp_hasDerivAt t (v t)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
