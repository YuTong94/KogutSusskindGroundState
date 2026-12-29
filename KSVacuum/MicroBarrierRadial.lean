import KSVacuum.MicroBarrierChord
import KSVacuum.MicroBarrierRelative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Inward drift of the free classical action against the smooth chord coordinate
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

private theorem positive_ray {f : ℝ → ℝ} (h : DifferentiableAt ℝ f 0)
    (u : 0 ≤ f 0) (v : f 0 ≤ π) (d : ℝ) :
    4 * (deriv (fun t => 1-cos (f t)) 0)^2 ≤
      deriv (fun t => 1/2*((2*f t)^2+d)) 0 * deriv (fun t => 1-cos (f t)) 0 := by
  have a := (h.hasDerivAt.cos.const_sub 1).deriv
  have b := ((((h.hasDerivAt.const_mul 2).pow 2).add_const d).const_mul (1/2)).deriv
  simp only [Pi.pow_apply] at b
  rw [a,b]
  have n := mul_nonneg (mul_nonneg (sub_nonneg.mpr (sin_le u))
    (sin_nonneg_of_nonneg_of_le_pi u v)) (sq_nonneg (deriv f 0))
  norm_num
  nlinarith only [n]

variable {I : Type} [Fintype I] (A : LinkField I) (e : I) (Y : LinkField I)

theorem sigma_turn (i : Fin 3) (t : ℝ) :
    sigma A (turnAt e i t Y) =
      1/2*((2*arccos (realPart (A e) (turnAt e i t Y e)))^2 +
        ∑ j ∈ univ.erase e, geodesic (A j) (Y j)^2) := by
  rw [sigma,← add_sum_erase _ _ (mem_univ e),geodesic_comm (A e)]
  refine congrArg (fun z => 1/2*((2*arccos (realPart (A e) (turnAt e i t Y e)))^2 + z)) ?_
  exact sum_congr rfl fun j hj => by rw [turnAt_other (mem_erase.mp hj).1]

theorem sigma_coordinate (i : Fin 3) (z : 0 ≤ realPart (A e) (Y e)) :
    4 * (diff e i (height A e) Y)^2 ≤
      diff e i (sigma A) Y * diff e i (height A e) Y := by
  by_cases w : realPart (A e) (Y e) = 1
  · have h := single_le_sum (s := (univ : Finset (Fin 3)))
      (f := fun j => (realSpeed (A e) j (Y e))^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [realPart_speed,w] at h
    have q : realSpeed (A e) i (Y e) = 0 := by nlinarith only [h]
    simp [height_diff,q]
  let f := fun t : ℝ => arccos (realPart (A e) (turnAt e i t Y e))
  have g : DifferentiableAt ℝ f 0 := by
    simp only [f,turnAt_self]
    refine DifferentiableAt.comp (g := arccos)
      (f := fun t => realPart (A e) (turn i t (Y e))) 0 (differentiableAt_arccos.mpr ?_)
      (((realPart_first (A e) i).along (Y e) 0).differentiableAt)
    rw [turn_zero]
    exact ⟨by linarith,w⟩
  have u : f 0 ∈ Set.Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have q : (fun t => height A e (turnAt e i t Y)) = fun t => 1 - cos (f t) := by
    funext t
    change 1 - realPart _ _ = 1 - cos (classAngle (turnAt e i t Y e * (A e)⁻¹))
    rw [classAngle_cos]
    rfl
  unfold diff
  rw [q]
  simp_rw [sigma_turn]
  exact positive_ray g u.1 u.2 _

theorem sigma_pair (r : geodesic (A e) (Y e) ≤ π) :
    height A e Y ≤ pairAt e (sigma A) (height A e) Y := by
  have z : 0 ≤ realPart (A e) (Y e) := by
    rw [real_cos]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [(geodesic_bounds (A e) (Y e)).1,pi_pos],
      by linarith⟩
  have w : realPart (A e) (Y e) ≤ 1 := by rw [real_cos]; exact cos_le_one _
  have h : height A e Y ≤ 4 * pairAt e (height A e) (height A e) Y := by
    rw [height_pair,height]
    nlinarith [mul_nonneg z (sub_nonneg.mpr w)]
  refine h.trans ?_
  rw [pairAt,pairAt,mul_sum]
  exact sum_le_sum fun i _ => by rw [← sq]; exact sigma_coordinate A e Y i z

end Barrier

end KSVacuum.Physical.PW.Micro
