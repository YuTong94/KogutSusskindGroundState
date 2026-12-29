import KSVacuum.MicroBarrierBracket
import KSVacuum.MicroBarrierInitial
import KSVacuum.MicroBarrierSupport

/-!
# The clipped product and the supporting test along a single edge
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type}

def clip (A : LinkField I) (a c R : ℝ) (e : I) (Y : LinkField I) :=
  max 0 (factor A a c R e Y)

def mask (A : LinkField I) (a c R : ℝ) (S : Finset I) (Y : LinkField I) :=
  ∏ e ∈ S, clip A a c R e Y

theorem clip_continuous (A : LinkField I) (a c R : ℝ) (e : I) :
    Continuous (clip A a c R e) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul
    ((continuous_const.sub ((realPart_continuous (A e)).comp (continuous_apply e))).sub
      continuous_const)).rexp)

theorem mask_continuous (A : LinkField I) (a c R : ℝ) (S : Finset I) :
    Continuous (mask A a c R S) :=
  continuous_finsetProd _ fun e _ => clip_continuous A a c R e

theorem mask_nonneg (A : LinkField I) (a c R : ℝ) (S : Finset I) (Y : LinkField I) :
    0 ≤ mask A a c R S Y := prod_nonneg fun _ _ => le_max_left _ _

theorem mask_le_one (A : LinkField I) (a c R : ℝ) (S : Finset I) (Y : LinkField I) :
    mask A a c R S Y ≤ 1 :=
  prod_le_one₀ (fun _ _ => le_max_left _ _)
    (fun _ _ => max_le zero_le_one (window_le_one ..))

theorem mask_ignores (A : LinkField I) (a c R : ℝ) (S : Finset I) (e : I) :
    Ignores e (mask A a c R (S.erase e)) := by
  intro X q
  unfold mask
  apply prod_congr rfl
  intro j hj
  rw [clip,clip,factor,factor,height,height,plug_other (mem_erase.mp hj).1]

variable [Fintype I] {A Y : LinkField I} {a c R : ℝ}

theorem mask_erase (A : LinkField I) (a c R : ℝ) (e : I) (Y : LinkField I) :
    mask A a c R univ Y = clip A a c R e Y * mask A a c R (univ.erase e) Y :=
  (mul_prod_erase _ _ (mem_univ e)).symm

variable (ha : 0 < a) (hc : 0 < c)
include ha hc

omit [Fintype I] in
theorem clip_eq (u : R ≤ π) (e : I) (z : geodesic (A e) (Y e) < R) :
    clip A a c R e Y = factor A a c R e Y :=
  max_eq_right (window_pos ha hc (height_lt A e Y u z)).le

theorem mask_outside (hr : 0 < R) (h : Y ∉ balls A R) :
    mask A a c R univ Y = 0 := by
  rw [balls_iff] at h
  push Not at h
  obtain ⟨e,he⟩ := h
  rw [mask_erase A a c R e,clip,factor,max_eq_left
    (window_outside ha hc (height_ge A e Y hr.le he)),zero_mul]

theorem mask_inside (u : R ≤ π) (small : leakage a c (radial R) ≤ 1/2)
    (e : ∀ i, geodesic (A i) (Y i) ≤ R/64) :
    (1-leakage a c (radial R))^Fintype.card I ≤ mask A a c R univ Y := by
  rw [← card_univ,← prod_const]
  apply prod_le_prod₀ (fun _ _ => by linarith only [small])
  intro i _
  refine le_max_of_le_right (window_inside ha hc ?_)
  rw [height_eq]
  exact radial_half (geodesic_bounds _ _).1 u (e i)

end Barrier

end KSVacuum.Physical.PW.Micro
