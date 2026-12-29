import KSVacuum.EllipticSegmentPower

/-!
# Zero excess identifies the entire child action on every set of sites
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {P D : Slice N} {s : ℝ} {Z : Finset (Site N)}
namespace Segment
variable (B : Segment k r c Q U)

variable (A : Trial r c P D) (v : Nodes N)

theorem zero_ae (hc : 0 < c) (z : B.excess A v = 0) :
    ∀ᵐ t : ℝ, t ∈ Set.uIcc (0:ℝ) 1 →
      Vanishes (B.change A t) ∧ magneticCurl r N (B.gap A v t) = 0 := by
  let u := freePower r c (B.gap A v) (B.change A)
  have h : ∫ t in (0:ℝ)..1, u t = 0 := (mul_eq_zero.mp z).resolve_left (by norm_num)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  have b : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)] u :=
    Eventually.of_forall fun t => by
      change 0 ≤ freePower r c (B.gap A v) (B.change A) t
      unfold freePower actionPower
      positivity
  have f := (integral_eq_zero_iff_of_nonneg_ae b (B.integrable_gap A v hc).1).mp h
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at f
  have g := (ae_restrict_iff' measurableSet_Icc).mp f
  filter_upwards [g] with t ht a
  rw [Set.uIcc_of_le zero_le_one] at a
  obtain ⟨x,y,w⟩ := Trial.action_zero hc (ht a)
  exact ⟨⟨x,y⟩,w⟩

theorem local_eq (hc : 0 < c) (z : B.excess A v = 0) (Z : Finset (Site N)) :
    A.localValue Z = B.portion Z := by
  rw [Trial.localValue,portion]
  refine congrArg ((1/2:ℝ) * ·) ?_
  apply intervalIntegral.integral_congr_ae
  filter_upwards [B.zero_ae A v hc z] with t e ht
  obtain ⟨⟨x,y⟩,m⟩ := e (Set.uIoc_subset_uIcc ht)
  rw [Trial.powerOn,B.electric,B.electric,B.magnetic_eq A v,x,y,m,zero_add,zero_add,zero_add,
    B.power_eq]

theorem gap_constant (hc : 0 < c) (z : B.excess A v = 0) (hi : i ≠ 2)
    (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    component i N (B.gap A v t) = component i N (B.gap A v 0) := by
  have a : AlmostDeriv (fun s => component i N (B.gap A v s)) 0 := by
    filter_upwards [B.zero_ae A v hc z,B.gap_deriv A v] with s hs ds u
    have h := apply_deriv (component i N) (ds u)
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rw [(hs u).1.1] at h
      exact h
    rw [(hs u).1.2] at h
    exact h
  obtain ⟨C,l⟩ := (absolute_component i (B.gap_ac A v)).const_of_ae_hasDerivAt_zero a
  exact (l t ht).trans (l 0 (by simp)).symm

end Segment

end KSVacuum.Uneven.Slab.Elliptic
