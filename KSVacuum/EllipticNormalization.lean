import KSVacuum.EllipticRing
import KSVacuum.TemporalDiagonal

/-!
# Exact normalization for the effective matrix on a time circle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T] (i : Link m)

theorem sampled_feasible (d : Fin T) :
    L g f N m (sampled h p' hc e i 0 d).field =
    if d = 0 then pulse i else 0 := by
  have l (τ : ℝ) : L g f N m (harmonicSlice h p' hc e i τ).field = pulse i :=
    feasible h p' (parameters hc e τ) (pulse i)
  rw [sampled_field,coeff_map,funext l]
  by_cases p : d = 0
  · rw [ite_eq_left p,p]
    exact time_zero (NeZero.pos T) 0 (pulse i)
  rw [ite_eq_right p]
  apply (Band.constant 0 (pulse i)).vanish
  have q : d.val ≠ 0 := fun e => p (Fin.ext (by simpa using e))
  unfold timeDistance
  omega

theorem sampled_stationary :
    Stationary k c (sampled h p' hc e i 0 (T := T)) :=
  ⟨sampled_divergence h p' hc e i,fun d _ w => sampled_spatial h p' hc e i d w⟩

theorem sampled_polarization (W : Fin T → Slice N) :
    ringPair k c W (sampled h p' hc e i 0) =
      -(1/2:ℂ) * ∑ d, ⟪L g f N m (W d).field, (columnResponse h p' hc e i 0 d).2.1⟫_ℂ := by
  rw [(sampled_stationary h p' hc e i).polarization hc,neg_mul,← mul_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  dsimp only [sampled,responseSlice,physicalForce]
  rw [LinearMap.neg_apply,inner_neg_right,adjoint_inner_right]

theorem normalized_entry (j : Link m) (s : Fin T) :
    ringPair k c (fun d => sampled h p' hc e j 0 (d-s)) (sampled h p' hc e i 0) =
      (1/2:ℂ) * effectiveEntry h p' hc e i j 0 s := by
  rw [sampled_polarization,entry_formula]
  rw [sum_eq_single s]
  · rw [sampled_feasible,sub_self,ite_eq_left rfl,pulse_inner,neg_mul,mul_neg]
  · intro b _ w
    rw [sampled_feasible,ite_eq_right (sub_ne_zero.mpr w),inner_zero_left]
  simp

/-- The normalization at one time frequency uses the conjugate test field first. -/
def energyPair (h : g.Regular m N) (p' : f.Regular m N) (a : Parameters D c t B)
    (test input : Fields m) := (1/2:ℂ) * minimumPair h p' a input test

theorem energy_multiplier (test input : Fields m) :
    energyPair h p' a test input =
      -(1/2:ℂ) * ⟪test,(solve h p' a (0,input,0)).2.1⟫_ℂ := by
  rw [energyPair,minimum_multiplier,neg_mul,mul_neg]

theorem energy_coefficient (j : Link m) (s : Fin T) :
    coefficient 0 s (fun τ => energyPair h p' (parameters hc e τ) (pulse j) (pulse i)) =
    ringPair k c (fun d => sampled h p' hc e j 0 (d-s)) (sampled h p' hc e i 0) := by
  rw [normalized_entry]
  exact coeff_smul (1/2:ℂ) s (fun τ =>
    minimumPair h p' (parameters hc e τ) (pulse i) (pulse j))

end KSVacuum.Uneven.Slab.Elliptic
