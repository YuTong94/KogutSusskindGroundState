import KSVacuum.NeumannCauchy

/-!
# Comparing volume and Gibbs integrals uniformly along an interpolation
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable [Fintype I]

namespace Box
variable (B : Box I)

omit [Fintype I] in
theorem bounded (f : Fn I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B.carrier, |f x| ≤ C := by
  obtain ⟨C, h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := B.carrier) f.continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (Real.norm_eq_abs _).symm.le.trans
    ((h x hx).trans (le_max_left _ _))⟩

theorem bounded_all (F : I → Fn I) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ i x, x ∈ B.carrier → |F i x| ≤ C := by
  choose c _ hc using fun i => B.bounded (F i)
  obtain ⟨C, h⟩ := Finite.bddAbove_range c
  exact ⟨max C 0, le_max_right _ _, fun i x hx =>
    (hc i x hx).trans ((h (mem_range_self i)).trans (le_max_left _ _))⟩

variable {B} {U : Fn I} {C : ℝ}

theorem volume_le (h : ∀ x ∈ B.carrier, |U x| ≤ C) (f : Fn I) :
    B.J (f^2) ≤ exp C * B.W U (f^2) := by
  rw [W_apply, ← smul_eq_mul (exp C), ← map_smul]
  refine B.mono fun x hx => ?_
  simp only [smul_apply, smul_eq_mul, mul_apply, pow_apply, boltz_apply, ← mul_assoc, ← exp_add]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_exp (by linarith [(abs_le.mp (h x hx)).2]))

theorem gibbs_le (h : ∀ x ∈ B.carrier, |U x| ≤ C) (f : Fn I) :
    B.W U (f^2) ≤ exp C * B.J (f^2) := by
  rw [W_apply, ← smul_eq_mul (exp C), ← map_smul]
  apply B.mono
  intro x hx
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((neg_le_abs _).trans (h x hx))) (sq_nonneg _)

theorem partition_pos (B : Box I) (U : Fn I) : 0 < B.W U 1 := by
  obtain ⟨C, _, h⟩ := B.bounded U
  have e := volume_le h 1
  rw [one_pow] at e
  exact pos_of_mul_pos_right (B.mass_pos.trans_le e) (exp_pos C).le

omit [Fintype I] in
theorem scaled_bound (h : ∀ x ∈ B.carrier, |U x| ≤ C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ x ∈ B.carrier, |(t • U) x| ≤ C := by
  intro x hx
  rw [smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (h x hx)

end Box

variable [DecidableEq I] {B : Box I} {P : Potential I}

theorem Test.constant (v : Test B) (P : Potential I) (a : ℝ) :
    B.W P.U (v.D P ^ 2) ≤ B.W P.U ((v.D P + a • 1)^2) := by
  have k : (v.D P + a • 1)^2 = v.D P ^ 2 + (2*a) • (v.D P) + (a • (1 : Fn I))^2 := by
    ext x
    simp
    ring
  rw [k, map_add, map_add, map_smul, v.mean_D, smul_zero, add_zero]
  exact le_add_of_nonneg_right (B.wsq _ _)

theorem scale_curved {c t : ℝ} (h : Curved B P 1 c) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Curved B (P.scaled t) 1 0 := by
  intro x hx y
  have e := mul_nonneg ht ((mul_nonneg hc
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (h x hx y))
  rw [zero_mul]
  refine e.trans_eq ?_
  simp only [Cube.Matrix.act, Potential.hess, Potential.scaled, smul_apply, smul_eq_mul,
    mul_sum, Pi.one_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end KSVacuum.Neumann
