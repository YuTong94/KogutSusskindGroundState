import KSVacuum.NeumannDrift
import KSVacuum.NeumannApprox

/-!
# Uniform graph bound along the path from the Laplacian to the full potential
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

variable {B : Box I} {P : Potential I} {c : ℝ}

theorem Test.diagonal (v : Test B) (hc : 0 ≤ c) (h : Curved B P 1 c) :
    (∑ i, B.W P.U (v.h i i ^ 2)) ≤ B.W P.U (v.D P ^ 2) := by
  apply le_trans _ (v.bochner_unweighted h)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc (sum_nonneg fun _ _ => B.wsq _ _))
  exact sum_le_sum fun i _ => single_le_sum (f := fun j => B.W P.U (v.h i j ^ 2))
    (fun _ _ => B.wsq _ _) (mem_univ i)

theorem Test.volume_diagonal (v : Test B) (a C : ℝ) (h : Curved B P 1 0)
    (hu : ∀ x ∈ B.carrier, |P.U x| ≤ C) :
    (∑ i, B.J (v.h i i ^ 2)) ≤ exp C * (exp C * B.J ((v.D P + a • 1)^2)) := by
  calc
    _ ≤ exp C * ∑ i, B.W P.U (v.h i i ^ 2) := by
      rw [mul_sum]
      exact sum_le_sum fun _ _ => Box.volume_le hu _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((v.diagonal le_rfl h).trans (v.constant P a)).trans (Box.gibbs_le hu _)) (exp_pos _).le

/-- The constant may depend on the whole finite box and the potential.
It is independent of the deformation parameter and the test. -/
theorem graph_bound (hc : 0 ≤ c) (h : Curved B P 1 c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (v : Test B) (a : ℝ),
      B.J (v.drift P ^ 2) ≤ L * B.J ((v.D (P.scaled t) + a • 1)^2) := by
  obtain ⟨R, _, hr⟩ := B.bounded_all coord
  obtain ⟨K, hk, hA⟩ := B.bounded (∑ i, P.A i ^ 2)
  obtain ⟨C, _, hu⟩ := B.bounded P.U
  refine ⟨K * (4 * R^2 * (exp C * exp C)), by positivity, ?_⟩
  intro t ht v a
  have e := v.volume_diagonal a C (scale_curved h hc ht.1) (Box.scaled_bound hu ht)
  apply (v.drift_estimate P hA).trans
  rw [mul_assoc K, mul_assoc (4 * R^2), mul_assoc (exp C)]
  exact mul_le_mul_of_nonneg_left ((v.gradient hr).trans
    (mul_le_mul_of_nonneg_left e (by positivity))) hk

theorem small_step {t s L : ℝ} (a : Approx B (P.scaled t))
    (h : ∀ (v : Test B) (b : ℝ),
      B.J (v.drift P ^ 2) ≤ L * B.J ((v.D (P.scaled t) + b • 1)^2))
    (hs : (s-t)^2 * L ≤ 1/32) : Approx B (P.scaled s) := by
  refine advance a fun v b => ?_
  rw [v.increment, smul_sq]
  apply (mul_le_mul_of_nonneg_left (h v b) (sq_nonneg _)).trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs (B.sq _)).trans_eq (by ring)

theorem full_range (hc : 0 ≤ c) (h : Curved B P 1 c) : Approx B P := by
  obtain ⟨L, hL, e⟩ := graph_bound hc h
  obtain ⟨n, hn⟩ := exists_nat_gt (32*L+1)
  have hn' : 0 < (n:ℝ) := by linarith
  have k : (1/(n:ℝ))^2 * L ≤ 1/32 := by
    field_simp
    nlinarith
  have r (j : ℕ) (hj : j ≤ n) : Approx B (P.scaled ((j:ℝ)/n)) := by
    induction j with
    | zero => simpa using base B P
    | succ j ih =>
      have q := Nat.le_of_succ_le hj
      refine small_step (ih q) (e _ ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast q)⟩) ?_
      rw [← sub_div, Nat.cast_succ, add_sub_cancel_left]
      exact k
  have u := r n le_rfl
  have one : P.scaled 1 = P := by cases P; simp [Potential.scaled]
  rwa [div_self hn'.ne', one] at u

theorem weighted_range (hc : 0 ≤ c) (h : Curved B P 1 c) (f : Fn I) {ε : ℝ} (he : 0 < ε) :
    ∃ (v : Test B) (a : ℝ), B.W P.U ((f - (v.D P + a • 1))^2) < ε := by
  obtain ⟨C, _, hu⟩ := B.bounded P.U
  obtain ⟨v, a, r⟩ := full_range hc h f (ε / exp C) (by positivity)
  exact ⟨v, a, (Box.gibbs_le hu _).trans_lt ((lt_div_iff₀' (exp_pos _)).mp r)⟩

end KSVacuum.Neumann
