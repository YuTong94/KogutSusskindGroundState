import KSVacuum.VarianceSymmetryLimit

/-!
# Interpolating pointwise finite-box comparison with the exterior decay of each tensor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type} {u : Filter I} {j d : ℕ} {α C : ℝ}
  {F : I → Coefficient d} {H : Coefficient d} {G : I → Entries} {A : Entries}

variable {δ E : ℝ} {T : ℕ} {L M : Coefficient d} (v : Energy.Lattice) (q : Slots d)

/-- A comparison is needed only for slots fully inside the window. -/
def EntryClose (A B : Entries) (T : ℕ) (δ E : ℝ) : Prop :=
  ∀ j d, Local.Listed j d → (j,d) ≠ (0,2) →
    ∀ v q, reach v q ≤ T → |A j d v q - B j d v q| ≤ E * exp (-δ*T)

def entryRate (α δ : ℝ) := min α δ / 2

theorem entryRate_pos (p : 0 < α) (b : 0 < δ) : 0 < entryRate α δ :=
  half_pos (lt_min p b)

theorem entry_decay (h : Controlled H α C) :
    |H v q| ≤ C * exp (-α * reach v q) := by
  have t := controlled_finset h v {q}
  rw [sum_singleton] at t
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right t (exp_pos _).le)
  rw [weight,mul_right_comm,← exp_add,← add_mul,add_neg_cancel,zero_mul,exp_zero,one_mul]

theorem entry_rate_bound (p : 0 < α) (a : Controlled L α C) (b : Controlled M α C)
    (near : reach v q ≤ T → |L v q - M v q| ≤ E * exp (-δ*T)) :
    |L v q - M v q| ≤
      max |E| (2*|C|) * exp (-entryRate α δ*T) * exp (-(α/2)*reach v q) := by
  have u : 0 ≤ max |E| (2*|C|) := (abs_nonneg _).trans (le_max_left ..)
  rw [mul_assoc,← exp_add]
  by_cases t : α/2 * reach v q ≤ entryRate α δ * T
  · have t₁ : entryRate α δ ≤ α/2 :=
      div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
    have t₂ : entryRate α δ ≤ δ/2 :=
      div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)
    have hv : reach v q ≤ T := by
      have z := t.trans (mul_le_mul_of_nonneg_right t₁ (Nat.cast_nonneg T))
      exact Nat.cast_le.mp (le_of_mul_le_mul_left z (half_pos p))
    refine (near hv).trans (mul_le_mul ((le_abs_self E).trans (le_max_left ..))
      (exp_le_exp.mpr ?_) (exp_pos _).le u)
    linarith only [t,mul_le_mul_of_nonneg_right t₂ (Nat.cast_nonneg T)]
  refine (abs_sub _ _).trans ((add_le_add (entry_decay v q a) (entry_decay v q b)).trans ?_)
  rw [← add_mul,← two_mul]
  refine mul_le_mul ((mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_max_right ..)) (exp_le_exp.mpr ?_) (exp_pos _).le u
  linarith only [lt_of_not_ge t]

end KSVacuum.Haar.Forest.Rect.Mesh
