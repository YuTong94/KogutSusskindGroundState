import KSVacuum.CoverKernelDiagonal

/-!
# Recovering every cover entry from arbitrarily long periodic repetitions
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}

namespace Period
variable [DecidableEq I] {q : Period X I}

/-- Off-diagonal errors cost the period minus the tested displacement. -/
theorem entry_approx (a : Rows G α C A) (s : q.Separated G P)
    (j : q.Compatible A) (x y : X) :
    |q.matrix A (q.project x) (q.project y) - A x y| ≤ exp (-α*(P-G.d x y))*C := by
  rw [← j,Period.row,← (hasSum_ite_eq y (A x y)).tsum_eq,
    ← (q.masked a x (q.project y)).tsum_sub (hasSum_ite_eq y _).summable]
  refine (((a.total x).scale (exp_pos (-α*(P-G.d x y))).le).dominates ?_).2
  intro z
  by_cases e : z = y
  · subst z
    simp [charged]
    positivity
  by_cases f : q.project z = q.project y
  · have d : P - G.d x y ≤ G.d x z := by
      have t := (s y z f e).trans (G.tri y x z)
      rw [G.flip y x] at t
      linarith only [t]
    rw [ite_eq_left f,ite_eq_right e,sub_zero,charged,← mul_assoc,← exp_add]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp
      (by linarith only [mul_le_mul_of_nonneg_left d a.rate]))
  simp [charged,e,f]
  positivity

end Period

variable {J : ℕ → Type} [∀ n, DecidableEq (J n)]
variable (q : ∀ n, Period X (J n)) (s : ∀ n, (q n).Separated G n)
include s

theorem repetition_limit (a : Rows G α C A) (r : 0 < α)
    (j : ∀ n, (q n).Compatible A) (x y : X) :
    Tendsto (fun n => (q n).matrix A ((q n).project x) ((q n).project y)) atTop (𝓝 (A x y)) := by
  have b : Tendsto (fun n : ℕ => exp (-α*((n:ℝ)-G.d x y))*C) atTop (𝓝 0) := by
    have v := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-α)).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr r))).mul_const (exp (α*G.d x y))).mul_const C
    simp only [zero_mul] at v
    refine v.congr (fun n => ?_)
    rw [← exp_natCast_mul,← exp_add]
    ring_nf
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ b
  exact Eventually.of_forall fun n => by
    rw [Real.dist_eq]
    exact Period.entry_approx a (s n) (j n) x y

omit [∀ n, DecidableEq (J n)] in
theorem eventually_injective {T : Type} [Finite T] {f : T → X} (e : Function.Injective f) :
    ∀ᶠ n in atTop, Function.Injective ((q n).project ∘ f) := by
  have m : ∀ᶠ n : ℕ in atTop, ∀ x y : T, G.dist (f x) (f y) < n :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [m] with n h
  intro x y t
  apply e
  by_contra u
  have d := s n (f x) (f y) t.symm (Ne.symm u)
  rw [Grid.d,Nat.cast_le] at d
  exact (not_le.mpr (h x y)) d

end KSVacuum.Hessian.Cover
