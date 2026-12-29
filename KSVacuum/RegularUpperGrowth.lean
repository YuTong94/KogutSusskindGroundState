import KSVacuum.RegularUpperBlock
import KSVacuum.RegularUpperFaces

/-!
# Comparing the spacing and the Wilson energy over a bounded number of steps
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

def jumpFactor (W : Finset (Σ k : ℕ, Window k)) :=
  1 + ∑ w ∈ W, ((w.1 : ℝ) + blockPrice w.1)

theorem jumpFactor_ge (W : Finset (Σ k : ℕ, Window k)) : 1 ≤ jumpFactor W :=
  le_add_of_nonneg_right (sum_nonneg fun w _ =>
    add_nonneg (Nat.cast_nonneg _) (blockPrice_pos w.1).le)

theorem jumpFactor_pos (W : Finset (Σ k : ℕ, Window k)) : 0 < jumpFactor W :=
  zero_lt_one.trans_le (jumpFactor_ge W)

theorem GridMove.jump_bounds (h : GridMove U V) (d : h.windowData ∈ W) :
    (h.k:ℝ) ≤ jumpFactor W ∧ blockPrice h.k ≤ jumpFactor W := by
  have e : (h.k:ℝ) + blockPrice h.k ≤ jumpFactor W :=
    (single_le_sum (f := fun w : Σ k : ℕ, Window k => (w.1:ℝ) + blockPrice w.1)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (blockPrice_pos w.1).le) d).trans
        (le_add_of_nonneg_left zero_le_one)
  exact ⟨(le_add_of_nonneg_right (blockPrice_pos h.k).le).trans e,
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans e⟩

theorem short_growth (f : ∀ i, i ≤ n → ℝ) (m : 1 ≤ R)
    (h : ∀ k, ∀ hk : k < n, f (k+1) hk ≤ R * f k hk.le)
    (q : ∀ k, ∀ hk : k ≤ n, 0 ≤ f k hk) (a : j ≤ i) (b : i ≤ n) (l : i ≤ j+r) :
    f i b ≤ R^r * f j (a.trans b) := by
  induction i generalizing r with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero a
    exact le_mul_of_one_le_left (q _ _) (one_le_pow₀ m)
  | succ i ih =>
    obtain e|e := a.eq_or_lt
    · subst j
      exact le_mul_of_one_le_left (q _ _) (one_le_pow₀ m)
    cases r with
    | zero => omega
    | succ r =>
      rw [pow_succ',mul_assoc]
      exact (h i b).trans (mul_le_mul_of_nonneg_left
        (ih (Nat.le_of_lt_succ e) (Nat.le_of_succ_le b) (r := r) (by omega))
        (zero_le_one.trans m))

namespace GridRun
variable (t : GridRun X Y c B β n) (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0)
  (a : j ≤ i) (b : i ≤ n) (l : i ≤ j + r)

include u a b l

theorem wilson_growth (x : (t.level 0).Links) :
    wilson (t.historyField i b x) ≤ jumpFactor W ^ r *
      wilson (t.historyField j (a.trans b) x) := by
  refine short_growth (fun k hk => wilson (t.historyField k hk x))
    (jumpFactor_ge W) ?_ (fun _ _ => wilson_nonneg _) a b l
  intro k hk
  exact ((t.move k hk).P.block_wilson _).trans
    (mul_le_mul_of_nonneg_right ((t.move k hk).jump_bounds (u k hk)).2 (wilson_nonneg _))

include s p in
theorem spacing_growth : z i ≤ jumpFactor W ^ r * z j := by
  refine short_growth (fun k _ => z k) (jumpFactor_ge W) ?_
    (fun _ hk => (t.positive s p hk).le) a b l
  intro k hk
  rw [s k hk]
  exact mul_le_mul_of_nonneg_right ((t.move k hk).jump_bounds (u k hk)).1 (t.positive s p hk.le).le

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
