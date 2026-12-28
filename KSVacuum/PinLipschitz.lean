import KSVacuum.RadialBound
import KSVacuum.PeriodError

/-!
# Global bounds in the maximum link norm

Inputs and intermediates can be in the closed quaternion ball. The
explicit estimate also applies after the first failed curvature test.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum

structure Near (U V : Links) (ε : ℝ) : Prop where
  left : Ball U
  right : Ball V
  diff : ∀ v i, ‖U v i - V v i‖ ≤ ε

theorem connector_ball {U : Links} (hu : Ball U) (v s : Site) : ‖connector U v s‖ ≤ 1 := by
  rw [connector, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (line_ball hu _ _ _)).trans (line_ball hu _ _ _)

theorem cost_diff {a b : ℍ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |‖a-1‖^2 - ‖b-1‖^2| ≤ 4 * ‖a-b‖ := by
  have he := abs_norm_sub_norm_le (a-1) (b-1)
  rw [sub_sub_sub_cancel_right] at he
  have hm : ‖a-1‖ + ‖b-1‖ ≤ 4 := by
    linarith [norm_sub_le a 1, norm_sub_le b 1, norm_one (α := ℍ)]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hm he (abs_nonneg _) (by norm_num)

theorem Plan.Large.twenty {N M : ℕ} {r : Plan N M} (hr : r.Large) (hn : 0 < N) :
    (20:ℝ)^r.depth ≤ N := by
  suffices (20:ℕ)^r.depth ≤ N by exact_mod_cast this
  induction r with
  | done => rw [Plan.depth, pow_zero]; exact hn
  | @step N K M s tail ih =>
    rw [Plan.Large] at hr
    rw [Plan.depth, pow_succ]
    exact (Nat.mul_le_mul (ih hr.2 s.pos) (show 20 ≤ s.pitch by omega)).trans
      (by rw [mul_comm]; exact Nat.div_mul_le_self N K)

namespace Near
variable {U V : Links} {ε : ℝ} (h : Near U V ε)
include h

theorem nonneg : 0 ≤ ε := (norm_nonneg _).trans (h.diff 0 .x)

theorem line_diff (v : Site) (i : Axis) (a : ℤ) :
    ‖line U v i a - line V v i a‖ ≤ a.natAbs * ε := by
  unfold line
  split
  · rw [show a.natAbs = a.toNat by omega]
    exact segment_compare h.left h.right h.diff _ _ _
  · rw [← star_sub, Quaternion.norm_star, show a.natAbs = (-a).toNat by omega]
    exact segment_compare h.left h.right h.diff _ _ _

theorem connector_diff (v s : Site) :
    ‖connector U v s - connector V v s‖ ≤ (s.1.natAbs + (s.2.natAbs:ℝ)) * ε := by
  rw [connector, connector, add_mul, add_comm]
  exact (norm_chain (line_ball h.left _ _ _) (line_ball h.right _ _ _)).trans
    (add_le_add (h.line_diff _ _ _) (h.line_diff _ _ _))

theorem detour_diff {N M : ℕ} (s : Grid N M) (v : Site) (i : Axis) (t : Sample s.pitch) :
    ‖detour U (s.anchor v) i (s.span v i) (offset t) -
      detour V (s.anchor v) i (s.span v i) (offset t)‖ ≤ 5*s.pitch*ε := by
  have e : ‖connector U (s.anchor v) (offset t) *
      line U (s.anchor v + offset t) i (s.span v i)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (connector_ball h.left _ _)).trans
      (line_ball h.left _ _ _)
  rw [detour, detour]
  apply (norm_chain e (by rw [Quaternion.norm_star]; exact connector_ball h.right _ _)).trans
  rw [← star_sub, Quaternion.norm_star]
  apply (add_le_add (h.connector_diff _ _)
    ((norm_chain (connector_ball h.left _ _) (line_ball h.right _ _ _)).trans
      (add_le_add (h.line_diff _ _ _) (h.connector_diff _ _)))).trans
  have k := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (s.detour_length v i t)) h.nonneg
  push_cast at k
  linarith

theorem block {N M : ℕ} (s : Grid N M) :
    Near (s.block Smoothing.profile U) (s.block Smoothing.profile V) (20*s.pitch*ε) := by
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  refine ⟨s.block_ball _ h.left, s.block_ball _ h.right, ?_⟩
  intro v i
  apply (Smoothing.normalize_lip _ _ _ _).trans
  rw [Grid.mean, Grid.mean, ← avg_sub]
  apply (mul_le_mul_of_nonneg_left (norm_avg_le _ _ (h.detour_diff s v i))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  ring

theorem reduce {N M : ℕ} (r : Plan N M) :
    Near (r.reduce Smoothing.profile U) (r.reduce Smoothing.profile V)
      (20^r.depth * r.ratios * ε) := by
  induction r generalizing U V ε with
  | done => simpa [Plan.reduce,Plan.depth,Plan.ratios] using h
  | step s tail ih =>
    rw [Plan.depth, Plan.ratios, Nat.cast_mul, pow_succ,
      show (20:ℝ)^tail.depth * 20 * (s.pitch * (tail.ratios:ℝ)) * ε =
      20^tail.depth * tail.ratios * (20*s.pitch*ε) by ring]
    exact ih (h.block s)

theorem period {N M : ℕ} (r : Plan N M) (i : Axis) :
    ‖r.period Smoothing.profile U i - r.period Smoothing.profile V i‖ ≤
      (20:ℝ)^r.depth * N * ε := by
  have e := h.reduce r
  apply (segment_compare e.left e.right e.diff 0 i M).trans
  have k : (r.ratios:ℝ) * M ≤ N := by exact_mod_cast r.ratios_le
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k h.nonneg)
    (show 0 ≤ (20:ℝ)^r.depth by positivity)]

theorem pin {N M : ℕ} (r : Plan N M) :
    |r.pin Smoothing.profile U - r.pin Smoothing.profile V| ≤
      16 * 20^r.depth * N * ε := by
  have e (i : Axis) := (cost_diff (r.period_ball Smoothing.profile h.left i)
    (r.period_ball Smoothing.profile h.right i)).trans
    (mul_le_mul_of_nonneg_left (h.period r i) (by norm_num))
  rw [abs_le, Plan.pin, Plan.pin]
  constructor <;> linarith [(abs_le.mp (e .x)).1, (abs_le.mp (e .x)).2,
    (abs_le.mp (e .y)).1, (abs_le.mp (e .y)).2]

theorem pin_large {N M : ℕ} {r : Plan N M} (hn : 0 < N) (hr : r.Large) :
    |r.pin Smoothing.profile U - r.pin Smoothing.profile V| ≤ 16 * (N:ℝ)^2 * ε := by
  have hp := hr.twenty hn
  apply (h.pin r).trans
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity))
    h.nonneg

theorem pin_all (m : ℕ) (hm : 1 < m) (N : ℕ) (hn : 0 < N) :
    |pinN m hm N Smoothing.profile U - pinN m hm N Smoothing.profile V| ≤ 512 * (N:ℝ)^6 * ε := by
  let r := (Plan.manuscript m hm N).2
  have e : (20:ℝ)^r.depth ≤ 32*(N:ℝ)^5 := by
    suffices (20:ℕ)^r.depth ≤ 32*N^5 by exact_mod_cast this
    calc
      _ ≤ 32^(Nat.log 2 N + 1) := (Nat.pow_le_pow_left (by decide : 20 ≤ 32) _).trans
        (Nat.pow_le_pow_right (by decide) (Plan.manuscript_depth m hm N))
      _ = 32*(2^Nat.log 2 N)^5 := by
        rw [pow_succ, mul_comm, ← pow_mul, mul_comm _ 5, pow_mul]
        rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hn.ne') _)
  apply (h.pin r).trans
  linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg (Nat.cast_nonneg N) h.nonneg)]

end Near
end KSVacuum
