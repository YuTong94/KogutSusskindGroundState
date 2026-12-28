import KSVacuum.LemmaTwo

/-!
# Comparing blocked windings with microscopic periods

For pitches at least 36 the single-step curvature estimate is at most
d³δ. A geometric slack in N⁴ absorbs the accumulated errors. A failed
normalization test already makes the bound trivial by the diameter.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum

theorem segment_join (U : Links) (v : Site) (i : Axis) (n k : ℕ) :
    segment U v i n * segment U (move v i n) i k = segment U v i (n+k) := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [Nat.add_succ n k, segment.eq_2 U (move v i n), ← mul_assoc, ih, segment.eq_2 U v,
      move_move, Nat.cast_add]

theorem segment_compare {U V : Links} (hu : Ball U) (hv : Ball V) {a : ℝ}
    (h : ∀ v i, ‖U v i - V v i‖ ≤ a) (v : Site) (i : Axis) (n : ℕ) :
    ‖segment U v i n - segment V v i n‖ ≤ n * a := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment, segment, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (norm_chain (segment_ball hu _ _ _) (hv _ _)).trans (add_le_add (h _ _) ih)

namespace Grid
variable {N K : ℕ} (s : Grid N K)

theorem straight_segment (U : Links) (v : Site) (i : Axis) (n : ℕ) :
    segment (s.straight U) v i n = segment U (s.anchor v) i (s.distance v i n).toNat := by
  induction n with
  | zero => simp [segment, distance]
  | succ n ih =>
    rw [segment, ih, s.straight_eq, s.distance_succ, Int.toNat_add (s.distance_nonneg _ _ _)
      (s.span_pos _ _).le, ← segment_join, Int.toNat_of_nonneg (s.distance_nonneg _ _ _),
      s.distance_anchor]
    rfl

theorem straight_winding (U : Links) (i : Axis) :
    winding (s.straight U) K i = winding U N i := by
  rw [winding, s.straight_segment, s.distance_period, Int.toNat_natCast, s.anchor_zero, winding]

theorem winding_error (p : Profile) {U : Links} (hu : Unitary U) {δ : ℝ} (hc : Curvature U δ)
    (hs : s.Regular δ) (i : Axis) :
    ‖winding (s.block p U) K i - winding U N i‖ ≤ K * (8 * (s.pitch : ℝ)^2 * δ) := by
  rw [← s.straight_winding U i]
  have hb : Ball (s.straight U) := fun _ _ => (line_unitary hu _ _ _).le
  have e := segment_compare (s.block_ball p hu.ball) hb (s.block_close hu hc hs p) 0 i K
  unfold radiusError at e
  exact e.trans_eq (by ring)

end Grid

namespace Plan

def Large {N M : ℕ} (r : Plan N M) : Prop :=
  match r with
  | .done => True
  | .step s tail => 36 ≤ s.pitch ∧ tail.Large

theorem regular_large (m : ℕ) (hm : 1 < m) (h : 36 ≤ m) (j : ℕ) : (regular m hm j).Large := by
  induction j with
  | zero => trivial
  | succ j ih =>
    rw [regular, Large, Grid.pitch, pow_succ m j, ← mul_assoc,
      Nat.mul_div_cancel_left _ (by positivity)]
    exact ⟨h, ih⟩

theorem manuscript_large (m : ℕ) (hm : 1 < m) (h : 36 ≤ m) (N : ℕ) :
    (manuscript m hm N).2.Large := by
  let f : (Σ M, Plan N M) → Prop := fun u => u.2.Large
  change f (manuscript m hm N)
  unfold manuscript
  split
  · rename_i he
    exact ⟨h.trans (first_pitch m hm he).1, regular_large m hm h _⟩
  · trivial

private theorem slack {K d N : ℝ} (hk : 1 ≤ K) (hd : 36 ≤ d) (h : K*d ≤ N) :
    K^4 * (36*d^2) + K*(8*d^2) ≤ N^4 := by
  have hk' := pow_le_pow_right₀ hk (show 1 ≤ 4 by decide)
  rw [pow_one] at hk'
  have hp : 0 ≤ K := by linarith
  have hd' : 0 ≤ d := by linarith
  calc
    _ ≤ K^4 * (36*d^2) + K^4 * (8*d^2) := by gcongr
    _ = K^4 * 44 * d^2 := by ring
    _ ≤ K^4 * d^2 * d^2 := by gcongr; nlinarith
    _ = (K*d)^4 := by ring
    _ ≤ _ := by gcongr

theorem period_error {N M : ℕ} {r : Plan N M} (hr : r.Large) (p : Profile)
    {U : Links} (hu : Unitary U) {δ : ℝ} (hc : Curvature U δ) (i : Axis) :
    ‖r.period p U i - winding U N i‖ ≤ (N : ℝ)^4 * δ := by
  have hδ := hc.nonneg
  induction r generalizing U δ with
  | done =>
    rw [period, reduce, sub_self, norm_zero]
    positivity
  | @step N K M s tail ih =>
    rw [Large] at hr
    have hk : (1:ℝ) ≤ K := by exact_mod_cast s.pos
    have hd : (36:ℝ) ≤ s.pitch := by exact_mod_cast hr.1
    have hkn : (K:ℝ)*s.pitch ≤ N := by
      exact_mod_cast (show K*s.pitch ≤ N by rw [mul_comm]; exact Nat.div_mul_le_self N K)
    have hsl := mul_le_mul_of_nonneg_right (slack hk hd hkn) hδ
    change ‖tail.period p (s.block p U) i - winding U N i‖ ≤ _
    by_cases hs : s.Regular δ
    · have hcurv := s.block_curvature hu hc hs p
      have e := ih hr.2 (s.block_regular_unitary hu hc hs p) hcurv hcurv.nonneg
      have f := s.winding_error p hu hc hs i
      apply (norm_sub_le_norm_sub_add_norm_sub _ (winding (s.block p U) K i) _).trans
      exact (add_le_add e f).trans (by linarith)
    · have e := tail.period_ball p (s.block_ball p hu.ball) i
      have f : ‖winding U N i‖ = 1 := segment_unitary hu _ _ _
      have h1 : (1:ℝ) ≤ (K:ℝ)^4 := one_le_pow₀ hk
      unfold Grid.Regular Grid.radiusError at hs
      apply (norm_sub_le _ _).trans
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 36*(s.pitch:ℝ)^2*δ by positivity)
      have h3 : 0 ≤ (K:ℝ)*(8*s.pitch^2)*δ := by positivity
      linarith

end Plan
end KSVacuum
