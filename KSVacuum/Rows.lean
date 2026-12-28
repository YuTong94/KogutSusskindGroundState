import KSVacuum.Linear

/-!
# Straight winding rows in the linearization

The same offset couples consecutive terms in the linear average. Their
connectors cancel exactly, and all longitudinal offsets drop out.
-/

noncomputable section
namespace KSVacuum
open Axis

def Axis.other : Axis → Axis
  | x => y
  | y => x

def transverse (i : Axis) (a : ℤ) := move 0 i.other a

namespace Grid
variable {N K : ℕ} (s : Grid N K)

theorem knot_mono : Monotone s.knot := by
  intro i j hij
  exact Int.ediv_le_ediv (by exact_mod_cast s.pos)
    (Int.mul_le_mul_of_nonneg_right hij (by omega))

theorem index_move (v : Site) (i : Axis) (a : ℤ) :
    index (move v i a) i = index v i + a := by cases i <;> rfl

def distance (v : Site) (i : Axis) (l : ℕ) :=
  s.knot (index v i + l) - s.knot (index v i)

theorem distance_nonneg (v : Site) (i : Axis) (l : ℕ) :
    0 ≤ s.distance v i l :=
  sub_nonneg.mpr (s.knot_mono (by omega))

theorem distance_succ (v : Site) (i : Axis) (l : ℕ) :
    s.distance v i (l+1) = s.distance v i l + s.span (move v i l) i := by
  simp only [distance, span, index_move, Nat.cast_succ, ← add_assoc]
  abel

theorem distance_anchor (v : Site) (i : Axis) (l : ℕ) :
    move (s.anchor v) i (s.distance v i l) = s.anchor (move v i l) := by
  cases i <;> simp [anchor, move, distance, index]

theorem distance_period (v : Site) (i : Axis) : s.distance v i K = N := by
  rw [distance, knot_period]
  abel

theorem anchor_transverse (i : Axis) (b : ℤ) :
    s.anchor (transverse i b) = transverse i (s.knot b) := by
  cases i <;> simp [transverse, Axis.other, anchor, move]

end Grid

namespace Linear
variable {N K M : ℕ} {E : Type*} [AddCommGroup E]

theorem segment_join (A : Cochain E) (v : Site) (i : Axis) (a b : ℕ) :
    segment A v i a + segment A (move v i a) i b = segment A v i (a+b) := by
  induction b with
  | zero => simp [segment]
  | succ b ih =>
    rw [Nat.add_succ a b, segment.eq_2 A (move v i a), ← add_assoc, ih, segment.eq_2 A v,
      move_move, Nat.cast_add]

theorem line_join (A : Cochain E) (v : Site) (i : Axis) {a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    line A v i a + line A (move v i a) i b = line A v i (a+b) := by
  have h := add_nonneg ha hb
  simp only [line, ha, hb, h, ↓reduceIte, Int.toNat_add ha hb]
  rw [← segment_join, Int.toNat_of_nonneg ha]

theorem detour_join (A : Cochain E) (v : Site) (i : Axis) (t : Site) {a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    detour A v i a t + detour A (move v i a) i b t = detour A v i (a+b) t := by
  unfold detour
  rw [← move_add, move_move, ← line_join _ _ _ ha hb]
  abel

theorem segment_periodic {A : Cochain E} (h : Periodic N A)
    (v : Site) (i j : Axis) (n : ℕ) :
    segment A (move v j N) i n = segment A v i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [segment, segment, ih, move_swap v j i, h]

theorem line_periodic {A : Cochain E} (h : Periodic N A)
    (v : Site) (i j : Axis) (a : ℤ) :
    line A (move v j N) i a = line A v i a := by
  unfold line
  rw [segment_periodic h, move_swap v j i, segment_periodic h]

theorem connector_periodic {A : Cochain E} (h : Periodic N A) (v t : Site) (j : Axis) :
    connector A (move v j N) t = connector A v t := by
  rw [connector, connector, line_periodic h, move_swap v j x, line_periodic h]

theorem detour_periodic {A : Cochain E} (h : Periodic N A)
    (v : Site) (i j : Axis) (a : ℤ) (t : Site) :
    detour A (move v j N) i a t = detour A v i a t := by
  unfold detour
  rw [connector_periodic h, ← move_add, line_periodic h, move_swap v j i, connector_periodic h]

theorem segment_shift_one {A : Cochain E} (h : Periodic N A) (v : Site) (i : Axis) :
    segment A (move v i 1) i N = segment A v i N := by
  have e := segment_join A v i 1 N
  rw [Nat.add_comm, segment.eq_2 A v i N, h] at e
  simp only [segment, Nat.cast_zero, move_zero, zero_add, Nat.cast_one] at e
  exact add_left_cancel (e.trans (add_comm _ _))

theorem segment_shift {A : Cochain E} (h : Periodic N A) (v : Site) (i : Axis) (k : ℤ) :
    segment A (move v i k) i N = segment A v i N := by
  induction k using Int.inductionOn' with
  | b => exact 0
  | zero => rw [move_zero]
  | succ k _ ih => rw [← move_move, segment_shift_one h, ih]
  | pred k _ ih => rw [← segment_shift_one h (move v i (k-1)), move_move, sub_add_cancel, ih]

def row (N : ℕ) (A : Cochain E) (i : Axis) (b : ℤ) := segment A (transverse i b) i N

theorem row_periodic {A : Cochain E} (h : Periodic N A) (i : Axis) :
    Function.Periodic (row N A i) (N : ℤ) := by
  intro b
  rw [row, row, transverse, transverse, ← move_move, segment_periodic h]

theorem detour_period {A : Cochain E} (h : Periodic N A) (v t : Site) (i : Axis) :
    detour A v i N t = segment A (v+t) i N := by
  rw [detour, connector_periodic h, line, ite_eq_left (by omega : 0 ≤ (N : ℤ)),
    Int.toNat_natCast]
  abel

theorem shifted_row {A : Cochain E} (h : Periodic N A) (i : Axis) (b : ℤ)
    (t : Site) :
    segment A (transverse i b + t) i N = row N A i (b + Grid.index t i.other) := by
  have e : transverse i b + t =
      move (transverse i (b + Grid.index t i.other)) i (Grid.index t i) := by
    cases i <;> ext <;> simp [transverse, Axis.other, move, Grid.index]
  rw [e, segment_shift h]
  rfl

variable [Module ℝ E]

theorem block_periodic (s : Grid N K) {A : Cochain E} (h : Periodic N A) :
    Periodic K (block s A) := by
  intro v i
  funext j
  simp only [block, s.span_period, s.anchor_period, detour_periodic h]

theorem segment_block (s : Grid N K) (A : Cochain E) (v : Site) (i : Axis) (l : ℕ) :
    segment (block s A) v i l =
      avg (fun t : Sample s.pitch => detour A (s.anchor v) i (s.distance v i l) (offset t)) := by
  induction l with
  | zero =>
    simp [segment, Grid.distance, detour, line, avg]
  | succ n ih =>
    rw [segment, ih, block, ← avg_add, s.distance_succ]
    congr 1
    funext t
    rw [← detour_join _ _ _ _ (s.distance_nonneg _ _ _) (s.span_pos _ _).le, s.distance_anchor]

theorem avg_transverse {d : ℕ} (hd : 0 < d) (i : Axis) (f : ℤ → E) :
    avg (fun t : Sample d => f (Grid.index (offset t) i.other)) =
      avg (fun t : Draw d => f (shift t)) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hc : (Fintype.card (Draw d) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e (g : Draw d → E) : avg (fun t : Sample d => g t.2) = avg g := by
    rw [avg, avg, Fintype.sum_prod_type]
    change (Fintype.card (Draw d × Draw d) : ℝ)⁻¹ • (∑ _ : Draw d, ∑ y, g y) = _
    rw [Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Fintype.card_prod, Nat.cast_mul,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  cases i with
  | x => exact e (fun t => f (shift t))
  | y =>
    have k := e (fun t => f (shift t))
    unfold avg at k ⊢
    rw [← k]
    exact congrArg ((Fintype.card (Sample d) : ℝ)⁻¹ • ·)
      ((Equiv.prodComm (Draw d) (Draw d)).sum_comp (fun t => f (shift t.2)))

/-- The longitudinal offset vanishes even on an uneven initial grid. -/
theorem row_block (s : Grid N K) {A : Cochain E} (h : Periodic N A)
    (i : Axis) (b : ℤ) :
    row K (block s A) i b =
      avg (fun t : Draw s.pitch => row N A i (s.knot b + shift t)) := by
  rw [row, segment_block]
  simp only [s.distance_period, s.anchor_transverse, detour_period h, shifted_row h]
  exact avg_transverse s.pitch_pos i (fun k => row N A i (s.knot b + k))

end Linear
end KSVacuum
