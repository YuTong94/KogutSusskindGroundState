import KSVacuum.Transport

/-!
# The initial uneven subdivision and the subsequent uniform grids

All anchors live on the cover. A plan is indexed by its input and output
periods so that incompatible successive steps cannot be composed.
-/

namespace KSVacuum

structure Grid (N K : ℕ) : Prop where
  pos : 0 < K
  le : K ≤ N

namespace Grid
variable {N K : ℕ}

def pitch (_ : Grid N K) := N / K

theorem pitch_pos (s : Grid N K) : 0 < s.pitch := by
  exact Nat.div_pos s.le s.pos

def knot (_ : Grid N K) (i : ℤ) : ℤ := i * N / K

@[simp] theorem knot_zero (s : Grid N K) : s.knot 0 = 0 := by simp [knot]

theorem knot_period (s : Grid N K) (i : ℤ) : s.knot (i+K) = s.knot i + N := by
  have hk : (K : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
  rw [knot, add_mul, mul_comm (K : ℤ), Int.add_mul_ediv_right _ _ hk, knot]

/-- The two possible lengths hold for negative as well as positive indices. -/
theorem knot_step (s : Grid N K) (i : ℤ) :
    s.knot (i+1) - s.knot i = s.pitch ∨
    s.knot (i+1) - s.knot i = (s.pitch : ℤ) + 1 := by
  have hk : (0 : ℤ) < K := by exact_mod_cast s.pos
  simp only [pitch, knot, add_mul, one_mul, Int.natCast_ediv]
  set A := i * (N : ℤ)
  have lo : A / K + (N : ℤ) / K ≤ (A + N) / K := by
    rw [Int.le_ediv_iff_mul_le hk, add_mul]
    exact add_le_add (Int.ediv_mul_le A hk.ne') (Int.ediv_mul_le _ hk.ne')
  have hi : (A + N) / K < A / K + (N : ℤ) / K + 2 := by
    rw [Int.ediv_lt_iff_lt_mul hk]
    linarith only [Int.lt_ediv_add_one_mul_self A hk, Int.lt_ediv_add_one_mul_self (N : ℤ) hk]
  omega

def anchor (s : Grid N K) (v : Site) : Site := (s.knot v.1, s.knot v.2)

def index (v : Site) : Axis → ℤ
  | .x => v.1
  | .y => v.2

def span (s : Grid N K) (v : Site) (i : Axis) :=
  s.knot (index v i + 1) - s.knot (index v i)

theorem span_pos (s : Grid N K) (v : Site) (i : Axis) : 0 < s.span v i := by
  have h := s.knot_step (index v i)
  have := s.pitch_pos
  unfold span
  omega

@[simp] theorem anchor_zero (s : Grid N K) : s.anchor 0 = 0 := by
  ext <;> simp [anchor]

theorem anchor_step (s : Grid N K) (v : Site) (i : Axis) :
    move (s.anchor v) i (s.span v i) = s.anchor (move v i 1) := by
  cases i <;> simp [span, anchor, index, move]

theorem anchor_period (s : Grid N K) (v : Site) (i : Axis) :
    s.anchor (move v i K) = move (s.anchor v) i N := by
  cases i <;> simp [anchor, move, knot_period]

theorem span_period (s : Grid N K) (v : Site) (i j : Axis) :
    s.span (move v i K) j = s.span v j := by
  cases i <;> cases j <;> simp [span, index, move, add_right_comm _ (K : ℤ) 1, knot_period]

theorem uniform (s : Grid N K) {d : ℕ} (h : N = K*d) (i : ℤ) :
    s.knot i = i*d := by
  have hk : (K : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
  rw [knot, h, Nat.cast_mul, mul_comm (K : ℤ), ← mul_assoc, Int.mul_ediv_cancel _ hk]

theorem uniform_span (s : Grid N K) {d : ℕ} (h : N = K*d) (v : Site) (i : Axis) :
    s.span v i = d := by
  rw [span, s.uniform h, s.uniform h, add_mul, one_mul, add_sub_cancel_left]

end Grid

inductive Plan : ℕ → ℕ → Type where
  | done {N : ℕ} : Plan N N
  | step {N K M : ℕ} (grid : Grid N K) (tail : Plan K M) : Plan N M

namespace Plan

def depth {N M : ℕ} : Plan N M → ℕ
  | .done => 0
  | .step _ tail => tail.depth + 1

def ratios {N M : ℕ} : Plan N M → ℕ
  | .done => 1
  | .step s tail => s.pitch * tail.ratios

theorem ratios_le {N M : ℕ} (p : Plan N M) : p.ratios * M ≤ N := by
  induction p with
  | done => simp [ratios]
  | @step N K M s tail ih =>
    rw [ratios, mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.div_mul_le_self N K)


def regular (m : ℕ) (hm : 1 < m) : (j : ℕ) → Plan (32 * m^j) 32
  | 0 => by simpa using (done : Plan 32 32)
  | j+1 =>
    step (K := 32 * m^j)
      ⟨by positivity, by
        rw [pow_succ, ← mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩ (regular m hm j)

theorem regular_depth (m : ℕ) (hm : 1 < m) (j : ℕ) : (regular m hm j).depth = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [regular, depth, ih]

def levels (m N : ℕ) := Nat.log m (N / (32 * m))

theorem first_size (m : ℕ) {N : ℕ} (hm : 1 < m) (h : 32 * m ≤ N) :
    m * (32 * m ^ levels m N) ≤ N ∧ N < m^2 * (32 * m ^ levels m N) := by
  have hp : 0 < 32 * m := by positivity
  have hpos := Nat.div_pos h hp
  constructor
  · have a := (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self m hpos.ne')
    unfold levels
    convert a using 1
    ring
  · have a := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_succ_log_self hm (N / (32*m)))
    unfold levels
    rw [pow_succ] at a
    convert a using 1
    ring

theorem first_maximal (m : ℕ) {N j : ℕ} (hm : 1 < m) (h : m * (32 * m^j) ≤ N) :
    j ≤ levels m N := by
  by_contra hh
  have lt := Nat.lt_pow_succ_log_self hm (N / (32*m))
  have le : m ^ (levels m N + 1) ≤ m ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  apply (not_le.mpr (lt.trans_le le))
  rw [Nat.le_div_iff_mul_le (by positivity : 0 < 32 * m)]
  convert h using 1
  ring

theorem first_pitch (m : ℕ) {N : ℕ} (hm : 1 < m) (h : 32*m ≤ N) :
    m ≤ N / (32 * m ^ levels m N) ∧ N / (32 * m ^ levels m N) < m^2 := by
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity)]
  exact first_size m hm h

/-- The specified plan for any ratio ≥2. In particular it works for powers of two. -/
def manuscript (m : ℕ) (hm : 1 < m) (N : ℕ) : Σ M, Plan N M :=
  if h : 32*m ≤ N then
    ⟨32, step ⟨by positivity, (Nat.le_mul_of_pos_left _ (by omega : 0 < m)).trans
        (first_size m hm h).1⟩ (regular m hm (levels m N))⟩
  else ⟨N, done⟩

theorem manuscript_depth (m : ℕ) (hm : 1 < m) (N : ℕ) :
    (manuscript m hm N).2.depth ≤ Nat.log 2 N + 1 := by
  let f : (Σ M, Plan N M) → ℕ := fun p => p.2.depth
  change f (manuscript m hm N) ≤ _
  unfold manuscript
  split
  · change (regular m hm (levels m N)).depth + 1 ≤ _
    rw [regular_depth]
    exact Nat.succ_le_succ (Nat.log_mono (by decide) hm (Nat.div_le_self N (32*m)))
  · exact Nat.zero_le _

theorem manuscript_final (m : ℕ) (hm : 1 < m) (N : ℕ) :
    (manuscript m hm N).1 ≤ 32 * m := by
  unfold manuscript
  split
  · change 32 ≤ 32 * m
    omega
  · change N ≤ 32 * m
    omega

end Plan
end KSVacuum
