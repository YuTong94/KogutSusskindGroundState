import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transport on the spatial cover

The convention is that a path from v to w transforms by left multiplication
by g(v) and right multiplication by the conjugate of g(w). Positive links can
be in the closed quaternion ball. Reversal is always quaternion conjugation.
-/

noncomputable section
open scoped Quaternion

namespace KSVacuum

inductive Axis where
  | x | y
  deriving DecidableEq, Repr

open Axis

abbrev Site := ℤ × ℤ
abbrev Links := Site → Axis → ℍ
abbrev Frame := Site → ℍ

def move (v : Site) (i : Axis) (a : ℤ) : Site :=
  match i with
  | x => (v.1 + a, v.2)
  | y => (v.1, v.2 + a)

@[simp] theorem move_zero (v : Site) (i : Axis) : move v i 0 = v := by
  cases i <;> simp [move]

@[simp] theorem move_move (v : Site) (i : Axis) (a b : ℤ) :
    move (move v i a) i b = move v i (a+b) := by
  cases i <;> simp [move, add_assoc]

theorem move_swap (v : Site) (i j : Axis) (a b : ℤ) :
    move (move v i a) j b = move (move v j b) i a := by
  cases i <;> cases j <;> simp [move, add_assoc, add_comm a b]

theorem move_add (v s : Site) (i : Axis) (a : ℤ) :
    move (v+s) i a = move v i a + s := by
  cases i <;> ext <;> simp [move, add_right_comm]

def Periodic {α : Type*} (N : ℕ) (f : Site → α) : Prop :=
  ∀ v i, f (move v i N) = f v

def IsFrame (g : Frame) : Prop := ∀ v, ‖g v‖ = 1
def Unitary (U : Links) : Prop := ∀ v i, ‖U v i‖ = 1
def Ball (U : Links) : Prop := ∀ v i, ‖U v i‖ ≤ 1

theorem Unitary.ball {U : Links} (h : Unitary U) : Ball U := fun v i => (h v i).le

theorem star_unit {a : ℍ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ha, one_mul,
    Quaternion.coe_one]

theorem unit_star {a : ℍ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ha, one_mul,
    Quaternion.coe_one]

theorem star_cancel {a : ℍ} (ha : ‖a‖ = 1) (b : ℍ) : star a * (a * b) = b := by
  rw [← mul_assoc, star_unit ha, one_mul]

def twist (g : Frame) (v w : Site) (q : ℍ) : ℍ := g v * q * star (g w)

def gauge (g : Frame) (U : Links) : Links :=
  fun v i => twist g v (move v i 1) (U v i)

theorem twist_norm {g : Frame} (hg : IsFrame g) (v w : Site) (q : ℍ) :
    ‖twist g v w q‖ = ‖q‖ := by
  simp [twist, norm_mul, hg _]

theorem twist_one {g : Frame} (hg : IsFrame g) (v : Site) : twist g v v 1 = 1 := by
  rw [twist, mul_one, unit_star (hg v)]

theorem twist_mul {g : Frame} (hg : IsFrame g) (u v w : Site) (a b : ℍ) :
    twist g u v a * twist g v w b = twist g u w (a*b) := by
  simp only [twist, mul_assoc, star_cancel (hg v)]

theorem twist_star (g : Frame) (u v : Site) (a : ℍ) :
    star (twist g u v a) = twist g v u (star a) := by
  simp [twist, star_mul, mul_assoc]

theorem twist_sub (g : Frame) (u v : Site) (a b : ℍ) :
    twist g u v (a-b) = twist g u v a - twist g u v b := by
  simp only [twist, mul_sub, sub_mul]

theorem twist_smul (g : Frame) (u v : Site) (c : ℝ) (a : ℍ) :
    twist g u v (c • a) = c • twist g u v a := by
  simp only [twist, mul_smul_comm, smul_mul_assoc]

theorem twist_dist_one {g : Frame} (hg : IsFrame g) (v : Site) (a : ℍ) :
    ‖twist g v v a - 1‖ = ‖a - 1‖ := by
  have e := twist_norm hg v v (a-1)
  rwa [twist_sub, twist_one hg] at e

theorem gauge_unitary {g : Frame} (hg : IsFrame g) {U : Links} (h : Unitary U) :
    Unitary (gauge g U) := fun v i => (twist_norm hg _ _ _).trans (h v i)

theorem periodic_gauge {N : ℕ} {g : Frame} (hg : Periodic N g) {U : Links}
    (h : Periodic N U) : Periodic N (gauge g U) := by
  intro v i
  funext j
  simp only [gauge, twist, move_swap v i j (N : ℤ) 1, h v i, hg v i, hg _ i]

/-- A straight path of natural length, including the empty path. -/
def segment (U : Links) (v : Site) (i : Axis) : ℕ → ℍ
  | 0 => 1
  | n+1 => segment U v i n * U (move v i n) i

@[simp] theorem segment_one (U : Links) (v : Site) (i : Axis) :
    segment U v i 1 = U v i := by simp [segment]

theorem segment_gauge {g : Frame} (hg : IsFrame g) (U : Links) (v : Site)
    (i : Axis) (n : ℕ) :
    segment (gauge g U) v i n = twist g v (move v i n) (segment U v i n) := by
  induction n with
  | zero => simp [segment, twist_one hg]
  | succ n ih =>
    simp only [segment, ih, gauge, twist_mul hg, move_move, Nat.cast_succ]

theorem segment_unitary {U : Links} (h : Unitary U) (v : Site) (i : Axis) (n : ℕ) :
    ‖segment U v i n‖ = 1 := by
  induction n with
  | zero => simp [segment]
  | succ n ih => rw [segment, norm_mul, ih, h, one_mul]

theorem segment_ball {U : Links} (h : Ball U) (v : Site) (i : Axis) (n : ℕ) :
    ‖segment U v i n‖ ≤ 1 := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment, norm_mul]
    simpa using mul_le_mul ih (h (move v i n) i) (norm_nonneg _) zero_le_one

theorem segment_periodic {N : ℕ} {U : Links} (h : Periodic N U) (v : Site)
    (i j : Axis) (n : ℕ) :
    segment U (move v j N) i n = segment U v i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment, segment, ih, move_swap v j i, h]

/-- Signed straight path. The negative branch traverses the positive path backwards. -/
def line (U : Links) (v : Site) (i : Axis) (a : ℤ) : ℍ :=
  if 0 ≤ a then segment U v i a.toNat
  else star (segment U (move v i a) i (-a).toNat)

theorem line_gauge {g : Frame} (hg : IsFrame g) (U : Links) (v : Site) (i : Axis)
    (a : ℤ) : line (gauge g U) v i a = twist g v (move v i a) (line U v i a) := by
  unfold line
  split
  · rename_i ha
    rw [segment_gauge hg, Int.toNat_of_nonneg ha]
  · rename_i ha
    rw [segment_gauge hg, twist_star, move_move, Int.toNat_of_nonneg (by omega : 0 ≤ -a),
      add_neg_cancel, move_zero]

theorem line_periodic {N : ℕ} {U : Links} (h : Periodic N U) (v : Site)
    (i j : Axis) (a : ℤ) : line U (move v j N) i a = line U v i a := by
  unfold line
  rw [segment_periodic h, move_swap v j i, segment_periodic h]

/-- The outgoing connector moves first along the first coordinate. -/
def connector (U : Links) (v s : Site) : ℍ :=
  line U v x s.1 * line U (move v x s.1) y s.2

theorem connector_gauge {g : Frame} (hg : IsFrame g) (U : Links) (v s : Site) :
    connector (gauge g U) v s = twist g v (v+s) (connector U v s) := by
  unfold connector
  rw [line_gauge hg, line_gauge hg, twist_mul hg]
  rfl

theorem connector_periodic {N : ℕ} {U : Links} (h : Periodic N U)
    (v s : Site) (j : Axis) :
    connector U (move v j N) s = connector U v s := by
  rw [connector, connector, line_periodic h, move_swap v j x, line_periodic h]

def detour (U : Links) (v : Site) (i : Axis) (a : ℤ) (s : Site) : ℍ :=
  connector U v s * line U (v+s) i a * star (connector U (move v i a) s)

theorem detour_gauge {g : Frame} (hg : IsFrame g) (U : Links) (v : Site)
    (i : Axis) (a : ℤ) (s : Site) :
    detour (gauge g U) v i a s = twist g v (move v i a) (detour U v i a s) := by
  unfold detour
  rw [connector_gauge hg, line_gauge hg, connector_gauge hg, twist_star, move_add,
    twist_mul hg, twist_mul hg]

theorem detour_periodic {N : ℕ} {U : Links} (h : Periodic N U) (v : Site)
    (i j : Axis) (a : ℤ) (s : Site) :
    detour U (move v j N) i a s = detour U v i a s := by
  unfold detour
  rw [connector_periodic h, ← move_add, line_periodic h, move_swap v j i,
    connector_periodic h]

def winding (U : Links) (N : ℕ) (i : Axis) : ℍ := segment U 0 i N

theorem winding_gauge {N : ℕ} {g : Frame} (hg : IsFrame g) (gp : Periodic N g)
    (U : Links) (i : Axis) : winding (gauge g U) N i = twist g 0 0 (winding U N i) := by
  simp only [winding, segment_gauge hg, twist, gp 0 i]

end KSVacuum
