import KSVacuum.Transport

/-!
# Flat fields and coordinates on the cover

A periodic flat field always admits a developing frame on the cover. The
frame descends to the torus exactly when both rooted windings are trivial.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis

/-- Equality of the two positively oriented paths around a face. -/
def Flat (U : Links) : Prop :=
  ∀ v, U v x * U (move v x 1) y = U v y * U (move v y 1) x

def Develops (U : Links) (g : Frame) : Prop :=
  ∀ v i, g v * U v i = g (move v i 1)

theorem cancel_unit_right {a b c : ℍ} (hc : ‖c‖ = 1) (h : a * c = b * c) :
    a = b := by
  have e := congrArg (· * star c) h
  simpa only [mul_assoc, unit_star hc, mul_one] using e

theorem cancel_unit_left {a b c : ℍ} (hc : ‖c‖ = 1) (h : c * a = c * b) :
    a = b := by
  simpa only [star_cancel hc] using congrArg (star c * ·) h

theorem segment_cons (U : Links) (v : Site) (i : Axis) (n : ℕ) :
    segment U v i (n+1) = U v i * segment U (move v i 1) i n := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment, ih, segment.eq_2 U (move v i 1) i n, move_move, Nat.cast_succ, add_comm (1 : ℤ),
      mul_assoc]

@[simp] theorem line_zero (U : Links) (v : Site) (i : Axis) : line U v i 0 = 1 := by
  simp [line, segment]

theorem line_nat (U : Links) (v : Site) (i : Axis) (n : ℕ) :
    line U v i n = segment U v i n := by simp [line]

theorem line_neg_nat (U : Links) (v : Site) (i : Axis) (n : ℕ) :
    line U v i (-(n : ℤ)) = star (segment U (move v i (-n)) i n) := by
  cases n with
  | zero => simp [segment]
  | succ n => unfold line; rw [ite_eq_right (by omega), neg_neg, Int.toNat_natCast]

theorem line_unitary {U : Links} (h : Unitary U) (v : Site) (i : Axis) (a : ℤ) :
    ‖line U v i a‖ = 1 := by
  unfold line
  split
  · exact segment_unitary h _ _ _
  · rw [Quaternion.norm_star, segment_unitary h]

theorem line_succ {U : Links} (h : Unitary U) (v : Site) (i : Axis) (a : ℤ) :
    line U v i a * U (move v i a) i = line U v i (a+1) := by
  by_cases ha : 0 ≤ a
  · lift a to ℕ using ha
    rw [line_nat, ← Nat.cast_succ, line_nat, segment]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -((k+1 : ℕ) : ℤ) := ⟨(-a-1).toNat, by omega⟩
    have he : -((k+1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
    rw [line_neg_nat, he, line_neg_nat, segment_cons, star_mul, mul_assoc, star_unit (h _ _),
      mul_one, move_move, he]

/-- Fix a frame by transporting first along the x axis and then vertically. -/
def development (U : Links) : Frame := fun v => connector U 0 v

theorem development_formula (U : Links) (a b : ℤ) :
    development U (a,b) = line U 0 x a * line U (a,0) y b := by
  simp [development, connector, move]

@[simp] theorem development_origin (U : Links) : development U 0 = 1 := by
  simp [development, connector]

theorem development_isFrame {U : Links} (h : Unitary U) : IsFrame (development U) := by
  intro v
  rw [development, connector, norm_mul, line_unitary h, line_unitary h, one_mul]

theorem development_y {U : Links} (h : Unitary U) (a b : ℤ) :
    development U (a,b) * U (a,b) y = development U (a,b+1) := by
  rw [development_formula, development_formula, mul_assoc, ← line_succ h]
  simp [move]

theorem development_x {U : Links} (h : Unitary U) (hf : Flat U) (a b : ℤ) :
    development U (a,b) * U (a,b) x = development U (a+1,b) := by
  have square (k : ℤ) :
      development U (a,k+1) * U (a,k+1) x =
        (development U (a,k) * U (a,k) x) * U (a+1,k) y := by
    have face : U (a,k) x * U (a+1,k) y = U (a,k) y * U (a,k+1) x := hf (a,k)
    rw [← development_y h, mul_assoc, mul_assoc, face]
  induction b using Int.inductionOn' with
  | b => exact 0
  | zero =>
    simp only [development_formula, line_zero, mul_one]
    rw [← line_succ h]
    simp [move]
  | succ k _ ih => rw [square, ih, development_y h]
  | pred k _ ih =>
    apply cancel_unit_right (h (a+1,k-1) y)
    rw [← square, development_y h, sub_add_cancel, ih]

theorem development_develops {U : Links} (h : Unitary U) (hf : Flat U) :
    Develops U (development U) := by
  rintro ⟨a,b⟩ i
  cases i with
  | x => exact development_x h hf a b
  | y => exact development_y h a b

variable {U : Links} {g : Frame}

theorem Develops.flat (d : Develops U g) (hg : IsFrame g) : Flat U := by
  intro v
  apply cancel_unit_left (hg v)
  rw [← mul_assoc, d, d, ← mul_assoc, d, d, move_swap v x y]

theorem Develops.segment_eq (d : Develops U g) (v : Site) (i : Axis) (n : ℕ) :
    g v * segment U v i n = g (move v i n) := by
  induction n with
  | zero => simp [segment]
  | succ n ih => rw [segment, ← mul_assoc, ih, d, move_move, Nat.cast_succ]

theorem Develops.line_eq (d : Develops U g) (h : Unitary U) (v : Site) (i : Axis) (a : ℤ) :
    g v * line U v i a = g (move v i a) := by
  unfold line
  split
  · rename_i ha
    rw [d.segment_eq, Int.toNat_of_nonneg ha]
  · rename_i ha
    apply cancel_unit_right (segment_unitary h (move v i a) i (-a).toNat)
    rw [mul_assoc, star_unit (segment_unitary h _ _ _), mul_one, d.segment_eq, move_move,
      Int.toNat_of_nonneg (by omega : 0 ≤ -a), add_neg_cancel, move_zero]

theorem Develops.connector_eq (d : Develops U g) (h : Unitary U) (v s : Site) :
    g v * connector U v s = g (v+s) := by
  rw [connector, ← mul_assoc, d.line_eq h, d.line_eq h]
  rfl

theorem Develops.detour_eq (d : Develops U g) (h : Unitary U) (v : Site)
    (i : Axis) (a : ℤ) (s : Site) :
    g v * detour U v i a s = g (move v i a) := by
  rw [detour, ← mul_assoc, ← mul_assoc, d.connector_eq h, d.line_eq h, move_add,
    ← d.connector_eq h (move v i a), mul_assoc, unit_star, mul_one]
  rw [connector, norm_mul, line_unitary h, line_unitary h, one_mul]

theorem Develops.periodic_iff {N : ℕ} (d : Develops U g) (h : Unitary U)
    (hg : IsFrame g) (hp : Periodic N U) :
    Periodic N g ↔ ∀ i, winding U N i = 1 := by
  constructor
  · intro pg i
    apply cancel_unit_left (hg 0)
    rw [winding, d.segment_eq, pg, mul_one]
  · intro hw v i
    have e : g (move 0 i N) = g 0 := by
      rw [← d.segment_eq, ← winding, hw, mul_one]
    have dv : Develops U (fun p => g (move p i N)) := by
      intro p j
      change g (move p i N) * U p j = g (move (move p j 1) i N)
      rw [← hp p i, d, move_swap p i j]
    have ev := dv.connector_eq h 0 v
    simp only [zero_add] at ev
    rw [← ev, e, d.connector_eq h, zero_add]

def PureGauge (N : ℕ) (U : Links) : Prop :=
  ∃ g, IsFrame g ∧ Periodic N g ∧ Develops U g

theorem pureGauge_iff {N : ℕ} (h : Unitary U) (hp : Periodic N U) :
    PureGauge N U ↔ Flat U ∧ ∀ i, winding U N i = 1 := by
  constructor
  · rintro ⟨g, hg, pg, d⟩
    exact ⟨d.flat hg, (d.periodic_iff h hg hp).mp pg⟩
  · rintro ⟨hf, hw⟩
    have d := development_develops h hf
    exact ⟨_, development_isFrame h, (d.periodic_iff h (development_isFrame h) hp).mpr hw, d⟩

theorem PureGauge.trivializes {N : ℕ} (ht : PureGauge N U) :
    ∃ g, IsFrame g ∧ Periodic N g ∧ gauge g U = fun _ _ => 1 := by
  obtain ⟨g, hg, gp, d⟩ := ht
  refine ⟨g, hg, gp, ?_⟩
  funext v i
  rw [gauge, twist, d, unit_star (hg _)]

end KSVacuum
