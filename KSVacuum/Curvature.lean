import KSVacuum.Cubic

/-!
# Moving paths past each other with bounded plaquette error

Use chordal distance on the unit sphere. The two products around a
face differ by exactly the chordal distance of its plaquette to 1.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis

theorem norm_mul_diff {q : ℍ} (h : ‖q‖ = 1) (a b : ℍ) :
    ‖q*a - q*b‖ = ‖a-b‖ := by rw [← mul_sub, norm_mul, h, one_mul]

theorem norm_diff_mul {q : ℍ} (h : ‖q‖ = 1) (a b : ℍ) :
    ‖a*q - b*q‖ = ‖a-b‖ := by rw [← sub_mul, norm_mul, h, mul_one]

theorem norm_chain {a b c d : ℍ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*b - c*d‖ ≤ ‖b-d‖ + ‖a-c‖ := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by rw [mul_sub, sub_mul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
    (mul_le_of_le_one_right (norm_nonneg _) hd)

theorem norm_slide {u v a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖u * star b - star a * v‖ = ‖v * b - a * u‖ := by
  rw [← norm_mul_diff ha, ← mul_assoc a (star a), unit_star ha, one_mul, ← norm_diff_mul hb,
    mul_assoc a _ b, mul_assoc u (star b) b, star_unit hb, mul_one, norm_sub_rev]

/-- A single bound for both orientations and the degenerate square. -/
def Curvature (U : Links) (δ : ℝ) : Prop :=
  ∀ v, ‖plaquette U v - 1‖ ≤ δ

theorem connector_unitary {U : Links} (h : Unitary U) (v s : Site) :
    ‖connector U v s‖ = 1 := by
  rw [connector, norm_mul, line_unitary h, line_unitary h, one_mul]

theorem detour_unitary {U : Links} (h : Unitary U)
    (v : Site) (i : Axis) (k : ℤ) (s : Site) : ‖detour U v i k s‖ = 1 := by
  rw [detour, norm_mul, norm_mul, Quaternion.norm_star, line_unitary h, connector_unitary h,
    connector_unitary h, one_mul, one_mul]

theorem plaquette_norm {U : Links} (h : Unitary U) (v : Site) :
    ‖plaquette U v - 1‖ = ‖U v x * U (move v x 1) y - U v y * U (move v y 1) x‖ := by
  have e : ‖U v y * U (move v y 1) x‖ = 1 := by rw [norm_mul, h, h, one_mul]
  rw [plaquette, ← norm_diff_mul e, mul_assoc _ (star _) _, star_unit e, mul_one, one_mul]

namespace Curvature
variable {U : Links} {δ : ℝ} (h : Curvature U δ)
include h

theorem nonneg : 0 ≤ δ := (norm_nonneg _).trans (h 0)

theorem edge (hu : Unitary U) (v : Site) (i j : Axis) :
    ‖U v i * U (move v i 1) j - U v j * U (move v j 1) i‖ ≤ δ := by
  have k := h v
  rw [plaquette_norm hu] at k
  cases i <;> cases j
  · simpa using h.nonneg
  · exact k
  · rw [norm_sub_rev]; exact k
  · simpa using h.nonneg

theorem edge_segment (hu : Unitary U) (v : Site) (i j : Axis) (n : ℕ) :
    ‖U v i * segment U (move v i 1) j n -
      segment U v j n * U (move v j n) i‖ ≤ n * δ := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment, segment, ← mul_assoc, move_swap v i j, Nat.cast_succ, Nat.cast_succ, ← move_move v j,
      add_mul, one_mul]
    let w := move v j n
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (segment U v j n * U w i * U (move w i 1) j) _).trans
    apply add_le_add
    · rw [norm_diff_mul (hu _ _)]
      exact ih
    · rw [mul_assoc (segment U v j n), mul_assoc (segment U v j n),
        norm_mul_diff (segment_unitary hu _ _ _)]
      exact h.edge hu w i j

theorem edge_line (hu : Unitary U) (v : Site) (i j : Axis) (k : ℤ) :
    ‖U v i * line U (move v i 1) j k -
      line U v j k * U (move v j k) i‖ ≤ k.natAbs * δ := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [line_nat, line_nat, Int.natAbs_natCast]
    exact h.edge_segment hu v i j _
  · have e := h.edge_segment hu (move v j k) i j (-k).toNat
    rw [move_move, Int.toNat_of_nonneg (by omega : 0 ≤ -k), add_neg_cancel, move_zero] at e
    rw [line, line, ite_eq_right hk, ite_eq_right hk, move_swap v i j,
      norm_slide (segment_unitary hu _ _ _) (segment_unitary hu _ _ _),
      show k.natAbs = (-k).toNat by omega]
    exact e

theorem edge_connector (hu : Unitary U) (v s : Site) (i : Axis) :
    ‖U v i * connector U (move v i 1) s - connector U v s * U (v+s) i‖ ≤
      ((s.1.natAbs : ℝ) + s.2.natAbs) * δ := by
  rw [connector, connector, ← mul_assoc, move_swap v i x, add_mul]
  let w := move v x s.1
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (line U v x s.1 * U w i * line U (move w i 1) y s.2) _).trans
  apply add_le_add
  · rw [norm_diff_mul (line_unitary hu _ _ _)]
    exact h.edge_line hu v i x _
  · rw [mul_assoc (line U v x s.1), mul_assoc (line U v x s.1),
      norm_mul_diff (line_unitary hu _ _ _)]
    exact h.edge_line hu w i y _

theorem segment_connector (hu : Unitary U) (v s : Site) (i : Axis) (n : ℕ) :
    ‖connector U v s * segment U (v+s) i n -
      segment U v i n * connector U (move v i n) s‖ ≤
      n * (((s.1.natAbs : ℝ) + s.2.natAbs) * δ) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment, segment, ← mul_assoc, move_add, Nat.cast_succ, Nat.cast_succ, ← move_move v i,
      add_mul, one_mul]
    let w := move v i n
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (segment U v i n * connector U w s * U (w+s) i) _).trans
    apply add_le_add
    · rw [norm_diff_mul (hu _ _)]
      exact ih
    · rw [mul_assoc (segment U v i n), mul_assoc (segment U v i n),
        norm_mul_diff (segment_unitary hu _ _ _), norm_sub_rev]
      exact h.edge_connector hu w s i

theorem detour_bound (hu : Unitary U) (v s : Site) (i : Axis) {k : ℤ} (hk : 0 ≤ k) :
    ‖detour U v i k s - line U v i k‖ ≤
      (k : ℝ) * (((s.1.natAbs : ℝ) + s.2.natAbs) * δ) := by
  lift k to ℕ using hk
  rw [detour, line_nat, line_nat, ← norm_diff_mul (connector_unitary hu (move v i k) s),
    mul_assoc _ (star _) _, star_unit (connector_unitary hu _ _), mul_one, Int.cast_natCast]
  exact h.segment_connector hu v s i k

theorem rectangle (hu : Unitary U) (v : Site) (i j : Axis) (n l : ℕ) :
    ‖segment U v i n * segment U (move v i n) j l -
      segment U v j l * segment U (move v j l) i n‖ ≤ n * (l * δ) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment.eq_2 U v i, segment.eq_2 U (move v j l) i, Nat.cast_succ, Nat.cast_succ, ← move_move v i,
      move_swap v j i, ← mul_assoc (segment U v j l), add_mul, one_mul, add_comm _ (l * δ)]
    let w := move v i n
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (segment U v i n * segment U w j l * U (move w j l) i) _).trans
    apply add_le_add
    · rw [mul_assoc (segment U v i n), mul_assoc (segment U v i n),
        norm_mul_diff (segment_unitary hu _ _ _)]
      exact h.edge_segment hu w i j l
    · rw [norm_diff_mul (hu _ _)]
      exact ih

end Curvature
end KSVacuum
