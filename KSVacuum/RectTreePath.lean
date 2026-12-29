import KSVacuum.RectTreeStrip

/-!
# The cutoff logarithm estimate using only plaquettes in the exact coordinate box
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas
variable {k n m l r N M T : ℕ}
  (U : Edge N M T → GroupQ) (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
variable {V W : Edge N M T → GroupQ}
variable {δ : ℝ}
open Folding

theorem two_strips (j l : Fin 3) (a b : ℤ) :
    dist (walk U x j a * walk U (shiftAt x j a) l b *
        U (shiftAt (shiftAt x j a) l b,i))
      (U (x,i) * (walk U (x+step i) j a * walk U (shiftAt (x+step i) j a) l b)) ≤
    strip U x i j a + strip U (shiftAt x j a) i l b := by
  rw [strip,strip,add_comm (dist _ _),mul_assoc]
  refine (dist_triangle _ (walk U x j a * (U (shiftAt x j a,i) *
    walk U (shiftAt x j a+step i) l b)) _).trans (add_le_add ?_ ?_)
  · rw [shift_left]
  rw [← mul_assoc,← mul_assoc,← shift_one (shiftAt x j a),shift_swap _ j a 1 i,
    shift_one,shift_right]

theorem small_loop (q : InBox z r) (h : LocalBound U x r δ) (u : 0 ≤ δ) :
    dist (loop U x z i) 1 ≤ 2*r*δ := by
  have p := strip_signed U (shiftAt x 0 (z 0)) i 1 (z 1) (δ := δ)
    (fun t a => by
      refine h _ ?_ _ _
      rw [move_y,move_x]
      exact ⟨⟨_,q 0,rfl⟩,⟨_,a.trans (q 1),rfl⟩,.refl _⟩)
  have w := strip_signed U (offsetAt x (z 0) (z 1)) i 2 (z 2) (δ := δ)
    (fun t a => by
      refine h _ ?_ _ _
      rw [move_t,offsetAt,move_y,move_x]
      exact ⟨⟨_,q 0,rfl⟩,⟨_,q 1,rfl⟩,⟨_,a.trans (q 2),rfl⟩⟩)
  have b (j) : (z j).natAbs * δ ≤ r * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (q j)) u
  rw [loop,end_dist,two_mul,add_mul]
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · have e := (two_strips U (shiftAt x 0 (z 0)) 0 1 2 (z 1) (z 2)).trans
      (add_le_add (p.trans (b 1)) (w.trans (b 2)))
    simpa [ordered,arrive,advanceAt,connector,offsetAt,walk_succ,← shift_sum,mul_assoc] using e
  · have e := (w.trans (b 2)).trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg r) u))
    simpa [ordered,arrive,advanceAt,strip,connector,offsetAt,walk_succ,← shift_sum,mul_assoc] using e
  rw [tree_factor _ _ _ _ (fun j e => by omega),dist_self]
  positivity

theorem path (q : InBox z r) (h : LocalBound U x r δ) (u : 0 ≤ δ) :
    ‖chi x z i U‖ ≤ logCost * (2*r*δ) := by
  have p := angle_bound (loop U x z i) 1
  rw [inv_one,mul_one] at p
  exact p.trans (mul_le_mul_of_nonneg_left (small_loop U x z i q h u) logCost_pos.le)

end KSVacuum.Haar.Forest.Rect.TreeChart
