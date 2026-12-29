import KSVacuum.RectWordInterior

/-!
# A single reserved left factor in every black-oriented output word
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {G : Type} [Group G] (U W : Edge N M T → G)
  (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def selectedPort (p : Port) (a b : ℤ) := if Parallel p.1 a b then p else startPort a b

namespace Mesh

omit [NeZero l] [NeZero T] in
theorem shifted_clear (r : ¬ Parallel i a b) (p : a.natAbs < k) (q : b.natAbs < k) :
    walk U (offsetAt (P.anchor v) a b) i d =
      walk (P.clear U) (offsetAt (P.anchor v) a b) i d := by
  apply P.walk_clear
  intro t _
  rw [offsetAt,move_x,move_y]
  unfold Parallel at r
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [move_x]
    simp [onBlack,rooted,anchor,P.north.nearby v.2.1 b (by omega) q]
  · rw [move_y]
    simp [onBlack,rooted,anchor,P.east.nearby v.1 a (by omega) p]
  rw [move_t]
  by_cases h : a = 0
  · simp [onBlack,rooted,anchor,P.north.nearby v.2.1 b (by omega) q]
  simp [onBlack,rooted,anchor,P.east.nearby v.1 a h p]

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem travel_ne (p : Port) : P.travel v p ≠ 0 := by
  simp only [travel]
  split <;> simp <;> exact (P.span_pos _ _).ne'

def word (p : Port) := detour U (P.anchor v) p.1 a b (P.travel v p)

theorem word_factor (p : Port) (h : a.natAbs < k) (l : b.natAbs < k) :
    P.word U a b s.val p =
      outgoingValue U (P.anchor s.val) (selectedPort p a b) * P.word (P.clear U) a b s.val p := by
  unfold word selectedPort
  split
  · next w =>
    rw [parallel_word _ _ _ _ _ _ w,parallel_word _ _ _ _ _ _ w]
    have u := P.walk_factor U (P.anchor s.val) p.1 (P.travel s.val p)
      (P.on_anchor s) (P.travel_ne _ _) (fun _ => P.no_black s p)
    rwa [travel_sign,Prod.mk.eta] at u
  next w =>
    have a' : a ≠ 0 ∨ b ≠ 0 := by unfold Parallel at w; omega
    rw [detour,detour,destination,P.end_clear U a b _ (P.other_white s p) h l,
      P.start_factor U a b s a' h l,P.shifted_clear U _ a b _ _ w h l,mul_assoc,mul_assoc,mul_assoc]

end Mesh

end KSVacuum.Haar.Forest.Rect
