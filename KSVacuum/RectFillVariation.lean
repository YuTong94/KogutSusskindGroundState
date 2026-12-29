import KSVacuum.RectFillStraight

/-!
# A length bound for perturbing rectangular group words
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

theorem segment_variation (h : ∀ e, dist (U e) (W e) ≤ ε) (r : ℕ) :
    dist (segment U x i r) (segment W x i r) ≤ r * ε := by
  induction r generalizing x with
  | zero => simp [segment]
  | succ r ih =>
    rw [segment,segment,Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
    exact (join_dist ..).trans (add_le_add (h _) (ih _))

theorem walk_variation (h : ∀ e, dist (U e) (W e) ≤ ε) :
    dist (walk U x i d) (walk W x i d) ≤ d.natAbs * ε := by
  cases d
  · exact segment_variation x i h _
  rw [walk,walk,reverse_dist]
  exact segment_variation _ i h _

theorem connector_variation (h : ∀ e, dist (U e) (W e) ≤ ε) :
    dist (connector U x a b) (connector W x a b) ≤
      (a.natAbs:ℝ)*ε + b.natAbs*ε :=
  (join_dist ..).trans (add_le_add (walk_variation _ _ _ h) (walk_variation _ _ _ h))

theorem detour_variation (h : ∀ e, dist (U e) (W e) ≤ ε) :
    dist (detour U x i a b d) (detour W x i a b d) ≤
      (2*((a.natAbs:ℝ) + b.natAbs) + d.natAbs)*ε := by
  unfold detour
  refine (join_dist ..).trans ?_
  rw [reverse_dist]
  refine (add_le_add ((join_dist ..).trans (add_le_add (connector_variation _ _ _ h)
    (walk_variation _ _ _ h))) (connector_variation _ _ _ h)).trans ?_
  exact le_of_eq (by ring)

theorem Mesh.word_variation (h : ∀ e, dist (U e) (W e) ≤ ε)
    (q : 0 ≤ ε) (z : Sample k) :
    dist (P.word U (shift z.1) (shift z.2) v p) (P.word W (shift z.1) (shift z.2) v p) ≤
      (5*(k:ℝ) + 1) * ε := by
  refine (detour_variation _ _ _ _ _ h).trans (mul_le_mul_of_nonneg_right ?_ q)
  have u := shift_support z.1
  have w := shift_support z.2
  have b := P.travel_max v p
  exact_mod_cast (show 2*((shift z.1).natAbs + (shift z.2).natAbs) +
    (P.travel v p).natAbs ≤ 5*k + 1 by omega)

end KSVacuum.Haar.Forest.Rect
