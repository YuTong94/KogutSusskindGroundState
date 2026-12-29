import KSVacuum.RectFiberReference

/-!
# Variation of the actual star coefficients with the free exponential variables
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}

theorem background_bound {R W : P.Residual → GroupQ}
    (q : 0 ≤ ε) (h : ∀ a, dist (R a) (W a) ≤ ε) (e : Edge N M T) :
    dist (P.background R e) (P.background W e) ≤ ε := by
  unfold background
  split
  · rwa [dist_self]
  split
  · rwa [dist_self]
  exact h _

theorem put_bound (q : 0 ≤ d) (u : y ∈ coords d P.Residual) (e : Edge N M T) :
    dist (P.background (put R y) e) (P.background R e) ≤ 3*d := by
  refine P.background_bound (by positivity) ?_ e
  intro a
  have ha : ‖y a‖ < d := mem_ball_zero_iff.mp (u a (Set.mem_univ a))
  rw [put,← end_dist, mul_inv_cancel_right, dist_repr,map_one]
  exact (rotate_gap _).trans (by gcongr)

theorem coeff_bound (q : 0 ≤ d) (u : y ∈ coords d P.Residual) (c : Curvature B δ) :
    ‖P.coefficients B (P.pivot B) (put (P.origin B) y) s j z - 1‖ ≤
      (5*(k:ℝ)+1)*(3*d) + areaBound k δ := by
  rw [P.coeff_distance]
  refine (dist_triangle _ (P.pivot B (s,ports (input j z)) *
    P.tail s j z (P.origin B)) _).trans (add_le_add ?_ ?_)
  · rw [shift_left]
    exact P.word_variation s.val (ports j) (P.put_bound (P.origin B) q u) (by positivity) z
  rw [← P.coeff_distance]
  exact P.origin_error s j z B c

theorem reference_near (q : 0 ≤ d) (u : y ∈ coords d P.Residual) (c : Curvature B δ)
    (h : (5*(k:ℝ)+1)*(3*d) + areaBound k δ ≤ L.free) :
    P.Nearby B (P.pivot B) (put (P.origin B) y) L := by
  intro s
  apply (pi_norm_le_iff_of_nonneg L.free_pos.le).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg L.free_pos.le).mpr
  intro z
  exact (P.coeff_bound s j z B q u c).trans h

end KSVacuum.Haar.Forest.Rect.Mesh
