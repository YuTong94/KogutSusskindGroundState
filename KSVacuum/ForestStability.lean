import KSVacuum.RectFillMetric

/-!
# Uniform Lipschitz bounds for a routed forest of bounded depth
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

open Rect
variable {V E : Type} {t : Tree V} (L : Routing t E) {U W : E → GroupQ} {ε : ℝ}

theorem Routing.oriented_dist (h : ∀ e, dist (U e) (W e) ≤ ε) (i : t.Inside) :
    dist (L.oriented U i) (L.oriented W i) ≤ ε := by
  unfold oriented
  split
  · exact h _
  rw [reverse_dist]
  exact h _

theorem Routing.gauge_dist (q : 0 ≤ ε) (h : ∀ e, dist (U e) (W e) ≤ ε) (v : V) :
    dist (t.gauge (L.oriented U) v) (t.gauge (L.oriented W) v) ≤ t.d v * ε := by
  induction v using (measure t.d).wf.induction with
  | h v ih =>
    by_cases hv : t.d v = 0
    · rw [t.at_root _ v hv,t.at_root _ v hv,dist_self,hv,Nat.cast_zero,zero_mul]
    let i : t.Inside := ⟨v,hv⟩
    rw [t.at_step _ i,t.at_step _ i]
    have b := t.drop v hv
    refine (join_dist ..).trans ((add_le_add (L.oriented_dist h i) (ih _ b)).trans ?_)
    rw [add_comm,← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) q

theorem Routing.fixed_dist {r : ℕ} (b : ∀ v, t.d v ≤ r) (q : 0 ≤ ε)
    (h : ∀ e, dist (U e) (W e) ≤ ε) (e : E) :
    dist (L.fixed U e) (L.fixed W e) ≤ (2*(r:ℝ) + 1)*ε := by
  have g (v) := (L.gauge_dist q h v).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b v)) q)
  unfold fixed
  refine (join_dist ..).trans ((add_le_add ((join_dist ..).trans (c := r*ε + ε) ?_) (g _)).trans ?_)
  · rw [reverse_dist]
    exact add_le_add (g _) (h e)
  exact le_of_eq (by ring)

end KSVacuum.Haar.Forest
