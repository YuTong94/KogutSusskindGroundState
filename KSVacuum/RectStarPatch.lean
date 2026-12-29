import KSVacuum.RectStarRegular

/-!
# A fixed product of closed balls with a smaller solution branch for each pitch
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}
variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

structure Patch (k : ℕ) where
  solve : Coeff k → Angles
  radius : ℝ
  free : ℝ
  positive : 0 < radius
  free_pos : 0 < free
  smaller : free < radius
  center : solve 1 = 0
  smooth : ∀ C, ‖C - 1‖ ≤ free → ContDiffAt ℝ ω solve C
  bound : ∀ C, ‖C - 1‖ ≤ free → ‖solve C‖ < radius/2
  right : ∀ C, ‖C - 1‖ ≤ free → equation C (solve C) = 0
  left : ∀ C Y, ‖C - 1‖ ≤ free → ‖Y‖ ≤ radius → equation C Y = 0 → solve C = Y
  regular : ∀ (C : Coeff k) Y, ‖C - 1‖ ≤ free → ‖Y‖ ≤ radius → Good C Y
  moving : ∀ (C : Coeff k) Y, ‖C - 1‖ ≤ free → ‖Y‖ ≤ radius →
    ∀ᶠ Z in 𝓝 (0 : Angles), Good (recenter C Y) Z

theorem patch_exists (hk : 0 < k) : Nonempty (Patch k) := by
  obtain ⟨s,h⟩ := local_solution hk
  obtain ⟨R,hR,g⟩ := Metric.eventually_nhds_iff.mp (((good_near hk).and h.unique).and (good_recenter_near hk))
  have b := h.smooth.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖s 1‖ < R/2/2 by rw [h.center,norm_zero]; positivity))
  obtain ⟨r,hr,m⟩ := Metric.eventually_nhds_iff.mp
    (h.solves.and (b.and (h.smooth.eventually (by simp))))
  let t := min (r/2) (R/4)
  have a : t ≤ R/4 := min_le_right _ _
  have c : t ≤ r/2 := min_le_left _ _
  have u (C : Coeff k) (e : ‖C-1‖ ≤ t) : dist C 1 < r := by
    rw [dist_eq_norm]; linarith
  have v (C : Coeff k) (Y : Angles) (e : ‖C-1‖ ≤ t) (l : ‖Y‖ ≤ R/2) :
      dist (C,Y) ((1,0) : Coeff k × Angles) < R := by
    rw [Prod.dist_eq,max_lt_iff]
    simp only [dist_eq_norm,sub_zero]
    constructor <;> linarith
  exact ⟨⟨s,R/2,t,by positivity,by unfold t; positivity,by linarith,h.center,
    fun C e => (m (u C e)).2.2,fun C e => (m (u C e)).2.1,fun C e => (m (u C e)).1,
    fun C Y e l => (g (v C Y e l)).1.2,fun C Y e l => (g (v C Y e l)).1.1,
    fun C Y e l => (g (v C Y e l)).2⟩⟩

def patch (hk : 0 < k) : Patch k := Classical.choice (patch_exists hk)

theorem Patch.success (L : Patch k) (h : ‖C - 1‖ ≤ L.free) : Good C (L.solve C) :=
  L.regular _ _ h ((L.bound C h).le.trans (half_le_self L.positive.le))

end KSVacuum.Haar.Forest.Rect.StarBlock
