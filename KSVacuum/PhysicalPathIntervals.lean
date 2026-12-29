import KSVacuum.MicroLocalCompact
import KSVacuum.FiniteCount
import KSVacuum.MicroReduction

/-!
# The unpinning leg and the remaining large-count weak endpoint
-/

noncomputable section
open Filter
namespace KSVacuum.Physical

open Haar.Forest.Rect.Mesh.MicroSlice

variable {m : ℕ} {hm : 1 < m} {X c : ℝ}

/-- The only region approaching zero that the compact and small-count
estimates leave uncovered. The scale m is fixed before choosing x. -/
def LargeCounts (hm : 1 < m) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ Weak.small (fun x => ∀ {N : ℕ} (n : Size N),
    (m:ℝ)^2 * Weak.R x^2 ≤ N → γ ≤ gap n.pos hm x 1)

/-- At any prescribed positive coupling the whole unpinning leg has
a positive infimum, including the physical endpoint u = 0. -/
theorem interval_unpinning (d : BareCompact hm X X) (hX : 0 < X) :
    0 < sInf (unpinning hm X) := by
  have f : Size 4 := ⟨⟨2,rfl⟩,le_rfl⟩
  refine (intervalBound_pos d.K d.w hX).trans_le (le_csInf
    (show (unpinning hm X).Nonempty from ⟨_,4,f,0,le_rfl,zero_le_one,rfl⟩) ?_)
  rintro _ ⟨N,n,u,hu,hu',rfl⟩
  exact d.explicit hX n (X,u) ⟨⟨le_rfl,le_rfl⟩,hu,hu'⟩

theorem dyadic_unpinning :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ (hm : 1 < 2^j) (X : ℝ),
      0 < X → 0 < sInf (unpinning hm X) := by
  filter_upwards [dyadic_boxes] with j h
  exact ⟨h.1,fun hm X hx => interval_unpinning (h.2 hm X hx X).some hx⟩

/-- A lower bound at the large-count weak endpoint is necessary and
sufficient for the entire path. The same endpoint estimate works for
every final coupling, with the resulting path bound allowed to vary. -/
theorem gap_iff_large (v : Parameters m c) (hm : 1 < m) (hX : 0 < X) :
    (∃ γ, PathBound hm X γ) ↔ LargeCounts hm := by
  constructor
  · rintro ⟨γ,g⟩
    refine ⟨γ,g.positive,min X (1/2),lt_min hX (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num),?_⟩
    intro x hx h N n _
    exact g.first n hx (h.trans (min_le_left _ _))
  · rintro ⟨γ,hγ,w⟩
    have h : 36 ≤ m := (by decide : 36 ≤ 100).trans v.large
    refine bare_path hX (lt_min (show (0:ℝ) < 7/10 by norm_num) hγ) ?_
      (fun x₀ hx₀ _ => v.compact hm hx₀ X)
    apply ((small_count hm h).and w).mono
    rintro x _ _ ⟨f,g⟩ N n
    rcases lt_or_ge (N:ℝ) ((m:ℝ)^2 * Weak.R x^2) with b|b
    · exact (min_le_left _ _).trans (f n.pos (by have := n.four; omega) b)
    · exact (min_le_right _ _).trans (g n b)

theorem path_of_weak (v : Parameters m c) (w : Microscopic.WeakInput hm) (hX : 0 < X) :
    ∃ γ, PathBound hm X γ ∧ γ ≤ sInf (pinned hm X) ∧ γ ≤ sInf (unpinning hm X) := by
  have h : 36 ≤ m := (by decide : 36 ≤ 100).trans v.large
  obtain ⟨γ,q⟩ := bare_path hX (lt_min (show (0:ℝ) < 7/10 by norm_num) (Weak.positive w.q))
    (w.weak_gap h) (fun x₀ hx₀ _ => v.compact hm hx₀ X)
  exact ⟨γ,q,q.infima hX⟩

end KSVacuum.Physical
