import KSVacuum.TheoremOneThreshold
import KSVacuum.ScheduleExistence

/-!
# Combining the explicit constants of §§3–4 with the preparation schedule
-/

noncomputable section
open Real
namespace KSVacuum.TheoremOne
open Physical Physical.Microscopic

set_option maxRecDepth 8000

variable {N m : ℕ} {hm : 1 < m} {x₀ X : ℝ}

theorem compact_bound (d : CompactInput hm x₀ X) (hx : 0 < x₀) (n : Size N)
    {x u : ℝ} (h : x ∈ Set.Icc x₀ X) (k : u ∈ Set.Icc (0:ℝ) 1) :
    intervalBound d.K d.w x₀ ≤ gap n.pos hm x u :=
  d.bare.explicit hx n (x,u) ⟨h,k⟩

def jointBound (d : CompactInput hm x₀ X) :=
  min (log 2 / 41) (intervalBound d.K d.w x₀)

theorem joint_path (d : CompactInput hm x₀ X) (hx : 0 < x₀) (hX : x₀ ≤ X)
    (hw : ∀ x, 0 < x → x ≤ x₀ → ∀ {N : ℕ} (d : Size N), log 2 / 41 ≤ gap d.pos hm x 1) :
    PathBound hm X (jointBound d) := by
  refine ⟨lt_min (by linarith [rational_floor]) (intervalBound_pos _ _ hx),
    (min_le_left _ _).trans (by linarith [log_two_lt_d9]),?_,?_⟩
  · intro N n x h h'
    rcases le_total x x₀ with a|a
    · exact (min_le_left _ _).trans (hw x h a n)
    · exact (min_le_right _ _).trans (compact_bound d hx n ⟨a,h'⟩ ⟨zero_le_one,le_rfl⟩)
  · intro N n u h h'
    exact (min_le_right _ _).trans (compact_bound d hx n ⟨hX,le_rfl⟩ ⟨h,h'⟩)

theorem at_forty (hX : 0 < X) (hm' : 36 ≤ m) (w : FiberInput hm)
    (ht : w.q.T = forty.T) :
    ∃ x₀, 0 < x₀ ∧ x₀ ≤ X ∧ ∀ d : CompactInput hm x₀ X,
      PathBound hm X (jointBound d) ∧
      jointBound d ≤ sInf (pinned hm X) ∧ jointBound d ≤ sInf (unpinning hm X) := by
  obtain ⟨x,hx,_,hw⟩ := small_box_of_fiber hm' w ht
  have h := lt_min hX hx
  refine ⟨_,h,min_le_left _ _,fun d => ?_⟩
  have a := joint_path d h (min_le_left _ _) (fun z hz h' =>
    hw z hz (h'.trans (min_le_right X x)))
  exact ⟨a,a.infima hX⟩

theorem quantitative (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (w : FiberInput hm) (ht : w.q.T = forty.T)
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (CompactInput hm x₀ X)) :
    ∃ x₀, 0 < x₀ ∧ x₀ ≤ X ∧ ∃ d : CompactInput hm x₀ X,
      0 < jointBound d ∧ jointBound d ≤ sInf (pinned hm X) ∧
      jointBound d ≤ sInf (unpinning hm X) ∧
      ∀ e : Poly.Enclosure X, ∃ a : FixedSchedule X, a.enclosure = e ∧ a.Correct hm hX := by
  obtain ⟨x₀,hx,h,d⟩ := at_forty hX hm' w ht
  obtain ⟨c⟩ := cpt x₀ hx h
  obtain ⟨b,l,r⟩ := d c
  exact ⟨x₀,hx,h,c,b.positive,l,r,path_schedule hX b hm' hd⟩

end KSVacuum.TheoremOne
