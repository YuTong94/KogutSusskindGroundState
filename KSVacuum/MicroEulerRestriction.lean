import KSVacuum.MicroEulerInvariant

/-!
# Intertwining a boundary problem and its real restriction
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E G : Type} [NormedAddCommGroup E] [CompleteSpace E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [CompleteSpace G] [NormedSpace ℝ G]
  {A B : E} {r : ℝ}
  {Q : C(I,E) → C(I,E) → C(I,E)} {R : C(I,G) → C(I,G) → C(I,G)}
  {f : E →L[ℝ] G} {g : G →L[ℝ] E}

def Intertwines (f : E →L[ℝ] G) (Q : C(I,E) → C(I,E) → C(I,E))
    (R : C(I,G) → C(I,G) → C(I,G)) :=
  ∀ p w, post f (Q p w) = R (post f p) (post f w)

variable (t : Intertwines f Q R)
include t

theorem Intertwines.iter (A B : E) (w : C(I,E)) :
    post f (update A B Q w) = update (f A) (f B) R (post f w) := by
  rw [update,post_velocity,t _ _,post_position,update]

omit [CompleteSpace E] [CompleteSpace G] in
theorem Intertwines.solution {p w : C(I,E)} (h : Solves A B Q p w) :
    Solves (f A) (f B) R (post f p) (post f w) := by
  refine ⟨congrArg f h.first,congrArg f h.last,h.path.map f,?_⟩
  rw [← t p w]
  exact h.equation.map f

variable (c : IsClosed (Set.range (post f))) (a : Inside (update (f A) (f B) R) r)
include c a

theorem Intertwines.speed_mem :
    speed (f A) (f B) R r ∈ Set.range (post f) := by
  apply a.mem c ⟨0,map_zero _⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨_,t.iter A B w⟩

theorem Intertwines.real_solution (e : Function.LeftInverse g f) :
    Solves A B Q (post g (arc (f A) (f B) R r)) (post g (speed (f A) (f B) R r)) := by
  obtain ⟨w,hw⟩ := t.speed_mem c a
  have b := selected_solves a
  unfold arc at b ⊢
  rw [← hw,← post_position] at b ⊢
  have k (v : C(I,E)) : post g (post f v) = v :=
    ContinuousMap.ext fun _ => e _
  rw [k,k]
  refine ⟨start _ _,e.injective ?_,position_rate _ _,?_⟩
  · exact b.last
  have z := b.equation.map g
  rw [← t _ _,k,k] at z
  exact z

end KSVacuum.Physical.MicroEuler
