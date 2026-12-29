import KSVacuum.MicroEulerBounds

/-!
# Closed invariant subspaces of the velocity iteration
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
  {F : E → E} {r : ℝ} {S : Set E}

theorem Inside.mem (h : Inside F r) (c : IsClosed S) (z : 0 ∈ S)
    (m : Set.MapsTo F S S) : branch F r ∈ S := by
  let T := closedBall (0:E) r ∩ S
  have p : Set.MapsTo F T T := by
    intro x hx
    refine ⟨?_,m hx.2⟩
    have b := hx.1
    rw [mem_closedBall,dist_zero_right] at b ⊢
    exact (h.bound x b).trans (half_le_self h.pos.le)
  have u : ContractingWith (1/2 : ℝ≥0) (p.restrict F T T) :=
    ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr (fun x y =>
      h.lipschitz.dist_le_mul _ x.2.1 _ y.2.1)⟩
  have a : (0:E) ∈ T := ⟨mem_closedBall_self h.pos.le,z⟩
  obtain ⟨x,hx,e,_⟩ := ContractingWith.exists_fixedPoint'
    (isClosed_closedBall.inter c).isComplete p u a (edist_ne_top _ _)
  have b := hx.1
  rw [mem_closedBall,dist_zero_right] at b
  rw [h.unique b e]
  exact hx.2

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ G]

def post (f : E →L[ℝ] G) : C(I,E) →L[ℝ] C(I,G) :=
  ContinuousLinearMap.compLeftContinuous ℝ I f

omit [CompleteSpace E] in
theorem post_apply (f : E →L[ℝ] G) (p : C(I,E)) (t : I) :
    post f p t = f (p t) := rfl

omit [CompleteSpace E] in
theorem Rate.map {p w : C(I,E)} (d : Rate p w) (f : E →L[ℝ] G) :
    Rate (post f p) (post f w) := by
  intro t
  exact f.hasFDerivAt.comp_hasDerivWithinAt _ (d t)

variable [CompleteSpace G] (f : E →L[ℝ] G) (A B : E) (w : C(I,E))

theorem post_position :
    post f (position A w) = position (f A) (post f w) := by
  have h := ((position_rate A w).map f).recover
  rw [post_apply,start] at h
  exact h

theorem post_velocity :
    post f (velocity A B w) = velocity (f A) (f B) (post f w) := by
  apply ((position_rate A (velocity A B w)).map f).boundary ((velocity_rate A B w).map f)
  · rw [post_apply,start]
  rw [post_apply,finish]

end KSVacuum.Physical.MicroEuler
