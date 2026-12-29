import KSVacuum.RectStarTriangular

/-!
# A two-sided analytic local branch for arbitrary nearby output errors
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (f : E × F → F) (x : E) (y : F)

structure Branch (solve : E × F → F) : Prop where
  center : solve (x,f (x,y)) = y
  smooth : ContDiffAt ℝ ω solve (x,f (x,y))
  right : ∀ᶠ z in 𝓝 (x,f (x,y)), f (z.1,solve z) = z.2
  left : ∀ᶠ z in 𝓝 (x,y), solve (z.1,f z) = z.2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem implicit_branch (h : ContDiffAt ℝ ω f (x,y)) {D : F →L[ℝ] F}
    (d : HasFDerivAt (fun q => f (x,q)) D y) (hd : Function.Injective D) :
    ∃ solve, Branch f x y solve := by
  have : CompleteSpace (E × F) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨L,e⟩ := augmented_inverse f x y (h.differentiableAt (by simp)) d hd
  have g : ContDiffAt ℝ ω (augmented f) (x,y) := contDiffAt_fst.prodMk h
  have n : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let u := g.localInverse (f' := L) e n
  have t := g.hasStrictFDerivAt (f' := L) e n
  refine ⟨fun z => (u z).2,?_,?_,?_,?_⟩
  · exact congrArg Prod.snd (g.localInverse_apply_image (f' := L) e n)
  · exact (g.to_localInverse (f' := L) e n).snd
  · have r : ∀ᶠ z in 𝓝 (x,f (x,y)), augmented f (u z) = z := t.eventually_right_inverse
    filter_upwards [r] with z hz
    have a := congrArg Prod.fst hz
    have b := congrArg Prod.snd hz
    change (u z).1 = z.1 at a
    change f (u z) = z.2 at b
    rw [← a,Prod.mk.eta,b]
  · have l : ∀ᶠ z in 𝓝 (x,y), u (augmented f z) = z := t.eventually_left_inverse
    exact l.mono fun _ hz => congrArg Prod.snd hz

end KSVacuum.Haar.Forest.Rect.StarBlock
