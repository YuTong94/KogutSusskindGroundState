import KSVacuum.VarianceWeight

/-!
# Differentiating the change of variance on the open time interval
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def radius (t : ℝ) := √(1-t)

def shrink (t : ℝ) := -1/(2*radius t)

def test (U : Fields I) (z t : ℝ) (x : I → ℝ) := solution U z t (radius t • x)

def slope (U : Fields I) (z t : ℝ) (x : I → ℝ) :=
  change U z t (radius t • x) + shrink t * dilation (solution U z t) (radius t) x

theorem radius_pos (ht : t < 1) : 0 < radius t := sqrt_pos.mpr (sub_pos.mpr ht)

theorem radius_cont : Continuous radius := by unfold radius; fun_prop

theorem shrink_cont (ht : t < 1) : ContinuousAt shrink t :=
  continuousAt_const.div (continuousAt_const.mul radius_cont.continuousAt)
    (mul_ne_zero two_ne_zero (radius_pos ht).ne')

theorem radius_deriv (ht : t < 1) : HasDerivAt radius (shrink t) t :=
  ((hasDerivAt_id' t).const_sub 1).sqrt (sub_pos.mpr ht).ne'

theorem moving_path {F : ℝ → (I → ℝ) → ℝ} (h : DifferentiableAt ℝ (Function.uncurry F) (t,x))
    {g : ℝ → I → ℝ} {v : I → ℝ} (e : g t = x)
    (q : HasDerivAt g v t) (a : HasDerivAt (fun r => F r x) D t) :
    HasDerivAt (fun r => F r (g r)) (D + fderiv ℝ (F t) x v) t := by
  subst x
  let L := fderiv ℝ (Function.uncurry F) (t,g t)
  have d : HasFDerivAt (Function.uncurry F) L (t,g t) := h.hasFDerivAt
  have j := d.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk q)
  have b₁ := d.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (g t)))
  have b : D = L (1,0) := a.unique b₁
  have u : fderiv ℝ (F t) (g t) v = L (0,v) := by
    have m := d.comp (g t) ((hasFDerivAt_const (𝕜 := ℝ) t (g t)).prodMk (hasFDerivAt_id _))
    exact congrArg (fun A : (I → ℝ) →L[ℝ] ℝ => A v) m.fderiv
  rw [b,u,← map_add,show ((1,0) : ℝ × (I → ℝ)) + (0,v) = (1,v) by simp]
  exact j

theorem Data.test_deriv (h : Data p U) (z : ℝ) (ht : t < 1) (x : I → ℝ) :
    HasDerivAt (fun r => test U z r x) (slope U z t x) t := by
  have a := moving_path (F := solution U z) ((h.smooth_solution z).contDiffAt.differentiableAt
    (by simp)) rfl ((radius_deriv ht).smul_const x) (solution_deriv U z t _)
  rw [map_smul,smul_eq_mul] at a
  rw [slope,dilation_eq]
  exact a

end KSVacuum.Perturbed.Variance
