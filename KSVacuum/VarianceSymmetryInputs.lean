import KSVacuum.VarianceSymmetryInverse
import KSVacuum.VarianceSymmetryTriples

/-!
# Invariance of the variance polynomial under local equivalence of the classical well and the lower orders
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Matrix Hessian Hessian.Coordinates Radial
variable {I : Type} [Fintype I] [DecidableEq I] {T : Space I →L[ℝ] Space I}
  {f g : Space I → ℝ} {R α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid (I × Fin 3)}
  (p : Well G α c M V R L k f) (q : Well G α c M V R L k g)
  (r : 0 < R) (b : R ≤ cubeSize V α c M L k)
  (hf : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ f x)
  (hg : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ g x)
  (e : Hessian.Coordinates.point R g = T (Hessian.Coordinates.point R f)) (h : f =ᶠ[𝓝 (Hessian.Coordinates.point R f)] g ∘ T)
  (d : Orthogonal T)
variable {U W : Fields (I × Fin 3)}

include e in
omit [DecidableEq I] in
theorem shifted_germ {A B : Space I → ℝ} (v : A =ᶠ[𝓝 (Hessian.Coordinates.point R f)] B ∘ T) :
    Hessian.Coordinates.shifted R f A =ᶠ[𝓝 0] Hessian.Coordinates.shifted R g B ∘ T := by
  have l : Tendsto (fun x => Hessian.Coordinates.point R f + x) (𝓝 (0 : Space I)) (𝓝 (Hessian.Coordinates.point R f)) := by
    have u : Continuous (fun x => Hessian.Coordinates.point R f + x) := by fun_prop
    simpa only [add_zero] using u.tendsto 0
  filter_upwards [l.eventually v] with x hx
  rw [Function.comp_apply,Hessian.Coordinates.shifted,Hessian.Coordinates.shifted,e,← map_add]
  exact hx

include p q r hf hg e h d

theorem sources_germ (j : ℕ) (v : U j =ᶠ[𝓝 (Hessian.Coordinates.point R f)] W j ∘ T) :
    source R f U j =ᶠ[𝓝 0] source R g W j ∘ T := by
  have a := shifted_germ e v
  unfold source
  split
  · exact a.add (log_germ p q r hf hg e h d)
  exact a

include b

theorem inputs_germ (j : ℕ) (v : U j =ᶠ[𝓝 (Hessian.Coordinates.point R f)] W j ∘ T) :
    inputs V α c M R k f U j =ᶠ[𝓝 0] inputs V α c M R k g W j ∘ T := by
  rw [p.input_formula r b hf,q.input_formula r b hg]
  have l := p.clip_pos r
  have a := truncate_near (I := I) l 0 (by rw [norm_zero]; exact half_pos l)
  have t : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  have y := (stationary_inverse p r b hf).1
  filter_upwards [a,t.eventually a,inverse_germ p q r b hf e h d,
    y.eventually (sources_germ p q r hf hg e h d j v)] with x hx ht hy hz
  simp only [Function.comp_apply,id_eq] at hx ht hy hz ⊢
  rw [hx,ht,hz,hy]

theorem inputs_polynomial
    (w : ∀ i, ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ (W i) x)
    (v : ∀ i ≤ 3, U i =ᶠ[𝓝 (Hessian.Coordinates.point R f)] W i ∘ T) (z : ℝ) :
    polynomial (inputs V α c M R k f U) z = polynomial (inputs V α c M R k g W) z :=
  d.polynomial_germ (q.regular_inputs r b hg w)
    (fun j hj => inputs_germ p q r b hf hg e h d j (v j hj)) z

end KSVacuum.Perturbed.Variance
