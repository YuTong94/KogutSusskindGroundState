import KSVacuum.VarianceTheorem

/-!
# A common one-coordinate tilt bound for the four fixed input functions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

structure GradientPrice (U : Fields I) (D : ℝ) : Prop where
  pos : 0 ≤ D
  entries : ∀ n ≤ 3, ∀ i x, |grad i (U n) x| ≤ D

theorem Data.gradient_price (h : Data p U) (v : CompactRange p) :
    ∃ D, GradientPrice U D := by
  obtain ⟨B,b,c⟩ := finite_bound (J := Fin 4 × I) v
    (F := fun q => grad q.2 (U q.1)) fun q => (h q.1).derivative _
  exact ⟨B,b,fun n hn i x => c (⟨n,by omega⟩,i) x⟩

theorem Data.uniform_variation (h : Data p U) (g : GradientPrice U D)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Perturbed.Variation Set.univ (4*D) (cubic z U) := by
  apply Hessian.variation_of_axes convex_univ (mul_nonneg (by norm_num) g.pos)
    (fun x _ => (h.cubic_reg z).diff x)
  intro x _ i
  change |grad i (cubic z U) x| ≤ 4*D
  rw [h.grad_cubic]
  exact cubic_bound hz fun n hn => g.entries n hn i x

theorem Data.uniform_tilt [DecidableEq I] (h : Data p U) (v : CompactRange p)
    (g : GradientPrice U D) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Potential (4*D) (cubic z U) := by
  obtain ⟨B,_,b⟩ := (h.cubic_reg z).bounded v
  have e := h.uniform_variation g hz
  refine ⟨e.pos,(h.cubic_reg z).smooth.continuous,⟨-B,fun x => (abs_le.mp (b x)).1⟩,?_⟩
  intro x i t
  have j := e.estimate (x+Pi.single i t) (Set.mem_univ _) x (Set.mem_univ _)
  rw [sumDist_step] at j
  linarith

end KSVacuum.Perturbed.Variance
