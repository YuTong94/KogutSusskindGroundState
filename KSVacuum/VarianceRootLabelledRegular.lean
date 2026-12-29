import KSVacuum.VarianceRootLabelledMorse

/-!
# Qualitative smoothness of the radial and spectral data in mixed coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {E A J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype A] [Fintype J] [DecidableEq J] {G : Hessian.Grid J}
  {k : ℕ} {H V α c U R D : ℝ} {K L : ℕ → ℝ} {T : E → (J → ℝ) → ℝ}
  (a : MixedChart G H α c U V R D k K L T) (h : 0 < H) (q : (A → ℝ) →L[ℝ] E)

def asPair (q : (A → ℝ) →L[ℝ] E) (J : Type) [Fintype J] :
    ((J ⊕ A) → ℝ) →L[ℝ] E × (J → ℝ) :=
  (q.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inr i))).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i))

omit [DecidableEq J] [Fintype A] in
theorem asPair_near {B : ℝ} (v : 0 < B) (z : 0 < H) :
    ∀ᶠ y in 𝓝 0, asPair q J y ∈ ball 0 H ×ˢ ball 0 B := by
  have t := (asPair q J).continuous.tendsto 0
  rw [map_zero] at t
  exact t.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds
    ⟨mem_ball_self z,mem_ball_self v⟩)

omit [DecidableEq J] in
theorem smooth_component {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Q : U → Mat J} {x : U} (b : ContDiffAt ℝ ∞ (fun y => linear (Q y)) x) (i j : J) :
    ContDiffAt ℝ ∞ (fun y => Q y i j) x := by
  have z := (readOp i j).contDiff.contDiffAt.comp x b
  simpa only [Function.comp_def,read_linear] using z

namespace MixedChart
include a h

omit [DecidableEq J] in
theorem regular_radial :
    ∀ᶠ y in 𝓝 0, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j,
      ContDiffAt ℝ ∞ (fun z : ((J ⊕ A) → ℝ) × ℝ => radialMatrix R (T ∘ q) z.1 z.2 i j) (y,t) := by
  filter_upwards [asPair_near (J := J) q (half_pos a.radius) h] with y hy
  intro t ht i j
  have u := a.smooth_weight (asPair q J y) hy t ht
  have w : ContDiffAt ℝ ∞ (fun z : ((J ⊕ A) → ℝ) × ℝ => (asPair q J z.1,z.2)) (y,t) :=
    (((asPair q J).contDiff.contDiffAt).comp (y,t) contDiffAt_fst).prodMk contDiffAt_snd
  have v := u.comp (f := fun z : ((J ⊕ A) → ℝ) × ℝ => (asPair q J z.1,z.2)) (y,t) w
  exact smooth_component (Q := fun z : ((J ⊕ A) → ℝ) × ℝ =>
    radialMatrix R (T ∘ q) z.1 z.2) v i j

omit [DecidableEq J] in
theorem regular_average : PositiveNear 0 (meanMatrix R (T ∘ q)) := by
  filter_upwards [asPair_near (J := J) q (half_pos a.radius) h] with y hy
  refine ⟨(a.well _ hy.1).averaged_family.definite (ball_subset_closedBall hy.2),fun i j => ?_⟩
  have w := (a.average hy.1 hy.2).smooth.comp (f := asPair q J) y (asPair q J).contDiff.contDiffAt
  exact smooth_component (Q := meanMatrix R (T ∘ q)) w i j

theorem regular_segment :
    ∀ᶠ y in 𝓝 0,
      (∀ i j, ContDiffAt ℝ ∞ (fun z => CFC.sqrt (meanMatrix R (T ∘ q) z) i j) y) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun z => forwardJac R (T ∘ q) z i j) y) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, (blend (CFC.sqrt (meanMatrix R (T ∘ q) y))
        (forwardJac R (T ∘ q) y) t).det ≠ 0) := by
  filter_upwards [asPair_near (J := J) q (half_pos a.radius) h] with y hy
  have w : ContDiffAt ℝ ∞ (asPair q J) y := (asPair q J).contDiff.contDiffAt
  have d := (a.principal hy.1 hy.2).smooth.comp (f := asPair q J) y w
  have e := (a.differential hy.1 hy.2).smooth.comp (f := asPair q J) y w
  exact ⟨smooth_component (Q := fun z => CFC.sqrt (meanMatrix R (T ∘ q) z)) d,
    smooth_component (Q := forwardJac R (T ∘ q)) e,
    fun _ ht => unit_of_lower (a.segment_lower hy.1 hy.2 ht)⟩

end MixedChart

end KSVacuum.Perturbed.Variance.Roots
