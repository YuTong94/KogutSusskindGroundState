import KSVacuum.CoverKernelReflectQuadratic
import KSVacuum.CoverKernelReflectAverage

/-!
# Preservation of positivity by independent boundary averaging
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

open Quadrature.Hopf
variable {Ω X : Type} [MetricSpace Ω] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {K : Ω → Ω → ℝ} (p : Gram K) (s : ∀ x y, K x y = K y x)
  (c : Continuous (uncurry K)) (f : Ω → X → Ω) (w : ∀ x, Continuous (f x))

def bothSides (K : Ω → Ω → ℝ) (f : Ω → X → Ω) (x y : Ω) :=
  ∫ z : X × X, K (f x z.1) (f y z.2) ∂μ.prod μ

omit [MetricSpace Ω] [BorelSpace X] in
include s in
theorem bothSides_symm (x y : Ω) :
    bothSides μ K f x y = bothSides μ K f y x := by
  rw [bothSides,bothSides,← integral_prod_swap (μ := μ) (ν := μ)]
  apply integral_congr_ae
  filter_upwards with z
  exact s _ _

include p s c w in
theorem Gram.both : Gram (bothSides μ K f) := by
  apply Gram.of_quadratic (bothSides_symm μ s f)
  intro I _ x u
  let F (i j : I) (z : X × X) :=
    u i * (K (f (x i) z.1) (f (x j) z.2) * u j)
  have a (i j : I) : Continuous (F i j) :=
    continuous_const.mul ((c.comp (((w (x i)).comp continuous_fst).prodMk
      ((w (x j)).comp continuous_snd))).mul continuous_const)
  have b : Continuous (fun z => ∑ i, ∑ j, F i j z) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => a i j
  have d : 0 ≤ ∫ z, ∑ i, ∑ j, F i j z ∂μ.prod μ :=
    average_positive μ (F := fun y z => ∑ i, ∑ j, F i j (y,z)) b
      (p.samples (fun i => f (x i)) u)
  rw [integral_finsetSum _ (fun i _ => int_compact
    (continuous_finsetSum _ fun j _ => a i j))] at d
  have r (i : I) : (∫ z, ∑ j, F i j z ∂μ.prod μ) =
      ∑ j, u i * (bothSides μ K f (x i) (x j) * u j) := by
    rw [integral_finsetSum _ (fun j _ => int_compact (a i j))]
    simp only [F,integral_const_mul,integral_mul_const,bothSides]
  simpa only [r] using d

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
