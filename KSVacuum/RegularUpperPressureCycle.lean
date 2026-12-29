import KSVacuum.RegularUpperPressureBox

/-!
# Cycles of continuous transfer kernels
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix
namespace MicroSlice
variable {Ω : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {M : ℕ} [NeZero M]

/-- Positivity on each finite set of points on a single plane. -/
structure Kernel (K : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  continuous : Continuous (Function.uncurry K)
  gram : ∀ (I : Type) [Fintype I] (x : I → Ω),
    Matrix.PosSemidef (Matrix.of fun i j => K (x i) (x j))

def word (F : ZMod M → Ω → Ω → ℝ) (x : ZMod M → Ω) :=
  ∏ i, F i (x i) (x (i+1))

def cycle (μ : Measure Ω) (M : ℕ) [NeZero M] (F : ZMod M → Ω → Ω → ℝ) :=
  ∫ x, word F x ∂Measure.pi (fun _ : ZMod M => μ)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem word_continuous {F : ZMod M → Ω → Ω → ℝ}
    (h : ∀ i, Continuous (Function.uncurry (F i))) : Continuous (word F) := by
  unfold word
  apply continuous_finsetProd
  intro i _
  have t : Continuous (fun x : ZMod M → Ω => (x i, x (i+1))) :=
    (continuous_apply i).prodMk (continuous_apply (i+1))
  exact (h i).comp t

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
