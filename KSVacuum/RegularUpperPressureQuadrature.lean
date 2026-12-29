import KSVacuum.RegularUpperPressureTrace
import KSVacuum.RegularUpperPressureAtoms

/-!
# Positive finite quadrature of an arbitrary plane cycle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix
namespace MicroSlice
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : SimpleFunc Ω Ω)
  {M : ℕ} [NeZero M]

def atomMatrix (K : Ω → Ω → ℝ) : Matrix g.range g.range ℝ :=
  Matrix.of fun i j => √(atomWeight μ g i) * K i.val j.val * √(atomWeight μ g j)

theorem atom_flip (K : Ω → Ω → ℝ) :
    atomMatrix μ g (Function.swap K) = (atomMatrix μ g K)ᵀ := by
  ext i j
  simp only [atomMatrix,of_apply,Function.swap,transpose_apply]
  ring

theorem atom_gram [MetricSpace Ω] {K : Ω → Ω → ℝ} (h : Kernel K) :
    (atomMatrix μ g K).PosSemidef := by
  let d := diagonal fun i : g.range => √(atomWeight μ g i)
  have a := (h.gram g.range Subtype.val).conjTranspose_mul_mul_same d
  convert a using 1
  ext i j
  simp [atomMatrix,d,diagonal_mul,mul_diagonal]

theorem atom_product (F : ZMod M → Ω → Ω → ℝ) (y : ZMod M → g.range) :
    (∏ i, atomMatrix μ g (F i) (y i) (y (i+1))) =
      (∏ i, atomWeight μ g (y i)) * word F (fun i => (y i).val) := by
  let d (i : ZMod M) := √(atomWeight μ g (y i))
  have h : (∏ i, d (i+1)) = ∏ i, d i := Equiv.prod_comp (Equiv.addRight (1 : ZMod M)) d
  have w : (∏ i, d i) * (∏ i, d i) = ∏ i, atomWeight μ g (y i) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => mul_self_sqrt (measureReal_nonneg)
  change (∏ i, d i * F i (y i).val (y (i+1)).val * d (i+1)) = _
  rw [prod_mul_distrib,prod_mul_distrib,h,mul_right_comm,w]
  rfl

theorem atom_cycle [IsFiniteMeasure μ] (F : ZMod M → Ω → Ω → ℝ) :
    cycleTrace (fun i => atomMatrix μ g (F i)) =
      ∫ x, word F (fun i => g (x i)) ∂Measure.pi (fun _ : ZMod M => μ) := by
  rw [trace_cycle,atom_integral μ g (word F)]
  exact sum_congr (Finset.ext fun _ => by simp) fun y _ => atom_product μ g F y

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
