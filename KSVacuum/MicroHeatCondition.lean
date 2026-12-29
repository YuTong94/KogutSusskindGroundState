import KSVacuum.MicroHeatFiber
import KSVacuum.MicroHeatTilt

/-!
# Conditioning on all paths except one link
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Survival
open Quadrature.Hopf

variable {I Ω : Type} [Fintype I]

def density (W : (I → Ω) → ℝ) (d : I → Ω → ℝ) (x : I → Ω) := W x * ∏ i, d i (x i)

def Oscillation (L : ℝ) (W : (I → Ω) → ℝ) :=
  ∀ (i : I) (x y : I → Ω), (∀ j, j ≠ i → x j = y j) → W x ≤ L * W y

variable [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] [Nonempty Ω]
  {W : (I → Ω) → ℝ} {d : I → Ω → ℝ}

omit [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [Nonempty Ω] in
theorem density_cont (w : Continuous W) (h : ∀ i, Continuous (d i)) :
    Continuous (density W d) :=
  w.mul (continuous_finsetProd _ fun i _ => (h i).comp (continuous_apply i))

variable [DecidableEq I]

omit [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [Nonempty Ω] in
theorem split_density (i : I) (y : Others i Ω) (x t : Ω) :
    density W d (join i y t) =
      W (join i y t) * (∏ j ∈ univ.erase i, d j (join i y x j)) * d i t := by
  rw [density,← prod_erase_mul _ _ (mem_univ i),join_same,← mul_assoc]
  congr 2
  refine prod_congr rfl fun j h => ?_
  rw [join_other i y t j (mem_erase.mp h).1,join_other i y x j (mem_erase.mp h).1]

omit [SecondCountableTopology Ω] in
theorem conditional (μ : Measure Ω) [IsFiniteMeasure μ] {D : Set Ω} (hD : MeasurableSet D)
    (w : Continuous W) (hw : ∀ z, 0 ≤ W z) (hd : ∀ i z, 0 ≤ d i z)
    {L ξ : ℝ} (p : 0 ≤ L) (h : 0 ≤ ξ) (osc : Oscillation L W)
    (i : I) (f : Continuous (d i))
    (tail : (∫ x in Dᶜ, d i x ∂μ) ≤ ξ * ∫ x, d i x ∂μ)
    (y : Others i Ω) :
    (1 - L * ξ) * (∫ t, density W d (join i y t) ∂μ) ≤
      ∫ t in D, density W d (join i y t) ∂μ := by
  let x := Classical.arbitrary Ω
  let c := ∏ j ∈ univ.erase i, d j (join i y x j)
  have g : 0 ≤ c := prod_nonneg fun j _ => hd j _
  simp_rw [split_density (W := W) (d := d) i y x]
  refine tilted μ hD (W := fun t => W (join i y t) * c)
    ((w.comp (join_continuous i y)).mul continuous_const) f
    (fun t => mul_nonneg (hw _) g) (hd i) p h ?_ tail
  intro z r
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (osc i _ _ fun j e =>
    (join_other i y z j e).trans (join_other i y r j e).symm) g

end Survival

end KSVacuum.Physical.PW.Micro
