import KSVacuum.RectFlatCurl

/-!
# The quadratic plaquette law along any differentiable flat curve
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Folding
variable {k n m l r N M T : ℕ}
variable {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (i j : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]

def energy (A : Edge N M T → ℍ) := ∑ x, ∑ i, ∑ j, ‖curl x i j A‖^2

theorem Tangent.energy_limit (h : Tangent U A) :
    Tendsto (fun t => (t:ℝ)⁻¹^2 * ∑ x, squares (U t) x) (𝓝[≠] 0) (𝓝 (energy A)) := by
  simp only [squares,energy,Finset.mul_sum]
  refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => h.limit x i j

theorem Tangent.quadratic (h : Tangent U A) {C D : ℝ}
    (q : ∀ᶠ t : ℝ in 𝓝 0, t^2 * D ≤ C * ∑ x, squares (U t) x) :
    D ≤ C * energy A := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (h.energy_limit.const_mul C) ?_
  filter_upwards [self_mem_nhdsWithin,q.filter_mono nhdsWithin_le_nhds] with t ht w
  have u : t ≠ 0 := ht
  have b := mul_le_mul_of_nonneg_left w (sq_nonneg t⁻¹)
  rwa [← mul_assoc,← mul_pow,inv_mul_cancel₀ u,one_pow,one_mul,mul_left_comm] at b

end KSVacuum.Haar.Forest.Rect.Linearized
