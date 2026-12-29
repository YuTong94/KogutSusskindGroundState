import KSVacuum.CoverKernelReflectMarked
import KSVacuum.CoverKernelReflectTransfers

/-!
# Convergence of arbitrary bounded nonnegative Borel observations on the sampled links
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

open Quadrature.Hopf
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {K : Layer N M → Layer N M → ℝ} {F : (Edge N M T → GroupQ) → ℝ}

theorem marked_box (c : Continuous (uncurry K)) (p : ∀ A B, 0 ≤ K A B) :
    (∫ U, F U ∂boxMeasure T K) = markedMass K F := by
  unfold markedMass boxMeasure
  rw [show density (T := T) K = (fun U => ENNReal.ofReal (torus K U))
    from funext (torus_density p)]
  rw [integral_withDensity_eq_integral_toReal_smul
    (torus_continuous c).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with U
  rw [ENNReal.toReal_ofReal (torus_nonneg p U),smul_eq_mul,mul_comm]

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1)
include ha hs h

theorem split_bound (n : ℕ) : a*(s/2^n) ≤ 1 := by
  rw [← mul_div_assoc]
  exact (div_le_self (by positivity) (one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2))).trans
    (by linarith only [h])

theorem split_mass (m : Measurable F) (n : ℕ) :
    markedMass (magneticStep a (s/2^n) spatialPotential)
      (F ∘ @thin N M (T*2^n) T (2^n)) =
    markedMass (dyadicKernel a spatialPotential n s) F := by
  have u : a*s ≤ 1 := by linarith only [h]
  have w := dyadic_law (N := N) (M := M) (T := T) ha hs u n rfl
  have e := integral_map (μ := boxMeasure (T*2^n)
    (magneticStep a (s/2^n) spatialPotential)) w.measurable.aemeasurable m.aestronglyMeasurable
  rw [w.map_eq] at e
  rw [← marked_box (magnetic_continuous ha (by positivity) spatialPotential_continuous)
    (fun A B => (magnetic_range ha (by positivity) (fun Z => (spatialPotential_range Z).1)
      (split_bound ha hs h n) A B).1)]
  rw [← marked_box (dyadic_continuous ha hs spatialPotential_continuous n)
    (fun A B => (dyadic_range ha hs spatialPotential_continuous
      (fun Z => (spatialPotential_range Z).1) u n A B).1)]
  exact e.symm

theorem split_limit (b : BoundedMark F) :
    Tendsto (fun n : ℕ => markedMass (magneticStep a (s/2^n) spatialPotential)
      (F ∘ @thin N M (T*2^n) T (2^n))) atTop
      (𝓝 (markedMass (kernelLimit a s spatialPotential) F)) := by
  have u : a*s ≤ 1 := by linarith only [h]
  have c (n : ℕ) := dyadic_continuous (I := SpatialEdge N M) ha hs spatialPotential_continuous n
  have r (n : ℕ) (A B : Layer N M) := dyadic_range ha hs spatialPotential_continuous
    (fun Z => (spatialPotential_range Z).1) u n A B
  obtain ⟨C,bc⟩ := b.bounded
  have d (U) : ‖F U‖ ≤ C := by rw [Real.norm_of_nonneg (b.nonneg U)]; exact bc U
  simp_rw [split_mass ha hs h b.measurable,markedMass]
  refine tendsto_integral_of_dominated_convergence (fun U => F U * torus (freeDensity (a*s)) U)
    (fun n => b.measurable.aestronglyMeasurable.mul (torus_continuous (c n)).aestronglyMeasurable)
    ((int_compact (torus_continuous (free_continuous (mul_pos ha hs)))).bdd_mul
      b.measurable.aestronglyMeasurable (Eventually.of_forall d)) ?_
    (Eventually.of_forall fun U => tendsto_const_nhds.mul (torus_dyadic ha hs h U))
  intro n
  filter_upwards with U
  rw [Real.norm_of_nonneg (mul_nonneg (b.nonneg U) (torus_nonneg (fun A B => (r n A B).1) U))]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => (r n _ _).1) (fun _ _ => (r n _ _).2)) (b.nonneg U)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
