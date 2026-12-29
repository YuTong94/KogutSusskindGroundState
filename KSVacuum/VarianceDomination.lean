import KSVacuum.VarianceTransport

/-!
# A locally integrable majorant for the derivative before taking the Gaussian trace
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

theorem norm_int (I : Type) [Fintype I] (hz : 0 < z) (hu : z ≤ 1) :
    Integrable (fun x : I → ℝ => ‖x‖ * density z x) := by
  have m : Integrable (fun x : I → ℝ => ∑ i, |x i| * density z x) :=
    integrable_finsetSum _ fun i _ => coord_int hz hu i
  apply m.mono' (show Continuous (fun x : I → ℝ => ‖x‖ * density z x) from
    continuous_norm.mul (density_cont z)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg x) (density_pos ..).le),
    ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (density_pos ..).le
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg (fun i _ => abs_nonneg (x i)))).mpr
  exact fun i => single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (mem_univ i)

theorem Data.majorant (h : Data p U) (v : CompactRange p) (hz : 0 < z) (hu : z ≤ 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ S ∈ 𝓝 t, S ⊆ Set.Ioo (0:ℝ) 1 ∧ ∃ G : (I → ℝ) → ℝ,
      Integrable G ∧ ∀ x, ∀ u ∈ S, ‖slope U z u x * density z x‖ ≤ G x := by
  obtain ⟨B,hb,b⟩ := family_bound v (h.smooth_change z).continuous (h.change_reg z)
  obtain ⟨C,hc,c⟩ := family_derivative_bound v (h.smooth_solution z) (h.solution_reg z)
  let K := |shrink t|+1
  have l : ∀ᶠ r in 𝓝 t, |shrink r| < K :=
    (shrink_cont ht.2).abs.eventually (gt_mem_nhds (by unfold K; linarith : |shrink t| < K))
  refine ⟨Set.Ioo 0 1 ∩ {u | |shrink u| < K},inter_mem (isOpen_Ioo.mem_nhds ht) l,
    Set.inter_subset_left,_,((density_int I hz).const_mul B).add
      ((norm_int I hz hu).const_mul (K*C)),?_⟩
  rintro x u ⟨q,w⟩
  have hu' := Set.Ioo_subset_Icc_self q
  have a := (c u hu' (radius u • x))
  have e := (fderiv ℝ (solution U z u) (radius u • x)).le_of_opNorm_le a x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (density_pos z x)]
  simp only [Pi.add_apply]
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (density_pos ..).le
  rw [slope,dilation_eq,mul_assoc]
  apply combine (b u hu' _)
  rw [abs_mul]
  exact mul_le_mul (le_of_lt w) e (abs_nonneg _) (by unfold K; positivity)

end KSVacuum.Perturbed.Variance
