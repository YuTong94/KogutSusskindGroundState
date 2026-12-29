import KSVacuum.RectJetTaylor
import KSVacuum.RectJetLine

/-!
# The sharp factorial Taylor remainder along the parent angle segment
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {d : ℕ} {C : ℝ} (X : E)

def directionalSum (F : E → ℝ) (d : ℕ) (X : E) :=
  ∑ i ∈ range (d+1), iteratedFDeriv ℝ i F 0 (fun _ => X) / (i.factorial : ℝ)

theorem line_jet (t : ℝ) (p : ContDiffAt ℝ d F (t • X)) :
    iteratedDeriv d (fun t : ℝ => F (t • X)) t =
      iteratedFDeriv ℝ d F (t • X) (fun _ => X) := by
  let g := (ContinuousLinearMap.id ℝ ℝ).smulRight X
  change iteratedDeriv d (F ∘ g) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,Jets.compose_right g (n := d) p,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [g]

theorem line_taylor (p : ContDiffAt ℝ d F 0) :
    taylorWithinEval (fun t : ℝ => F (t • X)) d (Set.Icc 0 1) 0 1 = directionalSum F d X := by
  rw [taylor_within_apply]
  refine sum_congr rfl fun i hi => ?_
  have e : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  have q : ContDiffAt ℝ i F ((0:ℝ) • X) := by
    rw [zero_smul]
    exact p.of_le (by exact_mod_cast e)
  have a : ContDiffAt ℝ i (fun t : ℝ => F (t • X)) 0 :=
    q.comp (f := fun t : ℝ => t • X) 0 (by fun_prop)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) a
    (Set.left_mem_Icc.mpr zero_le_one),line_jet X 0 q,zero_smul,smul_eq_mul,sub_zero,
    one_pow,mul_one,div_eq_inv_mul]

theorem line_remainder (p : ContDiffAt ℝ d F 0)
    (s : ContDiffOn ℝ (d+1) (fun t : ℝ => F (t • X)) (Set.Icc 0 1))
    (b : ∀ t ∈ Set.Ioo (0:ℝ) 1, |iteratedDeriv (d+1) (fun u : ℝ => F (u • X)) t| ≤ C) :
    |F X - directionalSum F d X| ≤ C / ((d+1).factorial : ℝ) := by
  have a : ContDiffOn ℝ (d+1) (fun t : ℝ => F (t • X)) (Set.uIcc 0 1) := by
    rwa [Set.uIcc_of_le zero_le_one]
  obtain ⟨t,ht,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := d) (show (0:ℝ) ≠ 1 by norm_num) a
  rw [Set.uIoo_of_lt zero_lt_one] at ht
  rw [Set.uIcc_of_le zero_le_one,line_taylor X p,one_smul,sub_zero,one_pow,mul_one] at e
  rw [e,abs_div,abs_of_nonneg (by positivity : 0 ≤ ((d+1).factorial : ℝ))]
  exact div_le_div_of_nonneg_right (b t ht) (by positivity)

theorem segment_remainder
    (p : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ (d+1) F (t • X))
    (b : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      |iteratedFDeriv ℝ (d+1) F (t • X) (fun _ => X)| ≤ C) :
    |F X - directionalSum F d X| ≤ C / ((d+1).factorial : ℝ) := by
  apply line_remainder X
  · have h := p 0 (Set.left_mem_Icc.mpr zero_le_one)
    rw [zero_smul] at h
    exact h.of_le (by simp)
  · exact fun t ht => ((p t ht).comp (f := fun u : ℝ => u • X) t (by fun_prop)).contDiffWithinAt
  intro t ht
  rw [line_jet (d := d+1) X t (by simpa using p t (Set.Ioo_subset_Icc_self ht))]
  exact b t ht

end KSVacuum.Haar.Forest.Rect.Mesh
