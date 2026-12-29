import KSVacuum.RegularUpperHolderApprox
import Mathlib.Probability.Independence.Basic

/-!
# Convergence of bounded approximating marks around a cycle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory ProbabilityTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice
variable {Ω : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  {F : Ω → Ω → ℝ} {m : ℕ} [NeZero m]

omit [MetricSpace Ω] [BorelSpace Ω] [CompactSpace Ω] in
theorem neighboring_law (d : 2 ≤ m) (i : ZMod m) :
    MeasurePreserving (fun x : ZMod m → Ω => (x i,x (i+1)))
      (Measure.pi (fun _ : ZMod m => μ)) (μ.prod μ) := by
  have : Fact (1 < m) := ⟨d⟩
  have z : i ≠ i+1 := fun h =>
    one_ne_zero (add_left_cancel (h.symm.trans (add_zero i).symm))
  let ν := Measure.pi (fun _ : ZMod m => μ)
  have k : iIndepFun (fun j : ZMod m => fun x : ZMod m → Ω => x j) ν :=
    iIndepFun_pi (Ω := fun _ => Ω) (X := fun _ => id) (μ := fun _ => μ)
      (fun _ => aemeasurable_id)
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)),?_⟩
  have e (j : ZMod m) : ν.map (fun x => x j) = μ :=
    (measurePreserving_eval (fun _ => μ) j).map_eq
  exact ((k.indepFun z).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply (i+1)).aemeasurable).trans (congrArg₂ Measure.prod (e i) (e (i+1)))

theorem cycle_tendsto (d : 2 ≤ m) {F : ZMod m → Ω → Ω → ℝ}
    {G : ℕ → ZMod m → Ω → Ω → ℝ} (h : ∀ i, Approximation μ (F i) (fun n => G n i)) :
    Tendsto (fun n => cycle μ m (G n)) atTop (𝓝 (cycle μ m F)) := by
  choose C w using fun i => (h i).bound
  unfold cycle
  refine tendsto_integral_of_dominated_convergence (fun _ => ∏ i, C i) ?_
    (integrable_const _) ?_ ?_
  · exact fun n => (word_continuous (F := G n) fun i =>
      (h i).continuous n).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [word,norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => w i n _ _)
  · have a (i : ZMod m) := (neighboring_law μ d i).quasiMeasurePreserving.ae (h i).limit
    filter_upwards [ae_all_iff.mpr a] with x e
    exact tendsto_finsetProd univ (fun i _ => e i)

variable {μ} {G : ℕ → Ω → Ω → ℝ}
omit [CompactSpace Ω] [BorelSpace Ω] in
theorem Approximation.flip (h : Approximation μ F G) :
    Approximation μ (Function.swap F) (fun n => Function.swap (G n)) := by
  obtain ⟨C,c⟩ := h.bound
  exact ⟨fun n => (h.continuous n).comp continuous_swap,⟨C,fun n x y => c n y x⟩,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.limit⟩

theorem Approximation.repeated (h : Approximation μ F G) (m : ℕ) [NeZero m] :
    Tendsto (fun n => repeated μ m (G n)) atTop (𝓝 (repeated μ m F)) := by
  refine cycle_tendsto μ (Nat.le_mul_of_pos_right 2 (NeZero.pos m)) ?_
  intro i
  unfold reflected
  by_cases e : Even i.val
  · simp only [ite_eq_left e]
    exact h
  simp only [ite_eq_right e]
  exact h.flip

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
