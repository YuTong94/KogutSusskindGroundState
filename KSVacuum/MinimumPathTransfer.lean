import KSVacuum.MinimumPathIntegral

/-!
# Integrating a constant difference of spatial derivatives
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.MinimumPath

open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {F G : E → ℝ → ℝ} {C : ℕ → ℝ} {x : E} {r : ℕ}
  (o : IsOpen S) (a : x ∈ S)
  (u : ∀ y ∈ S, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ, ContDiffAt ℝ n F.uncurry (y,s))
  (v : ∀ y ∈ S, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun z => F z s) y‖ ≤ C n)

def PathFormula (F : E → ℝ → ℝ) (x : E) (r : ℕ) : Prop :=
  IntegrableOn (fun t => iteratedFDeriv ℝ r (fun y => F y t) x) (Set.Ioo (0:ℝ) 1) ∧
  iteratedFDeriv ℝ r (meanPath F) x =
    ∫ t in Set.Ioo (0:ℝ) 1, iteratedFDeriv ℝ r (fun y => F y t) x

include o a u v in
theorem path_formula (r : ℕ) : PathFormula F x r := by
  refine ⟨?_,mean_entry o a u v r⟩
  have j : ContinuousOn (fun t => iteratedFDeriv ℝ r (fun y => F y t) x) (Set.Ioo (0:ℝ) 1) :=
    (section_cont o a u r).congr (fun t h => (section_eq o a h u r).symm)
  have k : IntegrableOn (fun _ => C r) (Set.Ioo (0:ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  apply Integrable.mono' k (j.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact v x a t ht r

theorem PathFormula.difference (h : PathFormula F x r) (g : PathFormula G x r)
    {L : E [×r]→L[ℝ] ℝ}
    (e : ∀ t ∈ Set.Ioo (0:ℝ) 1, iteratedFDeriv ℝ r (fun y => F y t) x -
      iteratedFDeriv ℝ r (fun y => G y t) x = L) :
    iteratedFDeriv ℝ r (meanPath F) x - iteratedFDeriv ℝ r (meanPath G) x = L := by
  rw [h.2,g.2,← integral_sub h.1 g.1]
  refine (setIntegral_congr_fun measurableSet_Ioo (g := fun _ => L) e).trans ?_
  simp [Real.volume_real_Ioo]

end KSVacuum.MinimumPath
