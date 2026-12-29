import KSVacuum.CoverKernelOccurrence
import KSVacuum.HessianChartDiameter

/-!
# The exact Fréchet derivative formula for a periodic sum of local functions
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {I A Ω : Type} {r : ℕ}

open Coordinates
variable [Fintype I] [Fintype A] [Fintype Ω]
variable {F : Ω → (A → ℝ) → ℝ} {p : Ω → A → Lift I} {v : I → ℝ}


def sample (p : A → Lift I) : (I → ℝ) →L[ℝ] (A → ℝ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (p a).1

omit [Fintype I] [Fintype A] in
theorem sample_axis (p : A → Lift I) (i : I) (a : A) :
    sample p (axis i) a = if (p a).1 = i then 1 else 0 :=
  axis_at i (p a).1

omit [Fintype I] [Fintype A] in
theorem sample_axes (p : A → Lift I) (j : Fin r → I) (b : Fin r → A) :
    (∏ i, sample p (axis (j i)) (b i)) =
      if (fun i => (p (b i)).1) = j then 1 else 0 := by
  by_cases e : (fun i => (p (b i)).1) = j
  · rw [ite_eq_left e]
    exact prod_eq_one fun i _ => by rw [sample_axis,ite_eq_left (congrFun e i)]
  rw [ite_eq_right e]
  obtain ⟨i,d⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ i) (by rw [sample_axis,ite_eq_right d])

theorem sample_entry (p : A → Lift I) (j : Fin r → I) {f : (A → ℝ) → ℝ}
    (h : ContDiffAt ℝ r f (sample p v)) :
    entry (f ∘ sample p) v j =
      ∑ b : Fin r → A, if (fun i => (p (b i)).1) = j then entry f (sample p v) b else 0 := by
  let M := iteratedFDeriv ℝ r f (sample p v)
  have e := M.map_sum (α:=fun _ => A)
    (fun i a => sample p (axis (j i)) a • axis a)
  simp only [Coordinates.expand] at e
  rw [entry,Haar.Forest.Rect.Jets.compose_right _ h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,e]
  refine sum_congr rfl fun b _ => ?_
  rw [M.map_smul_univ (fun i => sample p (axis (j i)) (b i)) (fun i => axis (b i)),
    smul_eq_mul,sample_axes]
  split
  · exact one_mul _
  exact zero_mul _

def action (p : Ω → A → Lift I) (F : Ω → (A → ℝ) → ℝ) (v : I → ℝ) :=
  ∑ u, F u (sample (p u) v)

theorem action_entry (j : Fin r → I) (h : ∀ u, ContDiffAt ℝ r (F u) (sample (p u) v)) :
    entry (action p F) v j =
      ∑ u, ∑ b : Fin r → A, if (fun i => (p u (b i)).1) = j then
        entry (F u) (sample (p u) v) b else 0 := by
  have e (u : Ω) : ContDiffAt ℝ r (F u ∘ sample (p u)) v :=
    (h u).comp v (sample (p u)).contDiff.contDiffAt
  rw [show action p F = fun v => ∑ u, (F u ∘ sample (p u)) v from rfl,entry_total j e]
  exact sum_congr rfl fun u _ => sample_entry _ _ (h u)

end Sheets

end KSVacuum.Hessian.Cover
