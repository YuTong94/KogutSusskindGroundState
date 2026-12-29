import KSVacuum.CoverKernelTensor

/-!
# Testing actual cover derivatives by independent finitely supported coordinate variations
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


/-- Each listed direction has its own scalar parameter, even for repeated sites. -/
def probe (p : A → Lift I) (y : Fin r → Lift I) : (Fin r → ℝ) →L[ℝ] (A → ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (fun a => if p a = y i then 1 else 0)

omit [Fintype I] [Fintype A] in
theorem probe_axis (p : A → Lift I) (y : Fin r → Lift I) (i : Fin r) (a : A) :
    probe p y (axis i) a = if p a = y i then 1 else 0 := by
  rw [probe,_root_.sum_apply,Finset.sum_apply]
  rw [sum_eq_single i]
  · simp [axis_at]
  · intro j _ h
    simp [axis_at,h]
  exact fun h => (h (mem_univ i)).elim

omit [Fintype I] [Fintype A] in
theorem probe_axes (p : A → Lift I) (y : Fin r → Lift I) (b : Fin r → A) :
    (∏ i, probe p y (axis i) (b i)) = if (fun i => p (b i)) = y then 1 else 0 := by
  by_cases e : (fun i => p (b i)) = y
  · rw [ite_eq_left e]
    exact prod_eq_one fun i _ => by rw [probe_axis,ite_eq_left (congrFun e i)]
  rw [ite_eq_right e]
  obtain ⟨i,d⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ i) (by rw [probe_axis,ite_eq_right d])

omit [Fintype I] in
theorem probe_entry (p : A → Lift I) (y : Fin r → Lift I) {f : (A → ℝ) → ℝ}
    {w : A → ℝ} (h : ContDiffAt ℝ r f w) :
    entry (fun t => f (w + probe p y t)) 0 id =
      ∑ b : Fin r → A, if (fun i => p (b i)) = y then entry f w b else 0 := by
  let M := iteratedFDeriv ℝ r f w
  have e := M.map_sum (α:=fun _ => A)
    (fun i a => probe p y (axis i) a • axis a)
  simp only [Coordinates.expand] at e
  have u : ContDiffAt ℝ r (fun z => f (w+z)) (probe p y 0) :=
    ContDiffAt.comp (g:=f) (f:=fun z => w+z) _ (by simpa using h)
      (contDiffAt_const.add contDiffAt_id)
  change entry ((fun z => f (w+z)) ∘ probe p y) 0 id = _
  rw [entry,Haar.Forest.Rect.Jets.compose_right _ u,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,
    iteratedFDeriv_comp_add_left,add_zero]
  simp only [id_eq]
  rw [e]
  refine sum_congr rfl fun b _ => ?_
  rw [M.map_smul_univ (fun i => probe p y (axis i) (b i)) (fun i => axis (b i)),
    smul_eq_mul,probe_axes]
  split
  · exact one_mul _
  exact zero_mul _

def variation (p : A → Lift I) (f : (A → ℝ) → ℝ) (v : I → ℝ)
    (y : Fin r → Lift I) (z : Sheet) (t : Fin r → ℝ) :=
  f (sample p v + probe (fun i => translate (p i) z) y t)

end Sheets

end KSVacuum.Hessian.Cover
