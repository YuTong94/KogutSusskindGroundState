import KSVacuum.CoverKernelDerivative

/-!
# Periodizing arbitrary-order labeled derivatives, retaining all multiplicities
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


def tensor (p : Ω → A → Lift I) (F : Ω → (A → ℝ) → ℝ)
    (v : I → ℝ) (y : Fin r → Lift I) :=
  ∑ u, ∑ b : Fin r → A, occurrence (fun i => p u (b i)) (entry (F u) (sample (p u) v) b) y

/-- Fix one period translate for the marked occurrence and sum every remaining lift. -/
theorem derivative_lifts (j : Fin r → I) (h : ∀ u, ContDiffAt ℝ r (F u) (sample (p u) v))
    (a : Fin r) (x : Sheet) :
    HasSum (fun s : Fin r → Sheet =>
      if s a = x then tensor p F v (fun i => (j i,s i)) else 0) (entry (action p F) v j) := by
  rw [action_entry j h]
  have m := hasSum_sum (s:=univ) fun u _ => hasSum_sum (s:=univ) fun (b : Fin r → A) _ =>
    occurrence_lifts (fun i => p u (b i)) (entry (F u) (sample (p u) v) b) j a x
  refine m.congr_fun fun s => ?_
  by_cases e : s a = x <;> simp [e,tensor]

theorem force_lift (h : ∀ u, ContDiffAt ℝ 1 (F u) (sample (p u) v)) (x : Lift I) :
    force (action p F) v x.1 = tensor p F v (fun _ : Fin 1 => x) := by
  have m := (derivative_lifts (fun _ : Fin 1 => x.1) h 0 x.2).tsum_eq.symm
  rw [entry,iteratedFDeriv_one_apply,tsum_eq_single (fun _ => x.2)] at m
  · simpa only [force,ite_true,Prod.mk.eta] using m
  intro s ne
  exact ite_eq_right (fun e => ne (funext fun i => by rw [Subsingleton.elim i 0,e]))

def hessian (p : Ω → A → Lift I) (F : Ω → (A → ℝ) → ℝ)
    (v : I → ℝ) (x y : Lift I) := tensor p F v ![y,x]

theorem hessian_lifts (h : ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) v))
    (x : Lift I) (j : I) :
    HasSum (fun z => hessian p F v x (j,z)) (Coordinates.matrix (action p F) v x.1 j) := by
  let f (s : Fin 2 → Sheet) :=
    if s 1 = x.2 then tensor p F v (fun i => (![j,x.1] i,s i)) else 0
  let g (z : Sheet) : Fin 2 → Sheet := ![z,x.2]
  have i : Function.Injective g := fun _ _ e => congrFun e 0
  have e : Function.support f ⊆ Set.range g := by
    intro s hs
    have a : s 1 = x.2 := by
      by_contra n
      exact hs (by simp [f,n])
    refine ⟨s 0,?_⟩
    funext b
    fin_cases b
    · rfl
    exact a.symm
  have m : HasSum f (Coordinates.matrix (action p F) v x.1 j) := by
    have t := derivative_lifts ![j,x.1] h 1 x.2
    rw [entry,iteratedFDeriv_two_apply] at t
    exact t
  have s := i.hasSum_range_iff.mp ((hasSum_subtype_iff_of_support_subset e).mpr m)
  refine s.congr_fun fun z => ?_
  have y : (fun i => (![j,x.1] i,g z i)) = ![(j,z),x] := by
    funext b
    fin_cases b <;> rfl
  simp only [Function.comp_apply,f,y,show g z 1 = x.2 from rfl,ite_true,hessian]

end Sheets

end KSVacuum.Hessian.Cover
