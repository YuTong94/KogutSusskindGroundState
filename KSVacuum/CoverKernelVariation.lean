import KSVacuum.CoverKernelProbe

/-!
# The infinite cover sum of actual local derivatives and its periodic Hessian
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


omit [Fintype I] in
theorem occurrence_sum (p : Fin r → Lift I) (g : ℝ) (y : Fin r → Lift I) (a : Fin r) :
    HasSum (fun z => if moved p z = y then g else 0) (occurrence p g y) := by
  rw [occurrence_at p g y a]
  refine (hasSum_ite_eq ((y a).2 - (p a).2) _).congr_fun fun z => ?_
  by_cases h : z = (y a).2 - (p a).2
  · rw [ite_eq_left h,h]
  have e : moved p z ≠ y := fun u => h ((translate_eq (y a) (p a) z).mp (congrFun u a)).2
  rw [ite_eq_right e,ite_eq_right h]

omit [Fintype I] in
theorem variation_sum (y : Fin r → Lift I) (a : Fin r)
    (h : ∀ u, ContDiffAt ℝ r (F u) (sample (p u) v)) :
    HasSum (fun z : Sheet => ∑ u, entry (variation (p u) (F u) v y z) 0 id)
      (tensor p F v y) := by
  have m := hasSum_sum (s:=univ) fun u _ => hasSum_sum (s:=univ) fun (b : Fin r → A) _ =>
    occurrence_sum (fun i => p u (b i)) (entry (F u) (sample (p u) v) b) y a
  refine m.congr_fun fun z => ?_
  exact sum_congr rfl fun u _ => probe_entry (fun i => translate (p u i) z) y (h u)

theorem gradient_sum (x : Lift I) (h : ∀ u, ContDiffAt ℝ 1 (F u) (sample (p u) v)) :
    HasSum (fun z : Sheet =>
      ∑ u, entry (variation (p u) (F u) v (fun _ : Fin 1 => x) z) 0 id)
      (force (action p F) v x.1) := by
  rw [force_lift h x]
  exact variation_sum _ 0 h

variable [DecidableEq I]

omit [Fintype I] in
theorem fibre {K : Lift I → Lift I → ℝ} (x : Lift I) (j : I) :
    (quotient I).row K x j = ∑' z : Sheet, K x (j,z) := by
  let g (z : Sheet) := (j,z)
  let f (y : Lift I) := if y.1 = j then K x y else 0
  have i : Function.Injective g := fun _ _ e => (Prod.mk.inj e).2
  have e : Function.support f ⊆ Set.range g := by
    rintro ⟨k,z⟩ h
    by_cases a : k = j
    · exact ⟨z,by rw [a]⟩
    exact False.elim (h (by simp [f,a]))
  change (∑' y, f y) = _
  rw [← i.tsum_eq e]
  simp [g,f]

theorem hessian_compatible (h : ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) v)) :
    (quotient I).Compatible (hessian p F v) := by
  intro x j
  rw [Period.matrix_apply,fibre,fibre,(hessian_lifts h x j).tsum_eq,
    (hessian_lifts h _ j).tsum_eq]
  rfl

theorem hessian_periodic (h : ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) v)) :
    (quotient I).matrix (hessian p F v) = Coordinates.matrix (action p F) v := by
  ext i j
  rw [Period.matrix_apply,fibre]
  exact (hessian_lifts h (i,0) j).tsum_eq

end Sheets

end KSVacuum.Hessian.Cover
