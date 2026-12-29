import KSVacuum.HessianChartExterior

/-!
# Cutting a contractive set of input directions in every Taylor coefficient
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Metric Real
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} {x : E}
  {A B R t α : ℝ} {K : ℕ → ℝ} {r : ℕ}
open Finset Haar.Forest.Rect
variable (P : E →L[ℝ] E) (hp : ‖P‖ ≤ 1)
  (hr : 0 < R) (e : 0 ≤ α) (a : 0 ≤ A)
  (h : ∀ y, ‖y‖ ≤ R → ∀ j : ℕ, ContDiffAt ℝ j f y)
  (s : ∀ y, ‖y‖ ≤ R → ‖f y - f (P y)‖ ≤ A * exp (-α))
  (q : ∀ y, ‖y‖ ≤ R → ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j f y‖ ≤ K j)

include hp in
theorem inside_chart (p : ‖x‖ ≤ R) : ‖P x‖ ≤ R :=
  (P.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans p)

include hp hr e a h s q

theorem mask_difference (r : ℕ) :
    ‖iteratedFDeriv ℝ r f 0 - iteratedFDeriv ℝ r (f ∘ P) 0‖ ≤
      interpolated A R (fun j => 2*K j) r * exp (-(α/2^r)) := by
  have u (y) (t : ‖y‖ ≤ R) (j : ℕ) : ContDiffAt ℝ j (f ∘ P) y :=
    (h _ (inside_chart P hp t) j).comp y P.contDiff.contDiffAt
  have t : ‖(0:E)‖ ≤ R := by rw [norm_zero]; exact hr.le
  rw [← iteratedFDeriv_sub_apply (h 0 t r) (u 0 t r)]
  refine interpolate (f := f - f ∘ P) hr e a (fun y p j => (h y p j).sub (u y p j)) s ?_ r
  intro y p j l
  have d := inside_chart P hp p
  rw [iteratedFDeriv_sub_apply (h y p j) (u y p j),two_mul,Jets.compose_right P (h _ d j)]
  refine (norm_sub_le _ _).trans (add_le_add (q _ p j l) ?_)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (q _ d j l))
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hp)

theorem masked_entry (v : Fin r → E) (a₀ : Fin r) (z : P (v a₀) = 0)
    (v₀ : ∀ i, ‖v i‖ ≤ 1) :
    ‖iteratedFDeriv ℝ r f 0 v‖ ≤ interpolated A R (fun j => 2*K j) r * exp (-(α/2^r)) := by
  have d := mask_difference P hp hr e a h s q r
  have l := (iteratedFDeriv ℝ r f 0 - iteratedFDeriv ℝ r (f ∘ P) 0).le_opNorm v
  have u : iteratedFDeriv ℝ r (f ∘ P) 0 v = 0 := by
    rw [Jets.compose_right P (h _ (by rw [map_zero,norm_zero]; exact hr.le) r),
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact ContinuousMultilinearMap.map_coord_zero _ a₀ z
  change ‖iteratedFDeriv ℝ r f 0 v - iteratedFDeriv ℝ r (f ∘ P) 0 v‖ ≤ _ at l
  rw [u,sub_zero] at l
  exact l.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => v₀ i))).trans d)

end KSVacuum.Hessian.Coordinates
