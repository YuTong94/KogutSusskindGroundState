import KSVacuum.RectInfluenceObservables

/-!
# Comparison of mixed derivatives on tori of different sizes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian.Coordinates

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : E → ℝ} {g : Y → ℝ} {x : E}
  {A R α : ℝ} {K : ℕ → ℝ}
  (P : E →L[ℝ] Y) (hp : ‖P‖ ≤ 1)
  (hr : 0 < R) (e : 0 ≤ α) (a : 0 ≤ A)
  (h : ∀ y, ‖y‖ ≤ R → ∀ j : ℕ, ContDiffAt ℝ j f y)
  (l : ∀ y, ‖y‖ ≤ R → ∀ j : ℕ, ContDiffAt ℝ j g y)
  (s : ∀ y, ‖y‖ ≤ R → ‖f y - g (P y)‖ ≤ A * exp (-α))
  (q : ∀ y, ‖y‖ ≤ R → ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j f y‖ ≤ K j)
  (z : ∀ y, ‖y‖ ≤ R → ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j g y‖ ≤ K j)

include hp in
theorem map_inside (p : ‖x‖ ≤ R) : ‖P x‖ ≤ R :=
  (P.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans p)

include hp hr e a h l s q z

theorem mixed_difference (r : ℕ) :
    ‖iteratedFDeriv ℝ r f 0 - iteratedFDeriv ℝ r (g ∘ P) 0‖ ≤
      tailPrice A R K r * exp (-(α/2^r)) := by
  have u (y) (t : ‖y‖ ≤ R) (j : ℕ) : ContDiffAt ℝ j (g ∘ P) y :=
    (l _ (map_inside P hp t) j).comp y P.contDiff.contDiffAt
  have t : ‖(0:E)‖ ≤ R := by rw [norm_zero]; exact hr.le
  rw [← iteratedFDeriv_sub_apply (h 0 t r) (u 0 t r)]
  refine interpolate (f := f - g ∘ P) hr e a (fun y p j => (h y p j).sub (u y p j)) s ?_ r
  intro y p j b
  have d := map_inside P hp p
  rw [iteratedFDeriv_sub_apply (h y p j) (u y p j),two_mul,Jets.compose_right P (l _ d j)]
  refine (norm_sub_le _ _).trans (add_le_add (q _ p j b) ?_)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (z _ d j b))
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hp)

theorem mixed_entry (r : ℕ) (v : Fin r → E) (v₀ : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ r f 0 v - iteratedFDeriv ℝ r g 0 (fun i => P (v i))| ≤
      tailPrice A R K r * exp (-(α/2^r)) := by
  have d := mixed_difference P hp hr e a h l s q z r
  have u := (iteratedFDeriv ℝ r f 0 - iteratedFDeriv ℝ r (g ∘ P) 0).le_opNorm v
  change ‖iteratedFDeriv ℝ r f 0 v - iteratedFDeriv ℝ r (g ∘ P) 0 v‖ ≤ _ at u
  have t := u.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => v₀ i))).trans d)
  rw [Jets.compose_right P (l _ (by rw [map_zero,norm_zero]; exact hr.le) r),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,Real.norm_eq_abs] at t
  exact t

end KSVacuum.Haar.Forest.Rect.Mesh
