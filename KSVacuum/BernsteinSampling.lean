import KSVacuum.BinomialGrid
import Mathlib.Analysis.Complex.Basic

/-!
# Tensor Bernstein approximation on a compact image

Choose the point of the original compact space closest to each
grid point in the sum of coordinate distances. The triangle
inequality replaces the extension lemma at a cost of a factor two.
-/

noncomputable section
open Finset
open scoped unitInterval Classical
namespace KSVacuum.Quadrature

variable {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X] [CompactSpace X]
  [Nonempty X] {c : X → ι → I} {k : ℕ} {b L : ℝ}

theorem nearest (hc : ∀ i, Continuous (fun u => (c u i:ℝ))) (y : ι → I) :
    ∃ v, ∀ u, deviation (c u) (c v) ≤ 2*deviation (c u) y := by
  have h : Continuous (fun u => deviation (c u) y) :=
    continuous_finsetSum _ fun i _ => ((hc i).sub continuous_const).abs
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuousOn
  refine ⟨v,fun u => ?_⟩
  rw [two_mul]
  calc
    _ ≤ deviation (c u) y + deviation (c v) y := by
      unfold deviation
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [abs_sub_comm (c v i:ℝ) (y i)]
      exact abs_sub_le _ _ _
    _ ≤ _ := add_le_add le_rfl (hv (Set.mem_univ u))

theorem sample_approximation [DecidableEq ι] (hc : ∀ i, Continuous (fun u => (c u i:ℝ)))
    (hk : 0 < k) (hb : 0 < b) (he : b^2 = k)
    {f : X → ℂ} (hL : 0 ≤ L)
    (hl : ∀ u v, ‖f u - f v‖ ≤ L * deviation (c u) (c v)) :
    ∃ a : (ι → Fin (k+1)) → ℂ, ∀ u,
      ‖f u - ∑ r, a r * (weightsAt k (c u) r:ℂ)‖ ≤ 2*L*((Fintype.card ι:ℝ)/b) := by
  choose v hv using nearest hc
  refine ⟨fun r => f (v (bernstein.z ∘ r)),fun u => ?_⟩
  have e : ∑ r, (weightsAt k (c u) r:ℂ) = 1 := by
    rw [← Complex.ofReal_sum,weights_total,Complex.ofReal_one]
  have identity : ∑ r, (f u - f (v (bernstein.z ∘ r))) * (weightsAt k (c u) r:ℂ) =
      f u - ∑ r, f (v (bernstein.z ∘ r)) * (weightsAt k (c u) r:ℂ) := by
    simp_rw [sub_mul,sum_sub_distrib,← mul_sum,e,mul_one]
  rw [← identity]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (total_deviation hk hb he (c u))
    (by positivity : 0 ≤ 2*L))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _ _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
  exact (hl u _).trans ((mul_le_mul_of_nonneg_left (hv _ u) hL).trans_eq (by ring))

end KSVacuum.Quadrature
