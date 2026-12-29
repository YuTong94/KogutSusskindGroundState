import KSVacuum.VarianceRootCost

/-!
# Dimension independent composition, products, and contractions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
open Haar.Forest.Rect.Jets

def mixedProduct (K L : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ) * K i * L (n-i)

def mixedComp (K L : ℕ → ℝ) (n : ℕ) :=
  n.factorial * capCost n K * (1+capCost n L)^n

theorem cap_cost (L : ℕ → ℝ) (e : r ≤ n) : L r ≤ capCost n L :=
  (le_abs_self _).trans (single_le_sum (f := fun i => |L i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (by omega)))

theorem cap_cost_nonneg (L : ℕ → ℝ) (n : ℕ) : 0 ≤ capCost n L :=
  sum_nonneg fun _ _ => abs_nonneg _

namespace Costed

theorem comp (a : Costed L z u) {g : F → H} (b : Costed K (u z) g) :
    Costed (mixedComp K L) z (g ∘ u) := by
  refine ⟨b.smooth.comp z a.smooth,fun n => ?_⟩
  obtain ⟨s,h,e,k⟩ := neighborhood (a.smooth.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞))
  obtain ⟨t,w,y,l⟩ := neighborhood (b.smooth.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞))
  obtain ⟨r,p,o,m⟩ := _root_.mem_nhds_iff.mp (inter_mem (h.mem_nhds e)
    (a.smooth.continuousAt.preimage_mem_nhds (w.mem_nhds y)))
  have i := norm_iteratedFDerivWithin_comp_le l (k.mono (p.trans Set.inter_subset_left))
    (n := n) le_rfl w.uniqueDiffOn o.uniqueDiffOn (fun _ hx => (p hx).2) m
    (C := capCost n K) (D := 1+capCost n L)
  simp only [iteratedFDerivWithin_of_isOpen _ o m,iteratedFDerivWithin_of_isOpen _ w y] at i
  refine i (fun j hj => (b.bound j).trans (cap_cost _ hj)) ?_
  intro j hj h
  exact (a.bound j).trans ((cap_cost _ h).trans
    ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (cap_cost_nonneg _ _)) (by omega))))

theorem bilinear (a : Costed K z u) (b : Costed L z p) (T : F →L[ℝ] H →L[ℝ] Y)
    (l : ‖T‖ ≤ 1) : Costed (mixedProduct K L) z (fun y => T (u y) (p y)) := by
  refine ⟨(T.contDiff.contDiffAt.comp z a.smooth).clm_apply b.smooth,fun n => ?_⟩
  obtain ⟨s,h,e,k⟩ := neighborhood (a.smooth.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞))
  obtain ⟨t,w,y,q⟩ := neighborhood (b.smooth.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞))
  have d := h.inter w
  have z₀ : z ∈ s ∩ t := ⟨e,y⟩
  have r := T.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (k.mono Set.inter_subset_left)
    (q.mono Set.inter_subset_right) d.uniqueDiffOn z₀ (n := n) le_rfl l
  simp only [iteratedFDerivWithin_of_isOpen _ d z₀] at r
  refine r.trans (sum_le_sum fun i _ => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (a.bound i) (by positivity))
    (b.bound _) (norm_nonneg _) (mul_nonneg (by positivity) (a.nonneg _))

theorem mul (a : Costed K z f) (b : Costed L z g) :
    Costed (mixedProduct K L) z (fun y => f y * g y) :=
  a.bilinear b (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le _ _)

theorem apply {f : E → F →L[ℝ] H} (a : Costed K z f) (b : Costed L z u) :
    Costed (mixedProduct K L) z (fun y => f y (u y)) := by
  refine a.bilinear b (ContinuousLinearMap.apply ℝ H).flip ?_
  simp only [ContinuousLinearMap.opNorm_flip,ContinuousLinearMap.apply]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp only [ContinuousLinearMap.coe_id',id,one_mul]
  rfl

theorem compose {f : E → H →L[ℝ] Y} {g : E → F →L[ℝ] H}
    (a : Costed K z f) (b : Costed L z g) :
    Costed (mixedProduct K L) z (fun y => (f y).comp (g y)) :=
  a.bilinear b (ContinuousLinearMap.compL ℝ F H Y) (ContinuousLinearMap.norm_compL_le ..)

end Costed

end KSVacuum.Perturbed.Variance.Roots
