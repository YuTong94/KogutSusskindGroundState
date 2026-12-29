import KSVacuum.LocalJetScalar

/-!
# All derivatives of the array cutoff satisfy uniform spatial bounds
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Radial

variable {I : Type} [Fintype I] {s : ℝ} (hs : 0 < s)
  (x y : Space I) (i : I) (a : Fin 3)
variable {W : Space I → ℝ} {B : ℝ}
open Hessian Hessian.Coordinates
variable {n r : ℕ} {G : Hessian.Grid (I × Fin 3)}

def clipCost (s : ℝ) (n : ℕ) :=
  if q : 0 < s then ∑ r ∈ range (n+1), (bounded_derivative q r).choose else 0

include hs

theorem clipCost_pos (n : ℕ) : 0 ≤ clipCost s n := by
  rw [clipCost,dite_eq_left hs]
  exact sum_nonneg fun i _ => (bounded_derivative hs i).choose_spec.1

theorem clipCost_bound (h : r ≤ n) (z : Triple) :
    ‖iteratedFDeriv ℝ r (clip s) z‖ ≤ clipCost s n := by
  rw [clipCost,dite_eq_left hs]
  exact ((bounded_derivative hs r).choose_spec.2 z).trans (single_le_sum
    (f := fun i => (bounded_derivative hs i).choose)
    (fun i _ => (bounded_derivative hs i).choose_spec.1) (mem_range.mpr (by omega)))

theorem clip_entries (h : r ≤ n) (i : I × Fin 3) (j : Fin r → I × Fin 3) :
    |entry (fun y => truncate s y i) x j| ≤ clipCost s n := by
  let L : Triple →L[ℝ] ℝ := ContinuousLinearMap.proj i.2
  have l : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_le_pi_norm z i.2
  apply (entry_le j).trans
  change ‖iteratedFDeriv ℝ r (L ∘ (clip s ∘ sector i.1)) x‖ ≤ _
  apply (L.norm_iteratedFDeriv_comp_left
    ((smooth s).comp (sector i.1).contDiff).contDiffAt (by simp)).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) l).trans
  rw [(sector i.1).iteratedFDeriv_comp_right (smooth s) x (by simp)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => sector_op i.1))).trans
      (clipCost_bound hs h _))

theorem localized (h : ∀ a b : I × Fin 3, a.1 = b.1 → G.d a b = 0) (α : ℝ) (n : ℕ) :
    VectorTest G α n (clipCost s n) x (truncate s) := by
  intro i
  have u : ContDiffAt ℝ ∞ (fun y => truncate s y i) x :=
    contDiffAt_pi.mp (truncate_smooth s).contDiffAt i
  refine ⟨u,clipCost_pos hs n,fun _ q => clip_entries hs x q i,?_⟩
  intro r e j a
  by_cases l : i.1 = (j a).1
  · rw [attenuate,h i (j a) l,mul_zero,exp_zero,mul_one]
    exact clip_entries hs x e i j
  have t := entry_zero j (u.of_le (by simp)) a (by
    intro y z w
    have b : sector i.1 y = sector i.1 z := funext fun d =>
      w (i.1,d) (fun p => l (by have e := congrArg Prod.fst p; exact e))
    rw [truncate,truncate,b])
  rw [t,abs_zero]
  exact mul_nonneg (clipCost_pos hs n) (exp_pos _).le

end KSVacuum.Perturbed.Radial
