import KSVacuum.VarianceSymmetryTaylor

/-!
# Commuting adjacent slots in a real Fréchet jet of finite order
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {d : ℕ}


theorem jet_first_pair (h : ContDiffAt ℝ (↑(d+2 : ℕ)) f x) (m : Fin (d+2) → E) :
    iteratedFDeriv ℝ (d+2) f x
      (m ∘ Equiv.swap (0 : Fin (d+1)).castSucc (0 : Fin (d+1)).succ) =
    iteratedFDeriv ℝ (d+2) f x m := by
  induction d generalizing F with
  | zero =>
    have q := h.isSymmSndFDerivAt (by simp)
    change iteratedFDeriv ℝ 2 f x (m ∘ Equiv.swap (0 : Fin 2) 1) = iteratedFDeriv ℝ 2 f x m
    rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply,Function.comp_apply,Function.comp_apply,
      Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact q _ _
  | succ d ih =>
    have a : Fin.init (m ∘ Equiv.swap (0 : Fin (d+2)).castSucc (0 : Fin (d+2)).succ) =
        Fin.init m ∘ Equiv.swap (0 : Fin (d+1)).castSucc (0 : Fin (d+1)).succ := by
      funext i
      exact congrArg m ((Fin.castSucc_injective (d+2)).swap_apply
        (0 : Fin (d+1)).castSucc (0 : Fin (d+1)).succ i)
    have b : Equiv.swap (0 : Fin (d+2)).castSucc (0 : Fin (d+2)).succ (Fin.last (d+2)) =
        Fin.last (d+2) :=
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
        (Fin.castSucc_ne_last (0 : Fin (d+1)).succ).symm
    have u : ContDiffAt ℝ (↑(d+2 : ℕ)) (fderiv ℝ f) x := h.fderiv_right
      (le_of_eq (Nat.cast_succ (d+2)).symm)
    rw [iteratedFDeriv_succ_apply_right (n := d+2) _,
      iteratedFDeriv_succ_apply_right (n := d+2) _,a,Function.comp_apply,b,ih u (Fin.init m)]

theorem jet_adjacent (h : ContDiffAt ℝ (↑(d+1 : ℕ)) f x) (m : Fin (d+1) → E) (i : Fin d) :
    iteratedFDeriv ℝ (d+1) f x (m ∘ Equiv.swap i.castSucc i.succ) =
    iteratedFDeriv ℝ (d+1) f x m := by
  induction d generalizing x with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => exact jet_first_pair h m
    | succ i =>
      have a : Fin.tail (m ∘ Equiv.swap i.succ.castSucc i.succ.succ) =
          Fin.tail m ∘ Equiv.swap i.castSucc i.succ := by
        funext j
        exact congrArg m ((Fin.succ_injective (d+1)).swap_apply i.castSucc i.succ j)
      have b : (m ∘ Equiv.swap i.succ.castSucc i.succ.succ) 0 = m 0 :=
        congrArg m (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.castSucc).symm
          (Fin.succ_ne_zero i.succ).symm)
      have u := h.differentiableAt_iteratedFDeriv (m := d+1)
        (by exact_mod_cast Nat.lt_succ_self (d+1))
      have g : (fun y => iteratedFDeriv ℝ (d+1) f y (Fin.tail m ∘ Equiv.swap i.castSucc i.succ)) =ᶠ[𝓝 x]
          (fun y => iteratedFDeriv ℝ (d+1) f y (Fin.tail m)) := by
        filter_upwards [h.eventually (by simp)] with y hy
        exact ih (hy.of_le (by exact_mod_cast Nat.le_succ (d+1))) (Fin.tail m) i
      rw [u.iteratedFDeriv_succ_apply_left',u.iteratedFDeriv_succ_apply_left',a,b,g.fderiv_eq]

end KSVacuum.Haar.Forest.Rect.Mesh
