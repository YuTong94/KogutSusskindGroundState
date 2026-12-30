import KSVacuum.WeakGaussianFlatten

/-!
# Successors and the single twisted bond in consecutive time blocks
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator

variable {N n k : ℕ} {V : Type} (O : V → V)

theorem next_of_succ (z : Fin n → V) (i j : Fin n) (a : i.val+1 = j.val) :
    next O z i = z j := by
  have p := a.trans_lt j.isLt
  rw [next,ite_eq_right p.ne]
  apply congrArg z
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h : i.val < n := by omega
    exact (finRotate_of_lt h).trans (Fin.ext a)

theorem next_of_end (z : Fin n → V) (i j : Fin n)
    (a : i.val+1 = n) (b : j.val = 0) :
    next O z i = O (z j) := by
  rw [next,ite_eq_left a]
  apply congrArg (O ∘ z)
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [show i = Fin.last n from Fin.ext (by simp only [Fin.val_last]; omega),finRotate_last]
    exact Fin.ext b.symm

variable (z : Fin (n*(k+1)) → Mesh.Vector N) (U : Mesh.Vector N → Mesh.Vector N)

theorem next_inside (i : Fin n) (j : Fin k) :
    next U z (finProdFinEquiv (i,j.castSucc)) = z (finProdFinEquiv (i,j.succ)) := by
  apply next_of_succ
  simp only [finProdFinEquiv_apply_val,Fin.val_castSucc,Fin.val_succ]
  omega

theorem next_outside (i : Fin n) :
    next U z (finProdFinEquiv (i,Fin.last k)) = next U (grouped N n k z).1 i := by
  by_cases p : i.val+1 = n
  · let j : Fin n := ⟨0,by omega⟩
    rw [next_of_end U _ i j p rfl,grouped_head]
    apply next_of_end
    · rw [finProdFinEquiv_apply_val,Fin.val_last,Nat.mul_comm (k+1) i.val]
      rw [show n*(k+1) = i.val*(k+1)+(k+1) from
        (congrArg (fun a => a*(k+1)) p).symm.trans (Nat.succ_mul _ _)]
      omega
    · simp [j,finProdFinEquiv_apply_val]
  · let j : Fin n := ⟨i.val+1,by omega⟩
    rw [next_of_succ U _ i j rfl,grouped_head]
    apply next_of_succ
    rw [finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,Fin.val_last,Fin.val_zero,
      show j.val = i.val+1 from rfl,Nat.mul_succ]
    dsimp only
    omega

end KSVacuum.Weak.Gaussian
