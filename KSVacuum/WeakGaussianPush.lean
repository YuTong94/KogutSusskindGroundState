import KSVacuum.CoverKernelMass
import KSVacuum.ColoredOperator

/-!
# Weighted sums under a countable relabeling
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

def push (g : P → J) (f : P → ℝ) (j : J) :=
  ∑' p, if g p = j then f p else 0

theorem at_mass (i : J) : Mass (fun j => if i = j then (1:ℝ) else 0) 1 := by
  have e : HasSum (fun j => if i = j then (1:ℝ) else 0) 1 :=
    (hasSum_ite_eq i 1).congr_fun (fun j => by split_ifs <;> grind)
  exact ⟨fun _ => by split <;> norm_num,e.summable,e.tsum_eq.le⟩

variable {w : P → ℝ}

theorem joint (g : P → J) (h : Mass w B) :
    Mass (fun z : P × J => if g z.1 = z.2 then w z.1 else 0) B := by
  have a := h.pairs zero_le_one (fun p => at_mass (g p))
  simpa only [mul_ite,mul_one,mul_zero,one_mul] using a

theorem push_mass (g : P → J) (h : Mass w B) : Mass (push g w) B :=
  (joint g h).by_second

theorem push_bound (g : P → J) (h : Mass w B) (a : J → ℝ) (f : P → ℝ)
    (p : ∀ j, 0 ≤ a j) (b : ∀ z, a (g z) * |f z| ≤ w z) :
    Mass (fun j => a j * |push g f j|) B := by
  refine (push_mass g h).mono (fun j => mul_nonneg (p j) (abs_nonneg _)) ?_
  intro j
  have u : Mass (fun z => if g z = j then w z else 0) (push g w j) :=
    ⟨fun z => by split; exact h.nonneg z; exact le_rfl,
      (joint g h).summable.prod_symm.prod_factor j,le_rfl⟩
  have q : |∑' z, a j * (if g z = j then f z else 0)| ≤ push g w j := by
    refine (u.dominates ?_).2
    intro z
    rw [abs_mul,abs_of_nonneg (p j)]
    split
    · rename_i e
      exact e ▸ b z
    · simp
  rwa [tsum_mul_left,abs_mul,abs_of_nonneg (p j)] at q

theorem push_integral (g : P → J) (h : Mass w B) {f : P → ℝ}
    (a : J → ℝ) (b : ∀ z, |f z * a (g z)| ≤ w z) :
    (∑' j, push g f j * a j) = ∑' z, f z * a (g z) := by
  let u (z : P) (j : J) := (if g z = j then f z else 0) * a j
  have q : Summable (Function.uncurry u) := by
    refine ((joint g h).dominates ?_).1
    rintro ⟨z,j⟩
    change |(if g z = j then f z else 0) * a j| ≤ if g z = j then w z else 0
    split
    · rename_i e
      exact e ▸ b z
    · simp
  have e (z : P) : (∑' j, u z j) = f z * a (g z) := by
    rw [tsum_eq_single (g z)]
    · simp [u]
    intro j d
    simp [u,d.symm]
  rw [← tsum_congr e,← q.tsum_comm]
  simp only [u,push,tsum_mul_right]

end Cells

end KSVacuum.Weak.Gaussian
