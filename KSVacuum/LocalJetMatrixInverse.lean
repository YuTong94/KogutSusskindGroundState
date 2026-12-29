import KSVacuum.LocalJetMatrixRestore

/-!
# An exponentially localized inverse to every finite derivative order
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
variable {H K : (I → ℝ) → Mat I} {u v : I → ℝ}

def invRate (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n+1 => invRate α n / 2 / 8 / 8

def invCost (V α B C : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => C
  | n+1 =>
    let δ := invRate α n / 2
    let R := invCost V α B C s n
    max C (productCost V (δ/8) (productCost V δ R B s n) R s n)

include p in
theorem inv_rate (n : ℕ) : 0 < invRate α n ∧ invRate α n ≤ α := by
  induction n with
  | zero => exact ⟨p,le_rfl⟩
  | succ n ih =>
    rw [invRate]
    constructor <;> linarith

theorem inv_cost (V α B C : ℝ) (s n : ℕ) : C ≤ invCost V α B C s n := by
  cases n
  · exact le_rfl
  exact le_max_left ..

variable [DecidableEq I]

include p geo hV in
theorem MatrixTest.inverse (a : MatrixTest G α n B x H)
    (b : 0 ≤ B) (c : 0 ≤ C) (d : (H x).det ≠ 0)
    (e : ∀ i j, |(H x)⁻¹ i j| ≤ C*attenuate G α i j) :
    MatrixTest G (invRate α n) n (invCost V α B C s n) x (fun y => (H y)⁻¹) := by
  have t : ∀ i j, ContDiffAt ℝ ∞ (fun z => H z i j) x := fun i j => (a i j).smooth
  have v := inverse_entry_smooth t d
  induction n with
  | zero => exact .start v e
  | succ n ih =>
    have q := ih (a.weaken b le_rfl (Nat.le_succ n) le_rfl)
    have u := inv_rate p (n+1)
    apply MatrixTest.assemble v (fun i j => (e i j).trans (mul_le_mul
      (inv_cost ..) (attenuate_mono G u.2 i j) (exp_pos _).le (c.trans (inv_cost ..)))) u.1.le
    intro k
    have y := inv_rate p n
    have m := c.trans (inv_cost V α B C s n)
    have l := half_pos y.1
    have z := q.weaken m (half_le_self y.1.le) le_rfl le_rfl
    have j := a.separate b (div_le_div_of_nonneg_right y.2 (by norm_num : (0:ℝ) ≤ 2)) p.le k
    have r := z.retain l geo hV k j m b
    have h := r.retain (by positivity) geo hV k
      (z.weaken m (by linarith : invRate α n / 2 / 8 ≤ invRate α n / 2) le_rfl le_rfl)
      (productCost_nonneg l hV m b n) m
    exact h.negative (matrixGrad_inverse t d k) (le_max_right ..) fun _ => (exp_pos _).le

end KSVacuum.Hessian.Coordinates
