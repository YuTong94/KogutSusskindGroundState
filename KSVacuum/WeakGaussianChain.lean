import KSVacuum.FreeIntervals
import KSVacuum.FiberLedger

/-!
# Pinned transfer product at one fixed time twist
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Oscillator.Mesh Haar
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)


def next {V : Type} (O : V → V) (z : Fin n → V) (j : Fin n) :=
  if j.val+1 = n then O (z (finRotate n j)) else z (finRotate n j)

def turn (z : Mesh.Vector N) := induced (basis hn r 0) (Colour.rotation hn Ω) z

theorem string_product (δ : ℝ) (x y : Mesh.Vector N) (z : Fin n → Mesh.Vector N) :
    string hn r δ 0 x y z =
      (∏ i : Fin n, transfer hn r δ 0
        (Fin.cons (α := fun _ => Mesh.Vector N) x z i.castSucc) (z i)) *
      transfer hn r δ 0 (Fin.cons (α := fun _ => Mesh.Vector N) x z (Fin.last n)) y := by
  induction n generalizing x with
  | zero => simp [string]
  | succ n ih =>
    rw [string, ih]
    simp only [Fin.prod_univ_succ,Fin.castSucc_zero,Fin.cons_zero,
      Fin.castSucc_succ,Fin.cons_succ,← Fin.succ_last,mul_assoc,Fin.cons_self_tail]
    rfl

theorem string_cycle (δ : ℝ) (z : Fin (n+1) → Mesh.Vector N) :
    twisted hn r δ 0 Ω z =
      ∏ i, transfer hn r δ 0 (z i) (next (turn hn r Ω) z i) := by
  have e (i : Fin n) : next (turn hn r Ω) z i.castSucc = z i.succ := by
    have b : i.val+1 ≠ n+1 := by omega
    rw [next,Fin.val_castSucc,ite_eq_right b]
    exact congrArg z (show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt)
  have d : next (turn hn r Ω) z (Fin.last n) = turn hn r Ω (z 0) := by
    simp [next]
  rw [twisted,string_product,Fin.cons_self_tail,Fin.prod_univ_castSucc
    (fun i => transfer hn r δ 0 (z i) (next (turn hn r Ω) z i))]
  simp only [e,d,Fin.tail,turn]

theorem pinned_cycle (δ α : ℝ) (z : Fin (n+1) → Mesh.Vector N) :
    twisted hn r δ α Ω z =
      (∏ i, transfer hn r δ 0 (z i) (next (turn hn r Ω) z i)) *
        exp (-(α*δ)*∑ i, P hn r (z i)) := by
  rw [twist_pin,string_cycle]

end KSVacuum.Weak.Gaussian
