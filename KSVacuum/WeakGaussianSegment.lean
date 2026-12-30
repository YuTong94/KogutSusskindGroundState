import KSVacuum.WeakGaussianInterlace

/-!
# Regrouping transfer kernels without changing the pinned planes
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Oscillator.Mesh Haar
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

variable (y : Fin (n*(k+1)) → Mesh.Vector N)

theorem grouped_cons (i : Fin n) :
    Fin.cons (α := fun _ => Mesh.Vector N)
      ((grouped N n k y).1 i) ((grouped N n k y).2 i) =
    fun j => y (finProdFinEquiv (i,j)) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [Fin.cons_zero,grouped_head]
  | succ j => rw [Fin.cons_succ,grouped_tail]

theorem segment (i : Fin n) (σ : ℝ) :
    string hn r σ 0 ((grouped N n k y).1 i)
      (next (turn hn r Ω) (grouped N n k y).1 i) ((grouped N n k y).2 i) =
    ∏ j : Fin (k+1), transfer hn r σ 0 (y (finProdFinEquiv (i,j)))
      (next (turn hn r Ω) y (finProdFinEquiv (i,j))) := by
  rw [string_product,grouped_cons,Fin.prod_univ_castSucc]
  simp only [grouped_tail,next_inside,next_outside]

def retained (z : Fin (n*K) → Mesh.Vector N) (i : Fin n) (p : 0 < K) :=
  z (finProdFinEquiv (i,⟨0,p⟩))

theorem grouped_product (σ δ α : ℝ) :
    product hn r Ω σ δ α (grouped N n k y) =
      (∏ i, transfer hn r σ 0 (y i) (next (turn hn r Ω) y i)) *
        exp (-(α*δ)*∑ i, P hn r (retained y i (Nat.succ_pos k))) := by
  unfold product
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin n × Fin (k+1) ≃ Fin (n*(k+1)))
    (fun i => transfer hn r σ 0 (y i) (next (turn hn r Ω) y i)), Fintype.prod_prod_type]
  simp only [segment hn r Ω y]
  rfl

end KSVacuum.Weak.Gaussian
