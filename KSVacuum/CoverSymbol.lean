import KSVacuum.CircularMatrix

/-!
# The symbol of an exponentially summable matrix on the temporal cover
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} {H : ℤ → Square I}

def scalar (z : ℤ → ℂ) (t : ℝ) := ∑' j, character j t * z j
def cost (α : ℝ) (z : ℤ → ℂ) (j : ℤ) := exp (α*|(j:ℝ)|)*‖z j‖

theorem scalar_sum {z : ℤ → ℂ} (ha : 0 ≤ α) (h : Summable (cost α z)) (t : ℝ) :
    Summable (fun j => character j t * z j) := by
  apply h.of_norm_bounded
  intro i
  rw [norm_mul,character,wave_norm,one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp_iff.mpr (by positivity))

theorem scalar_bound {z : ℤ → ℂ} (ha : 0 ≤ α) (h : Summable (cost α z)) :
    Weighted α (∑' j, cost α z j) (scalar z) := by
  let e := Equiv.intEquivNat.symm
  let F := fun (n : ℕ) (t : ℝ) => ∑ i ∈ range n, character (e i) t * z (e i)
  apply Weighted.limit (F:=F)
  · intro n
    apply (Weighted.sum (range n) (b:=fun i => cost α z (e i))
      (f:=fun i t => character (e i) t * z (e i)) (fun i _ => Weighted.term _ _)).mono
    have q := (e.summable_iff.mpr h).sum_le_tsum (range n) (by
      intro j _
      unfold Function.comp cost
      positivity)
    exact q.trans_eq (e.tsum_eq (cost α z))
  intro t
  exact (e.hasSum_iff.mpr (scalar_sum ha h t).hasSum).tendsto_sum_nat

def symbol (H : ℤ → Square I) (t : ℝ) : Square I :=
  Matrix.of fun i j => scalar (fun m => H m i j) t

variable [Fintype I]

structure Localized (α M : ℝ) (H : ℤ → Square I) : Prop where
  entry : ∀ i j, Summable (cost α (fun m => H m i j))
  rows : ∀ i, (∑ j, ∑' b, cost α (fun m => H m i j) b) ≤ M

theorem Localized.bound (l : Localized α M H) (ha : 0 ≤ α) : Rows α M (symbol H) :=
  ⟨_,fun i j => scalar_bound ha (l.entry i j),l.rows⟩

end KSVacuum.CircleLog
