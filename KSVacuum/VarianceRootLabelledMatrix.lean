import KSVacuum.VarianceRootLabelledFold

/-!
# Matrices of mixed jets with an explicit spatial label for each column
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {ρ : J → I} {H K : (A → ℝ) → Mat J}

/-- An entry remembers all auxiliary marks, including its column index.
The row label is the anchor of its exponential weight. -/
def KernelJet (G : Hessian.Grid I) (c : A → I) (ρ : J → I) (α : ℝ) (n : ℕ) (B : ℝ)
    (x : A → ℝ) (M : Set I) (H : (A → ℝ) → Mat J) :=
  ∀ i j, Labelled G c α n B x (ρ i) (insert (ρ j) M) (fun y => H y i j)

def partialMatrix (k : A) (H : (A → ℝ) → Mat J) (x : A → ℝ) : Mat J :=
  Matrix.of fun i j => grad k (fun y => H y i j) x

namespace KernelJet
variable (h : KernelJet G c ρ α n B x M H)
include h

theorem smooth (i j : J) : ContDiffAt ℝ ∞ (fun y => H y i j) x := (h i j).smooth

theorem value (i j : J) : |H x i j| ≤ B * attenuate G α (ρ i) (ρ j) :=
  ((h i j).pin (Set.mem_insert ..)).value

theorem congr (e : K =ᶠ[𝓝 x] H) : KernelJet G c ρ α n B x M K :=
  fun i j => (h i j).congr (e.mono fun _ he => congrArg (fun z : Mat J => z i j) he)

theorem weaken (p : β ≤ α) (q : r ≤ n) (y : B ≤ C) (t : N ⊆ M) :
    KernelJet G c ρ β r C x N H :=
  fun i j => (h i j).weaken p q y (Set.insert_subset_insert t)

theorem shrink (q : r ≤ n) : KernelJet G c ρ α r B x M H := fun i j => (h i j).shrink q

theorem reduce (p : β ≤ α) : KernelJet G c ρ β n B x M H := fun i j => (h i j).reduce p

theorem enlarge (y : B ≤ C) : KernelJet G c ρ α n C x M H := fun i j => (h i j).enlarge y

theorem neg : KernelJet G c ρ α n B x M (fun y => - H y) :=
  fun i j => (h i j).neg

theorem add (b : KernelJet G c ρ α n C x M K) :
    KernelJet G c ρ α n (B+C) x M (fun y => H y + K y) :=
  fun i j => (h i j).add (b i j)

theorem sub (b : KernelJet G c ρ α n C x M K) :
    KernelJet G c ρ α n (B+C) x M (fun y => H y - K y) :=
  fun i j => (h i j).sub (b i j)

theorem scale (t : ℝ) : KernelJet G c ρ α n (|t| * B) x M (fun y => t • H y) :=
  fun i j => (h i j).scale t

omit h

theorem initial (p : 0 ≤ α) (b : 0 ≤ B)
    (z : ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x)
    (v : ∀ i j, |H x i j| ≤ B * attenuate G α (ρ i) (ρ j)) :
    KernelJet G c ρ α 0 B x ∅ H := by
  intro i j
  apply Labelled.initial (z i j) ((v i j).trans (mul_le_of_le_one_right b (attenuate_le G p ..)))
  rintro _ (rfl|e)
  · exact v i j
  exact False.elim e

theorem derivative (k : A) (h : KernelJet G c ρ α (n+1) B x M H) :
    KernelJet G c ρ α n B x (insert (c k) M) (partialMatrix k H) := by
  intro i j
  rw [Set.insert_comm]
  exact (h i j).derivative k

theorem assemble (z : KernelJet G c ρ α 0 B x M H)
    (d : ∀ k, KernelJet G c ρ α n B x (insert (c k) M) (partialMatrix k H)) :
    KernelJet G c ρ α (n+1) B x M H := by
  intro i j
  refine Labelled.assemble (z i j) (fun k => ?_)
  rw [Set.insert_comm]
  exact d k i j

variable [Fintype I] [Fintype J]

theorem product (p : 0 < β) (l : β < α) (a : Packed G ρ V D s) (b : 0 ≤ B) (v : 0 ≤ C)
    (h : KernelJet G c ρ α n B x M H) (m : KernelJet G c ρ α n C x N K) :
    KernelJet G c ρ β n (linkPrice V D (α-β) B C s n) x (M ∪ N) (fun y => H y * K y) := by
  intro i j
  have t : insert (ρ j) (M ∪ N) = M ∪ insert (ρ j) N := by
    ext
    simp only [Set.mem_insert_iff,Set.mem_union]
    tauto
  rw [t]
  exact a.attach p l b v (h i) (fun k => m k j)

end KernelJet

end KSVacuum.Perturbed.Variance.Roots
