import KSVacuum.VarianceRootLabelledWeights

/-!
# Summing connected mixed factors at any strictly smaller exponent
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {w : I → ℝ} {K : ℝ} (p : 0 < β) (l : β < α)
variable [Fintype I] [Fintype J] {ρ : J → I}

/-- The count of summation labels and the shell majorant are uniform.
Free labels and coloured parent edge labels can use different maps. -/
structure Packed (G : Hessian.Grid I) (ρ : J → I) (V D : ℝ) (s : ℕ) : Prop where
  geometry : G.Growth V s
  volume : 0 ≤ V
  occupancy : Occupancy ρ D
  size : 0 ≤ D

def packedShellPrice (V D δ : ℝ) (s : ℕ) := D * price V (2*δ) s

def linkPrice (V D δ B C : ℝ) (s n : ℕ) := 2^n*B*C*packedShellPrice V D δ s

omit [Fintype I] in
include p l in
theorem Labelled.attach (h : Labelled G c α n B x i M f) (hj : j ∈ M)
    (b : Labelled G c α n C x j N g) :
    Labelled G c β n (2^n*B*C * attenuate G (α-β) i j) x i (M ∪ N)
      (fun y => f y * g y) := by
  have q := ((h.shared p l hj).product (b.remote p l i)).normalize
    (one_le_exp_iff.mpr (mul_nonneg p.le (G.nonneg ..)))
  have t : attenuate G (α-β) i j = attenuate G α i j * exp (β*G.d i j) := by
    rw [attenuate,attenuate,← exp_add]
    congr 1
    ring
  exact q.enlarge (le_of_eq (by rw [t]; ring))

namespace Packed
variable (a : Packed G ρ V D s)
include a

theorem shell_nonneg (h : 0 < γ) : 0 ≤ packedShellPrice V D γ s :=
  mul_nonneg a.size (price_nonneg a.volume (by positivity) s)

theorem link_nonneg (h : 0 < γ) (b : 0 ≤ B) (m : 0 ≤ C) (n : ℕ) :
    0 ≤ linkPrice V D γ B C s n :=
  mul_nonneg (by positivity) (a.shell_nonneg h)

theorem collect (h : 0 < γ) (b : 0 ≤ B) (i : I) :
    ∑ j, B * attenuate G γ i (ρ j) ≤ B * packedShellPrice V D γ s := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ b
  simpa only [show 2*γ/2 = γ by ring,attenuate,packedShellPrice] using
    a.occupancy.shell a.geometry a.volume (by positivity : 0 < 2*γ) a.size i

theorem fold {F : J → (A → ℝ) → ℝ}
    (h : 0 < γ) (b : 0 ≤ B)
    (m : ∀ j, Labelled G c α n (B * attenuate G γ i (ρ j)) x i M (F j)) :
    Labelled G c α n (B * packedShellPrice V D γ s) x i M (fun y => ∑ j, F j y) :=
  (Labelled.sum (E := fun j => B * attenuate G γ i (ρ j)) univ (fun j _ => m j)).enlarge
    (a.collect h b i)

include p l in
theorem attach {F Y : J → (A → ℝ) → ℝ} (b : 0 ≤ B) (v : 0 ≤ C)
    (h : ∀ j, Labelled G c α n B x i (insert (ρ j) M) (F j))
    (m : ∀ j, Labelled G c α n C x (ρ j) N (Y j)) :
    Labelled G c β n (linkPrice V D (α-β) B C s n) x i (M ∪ N)
      (fun y => ∑ j, F j y * Y j y) := by
  apply a.fold (F := fun j y => F j y * Y j y) (sub_pos.mpr l)
    (by positivity : 0 ≤ 2^n*B*C)
  intro j
  exact ((h j).attach p l (Set.mem_insert ..) (m j)).forget
    (Set.union_subset_union (Set.subset_insert ..) Set.Subset.rfl)

end Packed

end KSVacuum.Perturbed.Variance.Roots
