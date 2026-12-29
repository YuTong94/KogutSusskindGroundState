import KSVacuum.VarianceRootLabelledLayer
import KSVacuum.VarianceRootLabelledHeatPrice
import KSVacuum.VarianceRootLabelledGradientStep

/-!
# Step of the rooted recursion with the actual first operand
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A] [Fintype J]
  {G : Hessian.Grid I} {c : A → I} {ρ : J → I} {i j : I} {M : Set I}
  {α β B C D V L : ℝ} {s n r d : ℕ} {T Y : (A → ℝ) → (J → ℝ) → ℝ}
  (p : 0 < β) (l : β < α)
variable {Ω : Type} {τ : Ω → I}
    {U : (A → ℝ) → Fields J} {W : (A → ℝ) → Ω → Fields J}
    {P : (J → ℝ) → J → ℝ}
variable [Fintype I] (a : Packed G ρ V D s)
  (h : HeatLayer G c ρ τ α (n+2) d B U W)
  (hd : d+1 ≤ 3) (hr : r ≤ 3)

attribute [local irreducible] linkPrice packedShellPrice

namespace HeatLayer
include p l a h

theorem pair {t : ℕ} (ht : t ≤ d) (he : r ≤ 3)
    (b : Labelled G (Sum.elim ρ c) α (n+2) B 0 i ∅ (mix T)) :
    Labelled G (Sum.elim ρ c) β n (linkPrice V D (α-β) B B s n) 0 i ∅
      (mix (fun y => join (T y) (coeff (U y) t r))) :=
  (b.shrink (Nat.le_succ _)).join_free p l a h.price
    (fun u => (h.slope t ht r he u).shrink (by omega))

include hd hr in
theorem root_step (j : Ω) :
    Labelled G (Sum.elim ρ c) β n (heatStepPrice V D (α-β) B s n) 0 (τ j) ∅
      (mix (fun y => portion (U y) (W y j) (d+1) r)) := by
  have v := a.link_nonneg (sub_pos.mpr l) h.price h.price n
  have t := (h.root d le_rfl r hr j).trace_free p l a
  let Z (b k : ℕ) := mix (fun y => join (portion (U y) (W y j) b k)
    (coeff (U y) (d-b) (r-k)))
  have z (b) (hb : b ∈ range (d+1)) (k) (hk : k ∈ range (r+1)) :
      Labelled G (Sum.elim ρ c) β n (linkPrice V D (α-β) B B s n +
        linkPrice V D (α-β) B B s n) 0 (τ j) ∅ (Z b k) := by
    rw [mem_range] at hb hk
    exact (h.pair p l a (Nat.sub_le d b) ((Nat.sub_le r k).trans hr)
      (h.root b (by omega) k (by omega) j)).enlarge (le_add_of_nonneg_right v)
  have y := Labelled.heat_step (z := Z) (by omega : d ≤ 3) hr v t z
  apply y.congr
  filter_upwards with x
  exact congrFun (portion_step (U (x ∘ Sum.inr)) (W (x ∘ Sum.inr) j) d r) (x ∘ Sum.inl)

end HeatLayer

end KSVacuum.Perturbed.Variance.Roots
