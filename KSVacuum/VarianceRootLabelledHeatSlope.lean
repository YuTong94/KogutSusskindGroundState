import KSVacuum.VarianceRootLabelledHeatPair

/-!
# Simultaneous propagation of the retained root and the gradient of the total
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
variable [Fintype Ω] (q : ∀ᶠ y in 𝓝 0, Split P (U y) (W y))

attribute [local irreducible] linkPrice packedShellPrice

namespace HeatLayer
include p l a h hd q

include hr in
theorem slope_step (u : J) :
    Labelled G (Sum.elim ρ c) β n (heatStepPrice V D (α-β) B s n) 0 (ρ u) ∅
      (mix (fun y => grad u (coeff (U y) (d+1) r))) := by
  have v := a.link_nonneg (sub_pos.mpr l) h.price h.price n
  have t := (h.slope d le_rfl r hr u).trace_free p l a
  let Z (b k : ℕ) := mix (fun y x =>
    join (grad u (coeff (U y) b k)) (coeff (U y) (d-b) (r-k)) x +
      join (grad u (coeff (U y) (d-b) (r-k))) (coeff (U y) b k) x)
  have z (b) (hb : b ∈ range (d+1)) (k) (hk : k ∈ range (r+1)) :
      Labelled G (Sum.elim ρ c) β n (linkPrice V D (α-β) B B s n +
        linkPrice V D (α-β) B B s n) 0 (ρ u) ∅ (Z b k) := by
    rw [mem_range] at hb hk
    have z₁ := h.pair p l a (Nat.sub_le d b) ((Nat.sub_le r k).trans hr)
      (h.slope b (by omega) k (by omega) u)
    have z₂ := h.pair p l a (show b ≤ d by omega) (show k ≤ 3 by omega)
      (h.slope (d-b) (Nat.sub_le ..) (r-k) (by omega) u)
    exact z₁.add z₂
  have y := Labelled.heat_step (z := Z) (by omega : d ≤ 3) hr v t z
  apply y.congr
  filter_upwards [split_near_mixed q] with x hx
  exact congrFun (grad_coeff_step hx.data d r u) (x ∘ Sum.inl)

theorem advance :
    HeatLayer G c ρ τ β n (d+1) (heatStepPrice V D (α-β) B s n) U W := by
  have y : B ≤ heatStepPrice V D (α-β) B s n := le_max_left ..
  refine ⟨h.price.trans y,?_,?_⟩
  · intro t ht r hr j
    rcases ht.eq_or_lt with e|e
    · subst t
      exact h.root_step p l a hd hr j
    exact (h.root t (by omega) r hr j).weaken l.le (by omega) y Set.Subset.rfl
  intro t ht r hr i
  rcases ht.eq_or_lt with e|e
  · subst t
    exact h.slope_step p l a hd hr q i
  exact (h.slope t (by omega) r hr i).weaken l.le (by omega) y Set.Subset.rfl

end HeatLayer

end KSVacuum.Perturbed.Variance.Roots
