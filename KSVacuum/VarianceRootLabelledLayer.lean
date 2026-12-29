import KSVacuum.VarianceRootLabelledContractions
import KSVacuum.VarianceRootSplit

/-!
# Simultaneous bounds for a marked heat coefficient and the total gradient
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

/-- Keep the root of each contribution as well as the derivative slot of
the gradient of their sum. Only the initial gradient needs to be reanchored. -/
structure HeatLayer (G : Hessian.Grid I) (c : A → I) (ρ : J → I) (τ : Ω → I)
    (α : ℝ) (n d : ℕ) (B : ℝ) (U : (A → ℝ) → Fields J)
    (W : (A → ℝ) → Ω → Fields J) : Prop where
  price : 0 ≤ B
  root : ∀ t ≤ d, ∀ r ≤ 3, ∀ j,
    Labelled G (Sum.elim ρ c) α n B 0 (τ j) ∅
      (mix (fun y => portion (U y) (W y j) t r))
  slope : ∀ t ≤ d, ∀ r ≤ 3, ∀ u,
    Labelled G (Sum.elim ρ c) α n B 0 (ρ u) ∅
      (mix (fun y => grad u (coeff (U y) t r)))

def startHeatPrice (V L α β B : ℝ) (s : ℕ) :=
  max B (B * packedShellPrice V L (α-2*β) s)

variable [Fintype Ω] (q : ∀ᶠ y in 𝓝 0, Split P (U y) (W y))
include q

omit [Fintype A] in
theorem split_near_mixed :
    ∀ᶠ y : (J ⊕ A) → ℝ in 𝓝 0, Split P (U (y ∘ Sum.inr)) (W (y ∘ Sum.inr)) := by
  have t : Tendsto (fun y : (J ⊕ A) → ℝ => y ∘ Sum.inr) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun y : (J ⊕ A) → ℝ => y ∘ Sum.inr) from
      continuous_pi fun i => continuous_apply (Sum.inr i)).tendsto _
  exact t.eventually q

include p in
theorem HeatLayer.start [Fintype I] (k : 2*β < α) (a : Packed G τ V L s)
    (b : 0 ≤ B) (h : ∀ j, ∀ r ≤ 3, Labelled G (Sum.elim ρ c) α (n+1) B 0
      (τ j) ∅ (mix (fun y => W y j r))) :
    HeatLayer G c ρ τ β n 0 (startHeatPrice V L α β B s) U W := by
  refine ⟨b.trans (le_max_left ..),?_,?_⟩
  · intro t ht r hr j
    have e : t = 0 := by omega
    simp only [e,seed]
    exact (h j r hr).weaken (by linarith) (Nat.le_succ _) (le_max_left ..) Set.Subset.rfl
  intro t ht r hr i
  have e : t = 0 := by omega
  simp only [e,initial]
  have z (j : Ω) := (((h j r hr).free i).reanchor p k (Set.mem_insert ..)).forget
    (Set.empty_subset _)
  have d := a.fold (F := fun j => mix (fun y => grad i (W y j r))) (sub_pos.mpr k) b z
  apply (d.enlarge (le_max_right ..)).congr
  filter_upwards [split_near_mixed q] with y hy
  simp only [mix,hy.together]
  exact congrFun (grad_sum (F := fun j => W (y ∘ Sum.inr) j r) (T := univ)
    (fun j _ => hy.valid j r) i) (y ∘ Sum.inl)

end KSVacuum.Perturbed.Variance.Roots
