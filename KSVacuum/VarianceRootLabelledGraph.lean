import KSVacuum.VarianceRootLabelledMap

/-!
# Combining free and parent axes into a product of local fields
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
variable {F Y : (A → ℝ) → J → ℝ}
variable {U : Type} {τ : U → I} {Z : (A → ℝ) → U → ℝ}

theorem Packed.both [Fintype I] [Fintype J] [Fintype U]
    (h : Packed G ρ V D s) (b : Packed G τ V L s) :
    Packed G (Sum.elim ρ τ) V (D+L) s := by
  refine ⟨h.geometry,h.volume,?_,add_nonneg h.size b.size⟩
  intro i
  have cnt {W : Type} [Fintype W] (f : W → I) :
      (∑ j, if f j = i then (1:ℝ) else 0) = ((univ.filter (fun j => f j = i)).card : ℝ) := by simp
  rw [← cnt (Sum.elim ρ τ),Fintype.sum_sum_type]
  exact add_le_add ((cnt ρ).le.trans (h.occupancy i)) ((cnt τ).le.trans (b.occupancy i))

theorem Positioned.both (h : Positioned G c ρ α n B x F) (z : Positioned G c τ α n C x Z) :
    Positioned G c (Sum.elim ρ τ) α n (max B C) x (fun y => Sum.elim (F y) (Z y)) := by
  rintro (j|j)
  · exact (h j).enlarge (le_max_left ..)
  exact (z j).enlarge (le_max_right ..)

theorem Positioned.pull {u : U → J} (h : Positioned G c ρ α n B x F)
    (t : ∀ i, ρ (u i) = τ i) :
    Positioned G c τ α n B x (fun y => F y ∘ u) := by
  intro i
  rw [← t i]
  exact h (u i)

theorem Positioned.restriction (G : Hessian.Grid I) (c : A → I) (u : U → A) (α : ℝ) (n : ℕ) :
    Positioned G c (c ∘ u) α n 1 0 (fun y => y ∘ u) :=
  (identity G c α n).pull (u := u) (fun _ => rfl)

def graphField (F : (A → ℝ) → J → ℝ) (y : A → ℝ) := Sum.elim (F y) y

omit [Fintype A] in
theorem graphField_zero (h : F 0 = 0) : graphField F 0 = 0 := by
  funext j
  cases j <;> simp [graphField,h]

theorem Positioned.graph (h : Positioned G c ρ α n B 0 F) :
    Positioned G c (Sum.elim ρ c) α n (max B 1) 0 (graphField F) :=
  h.both (identity G c α n)

variable [Fintype J]

theorem graphField_smooth (h : ContDiffAt ℝ ∞ F x) :
    ContDiffAt ℝ ∞ (graphField F) x := by
  apply contDiffAt_pi.mpr
  rintro (j|j)
  · exact contDiffAt_pi.mp h j
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) j).contDiff.contDiffAt

theorem graphField_chain {φ : ((J ⊕ A) → ℝ) → ℝ}
    (h : ContDiffAt ℝ ∞ φ (graphField F x)) (e : ContDiffAt ℝ ∞ F x) (k : A) :
    grad k (φ ∘ graphField F) =ᶠ[𝓝 x] fun y =>
      (∑ j, grad (.inl j) φ (graphField F y) * grad k (fun z => F z j) y) +
      grad (.inr k) φ (graphField F y) := by
  filter_upwards [grad_composite h (graphField_smooth e) k] with y hy
  rw [hy,Fintype.sum_sum_type]
  simp [graphField,grad_evaluation,axis_at]

end KSVacuum.Perturbed.Variance.Roots
