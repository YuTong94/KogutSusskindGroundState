import KSVacuum.VarianceRootLabelledFold

/-!
# Dimension-independent costs of the finite ordered recursion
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

def heatStepPrice (V D δ B : ℝ) (s n : ℕ) :=
  let Y := linkPrice V D δ B B s n
  max B (B * packedShellPrice V D δ s + 4*(4*(Y+Y)))

theorem Labelled.four {f : ℕ → (A → ℝ) → ℝ} (e : d ≤ 3) (b : 0 ≤ B)
    (h : ∀ j ∈ range (d+1), Labelled G c α n B 0 i M (f j)) :
    Labelled G c α n (4*B) 0 i M (fun y => ∑ j ∈ range (d+1), f j y) := by
  apply (uniform_sum _ h).enlarge
  apply mul_le_mul_of_nonneg_right _ b
  rw [card_range]
  exact_mod_cast (by omega : d+1 ≤ 4)

theorem heat_factor (d : ℕ) : |(2*((d:ℝ)+1))⁻¹| ≤ 1 := by
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) d; linarith)

theorem Labelled.heat_step {δ : ℝ} {f : (A → ℝ) → ℝ} {z : ℕ → ℕ → (A → ℝ) → ℝ}
    (hd : d ≤ 3) (hr : r ≤ 3) (v : 0 ≤ linkPrice V D δ B B s n)
    (h : Labelled G c β n (B*packedShellPrice V D δ s) 0 i M f)
    (b : ∀ j ∈ range (d+1), ∀ k ∈ range (r+1),
      Labelled G c β n (linkPrice V D δ B B s n + linkPrice V D δ B B s n) 0 i M (z j k)) :
    Labelled G c β n (heatStepPrice V D δ B s n) 0 i M
      (fun y => (2*((d:ℝ)+1))⁻¹ *
        (f y - ∑ j ∈ range (d+1), ∑ k ∈ range (r+1), z j k y)) := by
  have w := Labelled.four (f := fun j y => ∑ k ∈ range (r+1), z j k y) hd
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (add_nonneg v v))
    (fun j hj => Labelled.four hr (add_nonneg v v) (b j hj))
  have y := h.sub w
  exact (y.scale (2*((d:ℝ)+1))⁻¹).enlarge
    ((mul_le_of_le_one_left y.price (heat_factor d)).trans (le_max_right ..))

end KSVacuum.Perturbed.Variance.Roots
