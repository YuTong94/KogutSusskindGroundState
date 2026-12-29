import KSVacuum.RootedJetSuccessor
import KSVacuum.RootedJetPlaquette

/-!
# Uniform contraction of child supports through any number of steps
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Mesh TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow Real
variable {k n m l r N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {φ : Vert N M T → Vert n m l}
  {L : (Edge n m l → Color) → Edge N M T → ℍ}
  {β E μ δ : ℝ} {X : Edge n m l → Color} {x y : Vert N M T}

def Compression (k : ℕ) (φ : Vert N M T → Vert n m l) : Prop :=
  ∀ {r : ℕ} {x y}, Near r x y →
    ∃ s : ℕ, Near s (φ x) (φ y) ∧ (s:ℝ) ≤ r/(k:ℝ) + 2

theorem compress_pitch (r k : ℕ) : ((r/k:ℕ):ℝ) ≤ r/(k:ℝ) := by
  by_cases h : k = 0
  · simp [h]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self r k

omit [NeZero n] [NeZero m] [NeZero l] in
theorem compression_step (P : Mesh k N M T n m l) : Compression k P.parentCell := by
  intro r x y a
  exact ⟨_,P.contract a,by push_cast; linarith only [compress_pitch r k]⟩

variable {n₁ m₁ l₁ p : ℕ}
  (P : Mesh p n m l n₁ m₁ l₁) (h : Compression k φ)
omit [NeZero N] [NeZero M] [NeZero T] in
include h in
theorem Compression.step : Compression (k*p) (P.parentCell ∘ φ) := by
  intro r x y a
  obtain ⟨s,b,c⟩ := h a
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by have := P.east.large; omega)
  have pos : (0:ℝ) < p := by linarith only [hp]
  refine ⟨_,P.contract b,?_⟩
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,← div_div]
  have e := (compress_pitch s p).trans (div_le_div_of_nonneg_right c pos.le)
  rw [add_div] at e
  linarith only [e,(div_le_one pos).mpr hp]

omit [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] in
include h in
theorem Compression.growth (a : Near r x y) (u : 0 ≤ δ) (p : 0 ≤ μ) (q : μ ≤ β/2/2/2)
    (b : Growing (φ x) (8*μ) δ X) :
    Growing (φ y) β (δ * exp (μ * (r/(k:ℝ)+2))) X := by
  obtain ⟨s,e,t⟩ := h a
  intro z d f
  refine (b z _ (e.trans f)).trans ?_
  rw [Nat.cast_add,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left t p,
      mul_le_mul_of_nonneg_right q (Nat.cast_nonneg d : (0:ℝ) ≤ d)])) u

end KSVacuum.Haar.Forest.Rect.Linearized
