import KSVacuum.CoverKernelMatchedAdvance

/-!
# Exponential transfer of the four finite scalar coefficients on aligned inputs
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}

open Perturbed.Variance.Roots
variable [Fintype X] [Fintype Y]

variable (h : Correspondence G H p q ρ σ L V D d)
    (a : 0 < α) (b : 0 < β) (t : α ≤ β)
    (r : 0 < R) (s : 0 ≤ B) (c : 0 ≤ C)

variable {U : Fields I} {Z : Fields J}
    {W : X → Fields I} {T : Y → Fields J}
    {n k m u w₀ : ℕ}

variable (b₁ : Family G β B ρ U W) (b₂ : Family H β B σ Z T)
    (m₀ : Transferred H p q σ L R α C k U W Z T) (l : k ≤ 2)


def completeRate (α : ℝ) := α/32/32/32

def completePrice (V β B C D R : ℝ) (d : ℕ) :=
  let C₁ := nextPrice V β B C D R d
  let C₂ := nextPrice V β B C₁ D (R/2/2) d
  4*nextPrice V β B C₂ D (R/2/2/2/2) d

theorem complete_nonneg (c : 0 ≤ C) (V β B D R : ℝ) (d : ℕ) :
    0 ≤ completePrice V β B C D R d :=
  mul_nonneg (by norm_num) (next_nonneg (next_nonneg (next_nonneg c ..) ..) ..)

attribute [local irreducible] nextPrice

include h a b t r s c b₁ b₂

theorem Correspondence.complete (m₀ : Transferred H p q σ L R α C 0 U W Z T)
    (i : Y) (e : n ≤ 3) :
    Similar H p (σ i) L (R/2/2/2/2/2/2) (completeRate α)
      (completePrice V β B C D R d) (part U (W (q i)) n) (part Z (T i) n) := by
  have v := h.advance a b t r s c b₁ b₂ m₀ (by norm_num)
  have c₁ := next_nonneg c V β B D R d
  have v₁ := h.advance (by positivity : 0 < α/32) b (by linarith only [a,t])
    (half_pos (half_pos r)) s c₁ b₁ b₂ v (by norm_num)
  have c₂ := next_nonneg c₁ V β B D (R/2/2) d
  have v₂ := h.advance (by positivity : 0 < α/32/32) b (by linarith only [a,t])
    (half_pos (half_pos (half_pos (half_pos r)))) s c₂ b₁ b₂ v₁ (by norm_num)
  intro S z e₀ x y u
  unfold part completePrice completeRate
  refine sum_four_difference e (next_nonneg c₂ ..) (exp_pos _).le ?_
  intro k hk
  rw [mem_range] at hk
  exact v₂ k (by omega) (n-k) (by omega) i S z e₀ x y u

end Compare

end KSVacuum.Hessian.Cover
