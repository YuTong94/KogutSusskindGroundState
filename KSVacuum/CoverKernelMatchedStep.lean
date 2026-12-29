import KSVacuum.CoverKernelMatchedJoin
import KSVacuum.CoverKernelMatchedFamily

/-!
# Repeated root comparison for a single quadratic term in the variance recursion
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


def pairPrice (V β B C D R : ℝ) (d : ℕ) :=
  joinPrice V β B C R (gradientFold V β B D d) (gatherPrice V β B C D R d) d

include h b r s c in
theorem Correspondence.pair_nonneg : 0 ≤ pairPrice V β B C D R d :=
  h.join_nonneg b r s c (fold_nonneg b h.volume s h.sites d) (h.gather_nonneg b r s c)

include h a b t r s c b₁ b₂ m₀ l

theorem Correspondence.quadratic (j : Y) (n₁ : n ≤ k) (m₁ : m ≤ k)
    (n₂ : n+u ≤ 3) (m₂ : m+w₀ ≤ 3) :
    Similar H p (σ j) L (R/2) (α/32) (pairPrice V β B C D R d)
      (Perturbed.Variance.join (portion U (W (q j)) n u) (coeff U m w₀))
      (Perturbed.Variance.join (portion Z (T j) n u) (coeff Z m w₀)) := by
  refine h.pair a b t r s c (h.test j (b₁.estimate n (n₁.trans l) u n₂ (q j)))
    (b₂.estimate n (n₁.trans l) u n₂ j) (m₀ n n₁ u n₂ j)
    (fold_nonneg b h.volume s h.sites d) (h.gather_nonneg b r s c)
    (b₁.total b h.left h.volume s h.first h.sites (m₁.trans l) m₂)
    (b₂.total b h.right h.volume s h.second h.sites (m₁.trans l) m₂) ?_
  intro S z e x y g i v
  rw [b₁.decompose,b₂.decompose]
  exact h.gather a b t r s c (b₁.estimate m (m₁.trans l) w₀ m₂)
    (b₂.estimate m (m₁.trans l) w₀ m₂) (m₀ m m₁ w₀ m₂) z e g i v

end Compare

end KSVacuum.Hessian.Cover
