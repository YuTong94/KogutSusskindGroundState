import KSVacuum.CoverKernelMatchedClose

/-!
# A uniform repeated-input estimate suffices for all rooted coefficients at zero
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


def rate (α β : ℝ) := min α (β/4/4/4)

def endRate (α β : ℝ) := completeRate (rate α β) / 2

def endPrice (V β B C D : ℝ) (d : ℕ) :=
  completePrice V (β/4/4/4) (interiorPrice V β B D d)
    (initialCost V β B C 1 d) D 1 d

theorem end_pos (a : 0 < α) (b : 0 < β) : 0 < endRate α β := by
  unfold endRate completeRate rate
  positivity

theorem initial_nonneg (v : 0 ≤ V) (b : 0 < β) (s : 0 ≤ B) (c : 0 ≤ C) (d : ℕ) :
    0 ≤ initialCost V β B C 1 d :=
  add_nonneg c (mul_nonneg (mul_nonneg s (price_nonneg v b d)) (by norm_num))

theorem end_nonneg (v : 0 ≤ V) (b : 0 < β) (s : 0 ≤ B) (c : 0 ≤ C) (D : ℝ) (d : ℕ) :
    0 ≤ endPrice V β B C D d :=
  complete_nonneg (initial_nonneg v b s c d) ..

theorem rate_bounds (a : 0 < α) (b : 0 < β) : 0 < rate α β ∧ rate α β ≤ β/4/4/4 :=
  ⟨lt_min a (by positivity),min_le_right ..⟩

include h a b c

theorem Correspondence.start
    (v : ∀ y k r, Test y 8 (attenuate H β (σ k)) B (T k r))
    (e : ∀ x k r, |W (q k) r x - T k r (x ∘ p)| ≤ C * exp (-α*L)) :
    Transferred H p q σ L 1 (rate α β) (initialCost V β B C 1 d) 0 U W Z T := by
  intro n hn r _ i
  rw [Nat.eq_zero_of_le_zero hn,seed,seed]
  have g := of_repeated h.right h.volume a.le b c zero_le_one
    (fun y => v y i r) (fun x => e x i r)
  intro S z e x y l
  have w : rate α β ≤ min α (β/2) :=
    le_min (min_le_left ..) ((rate_bounds a b).2.trans (by linarith only [b]))
  exact relax (initial_nonneg h.volume b (v y i r).pos c d) le_rfl
    (mul_le_mul_of_nonneg_right (neg_le_neg w) z) (g S z e x y l)

include s in
theorem Correspondence.at_zero {P₁ : (I → ℝ) → I → ℝ} {P₂ : (J → ℝ) → J → ℝ}
    (u₀ : Split P₁ U W) (v₀ : Split P₂ Z T)
    (u : ∀ x k r, Test x 8 (attenuate G β (ρ k)) B (W k r))
    (v : ∀ y k r, Test y 8 (attenuate H β (σ k)) B (T k r))
    (e : ∀ x k r, |W (q k) r x - T k r (x ∘ p)| ≤ C * exp (-α*L)) (l : 0 ≤ L)
    (i : Y) (j : n ≤ 3) :
    |part U (W (q i)) n 0 - part Z (T i) n 0| ≤
      endPrice V β B C D d * exp (-endRate α β*L) := by
  have b₁ := family_of_split b h.left h.volume s h.first h.sites u₀ u
  have b₂ := family_of_split b h.right h.volume s h.second h.sites v₀ v
  obtain ⟨m,t⟩ := rate_bounds a b
  have f := h.complete m (by positivity) t zero_lt_one (interior_nonneg b h.volume s D d)
    (initial_nonneg h.volume b s c d) b₁ b₂ (h.start a b c v e) i j
  rw [endRate,show -(completeRate (rate α β)/2)*L =
    -completeRate (rate α β)*(L/2) by ring]
  exact f (L/2) (by positivity) (by linarith) 0 0
    ⟨by rw [norm_zero]; norm_num,by rw [norm_zero]; norm_num,fun _ _ => rfl⟩

end Compare

end KSVacuum.Hessian.Cover
