import KSVacuum.RegularUpperTailStrip

/-!
# Three successive rectangular reflections and their pressure correction
-/

noncomputable section
open Real Finset
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace RepeatedArray
variable {Z Z₁ Z₂ Z₃ M M₁ M₂ M₃ p p₁ p₂ p₃ p' p₁' p₂' p₃' k k₁ k₂ k₃ : ℝ}
  {X Y A B C D P Q E F G K a b c : ℝ}

theorem one_error (t : a ∈ Set.Icc (0:ℝ) 2) (h : E ≤ K) (k : 0 ≤ K) :
    a*E ≤ 2*K :=
  (mul_le_mul_of_nonneg_left h t.1).trans (mul_le_mul_of_nonneg_right t.2 k)

theorem pressure_cost (x : a ∈ Set.Icc (0:ℝ) 2) (y : b ∈ Set.Icc (0:ℝ) 2)
    (z : c ∈ Set.Icc (0:ℝ) 2) (e : E ≤ K) (f : F ≤ K) (g : G ≤ K) (k : 0 ≤ K) :
    a*E + a*(b*F) + a*b*(c*G) ≤ 14*K := by
  have u := one_error x e k
  have v := one_error x (one_error y f k) (by positivity)
  have w := one_error x (one_error y (one_error z g k) (by positivity)) (by positivity)
  linarith only [u,v,w]

theorem three (u : 0 ≤ B) (v : 0 ≤ C) (w : 0 ≤ D)
    (x : a ∈ Set.Icc (0:ℝ) 2) (y : b ∈ Set.Icc (0:ℝ) 2) (z : c ∈ Set.Icc (0:ℝ) 2)
    (e : E ≤ K) (f : F ≤ K) (g : G ≤ K) (k : 0 ≤ K)
    (h₁ : A ≤ exp (a*E) * B ^ a) (h₂ : B ≤ exp (b*F) * C ^ b)
    (h₃ : C ≤ exp (c*G) * D ^ c) :
    A ≤ exp (14*K) * D ^ (a*b*c) := by
  have h := chain v w (mul_nonneg x.1 y.1) (chain u v x.1 h₁ h₂) h₃
  exact h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (pressure_cost x y z e f g k)) (rpow_nonneg w _))

theorem fraction (h : 0 ≤ k) (g : k ≤ p) (q : 0 < p') (u : p/2 ≤ p') :
    k/p' ∈ Set.Icc (0:ℝ) 2 :=
  ⟨div_nonneg h q.le,(div_le_iff₀ q).mpr (by linarith only [g,u])⟩

end RepeatedArray

end KSVacuum.Haar.Forest.Rect.Mesh
