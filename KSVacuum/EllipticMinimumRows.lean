import KSVacuum.EllipticFaceOffsets

/-!
# Draft (29) on minimizing paths with the outgoing linear connectors
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T]
variable {S W : Fin T → Slice N} (Y : Fin T → Fields m)

def MinimumRows (g f : AxisMap k) (m N : ℕ) [NeZero m] [NeZero N] (c γ C : ℝ) :=
  ∀ (r l p T : ℕ) [NeZero l] [NeZero T], 0 < p → k = r*p →
    ∀ (J : Readback r N l) (j : Site l) (P : Fin T → Routes g f m N)
      (W : Source T m → Fin T → Slice N) (A : ∀ s, Paths k c (W s)),
      (∀ s, ConnectedLeast P (singleSource s) (A s)) →
      let x := cellRoot g f m (J.root j)
      (∀ t ∈ Set.Icc (0:ℝ) 1,
        ∑ s, exp (γ * trip x s) * ‖(A s 0).spatialFace J t j‖ ≤
          C * (p:ℝ)⁻¹^2 * (1+log p)) ∧
      ∀ a : Fin 3, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+(p:ℝ)⁻¹ ≤ 1 →
        ∑ s, exp (γ * trip x s) * ‖(A s 0).temporalFace J (p:ℝ)⁻¹ t a j‖ ≤ C * (p:ℝ)⁻¹^2

theorem Intermediate.minimum {γ C : ℝ} (w : Intermediate h p' hc e γ C) :
    MinimumRows g f m N c γ C := by
  intro r l p T _ _ pos eq J j P W A q
  have u := w r l p T pos eq J j
  have hk : 0 < k := by have := g.large; omega
  have a := Level.of_ratio hk pos eq
  constructor
  · intro t ht
    have b (s : Source T m) := connector_space_entry h p' hc e J P s (q s) a ht j
    simp only [b,trip]
    rw [Fintype.sum_prod_type]
    exact u.1 t ht
  intro i hi t ht hr
  have b (s : Source T m) := connector_time_entry h p' hc e J P s (q s) a hi ht hr j
  simp only [b,trip]
  rw [Fintype.sum_prod_type]
  exact u.2 i hi t ht hr

theorem minimum_patterns {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ {m N b n : ℕ} [NeZero m] [NeZero N] (s r : Pattern n) (hb : 0 < b)
      (_hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (_hr : ∀ i : ℤ, r.p (i+b*m) = r.p i + N)
      {c : ℝ}, c ∈ Set.Icc c₀ c₁ →
      MinimumRows (s.axis hb) (r.axis hb) m N c γ C := by
  obtain ⟨γ,C,p,u,v⟩ := intermediate_patterns h₀ h₁
  refine ⟨γ,C,p,u,?_⟩
  intro m N b n _ _ s r hb hs hr c q
  exact (v s r hb hs hr q).minimum _ _ _ _

end KSVacuum.Uneven.Slab.Elliptic
