import KSVacuum.EllipticTimedMinimum

/-!
# Bounds (29) and (19) for arbitrary finite-action temporal representatives
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {T m : ℕ} [NeZero T] [NeZero m] {g f : AxisMap k}
variable {W : Fin T → Slice N} {Y : Fin T → Fields m} {P : Fin T → Routes g f m N}
variable {γ C : ℝ}

def TimedRows (g f : AxisMap k) (m N : ℕ) [NeZero m] [NeZero N] (c γ C : ℝ) :=
  ∀ (r l p T : ℕ) [NeZero l] [NeZero T], 0 < p → k = r*p →
    ∀ (J : Readback r N l) (j : Site l) (P : Fin T → Routes g f m N)
      (W : Source T m → Fin T → Slice N) (A : ∀ s, TimedPaths k c (W s)),
      (∀ s, TimedLeast P (singleSource s) (A s)) →
      let x := cellRoot g f m (J.root j)
      (∀ t ∈ Set.Icc (0:ℝ) 1,
        ∑ s, exp (γ * trip x s) * ‖(A s 0).spatialFace J t j‖ ≤
          C * (p:ℝ)⁻¹^2 * (1+log p)) ∧
      ∀ a : Fin 3, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+(p:ℝ)⁻¹ ≤ 1 →
        ∑ s, exp (γ * trip x s) * ‖(A s 0).temporalFace J (p:ℝ)⁻¹ t a j‖ ≤ C * (p:ℝ)⁻¹^2

theorem MinimumRows.timed (w : MinimumRows g f m N c γ C) :
    TimedRows g f m N c γ C := by
  intro r l p T _ _ pos eq J j P W A q
  have u := w r l p T pos eq J j P W (fun s => reducePaths (A s))
    (fun s => (timed_iff _).mp (q s))
  have a := Level.of_ratio g.large pos eq
  constructor
  · intro t ht
    simp only [← Timed.reduce_spatial J _ a]
    exact u.1 t ht
  intro i hi t ht hr
  simp only [← Timed.reduce_temporal J _ a hi ht hr]
  exact u.2 i hi t ht hr

theorem timed_axes {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C F : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ F ∧
    ∀ {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
      (h : g.Regular m N) (p' : f.Regular m N) (_ : ColumnMass g m N) (_ : ColumnMass f m N)
      {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      TimedRows g f m N c γ C ∧
      PositiveCells h p' (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect γ F := by
  obtain ⟨γ,C,F,p,u,w,v⟩ := finite_axes h₀ h₁
  refine ⟨γ,C,F,p,u,w,?_⟩
  intro k m N _ _ g f h p' v₁ v₂ c q
  obtain ⟨r,s⟩ := v h p' v₁ v₂ q
  exact ⟨r.timed,s⟩

end KSVacuum.Uneven.Slab.Elliptic
