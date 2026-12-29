import KSVacuum.EllipticUniformStep

/-!
# The successive-lift theorem for the two independent periodic words in Section 2
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime

variable {q n : ℕ}

omit [NeZero m] [NeZero N] [NeZero p] in
theorem word_period {s : Pattern n}
    (hs : ∀ j : ℤ, s.p (j+q*(p*m)) = s.p j + N) :
    ∀ j : ℤ, s.p (j+(p*q)*m) = s.p j + N := by
  intro j
  rw [show j+(p*q)*m = j+q*(p*m) by ring]
  exact hs j

theorem finite_words {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C A : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ A ∧
    ∀ {p q n m N : ℕ} [NeZero p] [NeZero m] [NeZero N]
      (s u : Pattern n) (hp : 100 ≤ p) (hq : 0 < q)
      (hs : ∀ j : ℤ, s.p (j+q*(p*m)) = s.p j + N)
      (hu : ∀ j : ℤ, u.p (j+q*(p*m)) = u.p j + N)
      {c : ℝ} (q₀ : c ∈ Set.Icc c₀ c₁),
      let a := uniformStep hp
      let hc := h₀.trans_le q₀.1
      let e := (compact_parameters h₀ q₀ 0).aspect
      let w := mul_pos (NeZero.pos p) hq
      let h := s.regular w (word_period hs)
      let h' := u.regular w (word_period hu)
      let x := s.regular hq hs
      let y := u.regular hq hu
      Composes h h' x y a a hc e γ C ∧ PositiveCells h h' hc e γ A ∧
        PositiveCells x y hc e γ A := by
  obtain ⟨γ,C,A,u₀,w₀,z₀,v⟩ := finite_composition h₀ h₁
  refine ⟨γ,C,A,u₀,w₀,z₀,?_⟩
  intro p q n m N _ _ _ s u hp hq hs hu c q₀
  have z := mul_pos (NeZero.pos p) hq
  exact v _ _ _ _ (step_cascade hp hq z s) (step_cascade hp hq z u)
    (step_regular hp m) (step_regular hp m)
    (pattern_mass s z (word_period hs)) (pattern_mass u z (word_period hu))
    (pattern_mass s hq hs) (pattern_mass u hq hu) q₀

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
