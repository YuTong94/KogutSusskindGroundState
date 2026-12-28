import KSVacuum.InterpolatedError
import KSVacuum.ConstrainedIntegration

/-!
# The extensive remainder after the normalized Gaussian expansion
-/

noncomputable section
open Finset Real MeasureTheory Metric
namespace KSVacuum.Hessian
open Cube.Matrix Matrix Perturbed
open scoped MatrixOrder NNReal

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}
variable {G : Grid I} {R z : ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {A W : (I → ℝ) → ℝ} {S : Set (I → ℝ)}
variable [DecidableEq I] {u : I → ℝ}

variable {P : Fin 4 → ℝ → ℝ}

theorem expansion.error (u : expansion E A W S a z) (hz : 0 < z) (hu : z ≤ 1)
    (w : Potential B W) (e : ∃ D, ∀ x, |W x| ≤ D) (p : ∀ j, Continuous (P j))
    (d : ∀ v ∈ Set.Icc (0:ℝ) 1,
      Remainder z v B W (Perturbed.average z W v - series P z v) C) :
    let U := ∫ x in S, exp (-E x/z - A x)
    let estimate := E 0/z - log ((√(2*π*z))^Fintype.card I) + polynomial P z
    0 < U ∧ |-log U - estimate| ≤ C*z^4 + 4*Fintype.card I*Scales.tail (a^2/4) z := by
  obtain ⟨D,g⟩ := e
  obtain ⟨m,l,t⟩ := u
  have q := w.error hz hu g p d
  refine ⟨m,abs_le.mpr ?_⟩
  constructor <;> linarith [(abs_le.mp q).1,(abs_le.mp q).2]

theorem ExpansionOn.estimate (u : ExpansionOn E A W R B a b) (ha : 0 < a)
    (w : Potential B W) (e : ∃ D, ∀ x, |W x| ≤ D) :
    Weak.small (fun z => ∀ (S : Set (I → ℝ)) (P : Fin 4 → ℝ → ℝ) (C : ℝ),
      MeasurableSet S → S ⊆ closedBall 0 R → closedBall 0 (width b z) ⊆ S →
      (∀ j, Continuous (P j)) → (∀ v ∈ Set.Icc (0:ℝ) 1,
        Remainder z v B W (Perturbed.average z W v - series P z v) C) →
      let U := ∫ x in S, exp (-E x/z - A x)
      let prediction := E 0/z - log ((√(2*π*z))^Fintype.card I) + polynomial P z
      0 < U ∧ |-log U - prediction| ≤
        (C + 4*Fintype.card I*Scales.constant (a^2/4) 4)*z^4) := by
  apply (Perturbed.threshold B ha).mono
  rintro z hz hu ⟨m,g⟩ S P C l t r p d
  obtain ⟨o,q⟩ := (u z hz m g S l t r).error hz hu.le w e p d
  refine ⟨o,q.trans ?_⟩
  rw [add_mul,mul_assoc ((4:ℝ)*Fintype.card I)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Scales.tail_le (by positivity) hz 4) (by positivity))

end KSVacuum.Hessian
