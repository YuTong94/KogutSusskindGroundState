import KSVacuum.MicroHeatCondition

/-!
# Multiplicative survival on a finite product of tilted path laws
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Survival
open Quadrature.Hopf

variable {I Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (D : I → Set Ω)

def marginal (μ : Measure Ω) (D : I → Set Ω) (S : Finset I) (i : I) :=
  if i ∈ S then μ.restrict (D i) else μ

instance [IsFiniteMeasure μ] (S : Finset I) (i : I) : IsFiniteMeasure (marginal μ D S i) := by
  unfold marginal
  split <;> infer_instance

variable [Fintype I] [IsFiniteMeasure μ] [TopologicalSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] [Nonempty Ω]
  {W : (I → Ω) → ℝ} {d : I → Ω → ℝ}
  (w : Continuous W) (f : ∀ i, Continuous (d i))
  (hw : ∀ x, 0 ≤ W x) (hd : ∀ i x, 0 ≤ d i x)
  (hD : ∀ i, MeasurableSet (D i))
  {L ξ : ℝ} (p : 0 ≤ L) (h : 0 ≤ ξ) (osc : Oscillation L W)
  (tail : ∀ i, (∫ x in (D i)ᶜ, d i x ∂μ) ≤ ξ * ∫ x, d i x ∂μ)

include w f hw hd hD p h osc tail

theorem single (S : Finset I) (i : I) (a : i ∉ S) :
    (1 - L * ξ) * (∫ x, density W d x ∂Measure.pi (marginal μ D S)) ≤
      ∫ x, density W d x ∂Measure.pi (marginal μ D (insert i S)) := by
  refine fiber_compare i _ _ ?_ (int_compact (density_cont w f))
    (int_compact (density_cont w f)) ?_
  · intro j e
    simp [marginal,e]
  intro y
  rw [show marginal μ D S i = μ by simp [marginal,a],
    show marginal μ D (insert i S) i = μ.restrict (D i) by simp [marginal]]
  exact conditional μ (hD i) w hw hd p h osc i (f i) (tail i) y

theorem product_bound (u : L * ξ ≤ 1) (S : Finset I) :
    (1 - L * ξ) ^ S.card * (∫ x, density W d x ∂Measure.pi (fun _ => μ)) ≤
      ∫ x, density W d x ∂Measure.pi (marginal μ D S) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : marginal μ D ∅ = fun _ => μ := by funext i; simp [marginal]
    rw [e,card_empty,pow_zero,one_mul]
  | @insert i S a ih =>
    rw [card_insert_of_notMem a,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr u)).trans
      (single μ D w f hw hd hD p h osc tail S i a)

/-- The full product lower bound remains useful even when the probability of
some exit is close to one. -/
theorem product (u : L * ξ ≤ 1) :
    (1 - L * ξ) ^ Fintype.card I * (∫ x, density W d x ∂Measure.pi (fun _ => μ)) ≤
      ∫ x in Set.univ.pi D, density W d x ∂Measure.pi (fun _ => μ) := by
  rw [Measure.restrict_pi_pi]
  have e : marginal μ D univ = fun i => μ.restrict (D i) := by funext i; simp [marginal]
  have b := product_bound μ D w f hw hd hD p h osc tail u univ
  rw [e,card_univ] at b
  exact b

end Survival

end KSVacuum.Physical.PW.Micro
