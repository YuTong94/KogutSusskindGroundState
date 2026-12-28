import KSVacuum.NeumannCompare

/-!
# The two-band comparison on all measurable sets of pin pairs
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
variable (p : I → Prop) [DecidablePred p]
variable (q : Free p → Prop) [DecidablePred q]
variable {m : I → ℝ} {d a : ℝ} {x : Pins p → ℝ} {y : Pins q → ℝ}
open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable {W : Potential I} {R : ℝ}
variable {p q} (H : Comparison p q B P Q W G α c M C R V k D r)
variable {S T U : Set (I → ℝ)}
namespace Comparison
include H

theorem tested {L : ℝ} (hT : MeasurableSet T)
    (accept : ∀ᵐ z ∂(B.law (r⁻¹ • W.U)).restrict U,
      ∀ᵐ w ∂(B.law (r⁻¹ • Q.U)).restrict S, discount L ≤
        ((B.rest p).given q (r⁻¹ • (P.pinned p (project p z)).U) (left p q w))
          (assemble p q (project p z) (left p q w) ⁻¹' T)) :
    discount (cost α c M C R V k D r (Fintype.card (Pins p)) +
      cost α c M (C+R*M) R V k D r (Fintype.card (Pins q)) + L) •
      ((((B.law (r⁻¹ • Q.U)).restrict S).map (left p q)).prod
        (((B.law (r⁻¹ • W.U)).restrict U).map (project p))) ≤
      ((B.law (r⁻¹ • P.U)).restrict T).map (pair p q) := by
  refine Match.product p q ⟨restrict_source (project_measurable p) H.right_dom, ?_⟩ hT
  filter_upwards [accept, ae_restrict_of_ae (B.mem (r⁻¹ • W.U))] with z hz h
  exact ⟨restrict_source (left_measurable p q) (H.left_dom (project_mem p h)),hz⟩

/-- Domination of a product of two normalized marginals by the
normalized joint law, without imposing a child test. -/
theorem unrestricted :
    discount (cost α c M C R V k D r (Fintype.card (Pins p)) +
      cost α c M (C+R*M) R V k D r (Fintype.card (Pins q))) •
      (((B.law (r⁻¹ • Q.U)).map (left p q)).prod ((B.law (r⁻¹ • W.U)).map (project p))) ≤
      (B.law (r⁻¹ • P.U)).map (pair p q) := by
  have h := H.tested (S := Set.univ) (U := Set.univ) (L := 0)
    MeasurableSet.univ (ae_of_all _ fun z => ae_of_all _ fun w => by
      simp [discount])
  simpa only [Measure.restrict_univ, add_zero] using h

theorem close (hS : MeasurableSet S) (hU : MeasurableSet U) (hT : MeasurableSet T)
    (hm : m ∈ B.carrier) (hz : ∀ j, P.A j m = 0) (hd : 0 ≤ d)
    (u : ∀ z ∈ U, z ∈ B.carrier → ∀ i, |project p z i - project p m i| ≤ d)
    (v : ∀ w ∈ S, w ∈ B.carrier → ∀ i, |left p q w i - left p q m i| ≤ d)
    (margin : ∀ j, B.lo j + shift α c M (d*M) V k < m j ∧
      m j + shift α c M (d*M) V k < B.hi j)
    (ha : 0 < a) (small : Small α c M V k a r)
    (hit : window m (max d (shift α c M (d*M) V k + Cube.width a r)) Set.univ ⊆ T) :
    discount (cost α c M C R V k D r (Fintype.card (Pins p)) +
      cost α c M (C+R*M) R V k D r (Fintype.card (Pins q)) + loss c a r (Fintype.card (Free q))) •
      ((((B.law (r⁻¹ • Q.U)).restrict S).map (left p q)).prod
        (((B.law (r⁻¹ • W.U)).restrict U).map (project p))) ≤
      ((B.law (r⁻¹ • P.U)).restrict T).map (pair p q) := by
  apply H.tested hT
  filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (B.mem (r⁻¹ • W.U))] with z h₁ h₂
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (B.mem (r⁻¹ • Q.U))] with w h₃ h₄
  exact H.target.two_accept p q H.growth H.volume hm hz hd (project_mem p h₂)
    (left_mem p q h₄) (u z h₁ h₂) (v w h₃ h₄) margin ha H.temp small hit

end Comparison

end KSVacuum.Neumann
