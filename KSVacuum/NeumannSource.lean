import KSVacuum.NeumannProduct

/-!
# From source minima to the target pin range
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

def Center (B : Box I) (P : Potential I) (m : I → ℝ) :=
  m ∈ B.carrier ∧ ∀ j, P.A j m = 0

/-- The chart only has to control the coordinates used on the chosen band. -/
def Source (B : Box I) (P : Potential I) (S : Set (I → ℝ))
    {J : Type} (ι : J → I) (u : ℝ) :=
  ∃ n, Center B P n ∧ ∀ z ∈ S, z ∈ B.carrier → ∀ i, |z (ι i) - n (ι i)| ≤ u

variable {u : ℝ}

theorem Source.close {J : Type} {ι : J → I} (s : Source B Q S ι u)
    (h : Regular B P G α c M) (growth : G.Growth V k) (hv : 0 ≤ V)
    (hC : 0 ≤ C) (t : Center B P m) (agr : ∀ i, Agreement B P Q G α C D (ι i))
    (dist : u + shift α c M C V k * attenuation (decay α c M) D ≤ d) :
    ∀ z ∈ S, z ∈ B.carrier → ∀ i, |z (ι i) - m (ι i)| ≤ d := by
  obtain ⟨n,⟨hn,hz⟩,f⟩ := s
  intro z h₁ h₂ i
  exact (abs_sub_le _ (n (ι i)) _).trans ((add_le_add (f z h₁ h₂ i)
    (lemma_five_minimum h growth hv hC (ι i) (agr i) t.1 hn t.2 hz)).trans dist)

namespace Comparison
include H

theorem regular (hS : MeasurableSet S) (hU : MeasurableSet U) (hT : MeasurableSet T)
    (t : Center B P m)
    (s₁ : Source B Q S (fun j : Pins q => j.val.val) u)
    (s₂ : Source B W U (fun j : Pins p => j.val) u)
    (hd : 0 ≤ d)
    (dist : u + shift α c M C V k * attenuation (decay α c M) D ≤ d)
    (margin : ∀ j, B.lo j + shift α c M (d*M) V k < m j ∧
      m j + shift α c M (d*M) V k < B.hi j)
    (ha : 0 < a) (small : Small α c M V k a r)
    (hit : window m (max d (shift α c M (d*M) V k + Cube.width a r)) Set.univ ⊆ T) :
    discount (cost α c M C R V k D r (Fintype.card (Pins p)) +
      cost α c M (C+R*M) R V k D r (Fintype.card (Pins q)) + loss c a r (Fintype.card (Free q))) •
      ((((B.law (r⁻¹ • Q.U)).restrict S).map (left p q)).prod
        (((B.law (r⁻¹ • W.U)).restrict U).map (project p))) ≤
      ((B.law (r⁻¹ • P.U)).restrict T).map (pair p q) :=
  H.close hS hU hT t.1 t.2 hd
    (s₂.close H.target H.growth H.volume H.perturb t H.agree₂ dist)
    (s₁.close H.target H.growth H.volume H.perturb t H.agree₁ dist)
    margin ha small hit
end Comparison

end KSVacuum.Neumann
