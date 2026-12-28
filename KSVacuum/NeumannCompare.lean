import KSVacuum.NeumannConditional

/-!
# The target and both Gibbs sources on a common chart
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

/-- There are no restrictions on the energy offsets or partition functions.
Q is the left source and W is the right source. -/
structure Comparison (B : Box I) (P Q W : Potential I) (G : Hessian.Grid I)
    (α c M C R V : ℝ) (k : ℕ) (D r : ℝ) : Prop where
  target : Regular B P G α c M
  source₁ : Regular B Q G α c M
  source₂ : Regular B W G α c M
  growth : G.Growth V k
  volume : 0 ≤ V
  temp : 0 < r
  perturb : 0 ≤ C
  diameter : 0 ≤ R
  widths : ∀ i, B.hi i - B.lo i ≤ R
  agree₁ : ∀ i : Pins q, Agreement B P Q G α C D i.val.val
  agree₂ : ∀ i : Pins p, Agreement B P W G α C D i.val
  separated : ∀ (i : Pins q) (j : Pins p), D ≤ G.d i.val.val j.val

def cost (α c M C R V : ℝ) (k : ℕ) (D r : ℝ) (n : ℕ) :=
  (R * sensitivity α c M C V k) * n * r⁻¹ * exp (-(decay α c M/2) * D)

namespace Comparison
variable {p q} (H : Comparison p q B P Q W G α c M C R V k D r)
include H

omit [DecidablePred q] in
theorem right_dom :
    discount (cost α c M C R V k D r (Fintype.card (Pins p))) •
      (B.law (r⁻¹ • W.U)).map (project p) ≤ (B.law (r⁻¹ • P.U)).map (project p) :=
  Box.dominate p fun _ hx =>
    lemma_five_marginal p H.target H.source₂ H.growth H.volume H.temp H.perturb
      H.agree₂ (fun i => H.widths i.val) hx

theorem left_dom (hx : x ∈ (B.part p).carrier) :
    discount (cost α c M (C+R*M) R V k D r (Fintype.card (Pins q))) •
      (B.law (r⁻¹ • Q.U)).map (left p q) ≤
      (B.given p (r⁻¹ • P.U) x).map (project q) := by
  rw [Box.given_eq]
  apply Box.integrate_source p q
  intro y hy
  rw [Box.given_eq]
  apply Box.dominate q
  exact fun _ hz => lemma_five p q H.target H.source₁ H.growth H.volume H.temp
    H.perturb hx hy H.agree₁ (fun i j e => False.elim ((H.separated i j).not_gt e))
    H.diameter H.widths hz

end Comparison

end KSVacuum.Neumann
