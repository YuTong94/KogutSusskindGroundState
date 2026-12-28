import KSVacuum.NeumannPrice

/-!
# Two distant bands with regular children and dimension-independent parameters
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
variable {b A : ℝ} {S T U : Set (I → ℝ)}
variable {p q} (H : Comparison p q B P Q W G α c M C R V k (A*log (1/r)) r)

omit [DecidableEq I] [Fintype I] [DecidablePred p] [DecidablePred q] in
theorem weaken {X : Type} [MeasurableSpace X] {μ ν : Measure X} {E : ℝ}
    (h : discount D • μ ≤ ν) (k : D ≤ E) : discount E • μ ≤ ν := by
  intro F
  apply le_trans _ (h F)
  simp only [smul_apply,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg k))) _

include H in
/-- A single comparison with explicit extensive loss. The cutoff in
`ready` depends only on the displayed scalar parameters. -/
theorem two_bands (e : Ready α c M C V k b A r) (hb : 0 < b)
    (hS : MeasurableSet S) (hU : MeasurableSet U) (hT : MeasurableSet T)
    (t : Center B P m)
    (s₁ : Source B Q S (fun j : Pins q => j.val.val) (Cube.width (thin α c M V k b) r))
    (s₂ : Source B W U (fun j : Pins p => j.val) (Cube.width (thin α c M V k b) r))
    (margin : ∀ j, B.lo j + Cube.width b r ≤ m j ∧ m j + Cube.width b r ≤ B.hi j)
    (hit : window m (Cube.width b r) Set.univ ⊆ T) :
    discount (charge α c M C R V k * (Fintype.card I : ℝ) *
      (r^4 + Scales.tail (c*(thin α c M V k b)^2/8) r)) •
      ((((B.law (r⁻¹ • Q.U)).restrict S).map (left p q)).prod
        (((B.law (r⁻¹ • W.U)).restrict U).map (project p))) ≤
      ((B.law (r⁻¹ • P.U)).restrict T).map (pair p q) :=
  weaken (H.uniform e hb hS hU hT t s₁ s₂ margin hit) (H.price e)

end KSVacuum.Neumann
