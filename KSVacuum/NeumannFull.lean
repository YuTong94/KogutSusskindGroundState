import KSVacuum.NeumannUniform

/-!
# The logarithmic collar and a uniform pair of child windows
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

include H in
theorem Comparison.uniform (e : Ready α c M C V k b A r) (hb : 0 < b)
    (hS : MeasurableSet S) (hU : MeasurableSet U) (hT : MeasurableSet T)
    (t : Center B P m)
    (s₁ : Source B Q S (fun j : Pins q => j.val.val) (Cube.width (thin α c M V k b) r))
    (s₂ : Source B W U (fun j : Pins p => j.val) (Cube.width (thin α c M V k b) r))
    (margin : ∀ j, B.lo j + Cube.width b r ≤ m j ∧ m j + Cube.width b r ≤ B.hi j)
    (hit : window m (Cube.width b r) Set.univ ⊆ T) :
    discount (cost α c M C R V k (A*log (1/r)) r (Fintype.card (Pins p)) +
      cost α c M (C+R*M) R V k (A*log (1/r)) r (Fintype.card (Pins q)) +
      loss c (thin α c M V k b) r (Fintype.card (Free q))) •
      ((((B.law (r⁻¹ • Q.U)).restrict S).map (left p q)).prod
        (((B.law (r⁻¹ • W.U)).restrict U).map (project p))) ≤
      ((B.law (r⁻¹ • P.U)).restrict T).map (pair p q) := by
  have h := H.target m t.1
  let u := thin α c M V k b
  let d := Cube.width (2*u) r
  have hu : 0 < u := thin_pos h.gap h.size hb
  have f := width_control h.gap h.size hb H.temp (show u = _ from rfl)
  have z : shift α c M (d*M) V k < Cube.width b r :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hu (rpow_pos_of_pos H.temp _)))
      ((le_max_right ..).trans f)
  apply H.regular hS hU hT t s₁ s₂ (d := d) (a := u)
    (mul_nonneg (by positivity) (rpow_pos_of_pos H.temp _).le) (e.proximity h.gap H.perturb rfl)
    _ hu e.small
  · exact fun w hw => hit fun i hi => (hw i hi).trans f
  · intro j
    exact ⟨lt_of_lt_of_le (by gcongr) (margin j).1,lt_of_lt_of_le (by gcongr) (margin j).2⟩

end KSVacuum.Neumann
