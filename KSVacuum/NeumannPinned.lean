import KSVacuum.NeumannKernel
import KSVacuum.NeumannPrincipal

/-!
# A dimension-independent threshold for all conditional pin kernels
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann


open Hessian Cube
variable {a c : ℝ}

/-- The pin value can be anywhere on the corresponding subbox, including
its boundary. Only the free derivatives are required to vanish. -/
theorem lemma_four_pins (ha : 0 < a) (hc : 0 < c) (α M V : ℝ) (k : ℕ) (hv : 0 ≤ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ,
      ∀ {I : Type} [DecidableEq I] [Fintype I] {B : Box I} {P : Potential I}
        {G : Hessian.Grid I} (p : I → Prop) [DecidablePred p]
        {x : Pins p → ℝ} {m : Free p → ℝ},
        Regular B P G α c M → G.Growth V k → x ∈ (B.part p).carrier →
        m ∈ (B.rest p).carrier → (∀ i : Free p, P.A i.val (join p x m) = 0) →
        exp (-4 * (Fintype.card (Free p) : ℝ) * Scales.tail (c*a^2/8) r) ≤
          (B.given p (r⁻¹ • P.U) x).real {y | ‖y - m‖ ≤ width a r} := by
  obtain ⟨δ, hδ, d⟩ := threshold ha hc α M V k
  refine ⟨δ,hδ,?_⟩
  intro r hr I _ _ B P G p _ x m h growth hx hm hz
  rw [B.given_eq p]
  exact h.pinned_cube p growth hx hm hz hv ha hr.1 (d r hr)

end KSVacuum.Neumann
