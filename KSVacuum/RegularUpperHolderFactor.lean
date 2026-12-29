import KSVacuum.RegularUpperHolderDiagonal

/-!
# Factoring a trace through normalized analytic families
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]


def Curve.around (f : Curve I) (A B : Mat I) (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) :
    Curve I where
  val z := A * f.val z * B
  analytic := ((Entire.const A).mul f.analytic).mul (Entire.const B)
  contract z e := mat_mul (mat_mul a (f.contract z e)) b
  boundary z e C c := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    exact f.boundary z e _ (mat_mul b (mat_mul c a))

/-- Scalar bound for an analytic factor at a given reciprocal exponent.
The selected scalar may be zero, as needed for a vanishing marked mass. -/
def Factor (A : Mat I) (t b : ℝ) :=
  ∃ r : ℝ, ∃ f : Curve I, 0 ≤ r ∧ r ≤ b ∧ A = (r : ℂ) • f.val t

variable {A B X : Mat I} {b c t : ℝ}

theorem Factor.nonneg (h : Factor X t b) : 0 ≤ b := by
  obtain ⟨_,_,a,d,_⟩ := h
  exact a.trans d

theorem Factor.mono (h : Factor X t b) (q : b ≤ c) : Factor X t c := by
  obtain ⟨r,f,a,d,e⟩ := h
  exact ⟨r,f,a,d.trans q,e⟩

theorem Factor.around (h : Factor X t b) (p : ‖A‖ ≤ 1) (q : ‖B‖ ≤ 1) :
    Factor (A * X * B) t b := by
  obtain ⟨r,f,a,d,e⟩ := h
  refine ⟨r,f.around A B p q,a,d,?_⟩
  rw [e,Matrix.mul_smul,Matrix.smul_mul]
  rfl

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
