import KSVacuum.RegularUpperHolderBound
import KSVacuum.RegularUpperHolderLift
import KSVacuum.RegularUpperPressureTrace

/-!
# Real trace Hölder in the order of a cyclic plane array
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

open CircleLog (cx cx_star cx_apply)
variable {A B X : Matrix I I ℝ} {t b : ℝ}

variable {n : ℕ}

theorem real_holder {A : Fin n → Matrix I I ℝ} {t b : Fin n → ℝ}
    (h : ∀ i, Factor (cx (A i)) (t i) (b i)) (p : ∀ i, 0 ≤ t i) (s : ∑ i, t i = 1) :
    |(List.ofFn A).prod.trace| ≤ ∏ i, b i := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,← cx_trace,map_list_prod,List.map_ofFn]
  exact trace_holder (A := ⇑cx ∘ A) h p s

theorem cyclic_holder [NeZero n] {A : ZMod n → Matrix I I ℝ} {t b : ZMod n → ℝ}
    (h : ∀ i, Factor (cx (A i)) (t i) (b i)) (p : ∀ i, 0 ≤ t i) (s : ∑ i, t i = 1) :
    MicroSlice.cycleTrace A ≤ ∏ i, b i := by
  rw [← (ZMod.finEquiv n).toEquiv.sum_comp t] at s
  rw [← (ZMod.finEquiv n).toEquiv.prod_comp b]
  exact (le_abs_self _).trans (real_holder
    (fun i => h (ZMod.finEquiv n i)) (fun i => p (ZMod.finEquiv n i)) s)

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
