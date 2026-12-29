import KSVacuum.VarianceGradient

/-!
# Four smooth inputs fixed independently of the Gaussian variance
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Perturbed Perturbed.Radial
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid (I × Fin 3)} {Q : Space I → Mat (I × Fin 3)}
  {f E A W : Space I → ℝ} {r : WithTop ℕ∞}

namespace Coordinates
open Perturbed.Variance
variable {U : Fields (I × Fin 3)} {z D C : ℝ}

def inputs (V α c M R : ℝ) (k : ℕ) (f : Space I → ℝ) (U : Fields (I × Fin 3)) :
    Fields (I × Fin 3) :=
  fun j => if j = 0 then extended V α c M R k f (U j)
    else fun x => extended V α c M R k f (U j) x - extended V α c M R k f (fun _ => 0) x

theorem cubic_inputs (z : ℝ) (U : Fields (I × Fin 3)) :
    cubic z (inputs V α c M R k f U) = extended V α c M R k f (cubic z U) := by
  funext x
  simp only [inputs,extended,smoothRepresentative,Function.comp_apply,transformed,shifted,cubic,
    ite_true,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right (by decide : (2:ℕ) ≠ 0),
    ite_eq_right (by decide : (3:ℕ) ≠ 0)]
  ring

namespace Well
variable (t : Well G α c M V R L k f)
  (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
  (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z)

include t hr
omit [DecidableEq I] in
theorem compact_pin : CompactRange (I := I × Fin 3) (pin (clipRadius V α c M R k)) :=
  ⟨_,pin_bound (t.clip_pos hr)⟩

include hc hf

theorem regular_extended (a : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ A x) :
    Variance.Regular (pin (clipRadius V α c M R k)) (extended V α c M R k f A) :=
  ⟨t.all_smooth hr hc hf a,fun x => translate_germs (t.clip_pos hr) x (localPotential R f A)⟩

theorem regular_inputs (d : ∀ j, ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ (U j) x) :
    Data (pin (clipRadius V α c M R k)) (inputs V α c M R k f U) := by
  intro n
  have g := t.regular_extended hr hc hf (d n)
  unfold inputs
  split
  · exact g
  exact g.sub (t.regular_extended hr hc hf (fun _ _ => contDiffAt_const))

end Well
end Coordinates

end KSVacuum.Hessian
