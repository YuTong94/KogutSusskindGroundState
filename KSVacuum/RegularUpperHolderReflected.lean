import KSVacuum.RegularUpperHolderBorel
import KSVacuum.RegularUpperHolderMarked
import KSVacuum.RegularUpperPressureApprox

/-!
# Alternating reflected products and their positive quadratures
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix Schatten
namespace MicroSlice

theorem alternating {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (m : ℕ) :
    (List.ofFn (fun i : Fin (2*m) => if Even i.val then A else Aᵀ)).prod =
      (A*Aᵀ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,pow_succ']
    simp [Nat.even_add_one,ih,Matrix.mul_assoc]

theorem fin_value {L : ℕ} [NeZero L] (i : Fin L) : (ZMod.finEquiv L i).val = i.val := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
  (m : ℕ) [NeZero m] {F : Ω → Ω → ℝ}

theorem reflected_atom (g : SimpleFunc Ω Ω) (F : Ω → Ω → ℝ) :
    cycleTrace (fun i : ZMod (2*m) => atomMatrix μ g (reflected F i)) =
      markedMass (atomMatrix μ g F) m := by
  rw [cycleTrace,markedMass,← alternating]
  simp only [reflected,fin_value,apply_ite (atomMatrix μ g),atom_flip]

variable [MetricSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ]

theorem repeated_tendsto (h : Continuous (Function.uncurry F)) :
    Tendsto (fun n => markedMass (atomMatrix μ (planeApprox Ω n) F) m)
      atTop (𝓝 (repeated μ m F)) := by
  have c (i : ZMod (2*m)) : Continuous (Function.uncurry (reflected F i)) := by
    unfold reflected
    split
    · exact h
    exact h.comp continuous_swap
  simpa only [repeated,reflected_atom] using trace_tendsto μ c

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
