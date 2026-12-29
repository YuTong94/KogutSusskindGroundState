import KSVacuum.RegularUpperPressurePath
import KSVacuum.RegularUpperPressureCycle

/-!
# Identifying the finite unnormalized cyclic trace
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix Fin.CommRing
namespace MicroSlice
variable {I : Type} [Fintype I] [DecidableEq I] {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem trace_rotated (F : Fin (M+1) → Matrix I I ℝ) :
    (List.ofFn F).prod.trace =
      ∑ x : Fin (M+1) → I, ∏ i, F i (x i) (x (finRotate _ i)) := by
  rw [trace_path,← (Fin.consEquiv (fun _ : Fin (M+1) => I)).sum_comp
    (fun x => ∏ i, F i (x i) (x (finRotate _ i))),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [pathWeight,Fin.snoc_eq_cons_rotate]
  rfl

def cycleTrace (F : ZMod M → Matrix I I ℝ) :=
  (List.ofFn (fun i : Fin M => F (ZMod.finEquiv M i))).prod.trace

theorem trace_cycle (F : ZMod M → Matrix I I ℝ) :
    cycleTrace F = ∑ x : ZMod M → I, ∏ i, F i (x i) (x (i+1)) := by
  have e : (List.ofFn (fun i : Fin M => F (ZMod.finEquiv M i))).prod.trace =
      ∑ x : Fin M → I, ∏ i, F (ZMod.finEquiv M i) (x i) (x (finRotate M i)) := by
    cases M with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact trace_rotated _
  let u := (ZMod.finEquiv M).toEquiv
  rw [cycleTrace,e,← (Equiv.arrowCongr u (Equiv.refl I)).sum_comp
    (fun x => ∏ i, F i (x i) (x (i+1)))]
  refine sum_congr rfl fun x _ => ?_
  let y := Equiv.arrowCongr u (Equiv.refl I) x
  have z (i : Fin M) : y (ZMod.finEquiv M i) = x i := by
    change x ((ZMod.finEquiv M).symm (ZMod.finEquiv M i)) = _
    rw [RingEquiv.symm_apply_apply]
  rw [← (ZMod.finEquiv M).toEquiv.prod_comp (fun i => F i (y i) (y (i+1)))]
  refine prod_congr rfl fun i _ => ?_
  have h : ZMod.finEquiv M i + 1 = ZMod.finEquiv M (finRotate M i) := by
    rw [finRotate_apply,map_add,map_one]
  change _ = F (ZMod.finEquiv M i) (y (ZMod.finEquiv M i)) (y (ZMod.finEquiv M i + 1))
  rw [h,z,z]

theorem trace_constant (A : Matrix I I ℝ) (M : ℕ) [NeZero M] :
    cycleTrace (fun _ : ZMod M => A) = (A ^ M).trace := by
  rw [cycleTrace,List.ofFn_const,List.prod_replicate]

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
