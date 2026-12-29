import KSVacuum.CoverKernelReflectPlane

/-!
# The positive boundary kernel before projecting the plane gauge
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M : ℕ} [NeZero N] [NeZero M] (H : Crossing) (P : Axis → Crossing)
  (A B : Layer N M) (g : Frames N M)

def crossWeight (P : Axis → Crossing) (A B : Layer N M) :=
  ∏ e, P e.2 (A e) (B e)

theorem cross_continuous : Continuous (uncurry (crossWeight (N := N) (M := M) P)) := by
  unfold uncurry crossWeight
  apply continuous_finsetProd
  intro e _
  exact (P e.2).kernel.continuous.comp (show Continuous
    (fun z : Layer N M × Layer N M => (z.1 e,z.2 e)) by fun_prop)

theorem cross_gram : Gram (crossWeight (N := N) (M := M) P) := by
  apply Gram.prod (F := fun (e : SpatialEdge N M) (A B : Layer N M) => P e.2 (A e) (B e))
  intro i
  exact Gram.pull (K := (P i.2).val) (P i.2).kernel.gram (fun A : Layer N M => A i)

theorem cross_twist : crossWeight P (twist g A) (twist g B) = crossWeight P A B := by
  apply prod_congr rfl
  intro e _
  rw [twist,twist,(P e.2).right,(P e.2).left]

theorem cross_symm : crossWeight P A B = crossWeight P B A :=
  prod_congr rfl fun e _ => (P e.2).flip _ _

def bareStep (H : Crossing) (P : Axis → Crossing) (A B : Layer N M) :=
  boundary H A * boundary H B * crossWeight P A B

theorem bare_twist : bareStep H P (twist g A) (twist g B) = bareStep H P A B := by
  rw [bareStep,bareStep,boundary_twist,boundary_twist,cross_twist]

theorem bare_symm : bareStep H P A B = bareStep H P B A := by
  rw [bareStep,bareStep,cross_symm,mul_comm (boundary H A)]

theorem bare_kernel : Kernel (bareStep (N := N) (M := M) H P) where
  nonneg _ _ := mul_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (prod_nonneg fun e _ => (P e.2).kernel.nonneg _ _)
  continuous :=
    (((boundary_continuous H).comp continuous_fst).mul
      ((boundary_continuous H).comp continuous_snd)).mul (cross_continuous P)
  gram := (Gram.factor (boundary H)).mul (cross_gram P)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
