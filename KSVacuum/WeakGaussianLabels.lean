import KSVacuum.WeakGaussianTime
import KSVacuum.WeakGaussianCoefficients
import KSVacuum.ColoredOperator

/-!
# Canonical residual labels on a tiled pair of parent layers
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog
variable {d n m l q N M T W : ℕ}
  [NeZero N] [NeZero M] [NeZero W] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {P : Mesh d N M W n m 2} {Q : Mesh d N M T n m l}
  (h : MeshTiling P Q) (hl : l = q*2)

theorem labels_inj :
    Function.Injective (fun r : Q.Residual =>
      (h.residual r,position hl (Q.address r).2.2)) := by
  intro i j e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  apply h.residual_unique _ a
  have p := (h.address i).trans ((congrArg P.address a).trans (h.address j).symm)
  rw [projected_vertex,projected_vertex] at p
  obtain ⟨u,v⟩ := Prod.mk.inj p
  obtain ⟨w,f⟩ := Prod.mk.inj v
  exact Prod.ext u (Prod.ext w (position_inj hl h.parent.time f b))

theorem labels_surj :
    Function.Surjective (fun r : Q.Residual =>
      (h.residual r,position hl (Q.address r).2.2)) := by
  rintro ⟨i,s⟩
  obtain ⟨t,a,b⟩ := position_surj hl h.parent.time (P.address i).2.2 s
  let v : Vert n m l := ((P.address i).1,(P.address i).2.1,t)
  have p : P.address i = h.parent.vertex v := by
    rw [projected_vertex]
    exact Prod.ext rfl (Prod.ext rfl a.symm)
  obtain ⟨j,p,w⟩ := h.residual_exists i v p
  exact ⟨j,Prod.ext w (by change position hl (Q.address j).2.2 = s; rw [p]; exact b)⟩

def labels : Q.Residual ≃ Space P.Residual q :=
  Equiv.ofBijective _ ⟨labels_inj h hl,labels_surj h hl⟩

theorem labels_apply (i : Q.Residual) :
    labels h hl i = (h.residual i,position hl (Q.address i).2.2) := rfl

theorem label_time (i : Q.Residual) :
    2*((labels h hl i).2.val:ℤ) ≤ (Q.address i).2.2.val ∧
    ((Q.address i).2.2.val:ℤ) ≤ 2*(labels h hl i).2.val+1 := by
  simp only [labels_apply,position]
  omega

end Cells

end KSVacuum.Weak.Gaussian
