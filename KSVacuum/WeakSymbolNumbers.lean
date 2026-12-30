import KSVacuum.WeakSymbolTests
import KSVacuum.CoverKernelMarked

/-!
# Numbering the free slots without changing the winding field
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Haar.Forest.Rect Haar.Forest.Rect.TreeChart
open Weak.Gaussian.Cells

open Hessian.Cover
variable {I J L K : Type} {U : Index → I × ℤ → ℝ} {roots : L → Energy.Lattice}
  {A R : ℝ} (E : I ≃ J)

/-- Transport a lattice stencil along a numbering of the free coordinates. -/
def numbered (U : Index → I × ℤ → ℝ) (p : Index) (z : J × ℤ) :=
  U p (E.symm z.1,z.2)

theorem numbered_stencil (v : Stencil roots U A R) :
    Stencil roots (numbered E U) A R := by
  refine ⟨v.nonneg,fun p => (v.rows p).reindex (E.symm.prodCongr (Equiv.refl ℤ)),?_,?_⟩
  · intro p i
    have h := (v.columns p (E.symm i)).reindex
      ((Equiv.refl L).prodCongr (E.symm.prodCongr (Equiv.refl ℤ)))
    convert h using 1
    funext z
    change (if z.2.1 = i then |U (link roots p z.1) (E.symm z.2.1,z.2.2)| else 0) =
      (if E.symm z.2.1 = E.symm i then |U (link roots p z.1) (E.symm z.2.1,z.2.2)| else 0)
    rw [E.symm.injective.eq_iff]
  exact fun v₀ p z h => v.time v₀ p (E.symm z.1,z.2) h

variable {q : ℕ}

def numbers (E : I ≃ J) (q : ℕ) : Space I q ≃ Space J q :=
  E.prodCongr (Equiv.refl (Fin q))

def pull (E : I ≃ J) (z : Space J q × K → ℝ) (i : Space I q × K) : ℝ :=
  z (numbers E q i.1,i.2)

theorem numbered_field [Fintype K] [DecidableEq K] (h : 0 < q) (O : Rotation K)
    (z : Space J q × K → ℝ) (j : ℤ) (a : K) :
    field (numbered E U) (continuation h O z) j a =
      field U (continuation h O (pull E z)) j a := by
  funext p
  unfold Weak.Gaussian.Cells.field
  rw [← (E.prodCongr (Equiv.refl ℤ)).tsum_eq]
  refine congrArg Complex.ofReal (tsum_congr ?_)
  rintro ⟨i,t⟩
  simp [contribution,numbered,continuation,pull,numbers]

end KSVacuum.CircleLog.Probe
