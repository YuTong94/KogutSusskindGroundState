import KSVacuum.WeakQuotientInterior
import KSVacuum.WeakQuotientLabels
import KSVacuum.WeakMaxwellLabels
import KSVacuum.RectWordPorts

/-!
# Tree, reserved and residual row labels of the full rectangular block
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

open Rect.TreeChart.Twisted

def rowIndex (N S : ℕ) [NeZero N] [NeZero S] :
    Rect.Edge N N S × Fin 3 ≃ Circle.Slot N S :=
  (Equiv.prodCongr (circleLabel N S) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

def portIndex (P : Rect.Mesh d N N (S*d) M M S) :
    Labels.Port P.Star ≃ P.Slot × Fin 3 where
  toFun x := ((x.1.1,Rect.ports x.2),x.1.2)
  invFun x := ((x.1.1,x.2),Rect.ports.symm x.1.2)
  left_inv x := by simp
  right_inv x := by simp

def parentIndex (P : Rect.Mesh d N N (S*d) M M S) :
    Labels.Port P.Star ≃ Circle.Slot M S :=
  (portIndex P).trans ((Equiv.prodCongr P.stars (.refl _)).trans (rowIndex M S))

def takeRows {I E : Type} {b : I → E} (u : Function.Injective b) :
    I × Fin 3 ⊕ Others b × Fin 3 ≃ E × Fin 3 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans
    (Equiv.prodCongr (((Equiv.ofInjective _ u).sumCongr
      (Equiv.refl _)).trans (Equiv.sumCompl (Chosen b))) (Equiv.refl _))

namespace Aligned
variable (h : Aligned P)

def indices :
    Labels.Layout (h.anchors.Lost S d) P.Star (P.Residual × Fin 3) ≃ Circle.Slot N (S*d) :=
  (Equiv.sumCongr h.nodes ((Equiv.sumCongr (portIndex P) (.refl _)).trans
    (takeRows P.starLink_inj))).trans
      ((takeRows P.routing.injective).trans (rowIndex N (S*d)))

theorem tree_index (z : h.anchors.Lost S d) :
    h.indices (.inl z) = rowIndex N (S*d) (P.link (h.nodes z).1.val,(h.nodes z).2) := rfl

theorem star_index (s : P.Star) (i : Fin 3) (j : Fin 6) :
    h.indices (.inr (.inl ((s,i),j))) =
      rowIndex N (S*d) (P.childEdge (s,Rect.ports j),i) := rfl

theorem residual_index (s : P.Residual) (i : Fin 3) :
    h.indices (.inr (.inr (s,i))) = rowIndex N (S*d) (s.val.val,i) := rfl

end Aligned

end KSVacuum.QuotientVolume.Torus
