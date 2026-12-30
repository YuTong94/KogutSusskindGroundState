import KSVacuum.WeakQuotientSection
import KSVacuum.WeakMaxwellOrbit
import KSVacuum.RectBlockExponential
import KSVacuum.RectBlockPotential

/-!
# Identifying quotient triples with the actual bond tangents
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open QuotientVolume Linearized
variable {N T : ℕ} [NeZero N] [NeZero T]

def circleLabel (N T : ℕ) [NeZero N] [NeZero T] :
    Edge N N T ≃ Fin T × (Haar.Edge N ⊕ Sites N) :=
  (bonds N T).trans {
    toFun := fun x => (x.1,match x.2.2 with
      | some i => .inl (x.2.1,i)
      | none => .inr x.2.1)
    invFun := fun x => match x.2 with
      | .inl e => (x.1,e.1,some e.2)
      | .inr v => (x.1,v,none)
    left_inv := by rintro ⟨t,v,_|i⟩ <;> rfl
    right_inv := by rintro ⟨t,⟨v,i⟩|v⟩ <;> rfl }

def fromCircle (A : Circle.Data N T) (e : Edge N N T) :=
  Atlas.embed (fun i => A ((circleLabel N T e).1,(circleLabel N T e).2,i))

def toCircle (A : Edge N N T → ℍ) (i : Circle.Slot N T) :=
  colour (A ((circleLabel N T).symm (i.1,i.2.1))) i.2.2

theorem fromCircle_skew (A : Circle.Data N T) : Linearized.Skew (fromCircle A) := by
  let B := fun e : Edge N N T => fun i => A ((circleLabel N T e).1,(circleLabel N T e).2,i)
  exact (exponential_tangent B).real_zero

theorem toCircle_from (A : Circle.Data N T) : toCircle (fromCircle A) = A := by
  funext i
  simp [toCircle,fromCircle,colour_embed]

theorem fromCircle_to (A : Edge N N T → ℍ) (sk : Linearized.Skew A) :
    fromCircle (toCircle A) = A := by
  funext e
  simp only [fromCircle,toCircle,Prod.mk.eta,Equiv.symm_apply_apply]
  exact congrFun (imaginary_colourField _ sk) e

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
