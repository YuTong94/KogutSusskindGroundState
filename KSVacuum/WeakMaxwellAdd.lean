import KSVacuum.WeakMaxwellMap

/-!
# Additivity on finite bonds and on scalar quotient triples
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable (P : Mesh k N M T n m l)
variable (Ω : GroupQ)

theorem unfold_add (A B : Edge N M T → ℍ) :
    unfoldField Ω (A+B) = unfoldField Ω A + unfoldField Ω B := by
  funext i
  simp only [unfoldField,periodize,Pi.add_apply,map_add]

theorem read_add (A B : Edge N M T → ℍ) :
    read P Ω (A+B) = read P Ω A + read P Ω B := by
  rw [read,unfold_add,readCover_add]
  rfl

open QuotientVolume
variable [NeZero N] [NeZero T]
theorem fromCircle_add (A B : Circle.Data N T) :
    fromCircle (A+B) = fromCircle A + fromCircle B := by
  funext e
  exact map_add Atlas.embed (fun i => A ((circleLabel N T e).1,(circleLabel N T e).2,i))
    (fun i => B ((circleLabel N T e).1,(circleLabel N T e).2,i))

theorem toCircle_add (A B : Edge N N T → ℍ) :
    toCircle (A+B) = toCircle A + toCircle B := by
  funext i
  exact Linearized.colour_add i.2.2 _ _

variable [NeZero n] [NeZero l]

theorem readCircle_add (Q : Mesh k N N T n n l) (g : GroupQ) (A B : Circle.Data N T) :
    readCircle Q g (A+B) = readCircle Q g A + readCircle Q g B := by
  rw [readCircle,fromCircle_add,read_add,toCircle_add]
  rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
