import KSVacuum.WeakMaxwellSquares
import KSVacuum.WeakMaxwellGauge
import KSVacuum.WeakQuotientPhysicalRead

/-!
# The complete twisted energy is quadratic on all quotient link coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
open Linearized QuotientVolume
variable [NeZero N] [NeZero T] (Ω : GroupQ) (a : Fin 3) (v : Energy.Lattice)

def sampleColour (X : Circle.Data N T) :=
  component (unfoldField Ω (fromCircle X)) a

def sampleSquare (D : Responses g f c) (X : Circle.Data N T) (w : Index × Index) :=
  (Energy.Flow.term (D.matrix v) (sampleColour Ω a X) (sampleColour Ω a X) w).re

theorem sample_add (X Y : Circle.Data N T) (i : Index) :
    sampleColour Ω a (X+Y) i = sampleColour Ω a X i + sampleColour Ω a Y i := by
  simp only [sampleColour,fromCircle_add,unfold_add,component,Pi.add_apply,colour_add,
    Complex.ofReal_add]

theorem sample_scale (X : Circle.Data N T) (i : Index) (t : ℝ) :
    sampleColour Ω a (t • X) i = t * sampleColour Ω a X i := by
  have b : fromCircle (t • X) = t • fromCircle X := by
    funext e
    exact map_smul Atlas.embed t
      (fun c => X ((circleLabel N T e).1,(circleLabel N T e).2,c))
  simp only [sampleColour,b,unfoldField,periodize,Pi.smul_apply,map_smul,component,colour_smul,
    Complex.ofReal_mul]

theorem sample_square (D : Responses g f c) (w : Index × Index) :
    QuadraticLine (fun X : Circle.Data N T => sampleSquare Ω a v D X w) := by
  intro X Y t
  simp [sampleSquare,Energy.Flow.term,sample_add,sample_scale]
  ring

variable (s : Valid D N N)
include s

theorem sample_value (X : Circle.Data N T) :
    HasSum (sampleSquare Ω a v D X) (D.value v (sampleColour Ω a X)) := by
  obtain ⟨_,_,_,h,p⟩ := s.1
  have b := component_bound (unfold_norm Ω (fromCircle X)) a
  exact Complex.hasSum_re ((h.weight v).summable v p b b).hasSum

theorem value_line :
    QuadraticLine (fun X : Circle.Data N T => D.value v (sampleColour Ω a X)) := by
  intro X Y t
  have q := sample_value (T := T) Ω a v s
  apply (q (X + t • Y)).unique
  convert ((q X).add ((((q (X+Y)).sub (q X)).sub (q Y)).mul_left t)).add
    ((q Y).mul_left (t^2)) using 1
  exact funext fun w => sample_square Ω a v D w X Y t

def circleCost (D : Responses g f c) (Ω : GroupQ) (X : Circle.Data N T) :=
  total D Ω (fromCircle X)

theorem cost_line :
    QuadraticLine (circleCost (N := N) (T := T) D Ω) := by
  intro X Y t
  simp only [circleCost,total,bill,charge,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => value_line Ω i (root x) s X Y t

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
