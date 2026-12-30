import KSVacuum.WeakMaxwellCollapse

/-!
# The averaged minimizer restricts to a twisted competitor with exactly the given output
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

private theorem periodize_avg {I : Type} [Fintype I] (U : I → Edge N M T → ℍ) :
    periodize (avg U) = avg (fun i => periodize (U i)) := by
  funext e
  simp only [periodize,avg,Pi.smul_apply,Finset.sum_apply]

variable [NeZero n] [NeZero m] [NeZero l]

theorem linear_read_avg {I : Type} [Fintype I] (U : I → Edge N M T → ℍ) :
    Linearized.read P (avg U) = avg (fun i => Linearized.read P (U i)) := by
  apply periodize_injective
  rw [← flat_read,periodize_avg,periodize_avg]
  funext e
  simp only [← flat_read,← coverMap_apply,avg,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply]

variable [NeZero N] [NeZero M] [NeZero T]
variable {q : ℕ} {Ω : GroupQ} (h : Ω^q = 1)
variable [NeZero q] {A : Edge N M (T*q) → ℍ} {Y : Edge n m l → ℍ}
  (a : Linearized.read (cycleMesh P q) A = inflate q Ω Y)

include h a
omit [NeZero N] [NeZero M] [NeZero T] in
theorem mean_read :
    Linearized.read (cycleMesh P q) (orbitMean T Ω A) = inflate q Ω Y := by
  rw [orbitMean,linear_read_avg]
  have r (i : ZMod q) :
      Linearized.read (cycleMesh P q) (roll T Ω i.val A) = inflate q Ω Y := by
    rw [roll_read Ω _ _ P,a,roll_inflate _ Ω _ h]
  simp only [r,avg_const]

theorem downstairs_read :
    read P Ω (downstairs T Ω A) = Y := by
  have e := read_inflate P h (downstairs T Ω A)
  rw [lift_downstairs _ _ _ h,mean_read P h a] at e
  exact (shrink_inflate h _).symm.trans
    ((congrArg (fun X => restrictField n m l (periodize X)) e.symm).trans (shrink_inflate h Y))

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
