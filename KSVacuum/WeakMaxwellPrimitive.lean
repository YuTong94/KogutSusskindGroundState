import KSVacuum.WeakMaxwellClock
import KSVacuum.WeakMaxwellTelescope

/-!
# The temporal root coordinate as a primitive on the integer cover
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval Weak.TerminalChart
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
open Physical.PW.Micro Oscillator.Colour KSVacuum.QuotientVolume.Circle
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (Ω : GroupQ) (u : Parameters N S)

def clockSum (f : ℤ → ℍ) (t : ℤ) :=
  (∑ i ∈ Finset.range t.toNat, f i) - ∑ i ∈ Finset.range (-t).toNat, f (-(i:ℤ)-1)

theorem clock_step (f : ℤ → ℍ) (t : ℤ) :
    clockSum f (t+1) - clockSum f t = f t := by
  rw [clockSum,clockSum]
  rcases le_or_gt 0 t with h|h
  · rw [show (t+1).toNat = t.toNat+1 by omega,sum_range_succ,
      show (-(t+1)).toNat = (-t).toNat by omega,Int.toNat_of_nonneg h]
    abel
  rw [show t.toNat = (t+1).toNat by omega,show (-t).toNat = (-(t+1)).toNat+1 by omega,
    sum_range_succ,show -((-(t+1)).toNat:ℤ)-1 = t by omega]
  abel

theorem clock_interval (f : ℤ → ℍ) (t : ℤ) (d : ℕ) :
    clockSum f (t+d) - clockSum f t = ∑ i : Fin d, f (t+i.val) := by
  have e := sum_range_sub (fun i : ℕ => clockSum f (t+i)) d
  simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,← add_assoc,clock_step] at e
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e.symm

def angleAt (v : Energy.Lattice) :=
  Atlas.embed (potential (NeZero.pos N) u (layer S v.1)
    (spatialSiteEquiv N (v.2.1,v.2.2)))

def rootAngle (t : Fin S) :=
  Atlas.embed (fun i => u (t,QuotientVolume.root (NeZero.pos N),i))

def rate (t : ℤ) := Oscillator.Colour.turn (sheet S Ω t) (rootAngle u (layer S t))

def gaugeAt (v : Energy.Lattice) :=
  Oscillator.Colour.turn (sheet S Ω v.1) (angleAt u v) + clockSum (rate Ω u) v.1

end KSVacuum.QuotientVolume.Torus
