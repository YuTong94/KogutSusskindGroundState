import KSVacuum.WeakMaxwellRoll

/-!
# The deck action factors through the cyclic group when the twist closes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {q : ℕ} (T : ℕ) (Ω : GroupQ) (j : ℤ) (A : Edge N M (T*q) → ℍ)

theorem roll_comp (i : ℤ) :
    roll T Ω j (roll T Ω i A) = roll T Ω (i+j) A := by
  funext e
  have q : periodMove T N M (i+j) = periodMove T N M j + periodMove T N M i := by
    simp [periodMove,Energy.stride,add_mul,add_comm]
  rw [roll,roll,roll,← turn_comp,zpow_add,mul_inv_rev,q,projected_add,add_assoc]

variable (h : Ω^q = 1)
include h

theorem roll_congr {i r : ℤ} (e : (i : ZMod q) = (r : ZMod q)) :
    roll T Ω i A = roll T Ω r A := by
  obtain ⟨a,b⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e.symm
  have p : Ω^i = Ω^r := by
    rw [← sub_add_cancel i r,b,zpow_add,turn_period h,one_mul]
  have v : periodMove T N M i =
      periodMove T N M r + Energy.stride (T*q) N M (a,0) := by
    simp [periodMove,Energy.stride]
    rw [show i = (q:ℤ)*a+r from sub_eq_iff_eq_add.mp b]
    ring
  funext x
  rw [roll,roll,p,v,project_period]

variable [NeZero q]

def orbitMean := avg (fun i : ZMod q => roll T Ω i.val A)

theorem roll_mean : roll T Ω j (orbitMean T Ω A) = orbitMean T Ω A := by
  have c : roll T Ω j (orbitMean T Ω A) =
      avg (fun i : ZMod q => roll T Ω j (roll T Ω i.val A)) := by
    funext e
    simp only [orbitMean,avg,roll,Pi.smul_apply,Finset.sum_apply,map_smul,map_sum]
  rw [c,orbitMean,avg,avg]
  apply congrArg (_ • ·)
  refine Fintype.sum_equiv (Equiv.addRight (j:ZMod q)) _ _ fun i => ?_
  rw [roll_comp]
  apply roll_congr T Ω A h
  simp

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
