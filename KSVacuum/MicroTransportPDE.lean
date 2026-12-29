import KSVacuum.MicroTransportLaplacian
import KSVacuum.MicroTransportChain

/-!
# The physical Hamilton–Jacobi transport hierarchy through the third correction
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

theorem half_re (z : ℂ) : (z / 2).re = z.re / 2 := by
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]

variable (h : Tube r s X Y)
include h

theorem Interior.row_force (j : ℕ) :
    (fieldLap (profiles r X j s) Y +
      ∑ i ∈ range (j+1), Barrier.pairing (profiles r X i s) (profiles r X (j-i) s) Y)/2 =
    s^j * (rowSource j (coeff r) (stateData X Y s)).re := by
  have b : (∑ i ∈ range (j+1), Barrier.pairing (profiles r X i s)
      (profiles r X (j-i) s) Y) = s^j *
      (∑ i ∈ range (j+1), pairC (coeff r i) (coeff r (j-i)) (stateData X Y s)).re := by
    rw [Complex.re_sum,mul_sum]
    refine sum_congr rfl fun i a => ?_
    rw [profiles,profiles,profile_pair (coeff_real r i) h (coeff_real r (j-i)),
      Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp a))]
  rw [b,profiles,profile_lap (coeff_real r j) h,rowSource,half_re,Complex.add_re]
  ring

theorem physical_transport (p : 0 < s) :
    Barrier.TransportAt (fun t => energy r t X) (profiles r X) s Y := by
  constructor
  · have d := profile_equation h (coeff_real r 0) p 0
    rw [h.first_equation,pow_zero,one_mul,firstSource,half_re,Complex.sub_re,
      Complex.ofReal_re,dimension] at d
    rw [energy_lap h]
    apply mul_left_cancel₀ p.ne'
    rw [show profiles r X 0 = profile 0 (coeff r 0) X from rfl,d]
    field_simp
    ring
  intro j _
  have d := profile_equation h (coeff_real r (j+1)) p (j+1)
  rw [h.next_equation,pow_succ] at d
  rw [h.row_force]
  apply mul_left_cancel₀ p.ne'
  rw [show profiles r X (j+1) = profile (j+1) (coeff r (j+1)) X from rfl,d]
  ring

end KSVacuum.Physical.MicroEuler
