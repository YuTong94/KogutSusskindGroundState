import KSVacuum.MicroBarrierJet

/-!
# Polarization of the normalized WKB profile
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {J : Type}

theorem sum_mix (S : Finset J) (a : ℝ) (x : J → ℝ) (g : J → ℕ → ℝ) :
    (∑ i ∈ S, mix a (x i) (g i)) =
      mix a (∑ i ∈ S, x i) (fun j => ∑ i ∈ S, g i j) := by
  simp only [mix,sum_add_distrib,← mul_sum]
  rw [sum_comm (s := S)]
  simp only [mul_sum]

theorem mix_mul (a x y : ℝ) (f : ℕ → ℝ) :
    mix a x f * y = mix a (x*y) (fun j => f j*y) := by
  simp only [mix,add_mul,sum_mul,mul_assoc]

variable {I : Type} [Fintype I] {E : Profile I} {b : ℕ → Profile I} {a s : ℝ}
  {Y : LinkField I}

theorem lap_jet (U : Profile I) (s : ℝ) (Y : LinkField I) :
    fieldLap (U s) Y = ∑ e, ∑ i, grad e i (grad e i U) s Y := by
  unfold fieldLap
  simp only [lapAt_diff,grad]

theorem pair_jet (U : Profile I) (G : LinkField I → ℝ) (s : ℝ) (Y : LinkField I) :
    pairing (U s) G Y = ∑ e, ∑ i, grad e i U s Y * diff e i G Y := rfl

theorem pairing_comm (F G : LinkField I → ℝ) (Y : LinkField I) :
    pairing F G Y = pairing G F Y := by
  unfold pairing pairAt
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

variable (ha : 0 < a) (hs : 0 < s) (h : RegularAt E s Y)
  (k : ∀ j ≤ 3, RegularAt (b j) s Y)
include ha hs h k

theorem log_lap :
    fieldLap (wkbLog a E b s) Y = mix a (fieldLap (E s) Y) (fun j => fieldLap (b j s) Y) := by
  simp only [lap_jet,log_second ha hs h k,sum_mix]

theorem log_pair (G : LinkField I → ℝ) :
    pairing (wkbLog a E b s) G Y =
      mix a (pairing (E s) G Y) (fun j => pairing (b j s) G Y) := by
  simp only [pair_jet,log_first ha hs h k,mix_mul,sum_mix]

theorem log_square :
    pairing (wkbLog a E b s) (wkbLog a E b s) Y =
      mix a (mix a (pairing (E s) (E s) Y) (fun j => pairing (E s) (b j s) Y))
        (fun i => mix a (pairing (E s) (b i s) Y) (fun j => pairing (b j s) (b i s) Y)) := by
  rw [log_pair ha hs h k]
  have d (F : LinkField I → ℝ) :
      pairing F (wkbLog a E b s) Y =
        mix a (pairing (E s) F Y) (fun j => pairing (b j s) F Y) :=
    (pairing_comm _ _ _).trans (log_pair ha hs h k F)
  simp only [d,pairing_comm (G := E s)]

end Barrier

end KSVacuum.Physical.PW.Micro
