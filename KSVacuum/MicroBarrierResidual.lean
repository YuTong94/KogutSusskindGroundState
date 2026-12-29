import KSVacuum.MicroBarrierPair
import KSVacuum.MicroBarrierCancel

/-!
# The exact WKB residual after solving the four transport equations
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} [Fintype I] {E : Profile I} {b : ℕ → Profile I} {a s : ℝ}
  {Y : LinkField I} {V : LinkField I → ℝ}

theorem residual_eq (ha : 0 < a) (hs : 0 < s)
    (h : RegularAt E s Y) (k : ∀ j ≤ 3, RegularAt (b j) s Y)
    (hj : speed E s Y + 1/2 * pairing (E s) (E s) Y = V Y)
    (tr : TransportAt E b s Y) :
    residual a V (wkbLog a E b) s Y = -a^4/2 *
      omitted a (fieldLap (b 3 s) Y) (fun i j => pairing (b i s) (b j s) Y) := by
  rw [residual,log_speed ha hs h k,log_lap ha hs h k,log_square ha hs h k]
  exact cancel ha (Fintype.card I:ℝ) s (V Y) (speed E s Y) (fieldLap (E s) Y)
    (pairing (E s) (E s) Y) (fun j => speed (b j) s Y)
    (fun j => fieldLap (b j s) Y) (fun j => pairing (E s) (b j s) Y)
    (fun i j => pairing (b i s) (b j s) Y) hj tr.initial tr.next

theorem lap_exp (h : RegularAt E s Y) :
    fieldLap (fun X => exp (E s X)) Y =
      exp (E s Y) * (fieldLap (E s) Y + pairing (E s) (E s) Y) := by
  rw [lap_jet (fun t X => exp (E t X)),lap_jet]
  simp only [h.second_exp,← mul_sum,sum_add_distrib]
  rfl

theorem residual_pde (h : RegularAt E s Y) (a : ℝ) (V : LinkField I → ℝ) :
    speed (fun t X => exp (E t X)) s Y -
      a/2 * fieldLap (fun X => exp (E s X)) Y + V Y/a * exp (E s Y) =
      exp (E s Y) * residual a V E s Y := by
  rw [h.speed_exp,lap_exp h,residual]
  ring

end Barrier

end KSVacuum.Physical.PW.Micro
