import KSVacuum.MicroBarrierLinear

/-!
# First and diagonal second jets of the normalized WKB logarithm
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} [Fintype I] {E : Profile I} {b : ℕ → Profile I} {a s : ℝ}
  {Y : LinkField I} (ha : 0 < a) (hs : 0 < s) (h : RegularAt E s Y)
  (k : ∀ j ≤ 3, RegularAt (b j) s Y)
include ha hs h k

theorem log_first (e : I) (i : Fin 3) :
    grad e i (wkbLog a E b) s Y =
      mix a (grad e i E s Y) (fun j => grad e i (b j) s Y) := by
  have d := layer_regular a k
  have t := (RegularAt.const (-1/a)).mul h
  rw [wkbLog_form,(norm_reg ha hs Y).grad_add (t.add (RegularAt.sum (range 4) d)),
    t.grad_add (RegularAt.sum (range 4) d),
    (RegularAt.const (-1/a)).grad_mul h,grad_sum (range 4) d,mix]
  have c (j : ℕ) (hj : j ∈ range 4) :
      grad e i (layer a b j) s Y = a^j * grad e i (b j) s Y := by
    unfold layer
    rw [(RegularAt.const (a^j)).grad_mul (k j (by rw [mem_range] at hj; omega))]
    simp only [grad_time,zero_mul,zero_add]
  rw [sum_congr rfl c]
  simp only [grad_time,zero_mul,zero_add]

theorem log_second (e : I) (i : Fin 3) :
    grad e i (grad e i (wkbLog a E b)) s Y =
      mix a (grad e i (grad e i E) s Y) (fun j => grad e i (grad e i (b j)) s Y) := by
  have d := layer_regular a k
  have t := (RegularAt.const (-1/a)).mul h
  rw [wkbLog_form,(norm_reg ha hs Y).second_add (t.add (RegularAt.sum (range 4) d)),
    t.second_add (RegularAt.sum (range 4) d),
    (RegularAt.const (-1/a)).second_mul h,second_sum (range 4) d,mix]
  have c (j : ℕ) (hj : j ∈ range 4) :
      grad e i (grad e i (layer a b j)) s Y = a^j * grad e i (grad e i (b j)) s Y := by
    unfold layer
    rw [(RegularAt.const (a^j)).second_mul (k j (by rw [mem_range] at hj; omega))]
    simp only [grad_time,zero_mul,mul_zero,zero_add]
  rw [sum_congr rfl c]
  simp only [grad_time,zero_mul,mul_zero,zero_add]

end Barrier

end KSVacuum.Physical.PW.Micro
