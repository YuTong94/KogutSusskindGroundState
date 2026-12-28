import KSVacuum.ProductBasis

/-!
# Exact multidegrees and orthogonality against words of lower degree
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature Poly
variable {N n : ℕ} {hn : 0 < N}

def profile (i : Multi N n) : Edge N → ℕ := fun e => (i e).1.val
def total (i : Multi N n) : ℕ := ∑ e, profile i e
def energy (i : Multi N n) : ℝ := ∑ e, Test.weight (profile i e)

theorem product_degree (i : Multi N n) : Tensor.psi i ∈ degrees (profile i) := by
  have k (e : Edge N) : phi (i e) ∈ polys (profile i e) :=
    (psi_mem (i e).2.1 (i e).2.2).representative (continuous_psi _ _)
  have m := degrees_prod (r := fun e => limit e (profile i e))
    (v := fun e => put e (phi (i e))) univ (fun e => put_mem e (k e))
  rw [show (∑ e, limit e (profile i e)) = profile i from by funext t; simp [limit]] at m
  exact m

theorem bracket_low {m : ℕ} {f : Functions₁} (x : Idx n) (h : m < x.1.val)
    (hf : f ∈ polys m) : bracket (phi x) f = 0 := by
  obtain ⟨c,hc⟩ := Tensor.expand hf
  have z (y : Idx m) : bracket (phi x) (phi y) = 0 :=
    psi_zero ((Nat.le_of_lt_succ y.1.isLt).trans_lt h) _ _ _ _
  unfold bracket at *
  simp_rw [hc,mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Hopf.int_compact (by fun_prop))]
  refine sum_eq_zero fun y _ => ?_
  simp_rw [mul_left_comm (conj _) (c y)]
  rw [integral_const_mul,z,mul_zero]

theorem low_word (i : Multi N n) (w : Word N) (e : Edge N)
    (h : degree w e < profile i e) :
    ⟪wave N (Tensor.psi i),wave N (word w)⟫_ℂ = 0 := by
  rw [← product_piece w,L2.inner_def]
  let f (e : Edge N) (q : GroupQ) := conj (phi (i e) q) * piece w e q
  calc
    _ = ∫ U, ∏ e, f e (U e) ∂law N := by
      apply integral_congr_ae
      filter_upwards [wave_value (Tensor.psi i),wave_value (product (piece w))] with U a b
      rw [a,b,RCLike.inner_apply,mul_comm,psi_apply,product_apply,map_prod,← prod_mul_distrib]
    _ = _ := by
      rw [integral_fintype_prod_eq_prod (E := fun _ : Edge N => GroupQ) f]
      exact prod_eq_zero (mem_univ e) (bracket_low (i e) h (piece_mem _ _))

theorem low_ne (i : Multi N n) (w : Word N) (h : w.length ≤ total i)
    (k : degree w ≠ profile i) :
    ⟪wave N (Tensor.psi i),wave N (word w)⟫_ℂ = 0 := by
  by_cases a : ∃ e, degree w e < profile i e
  · obtain ⟨e,he⟩ := a
    exact low_word i w e he
  push Not at a
  obtain ⟨e,he⟩ := Function.ne_iff.mp k
  rw [length_eq] at h
  exact False.elim (not_lt_of_ge h
    (sum_lt_sum (fun j _ => a j) ⟨e,mem_univ _,(a e).lt_of_ne he.symm⟩))

end KSVacuum.Physical.PW
