import KSVacuum.LevelGrowth

/-!
# Discreteness and heat summability at every positive time

Cover the level indices by polynomial-sized groups. Their Boltzmann
weights have a summable exponential majorant including multiplicity.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Physical.Problem

variable {N m d : ℕ} {r : ℝ}

def majorant (d : ℕ) (r : ℝ) (a : ℕ × ℕ) : ℝ :=
  if a.2 < (a.1+1)^d then exp (-r*a.1) else 0

theorem row_sum (d : ℕ) (r : ℝ) (k : ℕ) :
    HasSum (fun n => majorant d r (k,n)) (((k:ℝ)+1)^d * exp (-r*k)) := by
  have h : ∀ n ∉ range ((k+1)^d), majorant d r (k,n) = 0 :=
    fun n hn => ite_eq_right (mt mem_range.mpr hn)
  have e : ∑ n ∈ range ((k+1)^d), majorant d r (k,n) = ((k:ℝ)+1)^d * exp (-r*k) := by
    rw [sum_congr (rfl : range ((k+1)^d) = _) (g := fun _ => exp (-r*k))
      (fun i hi => show majorant d r (k,i) = _ from by simp [majorant,mem_range.mp hi])]
    simp
  exact e ▸ hasSum_sum_of_ne_finset_zero h

theorem majorant_summable (d : ℕ) (hr : 0 < r) : Summable (majorant d r) := by
  apply (summable_prod_of_nonneg (f := majorant d r) (by
    intro a
    change 0 ≤ majorant d r a
    unfold majorant
    split <;> positivity)).mpr
  refine ⟨fun k => (row_sum d r k).summable,?_⟩
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul d hr)
  refine (h.mul_right (exp r)).congr fun n => ?_
  rw [(row_sum d r n).tsum_eq,mul_assoc,← exp_add,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

theorem zone (hd : d ≠ 0) (n : ℕ) : ∃ k : ℕ, k^d ≤ n ∧ n < (k+1)^d := by
  have h : ∃ k : ℕ, n < (k+1)^d := ⟨n,(Nat.lt_succ_self n).trans_le (Nat.le_self_pow hd _)⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  generalize e : Nat.find h = k
  cases k with
  | zero => rw [zero_pow hd]; exact Nat.zero_le _
  | succ k => exact le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega))

theorem heat (p : Problem N m) (t : ℝ) (ht : 0 < t) :
    Summable (fun n => exp (-t * p.level n)) := by
  have hp := p.pos
  have hx := p.hx
  choose k hk using zone (d := 8*N^2) (by positivity)
  let f : ℕ → ℕ × ℕ := fun n => (k n,n)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.snd e
  apply ((majorant_summable (8*N^2) (show 0 < t * (p.x/4) by positivity)).comp_injective hf)
    |>.of_nonneg_of_le (fun _ => (exp_pos _).le)
  intro n
  change _ ≤ if n < (k n+1)^(8*N^2) then exp (-(t*(p.x/4))*k n) else 0
  rw [ite_eq_left (hk n).2,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (p.growth (hk n).1) ht.le]

def spectrum (p : Problem N m) : HeatSpectrum where
  level := p.level
  ordered := p.ordered
  heat := p.heat

end KSVacuum.Physical.Problem
