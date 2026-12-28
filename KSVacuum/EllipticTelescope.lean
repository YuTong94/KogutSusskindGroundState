import KSVacuum.EllipticFirstIndex

/-!
# The removable value of the telescoping quotient
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open Filter
open scoped Topology
variable {x a c t p : ℝ}

def quotient (c t p : ℝ) :=
  if p = 0 then (1-t^2)*(c^2/6) else (1 - damp (c*p) / damp (t*(c*p))) / p^2

theorem telescope_step (hc : 0 < c) (t p : ℝ) (n : ℕ) :
    p^2 * (1/(mass c n)^2 * retained c t 0 n p) =
      product (mass c) t n p - product (mass c) t (n+1) p := by
  simp only [retained,product,Nat.Ico_zero_eq_range,prod_range_succ]
  let a := mass c n
  have h : 0 < a := mass_pos hc n
  have e : p^2 / a^2 * normalized a p = 1-normalized a p := by
    unfold normalized
    field_simp
    ring
  unfold mix
  linear_combination (1-t^2)*(∏ i ∈ range n,
    (t^2+(1-t^2)*normalized (mass c i) p)) * e

theorem telescope_identity (hc : 0 < c) (t p : ℝ) (n : ℕ) :
    p^2 * telescoped c t n p = 1 - product (mass c) t n p := by
  rw [telescoped,mul_sum]
  simp_rw [telescope_step hc]
  rw [sum_range_sub' (fun j => product (mass c) t j p)]
  simp [product]

theorem mass_sum (hc : 0 < c) : HasSum (fun n => 1 / (mass c n)^2) (c^2/6) := by
  have p := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [range_one,sum_singleton,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero,
    sub_zero,Nat.cast_add,Nat.cast_one] at p
  have g := p.mul_left (c^2/π^2)
  rw [show c^2/π^2 * (π^2/6) = c^2/6 by have := pi_pos; field_simp] at g
  refine g.congr_fun fun n => ?_
  unfold mass
  field_simp

theorem quotient_limit (hc : 0 < c) (ht : 0 ≤ t) (hp : 0 ≤ p) :
    Tendsto (fun n => telescoped c t n p) atTop (𝓝 (quotient c t p)) := by
  rcases hp.eq_or_lt with rfl|hp
  · have u (n : ℕ) : normalized (mass c n) 0 = 1 := by simp [normalized,(mass_pos hc n).ne']
    have v (n : ℕ) : mix t (mass c n) 0 = 1 := by rw [mix,u]; ring
    rw [quotient,ite_eq_left rfl]
    apply ((mass_sum hc).mul_left (1-t^2)).tendsto_sum_nat.congr
    intro n
    refine sum_congr rfl fun j _ => ?_
    simp only [retained,u,v,prod_const_one,mul_one]
    ring
  rw [quotient,ite_eq_right hp.ne']
  apply ((tendsto_const_nhds.sub (mix_limit hc hp.le ht)).div_const (p^2)).congr
  intro n
  exact (div_eq_iff (by positivity : p^2 ≠ 0)).mpr
    ((telescope_identity hc t p n).symm.trans (mul_comm ..))

end KSVacuum.Uneven.Slab.Elliptic
