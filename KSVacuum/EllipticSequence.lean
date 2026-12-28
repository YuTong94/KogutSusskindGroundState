import KSVacuum.EllipticShielded

/-!
# A summable bound for both mass sequences
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}

structure Poles (B : ℝ) (s : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < s i
  linear : ∀ i : ℕ, (i:ℝ)+1 ≤ length B * s i

theorem ordinary (hc : 0 < c) (l : c ≤ B) : Poles B (mass c) :=
  ⟨mass_pos hc,ordinary_lower hc l⟩

theorem odd_poles (hc : 0 < c) (l : c ≤ B) : Poles B (pole c) :=
  ⟨pole_pos hc,pole_lower hc l⟩

theorem Poles.admissible (h : Poles B s) (n : ℕ) : Admissible B (s n) :=
  ⟨h.pos _,(le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (h.linear n)⟩

def massCost (B : ℝ) := length B ^ 2 * (π^2/6)

def productCost (B : ℝ) := 4 * exp (4*massCost B)

theorem massCost_nonneg (B : ℝ) : 0 ≤ massCost B := by unfold massCost; positivity

theorem productCost_pos (B : ℝ) : 0 < productCost B := by unfold productCost; positivity

theorem Poles.sum (h : Poles B s) (S : Finset ℕ) :
    ∑ i ∈ S, 1/(s i)^2 ≤ massCost B := by
  have p := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [range_one,sum_singleton,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero,
    sub_zero,Nat.cast_add,Nat.cast_one] at p
  have q := p.summable.sum_le_tsum S (fun _ _ => by positivity)
  rw [p.tsum_eq] at q
  apply le_trans _ (mul_le_mul_of_nonneg_left q (sq_nonneg (length B)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have l := pow_le_pow_left₀ (by positivity) (h.linear i) 2
  have v := h.pos i
  rw [mul_pow] at l
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact l

theorem Poles.price (h : Poles B s) (q : α ∈ Set.Icc (0:ℝ) 1) (S : Finset ℕ) :
    4 * exp (∑ i ∈ S, 4*α^2/(s i)^2) ≤ productCost B := by
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.sum S) (show (0:ℝ) ≤ 4 by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by linarith [pow_le_one₀ q.1 q.2 (n := 2)])
    (sq_nonneg _)

end KSVacuum.Uneven.Slab.Elliptic
