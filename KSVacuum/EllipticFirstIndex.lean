import KSVacuum.EllipticDerivative

/-!
# The first retained resolvent in the quotient expansion of RH §2.1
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

/-- The last factor n is retained for certain. The preceding slots are mixtures. -/
def retained (c t : ℝ) (j n : ℕ) (p : ℝ) :=
  (1-t^2) * (normalized (mass c n) p * ∏ a ∈ Ico j n, mix t (mass c a) p)

theorem retained_self (c t : ℝ) (n : ℕ) :
    retained c t n n = fun p => (1-t^2)*normalized (mass c n) p := by
  funext p
  simp [retained]

theorem retained_step (c t : ℝ) {j n : ℕ} (h : j < n) :
    retained c t j n = fun p => t^2 * retained c t (j+1) n p +
      (1-t^2)^2 * (normalized (mass c j) p * normalized (mass c n) p *
        ∏ a ∈ Ico (j+1) n, mix t (mass c a) p) := by
  funext p
  unfold retained
  rw [prod_eq_prod_Ico_succ_bot h]
  simp only [mix]
  ring

/-- Multiplication by the prefactor 1−t² lets the induction cover t=1 as well. -/
theorem first_retained (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (l : scale c ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin 3) {j n : ℕ} (v : j ≤ n) :
    DiffRows k N i α (derivativeCost B * (1+(j:ℝ)*(1-t^2))) (retained c t j n) := by
  have f : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  have p := derivativeCost_pos r.positive
  induction v using Nat.decreasingInduction with
  | self =>
    rw [retained_self]
    have a := normalized_derivative (N := N) r hk
      (ordinary_admissible hc ((scale_c hc).trans l) n) i
    have b : 128*mass c n ≤ derivativeCost B * ((n:ℝ)+1) := by
      unfold derivativeCost
      have := r.positive
      linarith only [mass_upper hc l n,
        show 0 ≤ π*B*((n:ℝ)+1)*productCost B^2 by positivity]
    apply ((a.mono b).scaled f).mono
    linarith only [mul_nonneg p.le (sq_nonneg t)]
  | of_succ j h ih =>
    rw [retained_step c t h]
    apply ((ih.scaled (sq_nonneg t)).add
      ((picked r hk hc l ht i j n (Ico (j+1) n)).scaled (sq_nonneg (1-t^2)))).mono
    rw [Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

def telescoped (c t : ℝ) (n : ℕ) (p : ℝ) :=
  ∑ i ∈ range n, (1/(mass c i)^2)*retained c t 0 i p

theorem finite_quotient (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (l : scale c ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin 3) (n : ℕ) :
    DiffRows k N i α (massCost B * derivativeCost B) (telescoped c t n) := by
  have e (n : ℕ) :
      DiffRows k N i α ((∑ j ∈ range n, 1/(mass c j)^2)*derivativeCost B) (telescoped c t n) := by
    induction n with
    | zero =>
      rw [show telescoped c t 0 = fun _ => 0 by funext; simp [telescoped],range_zero,sum_empty,zero_mul]
      exact DiffRows.zero k N i α
    | succ n ih =>
      have d := first_retained (N := N) r hk hc l ht i (Nat.zero_le n)
      simp only [Nat.cast_zero,zero_mul,add_zero,mul_one] at d
      have a := ih.add (d.scaled (by positivity : 0 ≤ 1/(mass c n)^2))
      rw [show telescoped c t (n+1) = fun p => telescoped c t n p + 1/(mass c n)^2 * retained c t 0 n p by
        funext; simp only [telescoped,sum_range_succ],sum_range_succ,add_mul]
      exact a
  exact (e n).mono (mul_le_mul_of_nonneg_right
    ((ordinary hc ((scale_c hc).trans l)).sum (range n)) (derivativeCost_pos r.positive).le)

end KSVacuum.Uneven.Slab.Elliptic
