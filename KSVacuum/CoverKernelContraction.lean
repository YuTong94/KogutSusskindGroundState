import KSVacuum.CoverKernelBalances

/-!
# One estimate for summing a scalar contraction or a family of roots
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}


variable [Fintype X] [Fintype Y]

def sumPrice (B C D : ℝ) := (C+4*B)*D

theorem Pairing.contract (h : Pairing G H p q ρ σ L) (j : J)
    (f : X → ℝ) (g : Y → ℝ) (a : 0 ≤ β) (r : α ≤ β) (s : 0 ≤ S) (l : 2*S ≤ L)
    (b : 0 ≤ B) (c : 0 ≤ C)
    (o : ∑ x, exp (-(β/2)*G.d (p j) (ρ x)) ≤ D)
    (u : ∑ y, exp (-(β/2)*H.d j (σ y)) ≤ D)
    (v : ∀ x, |f x| ≤ B * exp (-β*G.d (p j) (ρ x)))
    (w : ∀ y, |g y| ≤ B * exp (-β*H.d j (σ y)))
    (m : ∀ y, H.d j (σ y) < S → |f (q y) - g y| ≤ C * exp (-α*S)) :
    |∑ x, f x - ∑ y, g y| ≤ sumPrice B C D * exp (-(α/2)*S) := by
  have z : |∑ x with G.d (p j) (ρ x) < S, f x - ∑ y with H.d j (σ y) < S, g y| ≤
      (C+2*B) * exp (-(α/2)*S) * D := by
    rw [← h.near_sum l j f,← sum_sub_distrib]
    apply shell_sum (by positivity) u
    intro y hy
    have t := (mem_filter.mp hy).2
    have n := v (q y)
    rw [h.near l y t] at n
    have e := (abs_sub _ _).trans (add_le_add n (w y))
    rw [← add_mul,← two_mul] at e
    have d := share c (mul_nonneg zero_le_two b) (m y t) e
    rw [show -α*S/2 = -(α/2)*S by ring,
      show -β*H.d j (σ y)/2 = -(β/2)*H.d j (σ y) by ring] at d
    exact d
  have d := tail_sum b a r s o v
  have e := tail_sum b a r s u w
  rw [abs_le] at d e z ⊢
  unfold sumPrice
  constructor <;> linarith only [d,e,z]

end Compare

end KSVacuum.Hessian.Cover
