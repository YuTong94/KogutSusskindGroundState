import KSVacuum.InteractionOrder

/-!
# Homogeneous terms of substitution into rooted interactions

The coefficients of the different legs can vary independently. In degree k
there is just one term using a degree-k input. Higher classical inputs see
only degrees strictly below k−1 of the stationary field.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}

def total (v : Fin r → Fin (k+1)) := ∑ i, (v i).val

def choices (r k : ℕ) :=
  univ.filter (fun v : Fin r → Fin (k+1) => (∀ i, 0 < (v i).val) ∧ total v = k)

theorem degrees {v : Fin r → Fin (k+1)} (h : v ∈ choices r k) :
    r ≤ k ∧ ∀ i, (v i).val + r ≤ k+1 := by
  obtain ⟨_,l,h⟩ := mem_filter.mp h
  have a : (∑ i, ((v i).val-1)) + r = k := by
    refine Eq.trans ?_ h
    unfold total
    calc
      _ = ∑ i, ((v i).val-1+1) := by rw [sum_add_distrib]; simp
      _ = _ := sum_congr rfl fun i _ => Nat.sub_add_cancel (l i)
  refine ⟨by omega,fun i => ?_⟩
  have t : (v i).val-1 ≤ ∑ i, ((v i).val-1) :=
    single_le_sum (f := fun i => (v i).val-1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

def hom (r k : ℕ) (M : Fin r → ℕ → ℝ) :=
  ∑ v ∈ choices r k, ∏ i, M i (v i).val

theorem too_many (h : k < r) (M : Fin r → ℕ → ℝ) : hom r k M = 0 := by
  apply sum_eq_zero
  intro v hv
  exact (not_le.mpr h (degrees hv).1).elim

theorem diagonal (hk : 0 < k) (M : Fin k → ℕ → ℝ) :
    hom k k M = ∏ i, M i 1 := by
  let w : Fin k → Fin (k+1) := fun _ => ⟨1,by omega⟩
  have q : choices k k = {w} := by
    ext v
    rw [mem_singleton]
    constructor
    · intro h
      funext i
      have := (degrees h).2 i
      have b := (mem_filter.mp h).2.1 i
      exact Fin.ext (show (v i).val = 1 by omega)
    rintro rfl
    exact mem_filter.mpr ⟨mem_univ _,⟨fun _ => Nat.zero_lt_one,by simp [w,total]⟩⟩
  rw [hom,q,sum_singleton]

theorem same_stationary (hr : 3 ≤ r) (M L : Fin r → ℕ → ℝ)
    (h : ∀ i n, n+1 < k → M i n = L i n) :
    hom r k M = hom r k L := by
  refine sum_congr rfl fun v hv => prod_congr rfl fun i _ => h i _ ?_
  have := (degrees hv).2 i
  omega

theorem classical_value (hr : 2 ≤ r) (M L : Fin r → ℕ → ℝ)
    (h : ∀ i n, n < k → M i n = L i n) :
    hom r k M = hom r k L := by
  refine sum_congr rfl fun v hv => prod_congr rfl fun i _ => h i _ ?_
  have := (degrees hv).2 i
  omega

end KSVacuum.Local
