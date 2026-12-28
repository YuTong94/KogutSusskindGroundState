import KSVacuum.SegmentSquare

/-!
# Fixing the two subtracted digits leaves a packing of disjoint samples
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


abbrev Digits (b n : ℕ) := Fin b × Fin n

def regroup (b n : ℕ) : Digits b n × Digits b n ≃ Draw (b*n) :=
  (Equiv.prodComm _ _).trans ((Equiv.prodProdProdComm (Fin b) (Fin n) (Fin b) (Fin n)).trans
    (join b n))

theorem regroup_avg (f : Draw (b*n) → ℝ) :
    (↑(b*n):ℝ) * avg f = avg fun z : Digits b n =>
      ∑ a : Fin b, ∑ d : Fin n, f (regroup b n (z,(a,d))) := by
  by_cases h : b*n = 0
  · rcases Nat.mul_eq_zero.mp h with e|e <;> simp [e,avg,Digits]
  unfold avg
  rw [← Equiv.sum_comp (regroup b n) f,Fintype.sum_prod_type]
  simp only [fun z : Digits b n => Fintype.sum_prod_type
    (fun a : Digits b n => f (regroup b n (z,a)))]
  have c : (↑(b*n):ℝ) ≠ 0 := by exact_mod_cast h
  rw [smul_eq_mul,smul_eq_mul,show Fintype.card (Draw (b*n)) = b*n*(b*n) by
    simp [Draw],show Fintype.card (Digits b n) = b*n by simp [Digits],Nat.cast_mul (b*n)]
  field_simp

namespace Pattern
variable (s : Pattern n) (u : ℤ → ℝ) (z : Digits b n)

def start (i : ℤ) := s.p (i-z.1.val) - z.2.val

theorem gap (i : ℤ) : (n:ℤ) ≤ s.start z (i+1) - s.start z i := by
  simp only [start,sub_sub_sub_cancel_right]
  exact s.apart (by omega)

theorem regrouped (j : ℤ) (a : Fin b) (d : Fin n) :
    s.spot b j (regroup b n (z,(a,d))) = s.start z (b*j+a.val) + d.val := by
  change s.spot b j (join b n ((a,z.1),(d,z.2))) = _
  rw [spot_join,start,shift,shift]
  simp only
  simp only [← add_sub_assoc]
  omega

theorem packed (hu : ∀ i, 0 ≤ u i) (j : ℤ) :
    ∑ a : Fin b, ∑ d : Fin n, u (s.spot b j (regroup b n (z,(a,d)))) ≤
      segment u (s.start z (b*j)) (s.start z (b*(j+1))) := by
  have q := partition u (fun i => s.start z (b*j+i)) (fun i => by
    have e := s.gap z (b*j+i)
    rw [← add_assoc]; omega) b
  simp only [add_zero,← add_assoc] at q
  rw [mul_add,mul_one,← q,← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro a _
  simp_rw [regrouped]
  rw [Fin.sum_univ_eq_sum_range (fun d => u (s.start z (b*j+a.val)+d)) n]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by
    have := s.gap z (b*j+a.val)
    omega)) (fun _ _ _ => hu _)

end Pattern
end KSVacuum.Uneven
