import KSVacuum.CycleSum

/-!
# Quadratic estimates for random offsets and segments
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] in
theorem square_sum (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a)^2 ≤ (s.card:ℝ) * ∑ a ∈ s, f a^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem square_avg [Nonempty α] (f : α → ℝ) :
    avg f ^ 2 ≤ avg fun i => f i ^ 2 := by
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have s := square_sum univ f
  rw [card_univ] at s
  simp only [avg,smul_eq_mul]
  field_simp
  linarith

theorem sum_avg (f : α → β → ℝ) :
    ∑ i, avg (f i) = avg fun j => ∑ i, f i j := by
  simp only [avg,smul_eq_mul,← mul_sum]
  rw [sum_comm]

theorem segment_sq (u : ℤ → ℝ) (h : x ≤ y) :
    segment u x y ^ 2 ≤ ((y-x:ℤ):ℝ) * segment (fun i => u i^2) x y := by
  have a := square_sum (range (y-x).toNat) (fun i => u (x+i))
  rw [card_range,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)] at a
  exact a

theorem segment_primitive (u : ℤ → ℝ) (h : x ≤ y) :
    segment u x y = primitive u y - primitive u x := by
  rw [← telescope _ h,delta_primitive]

theorem segment_nonneg {u : ℤ → ℝ} (hu : ∀ i, 0 ≤ u i) (x y : ℤ) :
    0 ≤ segment u x y := sum_nonneg fun _ _ => hu _

theorem segment_mono {u : ℤ → ℝ} (hu : ∀ i, 0 ≤ u i) (e : x ≤ i) (f : i ≤ j) (g : j ≤ y) :
    segment u i j ≤ segment u x y := by
  have a := segment_nonneg hu x i
  have b := segment_nonneg hu j y
  rw [segment_primitive _ e] at a
  rw [segment_primitive _ g] at b
  rw [segment_primitive _ f,segment_primitive _ (by omega)]
  linarith

theorem partition (u : ℤ → ℝ) (v : ℤ → ℤ) (l : ∀ j, v j ≤ v (j+1)) (n : ℕ) :
    ∑ a ∈ range n, segment u (v a) (v (a+1)) = segment u (v 0) (v n) := by
  have e : v 0 ≤ v n := by
    induction n with
    | zero => simp
    | succ d ih => rw [Nat.cast_succ]; exact ih.trans (l _)
  rw [segment_primitive _ e]
  simp_rw [fun a => segment_primitive u (l a)]
  simpa only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] using
    sum_range_sub (fun a => primitive u (v a)) n

theorem partition_period [NeZero m] [NeZero N] {u : ℤ → ℝ}
    (hu : Function.Periodic u (N:ℤ)) (v : ℤ → ℤ) (l : ∀ j, v j ≤ v (j+1))
    (h : v m = v 0 + N) :
    ∑ a : ZMod m, segment u (v a.val) (v (a.val+1)) = ∑ i : ZMod N, u i.val := by
  rw [zsum (N := m) (fun i => segment u (v i) (v (i+1))),partition u v l,h,full_sum hu]

end KSVacuum.Uneven
