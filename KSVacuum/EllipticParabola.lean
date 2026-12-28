import KSVacuum.EllipticMaximum

/-!
# A concave comparison function for spatial increments
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {n s : ℕ}

def arc (n s : ℕ) : ℝ := (2*n-s:ℝ)*s

theorem arc_nonneg (h : s ≤ n) : 0 ≤ arc n s := by
  have q : (s:ℝ) ≤ n := by exact_mod_cast h
  exact mul_nonneg (by linarith [show 0 ≤ (n:ℝ) by positivity]) (Nat.cast_nonneg _)

theorem arc_le (n s : ℕ) : arc n s ≤ (n:ℝ)^2 := by
  unfold arc
  linarith only [sq_nonneg ((n:ℝ)-s)]

theorem arc_diff (p : 0 < s) (l : s < n) :
    |arc n (s-1) - arc n s| ≤ 2*n ∧ |arc n (s+1) - arc n s| ≤ 2*n ∧
    arc n (s+1) + arc n (s-1) - 2*arc n s = -2 := by
  have sp : 1 ≤ (s:ℝ) := by exact_mod_cast p
  have sn : (s:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast l
  unfold arc
  rw [Nat.cast_sub p,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  constructor
  · rw [abs_le]
    constructor <;> linarith
  constructor
  · rw [abs_le]
    constructor <;> linarith
  ring

omit [NeZero N] in
theorem product_six (e f x : Site N) (w : Site N → ℝ) (n s : ℕ) :
    six e f (fun y j => w y * arc n j) x s - 6*w x*arc n s =
      2*w x*(arc n (s+1) + arc n (s-1) - 2*arc n s) +
      lap w e f x * arc n s +
      (w (x+e)-w x)*(arc n (s-1)-arc n s) +
      (w (x-e)-w x)*(arc n (s+1)-arc n s) := by
  unfold six lap diff2
  ring

omit [NeZero N] in
theorem Barrier.curve (b : Barrier e f δ w) (hd : 0 ≤ δ) (l : δ*n ≤ 1/16)
    (x : Site N) (p : 0 < s) (q : s < n) :
    six e f (fun y j => w y * arc n j) x s ≤ 6*w x*arc n s - 3*w x := by
  have z := b.pos x
  have r := arc_diff p q
  have t := mul_le_mul (b.lap_bound x) (arc_le n s) (arc_nonneg q.le) (by positivity)
  have d : (δ*n)^2 ≤ (1/16:ℝ)^2 := pow_le_pow_left₀ (by positivity) l 2
  have tilt {v a : ℝ} (j : |v| ≤ 2*δ*w x) (i : |a| ≤ 2*n) :
      v*a ≤ 4*(δ*n)*w x := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul j i (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have u := tilt (b.edge x) r.1
  have v := tilt (b.back x) r.2.1
  have e := product_six e f x w n s
  rw [r.2.2] at e
  linarith only [u,v,e,t,z,mul_le_mul_of_nonneg_right l z.le,
    mul_le_mul_of_nonneg_right d z.le]

end KSVacuum.Uneven.Slab.Elliptic
