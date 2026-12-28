import KSVacuum.EllipticEuler

/-!
# Even and odd products for smoothing and interpolation of a slab
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open Filter
open scoped Topology
variable {x a c t p : ℝ}

def reflect (x : ℝ) := (cosh x)⁻¹
def bridge (t x : ℝ) := if x = 0 then t else sinh (t*x)/sinh x

theorem product_zero_pos {s : ℕ → ℝ} (h : ∀ n, 0 < s n) (n : ℕ) (p : ℝ) :
    0 < product s 0 n p := by
  simp only [product,mix_zero]
  exact prod_pos fun i _ => normalized_pos (h i) p

theorem mass_even (c : ℝ) (n : ℕ) : mass (2*c) (2*n+1) = mass c n := by
  unfold mass
  push_cast
  rw [show 2*(n:ℝ)+1+1 = 2*(n+1) by ring, mul_assoc, mul_div_mul_left _ _ (two_ne_zero)]

theorem odd_product (c p : ℝ) (n : ℕ) :
    product (mass (2*c)) 0 (2*n) p = product (pole c) 0 n p * product (mass c) 0 n p := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    unfold product at *
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,prod_range_succ,prod_range_succ,
      mass_even,pole]
    ring

theorem reflect_ratio (hx : 0 ≤ x) : damp (2*x)/damp x = reflect x := by
  rcases hx.eq_or_lt with rfl|h
  · simp [damp,reflect]
  have v : 0 < 2*x := by positivity
  have s := sinh_pos_iff.mpr h
  have q := cosh_pos x
  rw [damp,damp,ite_eq_right h.ne',ite_eq_right v.ne',reflect,sinh_two_mul]
  field_simp

theorem reflect_limit (hc : 0 < c) (hp : 0 ≤ p) :
    Tendsto (fun n => product (pole c) 0 n p) atTop (𝓝 (reflect (c*p))) := by
  have e : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have v := ((damp_limit (show 0 < 2*c by positivity) hp).comp e).div
    (damp_limit hc hp) (damp_pos (mul_nonneg hc.le hp)).ne'
  rw [mul_assoc,reflect_ratio (mul_nonneg hc.le hp)] at v
  apply v.congr
  intro n
  rw [Pi.div_apply,Function.comp_apply,odd_product,mul_div_cancel_right₀ _
    (product_zero_pos (mass_pos hc) n p).ne']

theorem mix_ratio (ha : 0 < a) (t p : ℝ) :
    mix t a p = normalized a p / normalized a (t*p) := by
  unfold mix normalized
  field_simp
  ring

theorem mix_product (hc : 0 < c) (n : ℕ) (t p : ℝ) :
    product (mass c) t n p = product (mass c) 0 n p / product (mass c) 0 n (t*p) := by
  simp only [product,mix_zero,← prod_div_distrib]
  exact prod_congr rfl fun i _ => mix_ratio (mass_pos hc i) t p

theorem bridge_eq (hx : 0 ≤ x) (ht : 0 ≤ t) : t * (damp x / damp (t*x)) = bridge t x := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [damp,bridge]
  rcases ht.eq_or_lt with rfl|ht
  · simp [bridge]
  have h := mul_pos ht hx
  have s := sinh_pos_iff.mpr h
  have r := sinh_pos_iff.mpr hx
  rw [damp,damp,ite_eq_right hx.ne',ite_eq_right h.ne',bridge,ite_eq_right hx.ne']
  field_simp

theorem mix_limit (hc : 0 < c) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    Tendsto (fun n => product (mass c) t n p) atTop (𝓝 (damp (c*p) / damp (t*(c*p)))) := by
  have z := mul_nonneg ht hp
  have v := (damp_limit hc hp).div (damp_limit hc z) (damp_pos (mul_nonneg hc.le z)).ne'
  rw [mul_left_comm c t p] at v
  exact v.congr (fun n => (mix_product hc n t p).symm)

theorem bridge_limit (hc : 0 < c) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    Tendsto (fun n => t * product (mass c) t n p) atTop (𝓝 (bridge t (c*p))) := by
  rw [← bridge_eq (mul_nonneg hc.le hp) ht]
  exact (mix_limit hc hp ht).const_mul _

end KSVacuum.Uneven.Slab.Elliptic
