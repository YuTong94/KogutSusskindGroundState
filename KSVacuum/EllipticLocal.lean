import KSVacuum.EllipticNear

/-!
# The local Green function estimate in RH §2.3
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}

def greenCost (B : ℝ) := (8 + 20 * tailCost B) * exp 1

theorem greenCost_pos (p : 0 < B) : 0 < greenCost B := by
  have := tailCost_pos p
  unfold greenCost
  positivity

def oddGradient (k N : ℕ) [NeZero N] (c : ℝ) (i : Fin 3) :=
  (difference k i N).comp (traceGreen k N c)

theorem green_inside (r : Rate B α) (hk : 0 < k) (hc : 0 < c)
    (p : 1 ≤ (k:ℝ)*R) (l : R ≤ 1) (hp : 0 ≤ H) (g : Growth v k α H z) (i : Fin 3) :
    ‖cut (box k R z) (oddGradient k N c i (cut (box k (2*R) z) v))‖ ≤
      8*(k:ℝ)*R*H*exp 1 := by
  apply (cut_le _ _).trans
  apply (green_global hc k i _).trans
  exact (box_point (by linarith : 1 ≤ (k:ℝ)*(2*R)) (by positivity : 0 ≤ H*exp 1)
    (fun _ h => g.in_box hp r hk (by linarith) h)).trans_eq (by ring)

theorem green_outside (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (s : scale c ≤ B)
    (p : 1 ≤ (k:ℝ)*R) (hR : 0 < R) (l : R ≤ 1)
    (hp : 0 ≤ H) (g : Growth v k α H z) (i : Fin 3) :
    ‖cut (box k R z) (oddGradient k N c i (v - cut (box k (2*R) z) v))‖ ≤
      4*k*R*(5*(tailCost B * (H*exp 1))*loss R) := by
  have a := tailCost_pos r.positive
  have y := zero_lt_one.trans_le (loss_ge hR l)
  apply box_point p (by positivity)
  intro x t
  exact green_far r hk hc s hR l (by positivity) (growth_outside g hp r hk l t)
    (outside_away v t) i

theorem green_local (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (s : scale c ≤ B)
    (p : 1 ≤ (k:ℝ)*R) (l : R ≤ 1) (hp : 0 ≤ H) (g : Growth v k α H z) (i : Fin 3) :
    ‖cut (box k R z) (oddGradient k N c i v)‖ ≤ greenCost B * R * loss R * (k*H) := by
  have hR : 0 < R := pos_of_mul_pos_right (zero_lt_one.trans_le p) (by positivity : 0 ≤ (k:ℝ))
  let w := cut (box k (2*R) z) v
  let T := oddGradient k N c i
  have b := norm_add_le (cut (box k R z) (T (v-w))) (cut (box k R z) (T w))
  rw [← cut_add,← map_add,sub_add_cancel] at b
  apply (b.trans (add_le_add (green_outside r hk hc s p hR l hp g i)
    (green_inside r hk hc p l hp g i))).trans
  unfold greenCost
  linarith only [mul_le_mul_of_nonneg_left (loss_ge hR l)
    (show 0 ≤ (k:ℝ)*R*H*exp 1 by positivity)]

/-- The Euclidean entries of the forcing are h times their physical values.
This statement has a constant independent of k and N. -/
theorem green_physical (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (s : scale c ≤ B)
    (p : 1 ≤ (k:ℝ)*R) (l : R ≤ 1) (hp : 0 ≤ H) (g : Growth v k α (H/k) z) (i : Fin 3) :
    window (box k R z) (difference k i N (traceGreen k N c v)) ≤
      greenCost B * R * loss R * H := by
  have a := green_local r hk hc s p l (by positivity) g i
  rw [cut_norm,mul_div_cancel₀ _ (by positivity)] at a
  exact a

end KSVacuum.Uneven.Slab.Elliptic
