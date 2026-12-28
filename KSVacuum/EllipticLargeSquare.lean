import KSVacuum.EllipticCover

/-!
# Square estimates on the full support of each readback stencil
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
variable {y : Site N} {u' : Nodes N} {F : ℝ → ℝ}

theorem doubled {r : ℕ} (e : (k:ℝ)*R = r) (u : R ≤ 4) (hk : 0 < k) (a : Rate B α)
    (h : Local v k α R H y) :
    Local v k α (2*R) (4*exp 1*H) y := by
  intro z
  let q := quadrant z r
  have w (b : Bool × Bool) : exp (profile k α y z) *
      ‖cut (box k R (q b)) v‖ ≤ exp 1 * H := by
    have t : q b ∈ box k R z := mem_box.mpr (by rw [e]; exact quadrant_dist ..)
    have l : profile k α z (q b) ≤ 1 := (profile_box a.pos.le hk t).trans
      ((mul_le_mul_of_nonneg_left u a.pos.le).trans (by linarith [a.small,a.pos]))
    have j := (weight_shift a.pos.le k y z (q b)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr l) (exp_pos _).le)
    apply (mul_le_mul_of_nonneg_right j (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left
    (cut_cover (box k (2*R) z) (fun b => box k R (q b))
      (fun _ m => quadrant_cover e m) v) (exp_pos _).le).trans
  rw [mul_sum]
  apply (sum_le_sum fun b _ => w b).trans
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

def coverCost := (4*exp 1)^2

theorem coverCost_pos : 0 < coverCost := by unfold coverCost; positivity

theorem Local.four {r : ℕ} (h : Local v k α R H y) (e : (k:ℝ)*R = r) (u : R ≤ 1)
    (hk : 0 < k) (a : Rate B α) : Local v k α (4*R) (coverCost*H) y := by
  have h' := doubled e (by linarith) hk a h
  have b : (k:ℝ)*(2*R) = ↑(2*r:ℕ) := by push_cast; linarith
  rw [show 4*R = 2*(2*R) by ring,coverCost,sq,mul_assoc]
  exact doubled b (by linarith) hk a h'

theorem Fine.local_four (g : Fine v k α H y) (hp : 0 ≤ H) (u : R ≤ 1)
    (q : 1 ≤ (k:ℝ)*R) (hk : 0 < k) (a : Rate B α) :
    Local v k α (4*R) (16*exp 1*H*R) y := by
  intro z
  have t := radius_pos q
  have w := g.growth a.pos.le z
  have e (x : Site N) (h : x ∈ box k (4*R) z) :
      ‖v x‖ ≤ H/exp (profile k α y z)/k * exp 1 := by
    apply (w x).trans
    have l : profile k α z x ≤ 1 := (profile_box a.pos.le hk h).trans
      ((mul_le_mul_of_nonneg_left (by linarith : 4*R ≤ 4) a.pos.le).trans
        (by linarith [a.small,a.pos]))
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr l) (by positivity)
  rw [mul_comm,← le_div_iff₀ (exp_pos _)]
  apply (box_point (by nlinarith) (by positivity) e).trans_eq
  field_simp
  ring

end KSVacuum.Uneven.Slab.Elliptic
