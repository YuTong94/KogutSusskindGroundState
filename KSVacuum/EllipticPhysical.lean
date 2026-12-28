import KSVacuum.EllipticDecay

/-!
# Physical units for exponential pointwise and square estimates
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

def Fine (v : Nodes N) (k : ℕ) (α H : ℝ) (y : Site N) :=
  Pointwise v k α (H/k) y

def Squares (v : Nodes N) (k : ℕ) (α H : ℝ) (y : Site N) :=
  ∀ ⦃R : ℝ⦄, 1 ≤ (k:ℝ)*R → R ≤ 1 → Local v k α R (H*R*loss R) y

section
omit [NeZero N]

theorem Fine.mono (g : Fine v k α H y) (l : H ≤ C) :
    Fine v k α C y := Pointwise.mono g (div_le_div_of_nonneg_right l (by positivity))

theorem Fine.add (g : Fine v k α H y) (j : Fine u' k α C y) :
    Fine (v+u') k α (H+C) y := by
  unfold Fine
  rw [add_div]
  exact Pointwise.add g j

theorem Fine.sub (g : Fine v k α H y) (j : Fine u' k α C y) :
    Fine (v-u') k α (H+C) y := by
  unfold Fine
  rw [add_div]
  exact Pointwise.sub g j

theorem Fine.scaled (g : Fine v k α H y) (p : 0 ≤ t) :
    Fine ((t:ℂ) • v) k α (t*H) y := by
  unfold Fine
  rw [mul_div_assoc]
  exact Pointwise.scaled g p

theorem Fine.growth (g : Fine v k α H y) (p : 0 ≤ α) (z : Site N) :
    Growth v k α (H / exp (profile k α y z) / k) z := by
  rw [div_right_comm]
  exact Pointwise.growth g p z

end

theorem Smoothing.fine (h : Smoothing k α C A) (p : 0 ≤ C)
    (l : ‖scaleMap (profile k α y) v‖ ≤ H) :
    Fine (A v) k α (C*H) y := by
  apply (h y v).mono
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l p) (by positivity)

theorem Rows.fine (h : Rows k α C A) (p : 0 ≤ α) (g : Fine v k α H y) (l : 0 ≤ H) :
    Fine (A v) k α (C*H) y := by
  unfold Fine
  rw [mul_div_assoc]
  exact h.pointwise p g (by positivity)

theorem radius_pos (h : 1 ≤ (k:ℝ)*R) : 0 < R := by
  by_contra! l
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) l]

theorem loss_pos (h : 1 ≤ (k:ℝ)*R) (l : R ≤ 1) : 0 < loss R :=
  zero_lt_one.trans_le (loss_ge (radius_pos h) l)

theorem Squares.mono (g : Squares v k α H y) (l : H ≤ C) :
    Squares v k α C y := by
  intro R q t
  exact (g q t).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l (radius_pos q).le) (loss_pos q t).le)

theorem Squares.add (g : Squares v k α H y) (j : Squares u' k α C y) :
    Squares (v+u') k α (H+C) y := by
  intro R q t
  rw [add_mul,add_mul]
  exact (g q t).add (j q t)

theorem Squares.sub (g : Squares v k α H y) (j : Squares u' k α C y) :
    Squares (v-u') k α (H+C) y := by
  intro R q t
  rw [add_mul,add_mul]
  exact (g q t).sub (j q t)

theorem Squares.scaled (g : Squares v k α H y) (p : 0 ≤ t) :
    Squares ((t:ℂ) • v) k α (t*H) y := by
  intro R q l
  rw [mul_assoc t,mul_assoc t]
  exact (g q l).scaled p

theorem Rows.squares (h : Rows k α C (radial k N F)) (p : 0 ≤ α)
    (g : Squares v k α H y) (l : 0 ≤ H) :
    Squares (radial k N F v) k α (C*H) y := by
  intro R q t
  rw [mul_assoc C,mul_assoc C]
  have := radius_pos q
  have := loss_pos q t
  exact h.local_square p (g q t) (by positivity)

theorem Fine.green (g : Fine v k α H y) (hp : 0 ≤ H) (r : Rate B α) (hk : 0 < k)
    (hc : 0 < c) (s : scale c ≤ B) (i : Fin 3) :
    Squares (difference k i N (traceGreen k N c v)) k α (greenCost B * H) y := by
  intro R q t z
  rw [cut_norm,mul_comm,← le_div_iff₀ (exp_pos _)]
  apply (green_physical r hk hc s q t (by positivity) (g.growth r.pos.le z) i).trans_eq
  ring

theorem Fine.squares (g : Fine v k α H y) (hp : 0 ≤ H) (r : Rate B α) (hk : 0 < k) :
    Squares v k α (4*exp 1*H) y := by
  intro R q t z
  have hr := radius_pos q
  have j := g.growth r.pos.le z
  rw [mul_comm,← le_div_iff₀ (exp_pos _)]
  apply (box_point q (by positivity) (fun _ h =>
    j.in_box (by positivity) r hk (by linarith) h)).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (loss_ge hr t)) (exp_pos _).le)
  apply le_of_eq
  field_simp

end KSVacuum.Uneven.Slab.Elliptic
