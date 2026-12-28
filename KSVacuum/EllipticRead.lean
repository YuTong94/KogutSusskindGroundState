import KSVacuum.EllipticLargeSquare

/-!
# Uniform control of the spatial and temporal readback functionals
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}

structure Level (k r : ℕ) (R : ℝ) : Prop where
  pos : 0 < r
  size : r ≤ k
  units : (k:ℝ)*R = r

theorem Level.of_le (p : 0 < r) (l : r ≤ k) : Level k r ((r:ℝ)/k) :=
  ⟨p,l,mul_div_cancel₀ _ (by have := p.trans_le l; positivity)⟩

theorem Level.fine (h : Level k r R) : 0 < k := h.pos.trans_le h.size

theorem Level.base (h : Level k r R) : 1 ≤ (k:ℝ)*R := by
  rw [h.units]
  exact_mod_cast h.pos

theorem Level.radius (h : Level k r R) : 0 < R := radius_pos h.base

theorem Level.le (h : Level k r R) : R ≤ 1 := by
  have e : 0 < (k:ℝ) := by exact_mod_cast h.fine
  apply le_of_mul_le_mul_left _ e
  rw [h.units,mul_one]
  exact_mod_cast h.size

def Supported (M : Nodes N →ₗ[ℂ] Nodes m) (r : ℕ) (z : Site N) (j : Site m) :=
  ∀ v : Nodes N, (r:ℝ) * ‖M v j‖ ≤
    ∑ x ∈ univ.filter (fun x => (PlaneGrid N).d z x ≤ 4*r), ‖v x‖

theorem l1_window (S : Finset (Site N)) (v : Nodes N) :
    ∑ x ∈ S, ‖v x‖ ≤ √(S.card:ℝ) * ‖cut S v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [cut_norm,window,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    S.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) (fun x => ‖v x‖)

variable {j : Site m}

theorem Supported.window (w : Supported M r z j) (h : Level k r R) (v : Nodes N) :
    ‖M v j‖ ≤ 16 * ‖cut (box k (4*R) z) v‖ := by
  have q : 0 < (r:ℝ) := by exact_mod_cast h.pos
  have e : (k:ℝ)*(4*R) = 4*r := by linarith [h.units]
  apply le_of_mul_le_mul_left _ q
  have b := w v
  rw [← e] at b
  apply (b.trans (l1_window (box k (4*R) z) v)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply sqrt_le_iff.mpr
  exact ⟨by positivity,(box_count (by linarith [h.base] : 1 ≤ (k:ℝ)*(4*R)) z).trans_eq
    (by rw [mul_assoc 4,e]; ring)⟩

theorem Supported.local_bound (w : Supported M r z j) (h : Level k r R)
    (g : Local v k α (4*R) H y) :
    exp (profile k α y z) * ‖M v j‖ ≤ 16*H := by
  apply (mul_le_mul_of_nonneg_left (w.window h v) (exp_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g z) (by norm_num)

theorem Supported.spatial (w : Supported M r z j) (h : Level k r R)
    (a : Rate B α) (g : Squares v k α H y) :
    exp (profile k α y z) * ‖(R:ℂ)*M v j‖ ≤ 16*coverCost*H*R^2*loss R := by
  rw [norm_mul,Complex.norm_real,norm_of_nonneg h.radius.le,mul_left_comm]
  have b := (g h.base h.le).four h.units h.le h.fine a
  exact (mul_le_mul_of_nonneg_left (w.local_bound h b) h.radius.le).trans_eq (by ring)

theorem Supported.temporal (w : Supported M r z j) (h : Level k r R)
    (a : Rate B α) (g : Fine v k α H y) (p : 0 ≤ H) :
    exp (profile k α y z) * ‖M v j‖ ≤ 256*exp 1*H*R := by
  have b := g.local_four p h.le h.base h.fine a
  exact (w.local_bound h b).trans_eq (by ring)

end KSVacuum.Uneven.Slab.Elliptic
