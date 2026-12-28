import KSVacuum.AdiabaticTransport
import KSVacuum.ResolventRegularity

/-!
# A relative adiabatic theorem with explicit constants

The input is an isolated spectral projection with a differentiable
centered Hamiltonian and a uniformly bounded reduced inverse. No
bound on the norm of the Hamiltonian occurs in the result.
-/

noncomputable section
open Set
namespace KSVacuum.Adiabatic

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  {H A P R V U W : ℝ → B} {L b M K T : ℝ} {c d : ℂ}

def phase (T : ℝ) := Complex.I * (T:ℂ)
def correction (T : ℝ) := Complex.I / (T:ℂ)

theorem phase_cancel (ht : 0 < T) : phase T * correction T = -1 := by
  rw [phase,correction,← mul_div_assoc,mul_right_comm,Complex.I_mul_I,
    mul_div_cancel_right₀ _ (by exact_mod_cast ht.ne')]

theorem correction_norm (ht : 0 < T) : ‖correction T‖ = 1/T := by
  rw [correction,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg ht.le]

structure Track (H A P R V : ℝ → B) (L b M K : ℝ) : Prop where
  centered : ∀ t ∈ interval, ∃ e : ℝ, H t = A t + e • (1:B)
  separated : Separated A P R interval L
  relative : ∀ t ∈ interval, ∃ r s : ℝ, ‖r‖ ≤ b ∧ ‖s‖ ≤ M ∧
    HasDerivWithinAt A (Adiabatic.relative (A t) (V t) r s) interval t
  speed : ∀ t ∈ interval, Speed V interval t M K

theorem moving_error (u : Evolution H U W c) (hc : c*d = -1) (h : Track H A P R V L b M K) :
    ‖moving U W P R V d 1 - moving U W P R V d 0‖ ≤ ‖d‖ * cost L b M K := by
  apply interval_bound
  intro t ht
  obtain ⟨e,he⟩ := h.centered t ht
  obtain ⟨r,s,hr,hs,ha⟩ := h.relative t ht
  obtain ⟨hp,hy⟩ := relative_speed h.separated.reduced ht (uniqueDiffOn_Icc zero_lt_one _ ht)
    ha ((h.separated.deriv_projection ht ha).differentiableWithinAt)
    (h.separated.deriv_inverse ht ha) (h.separated.projection t ht) (h.separated.inverse t ht) hr hs (h.speed t ht)
  exact moving_bound u hc ht (h.separated.reduced t ht) he hp hy

theorem boundary_error (u : Evolution H U W c) (h : Track H A P R V L b M K)
    (d : ℂ) {t : ℝ} (ht : t ∈ interval) :
    ‖moving U W P R V d t - W t * P t * U t‖ ≤ ‖d‖ * (2*M*L^2) := by
  rw [moving,mul_add,add_mul,add_sub_cancel_left]
  have k := (norm_smul_le d _).trans (mul_le_mul_of_nonneg_left
    (Y_bound (h.separated.projection t ht) (h.separated.inverse t ht) (h.speed t ht).norm) (norm_nonneg d))
  exact (prod_bound (prod_bound (u.wn t ht) k) (u.un t ht)).trans_eq (by ring)

def loss (T L b M K : ℝ) := (4*M*L^2 + cost L b M K)/T

theorem transport (ht : 0 < T) (u : Evolution H U W (phase T)) (h : Track H A P R V L b M K) :
    ‖W 1 * P 1 * U 1 - P 0‖ ≤ loss T L b M K := by
  let d := correction T
  let F := moving U W P R V d
  have e := moving_error u (phase_cancel ht) h
  have p := boundary_error u h d (right_mem_Icc.mpr zero_le_one)
  have q := boundary_error u h d (left_mem_Icc.mpr zero_le_one)
  rw [u.back,u.start,one_mul,mul_one] at q
  rw [norm_sub_rev] at p
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F 1) _).trans
    (add_le_add p ((norm_sub_le_norm_sub_add_norm_sub _ (F 0) _).trans
      (add_le_add e q)) |>.trans_eq ?_)
  rw [loss,show ‖d‖ = 1/T from correction_norm ht]
  ring

end KSVacuum.Adiabatic
