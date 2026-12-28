import KSVacuum.SpinPath
import KSVacuum.HamiltonianPair

/-!
# Testing the ground equation in the discarded subspace (§8.1)

An endpoint estimate for both sectors. The prefactor is a single
operator norm bound, independent of the number of discarded shells.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N m n : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x a b : ℝ}
  {h : TwoLevels (States hn j) a b}

def B (N : ℕ) (x : ℝ) := 8*(N:ℝ)^4/x

def tail (n : ℕ) (v : States hn j) := dropped (embed hn j n) v
def head (n : ℕ) (v : States hn j) := kept (embed hn j n) v

theorem together (n : ℕ) (v : States hn j) : head n v + tail n v = v := recombine _ _

theorem squares (n : ℕ) (v : States hn j) : ‖head n v‖^2 + ‖tail n v‖^2 = ‖v‖^2 := by
  rw [head,kept,LinearIsometry.norm_map]
  exact pythagoras _ _

theorem orth_pair (n : ℕ) (v : States hn j) : ⟪head n v,tail n v⟫_ℂ = 0 :=
  dropped_orthogonal _ _ _

theorem orth_electric (n : ℕ) (v : States hn j) : electric (tail n v) (head n v) = 0 :=
  split_orthogonal (in_cutoff n v) (outside n v)

theorem bound_ground (hx : 0 < x) (e : h.form = form hn hm j x 0) : a ≤ B N x := by
  have claim (v : States hn j) (hv : ‖v‖ = 1) (c : casimir v = 0) : a ≤ B N x := by
    have k := h.first v
    rw [hv,one_pow,mul_one,e,form_eq,c,mul_zero,zero_add] at k
    have f := (abs_le.mp (matrix_element (endpoint_norm hn hm hx) v.val v.val)).2
    change _ ≤ B N x * ‖v‖ * ‖v‖ at f
    rw [hv,mul_one,mul_one] at f
    exact k.trans f
  cases j with
  | full => exact claim (forget hn (constant hn)) (constant_norm hn) (constant_energy hn)
  | physical => exact claim (constant hn) (constant_norm hn) (constant_energy hn)

theorem tail_equation (n : ℕ) (e : h.form = form hn hm j x 0) :
    x/2 * casimir (tail n h.ground) +
      (⟪(tail n h.ground).val,multiplier hn hm x 0 h.ground.val⟫_ℂ).re =
      a * ‖tail n h.ground‖^2 := by
  let w := tail n h.ground
  have t : electric w h.ground = (casimir w:ℂ) := by
    nth_rw 1 [← together n h.ground]
    rw [electric_add,orth_electric,zero_add,electric_diag]
  have u : ⟪w,h.ground⟫_ℂ = (‖w‖:ℂ)^2 := by
    nth_rw 1 [← together n h.ground]
    have q : ⟪w,head n h.ground⟫_ℂ = 0 := by rw [← inner_conj_symm,orth_pair,map_zero]
    rw [inner_add_right,q,zero_add,inner_self_eq_norm_sq_to_K]
    rfl
  have z := weak_equation e w
  rw [pair,t,u,← Complex.ofReal_pow,← Complex.ofReal_mul] at z
  have k : (x:ℂ)/2*(casimir w:ℂ) = ((x/2*casimir w:ℝ):ℂ) := by push_cast; rfl
  rw [k] at z
  simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re z

theorem cross_tail (n : ℕ) (x : ℝ) (v : States hn j) (hm : 1 < m) (hN : 2 ≤ N) :
    ⟪(tail (n+1) v).val,multiplier hn hm x 0 v.val⟫_ℂ =
      ⟪(tail (n+1) v).val,multiplier hn hm x 0 (tail n v).val⟫_ℂ := by
  have k := endpoint_step hn hm hN x (in_cutoff n v)
  have z : ⟪(tail (n+1) v).val,multiplier hn hm x 0 (head n v).val⟫_ℂ = 0 := by
    rw [head,tail,← inner_conj_symm,(Submodule.mem_orthogonal _ _).mp (outside (n+1) v) _ k,map_zero]
  have l : multiplier hn hm x 0 v.val = multiplier hn hm x 0 (head n v).val +
      multiplier hn hm x 0 (tail n v).val := by
    rw [← map_add,← Submodule.coe_add,together]
  rw [l,inner_add_right,z,zero_add]

theorem tail_step (hN : 2 ≤ N) (hx : 0 < x) (e : h.form = form hn hm j x 0) (n : ℕ) :
    (x/2 * weight (n+1+1) - a) * ‖tail (n+1) h.ground‖ ≤ B N x * ‖tail n h.ground‖ := by
  have k := tail_equation (n+1) e
  rw [cross_tail n x _ hm hN] at k
  have l := (abs_le.mp (matrix_element (endpoint_norm hn hm hx)
    (tail (n+1) h.ground).val (tail n h.ground).val)).1
  have u : weight (n+1+1)*‖tail (n+1) h.ground‖^2 ≤ casimir (tail (n+1) h.ground) :=
    sector_floor (outside (n+1) h.ground)
  change -(B N x * ‖tail (n+1) h.ground‖ * ‖tail n h.ground‖) ≤ _ at l
  rcases (norm_nonneg (tail (n+1) h.ground)).eq_or_lt with z|z
  · rw [← z,mul_zero]
    unfold B
    positivity
  apply le_of_mul_le_mul_right _ z
  linarith only [mul_le_mul_of_nonneg_left u hx.le,k,l]

end KSVacuum.Physical.Poly
