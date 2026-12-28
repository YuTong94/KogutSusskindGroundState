import KSVacuum.EndpointTail

/-!
# Rayleigh excess and the compressed endpoint levels
-/

noncomputable section
open Module
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N m n k : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x a b : ℝ}
  {h : TwoLevels (States hn j) a b}

theorem head_equation (n : ℕ) (e : h.form = form hn hm j x 0) :
    form hn hm j x 0 (head n h.ground) +
      (⟪(head n h.ground).val,multiplier hn hm x 0 (tail n h.ground).val⟫_ℂ).re =
      a * ‖head n h.ground‖^2 := by
  let v := head n h.ground
  let w := tail n h.ground
  have eq : v+w = h.ground := together _ _
  have q : pair hm x 0 v (v+w) = (a:ℂ) * ⟪v,v+w⟫_ℂ := by rw [eq]; exact weak_equation e v
  have el : electric v w = 0 := by rw [← electric_flip,orth_electric,map_zero]
  rw [pair_add,pair_diag,pair,el,mul_zero,zero_add,inner_add_right,
    orth_pair,add_zero,inner_self_eq_norm_sq_to_K] at q
  have k : (a:ℂ) * (↑‖v‖ : ℂ)^2 = ((a * ‖v‖^2 : ℝ):ℂ) := by push_cast; rfl
  erw [k] at q
  simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re q

def excess (N : ℕ) (x : ℝ) (k : ℕ) := 2 * B N x * (1/2:ℝ)^k

theorem rayleigh (hN : 2 ≤ N) (hx : 0 < x) (e : h.form = form hn hm j x 0)
    (hk : 1 ≤ k) :
    form hn hm j x 0 (head (start N x+k) h.ground) ≤
      (a + excess N x k) * ‖head (start N x+k) h.ground‖^2 := by
  let n := start N x+k
  let v := head n h.ground
  let w := tail n h.ground
  have vpos : 1/2 ≤ ‖v‖ := retained_mass hN hx e hk
  have wbound : ‖w‖ ≤ (1/2:ℝ)^k := exponential_tail hN hx e k
  have bp : 0 < B N x := by unfold B; positivity
  have k₁ := head_equation n e
  have k₂ : -(B N x * ‖v‖ * ‖w‖) ≤ (⟪v.val,multiplier hn hm x 0 w.val⟫_ℂ).re :=
    (abs_le.mp (matrix_element (endpoint_norm hn hm hx) v.val w.val)).1
  have k₃ : B N x * ‖v‖ * ‖w‖ ≤ excess N x k * ‖v‖^2 :=
    calc
      _ ≤ B N x * ‖v‖ * ((1/2:ℝ)^k * (2*‖v‖)) := by
        gcongr
        exact wbound.trans (le_mul_of_one_le_right (by positivity) (by linarith))
      _ = _ := by unfold excess; ring
  change form _ _ _ _ _ v + (⟪v.val,multiplier hn hm x 0 w.val⟫_ℂ).re = a * ‖v‖^2 at k₁
  change form hn hm j x 0 v ≤ (a + excess N x k) * ‖v‖^2
  linarith only [k₁,k₂,k₃]

theorem two_dim (hn : 0 < N) (hN : 2 ≤ N) (j : Sector) (hz : 1 ≤ n) :
    2 ≤ finrank ℂ (band hn j n) := by
  have u := (trials hn hN hz).dimension
  cases j with
  | physical => exact u
  | full =>
    refine u.trans (Submodule.finrank_mono ?_)
    exact fun _ h => ⟨h.1,h.2.1⟩

theorem endpoint_levels (hN : 2 ≤ N) (hx : 0 < x) (e : h.form = form hn hm j x 0)
    (hk : 1 ≤ k) {r t : ℝ} {q : TwoLevels (band hn j (start N x+k)) r t}
    (eq : q.form = energy (embed hn j (start N x+k)) hm x 0) :
    a ≤ r ∧ b ≤ t ∧ r ≤ a + excess N x k := by
  obtain ⟨l,l'⟩ := upwards e eq
  refine ⟨l,l',?_⟩
  let n := start N x+k
  have p : 0 < ‖head n h.ground‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (retained_mass hN hx e hk)
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  apply le_trans _ (rayleigh hN hx e hk)
  have f := q.first (projection (embed hn j n) h.ground)
  rw [eq] at f
  rw [head,kept,LinearIsometry.norm_map]
  exact f

end KSVacuum.Physical.Poly
