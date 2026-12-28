import KSVacuum.TerminalHaar

/-!
# Uniform terminal link count and cost on the small Haar box
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator

variable {N L M m n : ℕ} {x c α δ t U Y : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

structure TerminalSize (p : Constants m q c) (g : Split m hm N x) (n : ℕ) : Prop where
  count : (Fintype.card (Bond g.L n):ℝ) ≤ p.D * R x^6
  cost : (n:ℝ)*(c*g.b/x)*(4*(g.L:ℝ)^4*x^3) ≤ 1
  large : 1 ≤ p.K/2*R x^7

theorem terminal_size (hc : 0 < c) (hD : 3*p.chart.C ≤ p.D) (hK : 2 ≤ p.K) (hm : 1 < m) :
    small (fun x => ∀ {N : ℕ} (g : Split m hm N x) {n : ℕ},
      n ≤ 2*q.periods (c*g.b/x) → TerminalSize p g n) := by
  have u := eventual_decay (show (0:ℝ) < 3 by norm_num)
    (4*p.chart.C*m^4) 8 zero_lt_one
  apply ((p.ready hm hc).and u).mono
  rintro x hx _ ⟨h,e⟩ N g n hn
  have hR := h.chart.fit.ge
  have hb := g.grid.cut.pos
  have hδ : 0 < c*g.b/x := by positivity
  have hd : 32*(c*g.b/x) ≤ 1 := by
    have k := mul_le_mul_of_nonneg_left g.grid.cut.le hc.le
    have hR' : 0 < R x := by linarith
    rw [← mul_div_assoc] at k
    have d : c*g.b/x ≤ 1/32 := by
      rw [div_le_iff₀ hx]
      exact k.trans ((div_le_iff₀ (by positivity)).mpr
        (by linarith only [mul_le_mul_of_nonneg_right h.chart.mesh hx.le]))
    linarith
  constructor
  · rw [Terminal.count,Nat.cast_mul,Nat.cast_ofNat]
    have k := (g.grid.vertex_bound q hx hc hd hn).trans
      (mul_le_mul_of_nonneg_right p.sizes.volume (by positivity))
    linarith only [k,mul_le_mul_of_nonneg_right hD (show 0 ≤ R x^6 by positivity)]
  · have k := (q.time_bounds hδ).2
    unfold Threshold.rounded at k
    have en : (n:ℝ) ≤ 2*(q.periods (c*g.b/x):ℝ) := by exact_mod_cast hn
    have ht : (n:ℝ)*(c*g.b/x) ≤ p.chart.C := by
      linarith only [k,hd,mul_le_mul_of_nonneg_right en hδ.le,p.sizes.time]
    rw [show x^(3:ℝ) = x^3 from by norm_cast] at e
    have hC := p.chart.positive
    have hL := g.grid.count.le
    calc
      _ ≤ p.chart.C*(4*((m:ℝ)*R x^2)^4*x^3) := by gcongr
      _ = (4*p.chart.C*m^4)*R x^8*x^3 := by ring
      _ ≤ 1 := e
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR)

end KSVacuum.Physical
