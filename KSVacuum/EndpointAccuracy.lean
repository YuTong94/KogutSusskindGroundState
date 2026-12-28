import KSVacuum.EndpointEnergy
import KSVacuum.PureState

/-!
# Endpoint spectrum and pure-state accuracy (§8.1)
-/

noncomputable section
open Module
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N m n k : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x a b g ε : ℝ}
  {h : TwoLevels (States hn j) a b}

structure EndpointResult (hm : 1 < m) (x a g ε : ℝ) (v : States hn j) (n : ℕ) : Prop where
  lower : a ≤ Variational.first (energy (embed hn j n) hm x 0)
  upper : Variational.first (energy (embed hn j n) hm x 0) ≤ a + g*(ε/8)^2
  gap : g/2 ≤ Variational.gap (energy (embed hn j n) hm x 0)
  vacuum : ∃ w : band hn j n, ‖w‖ = 1 ∧
    compressed (embed hn j n) hm x 0 w =
      (Variational.first (energy (embed hn j n) hm x 0):ℂ) • w ∧
    pureDistance v (embed hn j n w) ≤ ε/8 ∧
    ∀ w' : band hn j n, ‖w'‖ = 1 →
      energy (embed hn j n) hm x 0 w' = Variational.first (energy (embed hn j n) hm x 0) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ z • w = w'

theorem endpoint_accuracy (hN : 2 ≤ N) (hx : 0 < x) (e : h.form = form hn hm j x 0)
    (hg : 0 < g) (hl : g ≤ b-a) (he : 0 < ε) (he' : ε ≤ 1) (hk : 1 ≤ k)
    (hacc : excess N x k ≤ g * (ε/8)^2) :
    EndpointResult hm x a g ε h.ground (start N x+k) := by
  let n := start N x+k
  let U := embed hn j n
  let Q := energy U hm x 0
  obtain ⟨q,hq,hv,_⟩ := compressed_levels U hm x 0 (two_dim hn hN j (by unfold n; omega))
  obtain ⟨lo,li,up⟩ := endpoint_levels hN hx e hk hq
  have hδ : g * (ε/8)^2 ≤ g/2 := by
    rw [div_eq_mul_one_div g]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hg.le
  have hz : g/2 ≤ Variational.second Q - Variational.first Q := by
    change g/2 ≤ Variational.second (energy (embed hn j (start N x+k)) hm x 0) -
      Variational.first (energy (embed hn j (start N x+k)) hm x 0)
    linarith only [li,up,hacc,hδ,hl]
  have hw := up.trans (add_le_add_right hacc a)
  refine ⟨lo,hw,hz,q.ground,q.unit,hv,?_,?_⟩
  · apply h.pure_bound (by rw [LinearIsometry.norm_map,q.unit]) hg hl (by positivity)
    have e₀ := q.ground_energy
    rw [hq,energy] at e₀
    rw [e,e₀]
    exact hw
  · intro w hw₀ hw'
    exact q.simple (sub_pos.mp ((half_pos hg).trans_le hz)) hw₀ ((congrFun hq w).trans hw')

end KSVacuum.Physical.Poly
