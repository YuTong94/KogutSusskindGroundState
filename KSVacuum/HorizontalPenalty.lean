import KSVacuum.Folding

/-!
# Horizontal ground energy and the vertex penalty

With n(n+1) steps of size 1/(n+1), the folded waves vanish in norm.
This proves the ground-state inequality after subtracting the full
vertical term without a division by the ground state.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ} {hn : 0 < N} {x u : ℝ}

def folded (v ψ : States hn .full) (n : ℕ) :=
  foldWave v ψ (1/((n:ℝ)+1)) (n*(n+1))

theorem folded_value (v : States hn .full) {ψ : States hn .full} (h : Nonnegative ψ) (n : ℕ) :
    ∀ᵐ U ∂law N, ‖(folded v ψ n).val U‖ ≤
      max (1/((n:ℝ)+1)*‖ψ.val U‖) (‖v.val U‖ - n*‖ψ.val U‖) := by
  filter_upwards [fold_value v h (show 0 ≤ 1/((n:ℝ)+1) by positivity)
    (n*(n+1))] with U e
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    show ↑n * ((n:ℝ)+1) * (1/((n:ℝ)+1) * ‖ψ.val U‖) = n * ‖ψ.val U‖ by
      field_simp] at e
  exact e

theorem folded_bound (v : States hn .full) {ψ : States hn .full} (h : Nonnegative ψ)
     (n) : ∀ᵐ U ∂law N, ‖‖(folded v ψ n).val U‖^2‖ ≤ ‖ψ.val U‖^2 + ‖v.val U‖^2 := by
    filter_upwards [folded_value v h n] with U e
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_max_iff.mp e with e|e
    · apply le_add_of_le_of_nonneg _ (sq_nonneg _)
      apply pow_le_pow_left₀ (norm_nonneg _) (e.trans _) 2
      exact mul_le_of_le_one_left (norm_nonneg _) (by rw [div_le_iff₀ (by positivity)]; simp)
    · apply le_add_of_nonneg_of_le (sq_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) (e.trans (sub_le_self _ (by positivity))) _

theorem folded_pointwise (v : States hn .full) {ψ : States hn .full} (h : Nonnegative ψ)
    (hz : ∀ᵐ U ∂law N, ψ.val U ≠ 0) :
    ∀ᵐ U ∂law N, Tendsto (fun n => ‖(folded v ψ n).val U‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hz,ae_all_iff.mpr (folded_value v h)] with U e l
    have hp := norm_pos_iff.mpr e
    have hl : Tendsto (fun n => ‖(folded v ψ n).val U‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (g := fun n : ℕ => 1/((n:ℝ)+1) * ‖ψ.val U‖) ?_ ?_
      · filter_upwards [tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (‖v.val U‖/‖ψ.val U‖))] with n k
        exact (l n).trans (max_le le_rfl ((sub_nonpos.mpr ((div_le_iff₀ hp).mp k)).trans
          (by positivity)))
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖ψ.val U‖)
    simpa using (hl.pow 2)

theorem folded_limit (v : States hn .full) {ψ : States hn .full} (h : Nonnegative ψ)
    (hz : ∀ᵐ U ∂law N, ψ.val U ≠ 0) :
    Tendsto (fun n => ‖folded v ψ n‖^2) atTop (𝓝 0) := by
  let F (n : ℕ) (U : Config N) := ‖(folded v ψ n).val U‖^2
  have hb : Integrable (fun U => ‖ψ.val U‖^2 + ‖v.val U‖^2) (law N) :=
    (amplitude_integrable ψ.val).add (amplitude_integrable v.val)
  have t := tendsto_integral_of_dominated_convergence (μ := law N)
    (f := fun _ => (0:ℝ)) (F := F) (fun U => ‖ψ.val U‖^2 + ‖v.val U‖^2)
    (fun n => (amplitude_integrable (folded v ψ n).val).aestronglyMeasurable)
    hb (folded_bound v h) (folded_pointwise v h hz)
  rw [integral_zero] at t
  exact t.congr' (Eventually.of_forall fun n => amplitude_mass (folded v ψ n).val)

theorem vertex_penalty (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
    (v : States hn .full) :
    x/16 * vertical v ≤ form hn hm .full x u v -
      (fullProblem hN hm hx hu).level 0 * ‖v‖^2 := by
  let p := fullProblem hN hm hx hu
  obtain ⟨ψ,hψ,_,hp,hz⟩ := p.positive_ground
  apply sub_nonneg.mp
  have t := (folded_limit v hp hz).const_mul (-p.level 0)
  rw [mul_zero] at t
  apply le_of_tendsto t
  exact Eventually.of_forall fun n =>
    (horizontal_lower hm hx hu (p.level 0) (folded v ψ n)).trans
      (fold_decrease hN hx hu hψ v (1/((n:ℝ)+1)) (n*(n+1)))

end KSVacuum.Physical
