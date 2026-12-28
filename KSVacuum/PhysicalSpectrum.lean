import KSVacuum.HeatClass

/-!
# Unconditional diagonalization of equation (1) in finite volume

Norm completeness follows from the diverging variational levels.
Closedness of all sublevels gives the reverse inequality needed for
the energy expansion. This construction treats both gauge sectors.
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical
namespace Problem

variable {N m : ℕ} (p : Problem N m)

theorem rest_control (w : p.State) (n : ℕ) :
    p.level n * ‖p.rest n w‖^2 ≤ p.Q w :=
  (p.lower (p.rest_beyond n w)).trans ((le_add_of_nonneg_left
    (nonnegative _ _ p.hx p.hu _)).trans_eq (p.split_energy n w))

theorem rest_small (w : p.State) :
    Tendsto (fun n => ‖p.rest n w‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [p.diverges.eventually (eventually_gt_atTop (p.Q w/ε^2))] with n hn
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  by_contra! h
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) (p.nonneg n)
  rw [div_lt_iff₀ (by positivity)] at hn
  exact hn.not_ge (e.trans (p.rest_control w n))

theorem converges (w : p.State) :
    Tendsto (fun n => (p.prefixSum n w).val) atTop (𝓝 w.val) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_comm _ w.val,dist_eq_norm]
  exact p.rest_small w

theorem parseval (w : p.State) :
    HasSum (fun i => ‖⟪p.vector i,w⟫_ℂ‖^2) (‖w‖^2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _)]
  simp_rw [← p.prefix_norm]
  exact (p.converges w).norm.pow 2

theorem expansion (w : p.State) :
    HasSum (fun i => p.level i * ‖⟪p.vector i,w⟫_ℂ‖^2) (p.Q w) := by
  let f := fun i => p.level i * ‖⟪p.vector i,w⟫_ℂ‖^2
  have nn (i : ℕ) : 0 ≤ f i := mul_nonneg (p.nonneg i) (sq_nonneg _)
  have ub (n : ℕ) : ∑ i ∈ range n, f i ≤ p.Q w :=
    (p.prefix_energy n w).symm.le.trans
      ((le_add_of_nonneg_right (nonnegative _ _ p.hx p.hu _)).trans_eq (p.split_energy n w))
  have s := summable_of_sum_range_le nn ub
  have a : (∑' i, f i) ≤ p.Q w := le_of_tendsto s.hasSum.tendsto_sum_nat (Eventually.of_forall ub)
  have b : w.val ∈ Poly.sublevel p.pos p.hm p.j p.x p.u (∑' i, f i) := by
    apply (Poly.sublevel_closed _ _ _ p.hx _ _).mem_of_tendsto (p.converges w)
    exact Eventually.of_forall fun n =>
      ⟨p.prefixSum n w,rfl,(p.prefix_energy n w).le.trans
        (s.sum_le_tsum (range n) (fun i _ => nn i))⟩
  obtain ⟨z,ez,hz⟩ := b
  have he : p.Q w ≤ ∑' i, f i := (show z = w from Subtype.ext ez) ▸ hz
  exact (le_antisymm a he) ▸ s.hasSum

def diagonal : Diagonal p.pos p.hm p.j p.x p.u p.spectrum where
  v := p.vector
  orth := p.orth
  norm := p.parseval
  energy := p.expansion

end Problem

theorem diagonal_exists {N m : ℕ} (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m)
    (j : Sector) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    ∃ S : HeatSpectrum, Nonempty (Diagonal hn hm j x u S) :=
  let p : Problem N m := ⟨hN,hm,j,x,u,hx,hu⟩
  ⟨p.spectrum,⟨p.diagonal⟩⟩

end KSVacuum.Physical
