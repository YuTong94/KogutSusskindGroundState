import KSVacuum.WellSeed

/-!
# Projecting the seed to the actual initialization register
-/

noncomputable section
open Filter
namespace KSVacuum.Physical.LocalData
open Ramp Poly
set_option maxRecDepth 5000

variable {N m n S : ℕ} {hn : 0 < N} {hm : 1 < m} {A B : HeatSpectrum}
  {X x C δ : ℝ} (e : LocalData hn hm x C A)

theorem projection_error (hx : 0 < x) (hn' : 0 < n) (hd : 0 ≤ δ)
    (h : x/2 * casimir e.seed ≤ x/2*((n:ℝ)/2)^2 * δ^2) :
    ‖(e.projected n).val - e.seed.val‖ ≤ δ := by
  let U := embed hn .full n
  have k := spin_bound hn .full n e.seed
  have w := (le_add_of_nonneg_left (casimir_nonneg (kept U e.seed))).trans k
  have p := mul_le_mul_of_nonneg_left w (half_pos hx).le
  rw [← mul_assoc] at p
  rw [norm_sub_rev]
  change ‖dropped U e.seed‖ ≤ _
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (p.trans h) (by positivity)) hd

theorem projected_ready (hm' : 36 ≤ m) (hx : 0 < x) (hn' : 0 < n) (hC : 30000 ≤ C)
    (hf : Well.Fits C m N (Well.radius x)) (hδ : 0 ≤ δ)
    (ht : 40/7 * Well.tolerance C m N (Well.radius x) ≤ δ^2)
    (hJ : Well.height m N ≤ x/2*((n:ℝ)/2)^2 * δ^2)
    (d : Diagonal hn hm .physical x 1 B) :
    ‖e.projected n‖ ≤ 1 ∧ PhaseClose (e.projected n).val (d.v 0).val (2*δ) := by
  obtain ⟨l,h,r⟩ := e.seed_bound hm' hx hC hf hδ ht d
  have p := e.projection_error hx hn' hδ (h.trans hJ)
  rw [two_mul]
  exact ⟨le_of_sq_le_sq ((project_le _ _).trans_eq (congrArg (·^2) l)) zero_le_one,
    (PhaseClose.of_norm p).trans r⟩

theorem projected_eventually (hX : 0 < X) (hm : 1 < m) (hm' : 36 ≤ m) (hC : 30000 ≤ C) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ (hn : 0 < N) {A B : HeatSpectrum}
      (e : LocalData hn hm (initial X S) C A) (d : Diagonal hn hm .physical (initial X S) 1 B),
      ‖e.projected (twiceSpin S)‖ ≤ 1 ∧
        PhaseClose (e.projected (twiceSpin S)).val (d.v 0).val (2*seedError S) := by
  filter_upwards [well_scale hX hC m,well_tail hX m,eventually_ge_atTop 2] with S hs ht hS
  intro N hN hn A B e d
  exact e.projected_ready hm' (initial_range hX hS).1 (twiceSpin_pos hS) hC
    (hs N hN).1 (by unfold seedError; positivity) (hs N hN).2 (ht N hN) d

theorem perturbed_seed (hS : 2 ≤ S)
    {w : Simulation.Register hn S} {y : Hilbert N}
    (h : PhaseClose (e.projected (twiceSpin S)).val w.val (1/(S:ℝ)^6))
    (k : PhaseClose (e.projected (twiceSpin S)).val y (2*seedError S)) :
    PhaseClose w.val y (3/(S:ℝ)^5) := by
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have u := zero_lt_one.trans_le t
  apply (h.symm.trans k).mono
  calc
    _ ≤ 1/(S:ℝ)^5 + 2*(1/(S:ℝ)^5) := by
      unfold seedError
      gcongr <;> decide
    _ = _ := by ring

end KSVacuum.Physical.LocalData
