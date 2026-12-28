import KSVacuum.LatticeFilter

/-!
# Composing the warm ramp and high-precision filter

Given the physical path gap and an accurate seed, this combines both
parts for a fixed successful reduction candidate. The filters use
fresh copies of the warm attempt. Spectral bounds and energy-basis
coordinates are supplied by the endpoint theorem.
-/

noncomputable section
open Filter
namespace KSVacuum.Simulation
open Physical Physical.Poly Physical.Ramp
set_option maxRecDepth 8000

variable {N m S p : ℕ} {hm : 1 < m} {X C g ε : ℝ}

theorem constant_accuracy (hX : 0 < X) (h : PathBound hm X g) (hC : 0 ≤ C) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N, Nonempty (Candidate s.pos hm X S) ∧
      success s hm X S (C/(S:ℝ)^5) (2/3) (1/50) := by
  filter_upwards [candidate_eventually hX h hC,eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (50*(1+4*cost X g C)))] with S he hS ht
  intro N hN s
  obtain ⟨hp,k,q⟩ := he N hN s
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have b := ht.trans (le_self_pow₀ t (by decide : 5 ≠ 0))
  have a := zero_lt_one.trans_le t
  refine ⟨k,success_mono (s := s) q ?_ ?_⟩
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

def Prepared (s : Size N) (hm : 1 < m) (X g ε C : ℝ) (S p : ℕ) :=
  ∃ (f : Endpoint s.pos hm X (finalGap X g) ε (twiceSpin S))
    (A : HeatSpectrum) (d : Diagonal s.pos hm .physical (initial X S) 1 A),
    Nonempty (Candidate s.pos hm X S) ∧
    ∀ (c : Candidate s.pos hm X S) (w : Register s.pos S), ‖w‖ ≤ 1 →
      PhaseClose w.val (d.v 0).val (C/(S:ℝ)^5) → f.WarmOutput S p (c.run w)

theorem filtered_candidate (hX : 0 < X) (h : PathBound hm X g) (hC : 0 ≤ C) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N, ∀ p ≤ S, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
      Prepared s hm X g ε C S p := by
  filter_upwards [constant_accuracy hX h hC,endpoint_eventually hX h,eventually_ge_atTop 2]
    with S k q hS
  intro N hn s p hp ε he he'
  obtain ⟨f⟩ := q.2 N hn s p hp ε he he'
  have hN : 2 ≤ N := by have := s.four; omega
  obtain ⟨A,⟨d⟩⟩ := diagonal_exists s.pos hN hm .physical (initial_range hX hS).1 zero_le_one
  obtain ⟨B,⟨v⟩⟩ := diagonal_exists s.pos hN hm .physical hX (le_refl 0)
  obtain ⟨ne,acc⟩ := k N hn s
  refine ⟨f,A,d,ne,fun c w hw e => ?_⟩
  obtain ⟨l,t,r⟩ := acc d v c e
  apply f.apply_warm hX hS q.1 he he' l ((c.contract _).trans hw) t
  obtain ⟨z,hz,hv⟩ := f.ground_phase v (h.positive.trans_le (h.second s le_rfl zero_le_one))
  rw [← hv,pureDistance_phase _ _ hz]
  exact r

def scale (N p : ℕ) := 100*(N+p+1)

theorem precision_schedule (hX : 0 < X) (h : PathBound hm X g) (hC : 0 ≤ C) :
    ∃ L : ℕ, ∀ {N p : ℕ}, L ≤ N+p → ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
      Prepared s hm X g ε C (scale N p) p := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (filtered_candidate hX h hC)
  refine ⟨L,fun {N p} h s ε he he' => ?_⟩
  apply hL _ _ N _ s p _ ε he he' <;> unfold scale <;> omega

end KSVacuum.Simulation
