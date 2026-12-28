import KSVacuum.Unconditional

/-!
# The asymptotic search and preparation schedule

For any fixed successful dyadic m, the search eventually contains
it. All other candidates can have arbitrary branches of norm at most
one, including zero. Replacement, repeated energy tests and minimum
median selection return a normalized register on every outcome.
-/

noncomputable section
open Filter
namespace KSVacuum.Simulation
open Physical Physical.Poly Physical.Ramp
set_option maxRecDepth 8000

variable {N m S p : ℕ} {hm : 1 < m} {X C g ε : ℝ}

theorem strong_accuracy (hX : 0 < X) (h : PathBound hm X g) (hC : 0 ≤ C) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N, Nonempty (Candidate s.pos hm X S) ∧
      success s hm X S (C/(S:ℝ)^5) (999/1000) (1/50) := by
  filter_upwards [candidate_eventually hX h hC,eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2000*(1+4*cost X g C)))] with S he hS ht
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

def Searched (s : Size N) (hm : 1 < m) (X g ε C : ℝ) (S p : ℕ) :=
  ∃ i : Choice S, ratio i = m ∧
    let _ : Nonempty (Choice S) := ⟨i⟩
    ∃ (f : Endpoint s.pos hm X (finalGap X g) ε (twiceSpin S))
      (A : HeatSpectrum) (d : Diagonal s.pos hm .physical (initial X S) 1 A),
      Nonempty (Candidate s.pos hm X S) ∧
      ∀ (c : Candidate s.pos hm X S) (w : Register s.pos S), ‖w‖ ≤ 1 →
        PhaseClose w.val (d.v 0).val (C/(S:ℝ)^5) →
        ∀ (u : Choice S → Register s.pos S) (hu : ∀ j, ‖u j‖ ≤ 1), u i = c.run w →
          f.Selected p u hu

theorem search_eventually (hX : 0 < X) (h : PathBound hm X g)
    (hm' : ∃ j : ℕ, m = 2^j) (hC : 0 ≤ C) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N, ∀ p ≤ S, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
      Searched s hm X g ε C S p := by
  filter_upwards [strong_accuracy hX h hC,endpoint_eventually hX h,eventually_ge_atTop 10,
    ratio_eventually hm hm'] with S k q hS hi
  intro N hn s p hp ε he he'
  obtain ⟨i,hi⟩ := hi
  let _ : Nonempty (Choice S) := ⟨i⟩
  obtain ⟨f⟩ := q.2 N hn s p hp ε he he'
  have hN : 2 ≤ N := by have := s.four; omega
  have ht := (initial_range hX (show 2 ≤ S by omega)).1
  obtain ⟨A,⟨d⟩⟩ := diagonal_exists s.pos hN hm .physical ht zero_le_one
  obtain ⟨B,⟨v⟩⟩ := diagonal_exists s.pos hN hm .physical hX (le_refl 0)
  obtain ⟨ne,acc⟩ := k N hn s
  refine ⟨i,hi,f,A,d,ne,fun c w _ e u hu t => ?_⟩
  have hsep : 2*resolution S < finalGap X g / 2 := by
    have hz : 0 ≤ resolution S := by unfold resolution; positivity
    linarith only [q.1,hz]
  apply f.select u hu hX (by omega) hsep he i
  rw [t]
  obtain ⟨l,k₀,r⟩ := acc d v c e
  apply f.enough_mass he' l k₀
  obtain ⟨z,hz,hv⟩ := f.ground_phase v (h.positive.trans_le (h.second s le_rfl zero_le_one))
  rw [← hv,pureDistance_phase _ _ hz]
  exact r

theorem search_schedule (hX : 0 < X) (h : PathBound hm X g)
    (hm' : ∃ j : ℕ, m = 2^j) (hC : 0 ≤ C) :
    ∃ L : ℕ, ∀ {N p : ℕ}, L ≤ N+p → ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
      Searched s hm X g ε C (scale N p) p := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (search_eventually hX h hm' hC)
  refine ⟨L,fun {N p} hs s ε he he' => ?_⟩
  apply hL _ _ N _ s p _ ε he he' <;> unfold scale <;> omega

end KSVacuum.Simulation
