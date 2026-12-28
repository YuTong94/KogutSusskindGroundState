import KSVacuum.SeedProjection

/-!
# Theorem 1 reduced to analytic data and circuit implementation

This is the correctness statement for the mathematical operators. The
uniform construction of the inputs to those operators by finite gates
is a separate task. In particular, this section does not put a cost
on computing any entry of a continuous matrix.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Simulation
set_option maxRecDepth 8000

variable {N m S p : ℕ} {hm : 1 < m} {X C g ε : ℝ}

/-- Extend the chart information required for the logarithmic boxes
to the polynomial starting scale of the algorithm. -/
def SeedCharts (hm : 1 < m) (X C : ℝ) :=
  ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N, ∃ A,
    Nonempty (LocalData s.pos hm (initial X S) C A)

/-- Unconditional minimum-median selection, with the initial state specified
by the reverse transfer of the oscillator vacuum. -/
def FromSeed (s : Size N) (hm : 1 < m) (X g ε C : ℝ) (S p : ℕ) :=
  ∃ i : Choice S, ratio i = m ∧
    let _ : Nonempty (Choice S) := ⟨i⟩
    ∃ (f : Endpoint s.pos hm X (finalGap X g) ε (twiceSpin S))
      (A : HeatSpectrum) (e : LocalData s.pos hm (initial X S) C A),
      ‖e.projected (twiceSpin S)‖ ≤ 1 ∧ Nonempty (Candidate s.pos hm X S) ∧
      ∀ (c : Candidate s.pos hm X S) (w : Register s.pos S), ‖w‖ ≤ 1 →
        PhaseClose (e.projected (twiceSpin S)).val w.val (1/(S:ℝ)^6) →
        ∀ (u : Choice S → Register s.pos S) (hu : ∀ j, ‖u j‖ ≤ 1), u i = c.run w →
          f.Selected p u hu

theorem seed_schedule (hX : 0 < X) (h : PathBound hm X g) (hm' : 36 ≤ m)
    (hd : ∃ j : ℕ, m = 2^j) (hC : 30000 ≤ C) (hc : SeedCharts hm X C) :
    ∃ L : ℕ, ∀ {N p : ℕ}, L ≤ N+p → ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
      FromSeed s hm X g ε C (scale N p) p := by
  have t : ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N, ∀ p ≤ S, ∀ ε : ℝ,
      (1/2:ℝ)^p ≤ ε → ε ≤ 1 → FromSeed s hm X g ε C S p := by
    filter_upwards [search_eventually hX h hd (by norm_num : (0:ℝ) ≤ 3),
      LocalData.projected_eventually hX hm hm' hC,hc,eventually_ge_atTop 2] with S a b k hS
    intro N hn s p hp ε he he'
    obtain ⟨i,hi,f,B,d,nonempty,acc⟩ := a N hn s p hp ε he he'
    obtain ⟨A,⟨e⟩⟩ := k N hn s
    have z := b N hn s.pos e d
    exact ⟨i,hi,f,A,e,z.1,nonempty,fun c w hw u =>
      acc c w hw (e.perturbed_seed hS u z.2)⟩
  obtain ⟨L,hL⟩ := eventually_atTop.1 t
  refine ⟨L,fun {N p} hs s ε he he' => ?_⟩
  apply hL _ _ N _ s p _ ε he he' <;> unfold scale <;> omega

theorem paper_reduction (hX : 0 < X) (hd : ∃ j : ℕ, m = 2^j)
    (d : AnalyticData hm X) (hc : SeedCharts hm X d.weak.C) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ (g : ℝ) (L : ℕ), 0 < g ∧
      ∀ {N p : ℕ}, L ≤ N+p → ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
        FromSeed s hm X g ε d.weak.C (scale N p) p := by
  obtain ⟨g,h⟩ := path_bound hX d
  obtain ⟨a,b⟩ := h.infima hX
  obtain ⟨L,k⟩ := seed_schedule hX h d.large hd d.weak.bound hc
  exact ⟨h.positive.trans_le a,h.positive.trans_le b,g,L,h.positive,k⟩

end KSVacuum.Physical
