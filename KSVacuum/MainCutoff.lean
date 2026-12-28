import KSVacuum.FullAdiabatic
import KSVacuum.TargetAccuracy

/-!
# The common physical cutoff at error S to the power minus 24
-/

noncomputable section
open Filter Module
namespace KSVacuum.Physical.Ramp
open Poly Adiabatic
attribute [local instance] complete
set_option maxRecDepth 8000

variable {N m n S : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {hm : 1 < m}
  {X g a ν t x u : ℝ}

def CutoffReady (N S : ℕ) (X g : ℝ) : Prop :=
  2/g ≤ (S:ℝ) ∧ budget N (initial X S) + 3*X/2 ≤
    threshold N (initial X S) (((twiceSpin S:ℕ):ℝ)/2) (zeta S)

theorem cutoff_ready (hX : 0 < X) (g : ℝ) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, CutoffReady N S X g := by
  filter_upwards [main_threshold hX,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/g))] with S r a
  exact fun N hN => ⟨a,r N hN⟩

theorem zeta_pos (hS : 2 ≤ S) : 0 < zeta S := by
  have : 0 < S := by omega
  unfold zeta
  positivity

theorem CutoffReady.small (r : CutoffReady N S X g) (hg : 0 < g) (hS : 2 ≤ S) :
    zeta S ≤ g/2 := by
  have a : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have p := zero_lt_one.trans_le a
  have t := r.1.trans (le_self_pow₀ a (by decide : 24 ≠ 0))
  rw [div_le_iff₀ hg] at t
  rw [zeta,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem CutoffReady.phase (r : CutoffReady N S X g) (hg : 0 < g) (hS : 2 ≤ S) :
    2*zeta S/g ≤ (1/(S:ℝ)^5)^2 := by
  have a : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have p := zero_lt_one.trans_le a
  have t := r.1.trans (le_self_pow₀ a (by decide : 14 ≠ 0))
  rw [zeta,div_pow,one_pow,← pow_mul,show 24 = 14+5*2 by decide,pow_add]
  rw [show 2 * (1 / ((S:ℝ)^14 * (S:ℝ)^(5*2))) / g =
    (2/g)/(S:ℝ)^14 / (S:ℝ)^(5*2) by field_simp]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr t) (by positivity)

theorem main_path (s : Size N) (p : PathBound hm X g) (hX : 0 < X) (hS : 2 ≤ S)
    (r : CutoffReady N S X g) :
    Along (embed s.pos .physical (twiceSpin S)) hm (initial X S) X (g/2) := by
  obtain ⟨ha,h⟩ := initial_range hX hS
  have hN : 2 ≤ N := by have := s.four; omega
  have n := twiceSpin_pos hS
  have hd := two_dim s.pos hN .physical n
  refine ⟨half_pos p.positive,ha,h.trans (half_le_self hX.le),?_⟩
  intro x u hx hx' hu hu' path
  obtain ⟨A,⟨d⟩⟩ := diagonal_exists s.pos hN hm .physical (ha.trans_le hx) hu
  have z : g ≤ A.gap := by
    rw [← gap_eq s.pos hm d]
    rcases path with rfl|rfl
    · exact p.first s (ha.trans_le hx) hx'
    exact p.second s hu hu'
  have b := (spin_bound s.pos .physical (twiceSpin S)).low_levels (trials s.pos hN n).low
    hd ha hx hx' hu hu' (zeta_pos hS) r.2 d
  exact (show g/2 ≤ g-zeta S by linarith [r.small p.positive hS]).trans (b.gap z)

theorem main_ramps (hX : 0 < X) (p : PathBound hm X g) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N, ∀ hS : 2 ≤ S,
      Follows (embed s.pos .physical (twiceSpin S)) hm
        (two_dim s.pos (by have := s.four; omega) .physical (twiceSpin_pos hS))
        (initial X S) X ((S:ℝ)^1000) (fullConstant X (g/2)/(S:ℝ)^52) := by
  filter_upwards [cutoff_ready hX g] with S r
  intro N hn s hS
  exact (main_path s p hX hS (r N hn)).full_cutoff _ hS hn

theorem main_close {A : HeatSpectrum} {hd : 2 ≤ finrank ℂ (band hn .physical (twiceSpin S))}
    (hN : 2 ≤ N) (hX : 0 < X) (hS : 2 ≤ S) (r : CutoffReady N S X g)
    (hx : initial X S ≤ x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hg : 0 < g) (d : Diagonal hn hm .physical x u A) (hs : g ≤ gap hn hm x u) :
    pureDistance (d.v 0).val (target hn hm hd x u).val ≤ Real.sqrt (zeta S/g) ∧
    PhaseClose (d.v 0).val (target hn hm hd x u).val (1/(S:ℝ)^5) := by
  obtain ⟨b,z,hz,w⟩ := target_error (hd := hd) hN (twiceSpin_pos hS) (initial_range hX hS).1
    hx hx' hu hu' hg (zeta_pos hS) r.2 d hs
  exact ⟨b,z,hz,le_of_sq_le_sq (w.trans (r.phase hg hS)) (by positivity)⟩

end KSVacuum.Physical.Ramp
