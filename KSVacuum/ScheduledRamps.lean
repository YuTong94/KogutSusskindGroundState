import KSVacuum.ScheduleThreshold
import KSVacuum.TwoRamps

/-!
# The proposed two ramp times with a corrected estimate

Given the physical gap along both paths, for all sufficiently large S
and every permitted size N ≤ S, the stated spin cutoff works. Exact
evolution of the compressed vacuum from the first endpoint has norm
error at most C(X,g)/S^10 after phase alignment.
-/

noncomputable section
open Filter Module
namespace KSVacuum.Physical.Ramp
open Adiabatic Poly

set_option maxRecDepth 4000

variable {N m n S : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {U : E →ₗᵢ[ℂ] States hn j} {hm : 1 < m}
  {X g a ν : ℝ}

def overhead (L b M K : ℝ) := 4*M*L^2 + cost L b M K

def rampConstant (X g : ℝ) := 2 * (overhead g⁻¹ 0 (16/X) 0 +
  overhead g⁻¹ (X * D X) (48 * X * (D X)^2) (96 * X^2 * (D X)^3))

theorem overhead_nonneg {L b M K : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ b) (hm : 0 ≤ M) (hk : 0 ≤ K) :
    0 ≤ overhead L b M K := by unfold overhead cost; positivity

theorem rampConstant_nonneg (hX : 0 < X) (hg : 0 < g) :
    0 ≤ rampConstant X g := by unfold rampConstant overhead cost D; positivity

theorem Along.scheduled (hd : 2 ≤ finrank ℂ E) (h : Along U hm (initial X S) X g)
    (hS : 2 ≤ S) (hN : N ≤ S) :
    Follows U hm hd (initial X S) X ((S:ℝ)^530) (rampConstant X g/(S:ℝ)^10) := by
  have s : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have p := zero_lt_one.trans_le s
  have hX := h.start.trans_le h.le
  have hg := h.positive
  have hD : 0 < D X := by unfold D; positivity
  apply (h.both hd (by positivity : 0 < (S:ℝ)^530) (up_scheduled U hm hX hS hN)).mono
  have h₁ : loss ((S:ℝ)^530) g⁻¹ 0 (16/X) 0 ≤ overhead g⁻¹ 0 (16/X) 0 / (S:ℝ)^10 :=
    div_le_div_of_nonneg_left (overhead_nonneg (by positivity) le_rfl (by positivity) le_rfl)
      (by positivity) (pow_le_pow_right₀ s (by decide))
  have h₂ := loss_power (L := g⁻¹) (by positivity : 0 ≤ X * D X)
    (by positivity : 0 ≤ 48 * X * (D X)^2) (by positivity : 0 ≤ 96 * X^2 * (D X)^3) s
  rw [rampConstant,mul_add,add_div,mul_div_assoc,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))

theorem physical_path (s : Size N) (p : PathBound hm X g) (h : 1 ≤ n)
    (ha : 0 < a) (ha' : a ≤ X) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hJ : budget N a + 3*X/2 ≤ threshold N a ((n:ℝ)/2) (compressionError g ν)) :
    Along (embed s.pos .physical n) hm a X (g/2) where
  positive := half_pos p.positive
  start := ha
  le := ha'
  low _ _ := concrete_path s p h ha hν hν' hJ

theorem twiceSpin_pos (hS : 2 ≤ S) : 1 ≤ twiceSpin S := by
  have h : 0 < S := by omega
  exact Nat.one_le_iff_ne_zero.mpr (by unfold twiceSpin; positivity)

def Scheduled (s : Size N) (hm : 1 < m) (X g : ℝ) (hS : 2 ≤ S) : Prop :=
  Follows (embed s.pos .physical (twiceSpin S)) hm
    (two_dim s.pos (by have := s.four; omega) .physical (twiceSpin_pos hS))
    (initial X S) X ((S:ℝ)^530) (rampConstant X (g/2)/(S:ℝ)^10)

theorem scheduled_ramps (hX : 0 < X) (p : PathBound hm X g) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N, ∀ hS : 2 ≤ S, Scheduled s hm X g hS := by
  filter_upwards [compress_eventually hX p.positive] with S he
  intro N hn s hS
  obtain ⟨ha,h⟩ := initial_range hX hS
  have a : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have b := zero_lt_one.trans_le a
  have hν : 1 / (S:ℝ)^5 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ a)
  have q := physical_path s p (twiceSpin_pos hS) ha (h.trans (half_le_self hX.le))
    (by positivity) hν (he N hn)
  exact q.scheduled _ hS hn

end KSVacuum.Physical.Ramp
