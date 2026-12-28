import KSVacuum.LocalizedRankOne
import KSVacuum.ConcreteCutoff

/-!
# Passing the oscillator lower bound to the entire physical form domain
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

open Well
variable {hn : 0 < N} {hm : 1 < m}

variable (a : Room hn hm d K C s)
local notation "δ" => Well.delta C N s
local notation "χ" => Atlas.interior hn s
local notation "L₀" => Well.line hn hm

variable {f : Residual N → ℂ} (b : Local hn s f) {U : Config N}
local notation "W₀" => weight (N := N) d


local notation "E₀" => Oscillator.vacuumEnergy hn (Sigma.snd (Plan.manuscript m hm N)) 1
local notation "μ₀" => Initialization.normal (covariance hn hm (s^4))
local notation "γ" => covariance_range hn hm a.width_pos
local notation "M₀" => height m N


open Poly

theorem pass_bound {c e x u : ℝ} (hx : 0 < x) (w : Hilbert N)
    (h : ∀ {n : ℕ} (v : States hn .physical), v.val ∈ space N n →
      e*‖v‖^2 ≤ form hn hm .physical x u v + c*‖⟪w,v.val⟫_ℂ‖^2) (v : States hn .physical) :
    e*‖v‖^2 ≤ form hn hm .physical x u v + c*‖⟪w,v.val⟫_ℂ‖^2 := by
  let V := multiplier hn hm x u
  let B (y : Hilbert N) := x/2 * casimir v + (⟪y,V y⟫_ℂ).re + c*‖⟪w,y⟫_ℂ‖^2
  have k : Continuous B := by unfold B; fun_prop
  have t := Poly.converges v.val
  have g : ∀ n, e * ‖(space N n).starProjection v.val‖^2 ≤
      B ((space N n).starProjection v.val) := by
    intro n
    rw [embed_projection n v]
    have p := h _ (in_cutoff n v)
    rw [form_eq] at p
    have b : casimir (kept (Poly.embed hn .physical n) v) ≤ casimir v :=
      (le_add_of_nonneg_right (casimir_nonneg _)).trans_eq (split_sector n v)
    exact p.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left b (half_pos hx).le) le_rfl) le_rfl)
  rw [form_eq]
  exact le_of_tendsto_of_tendsto ((t.norm.pow 2).const_mul e) (k.continuousAt.tendsto.comp t)
    (Eventually.of_forall g)

theorem Room.rank_one (v : States hn .physical) :
    (E₀ + 18/25 - 100*δ*M₀) * ‖v‖^2 ≤
      form hn hm .physical (s^4) 1 v + 18/25 * ‖⟪a.seed.val,v.val⟫_ℂ‖^2 := by
  apply pass_bound a.width_pos
  intro n v h
  obtain ⟨p,r⟩ := represent h
  exact a.polynomial_bound r

end KSVacuum.Physical.Slice
