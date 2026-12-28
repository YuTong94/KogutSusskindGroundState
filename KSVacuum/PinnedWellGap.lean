import KSVacuum.PhysicalRankOne

/-!
# A uniform physical gap in the inner regime of §7.1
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


variable {A : HeatSpectrum}

include a in
theorem Room.first_cap (hN : 2 ≤ N) (D : Diagonal hn hm .physical (s^4) 1 A) :
    A.level 0 ≤ E₀ + 100*δ*M₀ := by
  have e : A.level 0 = (a.problem hN).level 0 :=
    (Variational.spectrum D).1.symm.trans (Variational.spectrum (a.problem hN).diagonal).1
  exact e.le.trans (a.upper_level hN)

include a in
theorem Room.second_floor (D : Diagonal hn hm .physical (s^4) 1 A) :
    E₀ + 18/25 - 100*δ*M₀ ≤ A.level 1 := by
  obtain ⟨v,h,e,k⟩ := D.discrete.trial (Physical.domain hn .physical).subtype a.seed.val
  have p := a.rank_one v
  change ⟪a.seed.val,v.val⟫_ℂ = 0 at k
  rw [k,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at p
  exact le_of_mul_le_mul_right (p.trans e) h

include a in
theorem Room.pinned_gap (hN : 2 ≤ N) : 7/10 ≤ Physical.gap hn hm (s^4) 1 := by
  let p := a.problem hN
  rw [gap_eq _ _ p.diagonal,HeatSpectrum.gap]
  linarith only [a.first_cap hN p.diagonal,a.second_floor p.diagonal,a.price]

include a in
theorem Room.first_lower (D : Diagonal hn hm .physical (s^4) 1 A) :
    E₀ - 100*δ*M₀ ≤ A.level 0 := by
  have h := a.rank_one (D.v 0)
  have j : ‖D.v 0‖ = 1 := D.discrete.unit
  have e : form hn hm .physical (s^4) 1 (D.v 0) = A.level 0 := D.discrete.ground_energy
  have k : ‖⟪a.seed.val,(D.v 0).val⟫_ℂ‖ ≤ 1 := by
    apply (norm_inner_le_norm _ _).trans
    rw [show ‖(D.v 0).val‖ = 1 from j,mul_one]
    exact le_of_sq_le_sq (a.seed_bound.trans_eq (one_pow 2).symm) zero_le_one
  rw [j,one_pow,mul_one,e] at h
  linarith only [h,pow_le_one₀ (norm_nonneg _) k (n := 2)]

end KSVacuum.Physical.Slice
