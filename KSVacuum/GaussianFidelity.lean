import KSVacuum.FiniteCount
import KSVacuum.SmoothSeed

/-!
# Quantitative overlap with the normalized correlated packet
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

set_option maxHeartbeats 160000
open Tensor

include a in
theorem Room.rad : Well.radius (s^4) = s :=
  (pow_left_inj₀ (Well.radius_pos a.width_pos).le a.pos.le (by decide : (4:ℕ) ≠ 0)).mp
    (Well.radius_pow a.width_pos)

theorem Room.seed_eq :
    a.seed.val = gaussianSeed a.fixed.box hn hm a.width_pos := by
  rw [Room.seed,a.lift_val,gaussianSeed]
  dsimp only
  apply congrArg (unfix hn)
  apply Lp.ext
  unfold Atlas.Window.packet
  refine (a.fixed.box.transport_ae _ _).trans
    (EventuallyEq.trans ?_ (a.fixed.box.transport_ae _ _).symm)
  have t : (γ).amplitude • bell hn s =
      fun y => ((Atlas.interior hn (Well.radius (s^4)) y * (γ).amplitude y : ℝ) : ℂ) := by
    funext y
    rw [Pi.smul_apply',bell,a.rad,Complex.real_smul,mul_comm (Atlas.interior _ _ _),
      Complex.ofReal_mul]
  rw [t]
  exact EventuallyEq.rfl

theorem normalized_overlap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : H} (w : H) (h : 1/2 ≤ ‖v‖^2) (b : ‖v‖^2 ≤ 1) :
    ‖unitVector v‖ = 1 ∧ ‖⟪v,w⟫_ℂ‖^2 ≤ ‖⟪unitVector v,w⟫_ℂ‖^2 := by
  have u : ‖v‖ ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have g : (‖v‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u
  have l : (‖v‖:ℂ) • unitVector v = v := smul_inv_smul₀ g v
  refine ⟨unitVector_unit (norm_ne_zero_iff.mp u),?_⟩
  have e := congrArg (fun y => ‖⟪y,w⟫_ℂ‖^2) l
  simp only [inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs] at e
  exact e.symm.le.trans (mul_le_of_le_one_left (sq_nonneg _) b)

variable {A : HeatSpectrum}

theorem Room.fidelity (hN : 2 ≤ N) (D : Diagonal hn hm .physical (s^4) 1 A) :
    2 * (1 - ‖⟪unitVector a.seed.val,(D.v 0).val⟫_ℂ‖^2) ≤ 600*δ*M₀ := by
  have h := a.rank_one (D.v 0)
  have j : ‖D.v 0‖ = 1 := D.discrete.unit
  have e : form hn hm .physical (s^4) 1 (D.v 0) = A.level 0 := D.discrete.ground_energy
  rw [j,one_pow,mul_one,e] at h
  have k := (normalized_overlap (v := a.seed.val) (D.v 0).val a.retained a.seed_bound).2
  have p : 0 < M₀ := zero_lt_one.trans_le a.estimates.size
  linarith only [h,a.first_cap hN D,k,mul_pos a.t_pos p]

theorem Room.distance (hN : 2 ≤ N) (D : Diagonal hn hm .physical (s^4) 1 A)
    (ht : 0 ≤ t) (he : 40/7 * Well.tolerance (1000*C) m N s ≤ t^2) :
    PhaseClose (unitVector (gaussianSeed a.fixed.box hn hm a.width_pos)) (D.v 0).val t := by
  rw [← a.seed_eq]
  have k := (normalized_overlap (v := a.seed.val) (D.v 0).val a.retained a.seed_bound).1
  refine ⟨_,phase_unit _,le_of_sq_le_sq ((phase_distance_le k
    (show ‖(D.v 0).val‖ = 1 from D.discrete.unit)).trans ((a.fidelity hN D).trans ?_)) ht⟩
  have p : 0 < M₀ := zero_lt_one.trans_le a.estimates.size
  rw [← Well.tolerance_eq,show Well.delta (1000*C) N s = 1000*δ by unfold Well.delta; ring,
    Well.error] at he
  linarith only [he,mul_pos a.t_pos p]

end KSVacuum.Physical.Slice
