import KSVacuum.SectionPolynomial
import KSVacuum.ChartProduct

/-!
# Pulling a physical polynomial into flat oscillator coordinates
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

open Test
variable {p : Functions N} (hp : ∀ i, Reg hn i p)
local notation "η" => a.extend (bell_local hn a.pos)

variable {v : States hn .physical} (r : Representative v p)


def flatWave (hn : 0 < N) (d s : ℝ) (p : Functions N) :=
  (weight (N := N) d)⁻¹ • (bell hn s * restriction p)

include a r in
theorem Room.reverse_local : Local hn s (flatWave hn d s p) := by
  have h := bell_local hn a.pos
  have l : Local hn s (bell hn s * restriction p) := by
    exact ⟨h.smooth.mul r.smooth,fun y hy => by rw [Pi.mul_apply,h.away y hy,zero_mul]⟩
  exact a.mul_local l (fun y hy => (weight_smooth a.fixed.box hy).inv (weight_pos d y).ne')

theorem Room.reverse_apply :
    a.extend (a.dressed (a.reverse_local r)) = η*p := by
  ext1 U
  by_cases h : U ∈ region hn d
  · rw [a.extend_eq _ h,mul_apply,a.extend_eq _ h,Pi.smul_apply',flatWave,Pi.smul_apply',
      Pi.inv_apply,smul_inv_smul₀ (weight_pos d _).ne',Pi.mul_apply,r.chart h]
  have k : ¬ fitted hn s U := fun e => h (a.within e)
  rw [mul_apply,a.extend_away _ k,a.extend_away _ k,zero_mul]

theorem Room.reverse_energy :
    form hn hm .full (s^4) 1 (a.lift (a.reverse_local r)) +
        M₀*(‖v‖^2 - ‖a.lift (a.reverse_local r)‖^2) ≤
      (1+δ)*form hn hm .physical (s^4) 1 v + 4*δ*‖v‖^2 := by
  apply a.cut_form r.regular _ _ r.eq
  exact congrArg (wave N) (a.reverse_apply r)

theorem Room.reverse_norm : ‖a.lift (a.reverse_local r)‖^2 ≤ ‖v‖^2 := by
  have h : ∀ U, ‖(η*p) U‖^2 ≤ ‖p U‖^2 := by
    intro U
    rw [mul_apply,norm_mul,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (a.cut_weight U)
  have k := integral_mono (test_int (η*p)) (test_int p) h
  rw [test_mass,test_mass,← r.eq,← a.reverse_apply r] at k
  exact k

theorem reverse_scalar (w x y : ℝ) (hw : 0 < w) (c : ℂ) :
    w^2 • (x • (w⁻¹ • ((y:ℂ)*c))) = ⟪w • (x • (y:ℂ)),c⟫_ℂ := by
  simp only [RCLike.inner_apply,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv,
    map_mul,Complex.conj_ofReal]
  have e : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  field_simp

include r in
theorem Room.pair_point (U : Config N) :
    pairPush hn d ((γ).amplitude • flatWave hn d s p) U =
      ⟪a.extend (a.dressed a.packet) U,p U⟫_ℂ := by
  by_cases h : U ∈ region hn d
  · rw [pairPush_eq hn a.fixed.box h,a.extend_eq _ h,Pi.smul_apply',Pi.smul_apply',
      flatWave,Pi.smul_apply',Pi.inv_apply,Pi.mul_apply,r.chart h,Pi.smul_apply']
    exact reverse_scalar _ _ _ (weight_pos d _) _
  have k : ¬ fitted hn s U := fun e => h (a.within e)
  rw [pairPush,indicator_of_notMem (show Haar.fix hn U ∉ Atlas.chart d N from h),
    a.extend_away _ k,inner_zero_left]

include r in
theorem Room.overlap_eq :
    Well.overlap hn hm γ (flatWave hn d s p) = ⟪a.seed.val,v.val⟫_ℂ := by
  have b := a.reverse_local r
  have m : Measurable ((γ).amplitude • flatWave hn d s p) :=
    ((γ).continuous.smul b.smooth.continuous).measurable
  have k : ∀ y, y ∉ Atlas.domain d N → ((γ).amplitude • flatWave hn d s p) y = 0 := by
    intro y hy
    rw [Pi.smul_apply',b.away _ (lt_of_not_ge fun t => hy (a.local_domain t)),smul_zero]
  change (∫ y, ((γ).amplitude • flatWave hn d s p) y) = _
  rw [← pairPush_integral hn a.fixed.box m k,r.eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_value (a.extend (a.dressed a.packet)),wave_value p] with U h₁ h₂
  rw [a.pair_point r]
  exact congrArg₂ (inner ℂ) h₁.symm h₂.symm

end KSVacuum.Physical.Slice
