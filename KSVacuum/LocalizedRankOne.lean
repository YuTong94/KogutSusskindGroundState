import KSVacuum.ReverseSlice

/-!
# Lower bound with a single rank-one correction on polynomial states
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


set_option maxHeartbeats 180000

theorem combine_local {u M t w n p q Q c : ℝ}
    (b : u ≤ M) (d : 1 ≤ M) (h : 0 < t) (k : t ≤ 1/100000)
    (z : 0 ≤ w) (a : w ≤ n) (y : 0 ≤ c)
    (l : u*w ≤ q+c) (g : |p-q| ≤ 6*t*(q+w))
    (r : p+M*(n-w) ≤ (1+t)*Q + 4*t*n) :
    (u-100*t*M)*n ≤ Q+c := by
  have j : 0 ≤ n := z.trans a
  have m : 0 < M := zero_lt_one.trans_le d
  have e : 0 ≤ 1-6*t := by linarith only [k]
  have f : u*w - 12*t*M*w ≤ p+c := by
    linarith only [mul_le_mul_of_nonneg_left l e,(abs_le.mp g).1,
      mul_nonneg h.le y,mul_le_mul_of_nonneg_right b (mul_nonneg h.le z),
      mul_le_mul_of_nonneg_right d (mul_nonneg h.le z)]
  have s : u*n-16*t*M*n ≤ (1+t)*(Q+c) := by
    linarith only [f,r,mul_le_mul_of_nonneg_left a (mul_nonneg h.le m.le),
      mul_le_mul_of_nonneg_right b (sub_nonneg.mpr a),mul_nonneg h.le y,
      mul_le_mul_of_nonneg_right d (mul_nonneg h.le j)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+t)
  linarith only [s,mul_le_mul_of_nonneg_right b (mul_nonneg h.le j),
    mul_nonneg (sq_nonneg t) (mul_nonneg m.le j),mul_nonneg h.le (mul_nonneg m.le j)]

include r in
theorem Room.polynomial_bound :
    (E₀ + 18/25 - 100*δ*M₀) * ‖v‖^2 ≤
      form hn hm .physical (s^4) 1 v + 18/25 * ‖⟪a.seed.val,v.val⟫_ℂ‖^2 := by
  have b := a.reverse_local r
  have g := Well.oscillator_gap hn hm γ a.width_pos b.smooth b.compact
  rw [← a.lift_norm b,a.overlap_eq r] at g
  have e : E₀ + 18/25 ≤ M₀ := by
    linarith only [Room.height_bound (hn := hn) (hm := hm)]
  exact combine_local e a.estimates.size a.t_pos a.t_small (sq_nonneg _)
    (a.reverse_norm r) (by positivity) g (a.lift_form b) (a.reverse_energy r)

end KSVacuum.Physical.Slice
