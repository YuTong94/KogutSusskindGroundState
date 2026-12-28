import KSVacuum.HopfMultiplier
import KSVacuum.PotentialVariation

/-!
# The prescribed cube mesh and the power saving for the two-ramp schedule
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Finset
open scoped InnerProductSpace ComplexConjugate
variable {M n N : ℕ} [NeZero M]
open Physical.Poly
attribute [local instance] Physical.complete
variable {hn : 0 < N} {r : ℝ}
open Physical.Ramp Simulation
variable {S m : ℕ} {X x u : ℝ}

def divisions (S : ℕ) := S^4800
def scale (S : ℕ) := 1/(S:ℝ)^2400

instance [NeZero S] : NeZero (divisions S) := ⟨pow_ne_zero _ (NeZero.ne _)⟩

theorem resolution (S : ℕ) : Fintype.card (Label (divisions S)) = S^14400 := by
  rw [grid_size,divisions,← pow_mul]

theorem scale_sq (S : ℕ) : scale S ^ 2 = 1/((divisions S:ℕ):ℝ) := by
  rw [scale,divisions,Nat.cast_pow,div_pow,one_pow,← pow_mul]

theorem defect_power (hS : 2 ≤ S) :
    defect (twiceSpin S) (scale S) ≤ 7290/(S:ℝ)^1456 := by
  have l : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have p := zero_lt_one.trans_le l
  have k : (twiceSpin S:ℝ)+1 ≤ 3*(S:ℝ)^236 := by
    unfold twiceSpin
    push_cast
    linarith only [one_le_pow₀ (n := 236) l]
  unfold defect scale
  calc
    _ ≤ 90*(3*(S:ℝ)^236)^4*(1/(S:ℝ)^2400) := by gcongr
    _ = _ := by field_simp; ring

set_option maxRecDepth 24000 in
theorem mesh (hS : 2 ≤ S) : Mesh (divisions S) (twiceSpin S) (scale S) := by
  have l : 2 ≤ (S:ℝ) := by exact_mod_cast hS
  have t : 1 ≤ (S:ℝ) := by linarith only [l]
  have p := zero_lt_one.trans_le t
  refine ⟨by unfold scale; positivity,?_,(scale_sq S).ge,?_⟩
  · exact (div_le_one (by positivity : 0 < (S:ℝ)^2400)).mpr (one_le_pow₀ t)
  have q : 7290 < (S:ℝ)^1456 := by
    calc
      _ < (2:ℝ)^13 := by norm_num
      _ ≤ (S:ℝ)^13 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ t (by decide)
  have w : 7290/(S:ℝ)^1456 < 1 := (div_lt_one (pow_pos p 1456)).mpr q
  have e := defect_power (S := S) hS
  exact e.trans_lt w

theorem edges (N : ℕ) : Fintype.card (Edge N) = 2*N^2 := by
  simp only [Edge,Fintype.card_prod,Sites,Fintype.card_fin,show Fintype.card Axis = 2 by decide]
  ring

def symbolCost (X : ℝ) (S : ℕ) := 9792*D X*(S:ℝ)^134 * scale S

theorem quadrature_rate (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) :
    2*(Fintype.card (Edge N) * (2*defect (twiceSpin S) (scale S)))*potentialLimit X S +
      symbolCost X S ≤ 1409472 * D X/(S:ℝ)^1322 := by
  have l : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have p := zero_lt_one.trans_le l
  have k : 0 ≤ D X := by unfold D; positivity
  have e := defect_nonneg (twiceSpin S) (mesh hS).nonneg
  rw [edges,potentialLimit,symbolCost,scale]
  push_cast
  calc
    _ ≤ 2*(2*(S:ℝ)^2*(2*(7290/(S:ℝ)^1456)))*(24*D X*(S:ℝ)^132) +
        9792*D X*(S:ℝ)^134*(1/(S:ℝ)^2400) := by
      have t := defect_power hS
      unfold scale at t e
      gcongr
    _ = 1399680*D X/(S:ℝ)^1322 + 9792*D X/(S:ℝ)^2266 := by field_simp; ring
    _ ≤ 1399680*D X/(S:ℝ)^1322 + 9792*D X/(S:ℝ)^1322 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ l (by decide)))
    _ = _ := by ring

theorem rate_tolerance (hX : 0 < X) (hS : 2 ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4) :
    1409472 * D X/(S:ℝ)^1322 ≤ nodeTolerance S := by
  have l : 2 ≤ (S:ℝ) := by exact_mod_cast hS
  have p : 1 ≤ (S:ℝ) := by linarith
  have e := zero_lt_one.trans_le p
  have d : 0 ≤ D X := by unfold D; positivity
  have b : 1409472 * D X ≤ (S:ℝ)^282 := by
    calc
      _ ≤ (2:ℝ)^6*(34816*D X) := by linarith only [d]
      _ ≤ (S:ℝ)^6 * (S:ℝ)^4 := mul_le_mul (by gcongr) hc (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ p (by decide)
  rw [nodeTolerance,div_le_div_iff₀ (pow_pos e _) (pow_pos e _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (pow_pos e _).le).trans_eq (by rw [← pow_add])

theorem grid_tolerance (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (hc : 34816*D X ≤ (S:ℝ)^4) :
    2*(Fintype.card (Edge N) * (2*defect (twiceSpin S) (scale S)))*potentialLimit X S +
      symbolCost X S ≤ nodeTolerance S :=
  (quadrature_rate hX hS hN).trans (rate_tolerance hX hS hc)

end KSVacuum.Quadrature.Hopf
