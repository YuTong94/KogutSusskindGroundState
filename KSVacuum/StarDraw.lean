import KSVacuum.TentCDF
import KSVacuum.SixLinks

/-!
# Crossing probabilities for an outgoing star
-/

noncomputable section
open MeasureTheory Finset LinearMap
namespace KSVacuum.QuotientVolume.Star
open Uneven
variable {n : ℕ}

def Z (a : Draw n) : ℝ := if shift a = 0 then 1 else 0
def P (a : Draw n) : ℝ := if 0 < shift a then 1 else 0
def M (a : Draw n) : ℝ := if shift a < 0 then 1 else 0

theorem z_avg (hn : 0 < n) : avg (@Z n) = (n:ℝ)⁻¹ := by
  have z : (n:ℝ) ≠ 0 := by positivity
  unfold Z
  rw [draw_avg,draw_count]
  simp only [Int.natAbs_zero,Nat.sub_zero]
  field_simp

theorem m_avg (hn : 0 < n) : avg (@M n) = (1-(n:ℝ)⁻¹)/2 := by
  let : Nonempty (Draw n) := ⟨⟨0,hn⟩,⟨0,hn⟩⟩
  have a : avg (fun x : Draw n => M x + M x.swap + Z x) = 1 := by
    have w (x : Draw n) : M x + M x.swap + Z x = 1 := by
      rw [show M x.swap = P x by simp [M,P,shift]]
      rcases lt_trichotomy (shift x) 0 with h|h|h
      · simp [M,Z,P,h,not_lt.mpr h.le,h.ne]
      · simp [M,Z,P,h]
      simp [M,Z,P,h,not_lt.mpr h.le,h.ne']
    simp_rw [w,avg_const]
  rw [avg_add,avg_add,avg_reverse,z_avg hn] at a
  linarith

theorem p_avg (hn : 0 < n) : avg (@P n) = (1-(n:ℝ)⁻¹)/2 := by
  have e : (@P n) = fun x => M x.swap := by
    funext x
    simp [M,P,shift]
  rw [e,avg_reverse,m_avg hn]

theorem joint (f g : Draw n → ℝ) :
    avg (fun z : Sample n => f z.1 * g z.2) = avg f * avg g := by
  simp only [avg,smul_eq_mul,Sample,Fintype.sum_prod_type,← mul_sum,← sum_mul,
    Fintype.card_prod,Nat.cast_mul,mul_inv]
  ring

def turn (a b : ℝ) (z : Draw n) := a*P z + b*M z
def across (a b : ℝ) (z : Draw n) := a*(M z+Z z)-b*M z

theorem avg_turn (hn : 0 < n) (a b : ℝ) :
    avg (turn (n:=n) a b) = (1-(n:ℝ)⁻¹)/2*(a+b) := by
  unfold turn
  rw [avg_add,avg_scale,avg_scale,p_avg hn,m_avg hn]
  ring

theorem avg_across (hn : 0 < n) (a b : ℝ) :
    avg (across (n:=n) a b) * (n:ℝ)⁻¹ = pair (n:ℝ)⁻¹ a b := by
  unfold across
  rw [avg_sub,avg_scale,avg_scale,avg_add,z_avg hn,m_avg hn]
  unfold pair
  ring

end KSVacuum.QuotientVolume.Star
