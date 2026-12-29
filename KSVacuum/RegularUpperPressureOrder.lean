import KSVacuum.RegularUpperPressureAxes

/-!
# Monotone pressure in all three periods
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
namespace MicroSlice
variable {a c : ℝ} {N M T N' M' T' : ℕ}
variable [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']

def Decreasing (a c : ℝ) :=
  ∀ {N M T N' M' T' : ℕ} [NeZero N] [NeZero M] [NeZero T]
    [NeZero N'] [NeZero M'] [NeZero T'], N ≤ N' → M ≤ M' → T ≤ T' →
    pressure N' M' T' a c ≤ pressure N M T a c

variable (d : PlaneTransfers a c) (p : 0 < a) (q : 0 < c) (s : 36*(a*c) ≤ 1)
include d p q s

theorem PlaneTransfers.east_pressure (M T : ℕ) [NeZero M] [NeZero T] (h : N ≤ N') :
    pressure N' M T a c ≤ pressure N M T a c := by
  let D := a * (M*a) * (T*(c*a))
  have e (X : ℕ) : (X*a)*(M*a)*(T*(c*a)) = X*D := by unfold D; ring
  rw [pressure,pressure,e,e]
  conv_lhs => rw [← div_div]
  conv_rhs => rw [← div_div]
  exact div_le_div_of_nonneg_right
    (root_log (Z_positive N M T p q s) (Z_positive N' M T p q s) (d.east_anti M T h))
    (show 0 ≤ D by unfold D; positivity)

theorem PlaneTransfers.north_pressure (T N : ℕ) [NeZero T] [NeZero N] (h : M ≤ M') :
    pressure N M' T a c ≤ pressure N M T a c := by
  let D := (N*a) * a * (T*(c*a))
  have e (X : ℕ) : (N*a)*(X*a)*(T*(c*a)) = X*D := by unfold D; ring
  rw [pressure,pressure,e,e]
  conv_lhs => rw [← div_div]
  conv_rhs => rw [← div_div]
  exact div_le_div_of_nonneg_right
    (root_log (Z_positive N M T p q s) (Z_positive N M' T p q s) (d.north_anti T N h))
    (show 0 ≤ D by unfold D; positivity)

theorem PlaneTransfers.time_pressure (N M : ℕ) [NeZero N] [NeZero M] (h : T ≤ T') :
    pressure N M T' a c ≤ pressure N M T a c := by
  let D := (N*a) * (M*a) * (c*a)
  have e (X : ℕ) : (N*a)*(M*a)*(X*(c*a)) = X*D := by unfold D; ring
  rw [pressure,pressure,e,e]
  conv_lhs => rw [← div_div]
  conv_rhs => rw [← div_div]
  exact div_le_div_of_nonneg_right
    (root_log (Z_positive N M T p q s) (Z_positive N M T' p q s) (d.time_anti N M h))
    (show 0 ≤ D by unfold D; positivity)

theorem PlaneTransfers.decreasing : Decreasing a c := by
  intro N M T N' M' T' _ _ _ _ _ _ h e f
  exact (d.time_pressure p q s N' M' f).trans
    ((d.north_pressure p q s T N' e).trans (d.east_pressure p q s M T h))

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
