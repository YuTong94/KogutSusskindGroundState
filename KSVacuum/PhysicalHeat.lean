import KSVacuum.HeatRectangles
import KSVacuum.HeatSign

/-!
# Positive heat kernels of equation (1)

These act on the full real Haar L² space and include the sector
projection. The shift parameter can restore the ground energy.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

open Real

def heatExpansion (ht : 0 < t) (a : ℝ) : Transfer.Expansion (law N) where
  b := p.basisReal
  orth := p.basis_orth
  a i := exp (-t*(p.level i-a))
  pos _ := (exp_pos _).le
  sum := by
    have e (i : ℕ) : exp (-t*(p.level i-a)) = exp (t*a)*exp (-t*p.level i) := by
      rw [← exp_add]; congr 1; ring
    simp_rw [e]
    exact (p.heat t ht).mul_left _

theorem heat_pair (ht : 0 < t) (a : ℝ) (f g : RealSpace N) :
    ⟪(p.heatExpansion ht a).op f,g⟫_ℝ =
      exp (t*a)*p.diagonalTest (fun i => exp (-t*p.level i)) f g := by
  rw [diagonalTest,← tsum_mul_left,← ((p.heatExpansion ht a).pairing f g).tsum_eq]
  apply tsum_congr
  intro i
  change exp (-t*(p.level i-a))*p.correlation f g i = _
  rw [← mul_assoc,← exp_add]
  congr 2
  ring

theorem heat_positive (ht : 0 < t) (a : ℝ) : (p.heatExpansion ht a).Positive := by
  intro f g hf hg
  rw [p.heat_pair]
  exact mul_nonneg (exp_pos _).le (p.heat_nonneg ht hf hg)

theorem heat_rows_positive (ht : 0 < t) (a : ℝ) :
    ∀ᵐ U ∂law N, 0 ≤ (p.heatExpansion ht a).row U :=
  (p.heatExpansion ht a).row_pos (p.heat_positive ht a)

theorem heat_contraction (ht : 0 < t) {a : ℝ} (ha : a ≤ p.level 0) :
    ‖(p.heatExpansion ht a).op‖ ≤ 1 := by
  apply Expansion.contraction
  intro i
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
    (sub_nonneg.mpr (ha.trans (p.ordered (Nat.zero_le i)))))

theorem heat_add (ht : 0 < t) (hs : 0 < s) (a : ℝ) :
    (p.heatExpansion ht a).op.comp (p.heatExpansion hs a).op =
      (p.heatExpansion (add_pos ht hs) a).op := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.comp_apply,← ((p.heatExpansion ht a).pairing _ g).tsum_eq,
    ← ((p.heatExpansion (add_pos ht hs) a).pairing _ g).tsum_eq]
  apply tsum_congr
  intro i
  change exp (-t*(p.level i-a)) *
    (⟪(p.heatExpansion hs a).b i,(p.heatExpansion hs a).op f⟫_ℝ * ⟪p.basisReal i,g⟫_ℝ) = _
  rw [Expansion.coefficient]
  change exp _ * (exp (-s*(p.level i-a))*⟪p.basisReal i,f⟫_ℝ*⟪p.basisReal i,g⟫_ℝ) =
    exp (-(t+s)*(p.level i-a)) * _
  rw [← mul_assoc,← mul_assoc,← exp_add,neg_add,add_mul]
  exact mul_assoc _ _ _

theorem heat_mass (ht : 0 < t) (a : ℝ) :
    ‖(p.heatExpansion ht a).row‖^2 = exp (2*t*a) * p.spectrum.Z (2*t) := by
  rw [← (p.heatExpansion ht a).row_weight.tsum_eq,HeatSpectrum.Z,← tsum_mul_left]
  apply tsum_congr
  intro i
  change exp (-t*(p.level i-a)) ^2 = exp _ * exp (_*p.level i)
  rw [sq,← exp_add,← exp_add]
  congr 1
  ring

theorem shifted_mass (ht : 0 < t) :
    ‖(p.heatExpansion ht (p.level 0)).row‖^2 = p.spectrum.Q (2*t) := by
  rw [p.heat_mass,HeatSpectrum.Q_eq]
  rfl

end Problem
end KSVacuum.Physical
