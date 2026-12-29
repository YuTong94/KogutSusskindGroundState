import KSVacuum.RegularUpperCompactCosts
import KSVacuum.RegularUpperCompactInitial
import KSVacuum.RegularUpperCompactFaces

/-!
# A uniform absolute price for the terminal weight on any path
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace FixedStop

variable [NeZero N] {B β α A ρ ρ' τ D H S : ℝ}
  {U : GridLevel N N c B β} {G : Entries}

theorem Initial.shrink (h : Initial U z τ D ρ H S G) (p : ρ' ≤ ρ) :
    Initial U z τ D ρ' H S G := by
  have f : threshold ρ' z ≤ threshold ρ z :=
    mul_le_mul_of_nonneg_right p (rpow_nonneg h.pos.le _)
  refine ⟨h.pos,h.bound,h.nonneg,h.invariant,h.admissible,fun x e => h.expansion x ?_⟩
  exact ⟨e.1.trans f,fun i j k => (e.2 i j k).trans f⟩

def raw (m : ℕ) (hm : 0 < m) (y U α A B β ρ H : ℝ) :=
  upperPrice α A (rateOf β) (matrixPrice B β) * maxSites m y U / foot m y +
    4 * (H + windowCharge (standardWindows m hm) α A B β ρ) * maxSites m y U

theorem raw_bound (a : FixedStop m N x y) {R : ℝ} (h : 0 < y) (e : y ≤ 1)
    (w : U.sites * a.b^3 ≤ R^3) (d : U.TraceData)
    (p : 0 < α) (g : Series.Admissible G α A) (ρ : ℝ) (j : 0 ≤ H) (V : U.Links) :
    |U.energy G a.b V| +
        4 * (H + windowCharge (standardWindows m a.m_pos) α A B β ρ) * U.sites * a.b^4 ≤
      raw m a.m_pos y R α A B β ρ H := by
  have v := a.sites h U.sites_nonneg w
  have b := a.cut.le.trans e
  have r := upperPrice_nonneg α A (rateOf β) (matrixPrice B β)
  have q : 0 ≤ 4 * (H + windowCharge (standardWindows m a.m_pos) α A B β ρ) :=
    mul_nonneg (by norm_num) (add_nonneg j windowCharge_nonneg)
  rw [raw]
  apply add_le_add
  · exact (action_upper p a.cut.pos b g d.positive d.assignment V).trans
      (div_le_div₀ (mul_nonneg r (U.sites_nonneg.trans v)) (mul_le_mul_of_nonneg_left v r)
        (foot_pos a.m_pos h) a.above_foot)
  exact (mul_le_of_le_one_right (mul_nonneg q U.sites_nonneg)
    (pow_le_one₀ a.cut.pos.le b)).trans (mul_le_mul_of_nonneg_left v q)

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
