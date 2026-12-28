import KSVacuum.PhysicalHeat

/-!
# The two-plane normalization and eigenmodes of the actual slab
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

open Real Set

def shiftedHeat (ht : 0 < t) :=
  p.heatExpansion (div_pos ht p.hx) (p.level 0)

/-- A restriction of the slab to any retained set of histories may be
represented by a dominated nonnegative row. -/
structure Retained (ht : 0 < t) where
  row : Config N → RealSpace N
  square : MemLp row 2 (law N)
  pos : ∀ᵐ U ∂law N, 0 ≤ row U
  sub : ∀ᵐ U ∂law N, row U ≤ (p.shiftedHeat ht).row U

def allRows (ht : 0 < t) : p.Retained ht where
  row := (p.shiftedHeat ht).row
  square := Lp.memLp _
  pos := p.heat_rows_positive _ _
  sub := Eventually.of_forall fun _ => le_rfl

namespace Retained
variable {p} {ht : 0 < t} (e : p.Retained ht)

def rows : Rows (law N) :=
  (p.shiftedHeat ht).rows e.row e.square e.pos e.sub

theorem slab : Slab e.rows p.spectrum p.x t := by
  refine ⟨p.heat_contraction _ le_rfl,p.basisReal 0,p.basisReal 1,p.basis_orth.norm_eq_one _,
    p.basis_orth.norm_eq_one _,p.basis_orth.inner_eq_zero zero_ne_one,?_,?_⟩
  · apply ((p.shiftedHeat ht).eigen 0).trans
    change exp (_*(p.level 0-p.level 0)) • p.basisReal 0 = _
    rw [sub_self,mul_zero,exp_zero,one_smul]
  · apply ((p.shiftedHeat ht).eigen 1).trans
    change exp (-(t/p.x)*p.spectrum.gap) • p.basisReal 1 = _
    rw [neg_div',div_mul_eq_mul_div,mul_div_assoc]

theorem total : e.rows.joint univ univ = p.spectrum.Q (2*t/p.x) := by
  simp only [Rows.joint,rows,Expansion.rows,setIntegral_univ]
  rw [Expansion.mass_row,shiftedHeat,p.shifted_mass,mul_div_assoc]

theorem full : e.rows.joint univ univ / p.spectrum.Q (2*t/p.x) = 1 := by
  have hx := p.hx
  rw [e.total]
  exact div_self (zero_lt_one.trans_le (p.spectrum.Q_ge_one (by positivity))).ne'

end Retained
end Problem
end KSVacuum.Physical
