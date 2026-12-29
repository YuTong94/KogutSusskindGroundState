import KSVacuum.EllipticSplitChains

/-!
# Each child of an optimal chain is a genuine minimizing slab
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {p : ℕ} {Z : Finset (Site N)}

namespace SplitTime
variable (w : Level k r (p:ℝ)⁻¹)

namespace TimedPieces
variable (A : TimedPieces r c N)

def straight : TimedPieces r c N where
  plane := A.plane
  path j := (TimeProfile.flat _).lift (interpolant r c (A.plane j) (A.plane (j+1)))

theorem straight_joins (h : A.Joins p Q U) : A.straight.Joins p Q U :=
  ⟨h.first,h.last,h.total⟩

theorem straight_value (j : ℕ) :
    (A.straight.path j).value = cellEnergy r c univ (A.plane j) (A.plane (j+1)) := by
  simp only [straight,TimeProfile.value,Trial.interp_value]

theorem child_value (hc : 0 < c) (h : A.Minimal p Q U) {j : ℕ} (hj : j < p) :
    (A.path j).value = cellEnergy r c univ (A.plane j) (A.plane (j+1)) := by
  have b (j : ℕ) (_ : j ∈ range p) : (A.straight.path j).value ≤ (A.path j).value := by
    rw [A.straight_value,← Timed.reduce_value]
    exact Trial.lower _ hc
  have q : A.straight.value p = A.value p :=
    le_antisymm (sum_le_sum b) (h.2 A.straight (A.straight_joins h.1))
  exact (((sum_eq_sum_iff_of_le b).mp q j (mem_range.mpr hj)).symm.trans (A.straight_value j))

theorem child_local (hc : 0 < c) (h : A.Minimal p Q U) {j : ℕ} (hj : j < p) (Z : Finset (Site N)) :
    (A.path j).localValue Z = cellEnergy r c Z (A.plane j) (A.plane (j+1)) := by
  rw [← Timed.reduce_local]
  exact Trial.local_equal _ hc ((A.path j).reduce_value.trans (A.child_value hc h hj)) Z

theorem child_group (hc : 0 < c) (h : A.Minimal p Q U) {m : ℕ} [NeZero m]
    (g f : AxisMap r) (S : Finset (Site m)) :
    ∑ j ∈ range p, ∑ x ∈ S, (A.path j).localValue (cellSites g f N x) =
      A.localValue p (cellUnion g f N S) := by
  apply sum_congr rfl
  intro j hj
  simp only [A.child_local hc h (mem_range.mp hj),energy_group]

end TimedPieces

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
