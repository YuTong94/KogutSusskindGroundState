import KSVacuum.EllipticCellNorm

/-!
# Exact additivity over any collection of half-open cells
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
variable {m : ℕ} [NeZero m] {g f : AxisMap k} (W : Finset (Site m))

def cellUnion (g f : AxisMap k) (N : ℕ) [NeZero N] (W : Finset (Site m)) :=
  univ.filter fun z : Site N => cellRoot g f m z ∈ W

omit [NeZero m] in
theorem cellUnion_mem (z : Site N) :
    z ∈ cellUnion g f N W ↔ cellRoot g f m z ∈ W := by simp [cellUnion]

omit [NeZero m] in
theorem cellUnion_fiber {x : Site m} (hx : x ∈ W) :
    (cellUnion g f N W).filter (fun z => cellRoot g f m z = x) = cellSites g f N x := by
  ext z
  rw [mem_filter,cellUnion_mem,cell_mem]
  exact and_iff_right_of_imp fun e => e.symm ▸ hx

omit [NeZero m] in
theorem restricted_group (g f : AxisMap k) (u v : Nodes N) :
    ∑ x ∈ W, restrictedPair (cellSites g f N x) u v = restrictedPair (cellUnion g f N W) u v := by
  simp only [restricted_sum]
  rw [← sum_fiberwise_of_maps_to (g := cellRoot g f m) (t := W)
    (fun z h => (cellUnion_mem W z).mp h)]
  exact sum_congr rfl fun _ h => by rw [cellUnion_fiber W h]

omit [NeZero m] in
theorem density_group (g f : AxisMap k) (c t : ℝ) (Q' U' Q U : Slice N) :
    ∑ x ∈ W, cellDensity k c t (cellSites g f N x) Q' U' Q U =
      cellDensity k c t (cellUnion g f N W) Q' U' Q U := by
  simp only [cellDensity,sum_add_distrib,← mul_sum,restricted_group]

omit [NeZero m] in
theorem pair_group (g f : AxisMap k) (c : ℝ) (Q' U' Q U : Slice N) :
    ∑ x ∈ W, cellPair k c (cellSites g f N x) Q' U' Q U =
      cellPair k c (cellUnion g f N W) Q' U' Q U := by
  simp only [cellPair,← mul_sum]
  rw [← intervalIntegral.integral_finsetSum (f := fun x t => cellDensity k c t
    (cellSites g f N x) Q' U' Q U) (fun _ _ => (cellDensity_continuous ..).intervalIntegrable _ _)]
  simp only [density_group]

omit [NeZero m] in
theorem energy_group (g f : AxisMap k) (c : ℝ) (Q U : Slice N) :
    ∑ x ∈ W, cellEnergy k c (cellSites g f N x) Q U =
      cellEnergy k c (cellUnion g f N W) Q U := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← cellPair_self,pair_group]

end KSVacuum.Uneven.Slab.Elliptic
