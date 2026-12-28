import KSVacuum.EllipticCell

/-!
# Summing the positive assignments over actual half-open cells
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
variable {m : ℕ} [NeZero m] (g f : AxisMap k)

theorem cut_univ (v : Nodes N) : cut univ v = v := by
  ext z
  simp [cut_at]

theorem restricted_sum (Z : Finset (Site N)) (u v : Nodes N) :
    restrictedPair Z u v = ∑ x ∈ Z, ⟪u x,v x⟫_ℂ := by
  rw [restrictedPair,PiLp.inner_apply,← sum_filter_of_ne (p := fun x => x ∈ Z)]
  · simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun x h => ?_
    simp [cut_at,h]
  intro x _ h
  by_contra p
  exact h (by simp [cut_at,p])

theorem restricted_partition (u v : Nodes N) :
    ∑ x : Site m, restrictedPair (cellSites g f N x) u v = ⟪u,v⟫_ℂ := by
  simp only [restricted_sum,cellSites,PiLp.inner_apply]
  exact sum_fiberwise univ (cellRoot g f m) _

theorem power_partition (c t : ℝ) (Q' U' Q U : Slice N) :
    ∑ x : Site m, cellDensity k c t (cellSites g f N x) Q' U' Q U = density k c t Q' U' Q U := by
  simp only [cellDensity,sum_add_distrib,← mul_sum,restricted_partition,density,pair2,speed]

theorem cell_partition (c : ℝ) (Q' U' Q U : Slice N) :
    ∑ x : Site m, cellPair k c (cellSites g f N x) Q' U' Q U = slabPair k c Q' U' Q U := by
  simp only [cellPair,slabPair,← mul_sum]
  rw [← intervalIntegral.integral_finsetSum (f := fun x t => cellDensity k c t
    (cellSites g f N x) Q' U' Q U) (fun _ _ => (cellDensity_continuous ..).intervalIntegrable _ _)]
  simp only [power_partition]

theorem cell_full (k : ℕ) (c : ℝ) (Q' U' Q U : Slice N) :
    cellPair k c univ Q' U' Q U = slabPair k c Q' U' Q U := by
  simp only [cellPair,cellDensity,restrictedPair,cut_univ,slabPair,density,pair2,speed]

theorem energy_partition (c : ℝ) (Q U : Slice N) :
    ∑ x : Site m, cellEnergy k c (cellSites g f N x) Q U = cellEnergy k c univ Q U := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← cellPair_self,cell_partition,cell_full]

variable {T : ℕ} [NeZero T]

def energy (k : ℕ) (c : ℝ) (S : Fin T → Slice N) :=
  ∑ d, cellEnergy k c univ (S d) (S (d-1))

theorem energy_nonneg (hc : 0 < c) (k : ℕ) (S : Fin T → Slice N) : 0 ≤ energy k c S :=
  sum_nonneg fun _ _ => cellEnergy_nonneg hc _ _ _ _

theorem ring_self (k : ℕ) (c : ℝ) (S : Fin T → Slice N) :
    ringPair k c S S = (energy k c S:ℂ) := by
  rw [energy,Complex.ofReal_sum]
  simp only [← cellPair_self,cell_full,ringPair]

theorem energy_cells (c : ℝ) (S : Fin T → Slice N) :
    ∑ d, ∑ x : Site m, cellEnergy k c (cellSites g f N x) (S d) (S (d-1)) = energy k c S := by
  simp only [energy_partition,energy]

end KSVacuum.Uneven.Slab.Elliptic
