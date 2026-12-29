import KSVacuum.EllipticPeriodicFormLocal

/-!
# Integration over a union of selected half-open rectangular cells
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (W : Finset (Plane m l))
include h q

omit [NeZero m] [NeZero l] in
theorem inner_group (u v : Nodes L) :
    ∑ x ∈ W, restrictedPair (tile g f N M L x) u v =
      restrictedPair (zone g f N M L W) u v := by
  simp only [restricted_sum,zone]
  rw [sum_image (pick_inj h q g f m l).injOn,
    ← sum_fiberwise_of_maps_to (s := part g f N M W) (g := inCell g f m l) (t := W)
      (fun z hz => (mem_filter.mp hz).2)]
  refine sum_congr rfl fun x hx => ?_
  have b : (part g f N M W).filter (fun z => inCell g f m l z = x) = region g f N M x := by
    ext z
    simp [part,region]
    exact fun e => e.symm ▸ hx
  rw [b,tile,sum_image (near_inj h q g f x).injOn]
  exact sum_congr rfl fun z hz => by
    rw [pick,show inCell g f m l z = x from (mem_filter.mp hz).2]

omit [NeZero m] [NeZero l] in
theorem pair_group (c : ℝ) (A B C D : Slice L) :
    ∑ x ∈ W, cellPair k c (tile g f N M L x) A B C D =
      cellPair k c (zone g f N M L W) A B C D := by
  simp only [cellPair,← mul_sum]
  rw [← intervalIntegral.integral_finsetSum (f := fun x t =>
    Elliptic.cellDensity k c t (tile g f N M L x) A B C D)
    (fun _ _ => (cellDensity_continuous ..).intervalIntegrable _ _)]
  simp only [Elliptic.cellDensity,sum_add_distrib,← mul_sum,inner_group h q]

omit [NeZero m] [NeZero l] in
theorem energy_group (c : ℝ) (A B : Slice L) :
    ∑ x ∈ W, cellEnergy k c (tile g f N M L x) A B =
      cellEnergy k c (zone g f N M L W) A B := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← cellPair_self,pair_group h q]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
