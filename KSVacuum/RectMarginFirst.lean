import KSVacuum.RectMarginConclusion

/-!
# The first rectangular step from the microscopic identity stencil
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k n m l N M T X Y r b : ℕ}
  (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

def patternOf (a : Partition k N n) : Pattern k where
  large := a.large
  p := a.axis.t
  step i := by
    have h := (a.axis.span i).1
    have s := a.short i
    omega

omit [NeZero n] [NeZero N] in
theorem pattern_period (a : Partition k N n) (i : ℤ) :
    (patternOf a).p (i+1*n) = (patternOf a).p i + N := by
  simpa only [patternOf,one_mul] using a.periodic.knot i

omit [NeZero n] [NeZero N] in
theorem first_coupling (a : Partition k N n) (h : Ordinary a) :
    Cascade ((patternOf a).axis one_pos) identityAxis a.axis where
  nested i := by simp [Pattern.axis,patternOf,identityAxis]
  units := rfl
  draws := by
    refine ⟨(Equiv.prodComm _ _).trans (Uneven.join 1 k),?_⟩
    intro j x y
    have q : shift y = 0 := by unfold shift; omega
    change (patternOf a).spot 1 j (Uneven.join 1 k (y,x)) = a.axis.pos j x
    rw [Pattern.spot_join,q,h]
    simp [patternOf]

def firstTile (n L : ℕ) [NeZero L] (e : n ≤ L) : Tiling identityAxis n L L :=
  ⟨L,inferInstance,(identity_regular L).toRepeats,identity_mass L,dvd_refl _,e⟩

variable (h : Ordinary P.east) (d : Ordinary P.north)
  (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k)
include h d s sz hc sf r₀ small in
omit [NeZero l] [NeZero T] in
theorem first_successor : P.Successor identityAxis identityAxis N M c B β := by
  refine ⟨h,d,s,sz,PeriodicGrid.unit_family hc sf r₀ small,?_,?_⟩
  · exact ⟨_,_,_,PeriodicGrid.pattern_family hc sf r₀ small _ _ one_pos
      (pattern_period P.east) (pattern_period P.north),first_coupling P.east h,
      first_coupling P.north d⟩
  exact ⟨N*M,N*M,inferInstance,inferInstance,dvd_mul_right _ _,dvd_mul_left _ _,
    ⟨firstTile _ _ (Nat.le_mul_of_pos_right _ (NeZero.pos _))⟩,
    ⟨firstTile _ _ (Nat.le_mul_of_pos_left _ (NeZero.pos _))⟩⟩

end KSVacuum.Haar.Forest.Rect.Mesh
