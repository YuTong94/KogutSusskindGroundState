import KSVacuum.RectMarginFirst

/-!
# Coupling the original irregular words with every later uniform subdivision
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
variable [NeZero b] [NeZero X] [NeZero Y]
  (u v : Pattern r) (hb : 0 < b)
  (e₀ : ∀ i : ℤ, u.p (i+b*N) = u.p i + X)
  (e₁ : ∀ i : ℤ, v.p (i+b*M) = v.p i + Y)

variable (a : Partition k N n) (unif : ∀ j : ℤ, a.axis.t j = j*k)

omit [NeZero n] [NeZero N] [NeZero b] in
include unif in
theorem next_coupling (h : Ordinary a) (hkb : 0 < k*b) :
    Cascade (u.axis hkb) (u.axis hb) a.axis where
  nested i := by simp only [Pattern.axis,unif,Nat.cast_mul]; ring_nf
  units := by ring
  draws := by
    let σ := (Equiv.prodCongr (Equiv.refl (Draw k)) (Uneven.join b r).symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongr (Uneven.join k b) (Equiv.refl _)).trans (Uneven.join (k*b) r)))
    refine ⟨σ,?_⟩
    intro j x y
    obtain ⟨⟨q,z⟩,rfl⟩ := (Uneven.join b r).surjective y
    unfold Ordinary at h
    simp only [σ,Prod.map,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Equiv.symm_apply_apply,
      Equiv.prodAssoc_symm_apply,Pattern.axis,Pattern.spot_join,join_shift,h,unif,Nat.cast_mul]
    ring_nf

omit [NeZero n] [NeZero N] [NeZero b] [NeZero X] in
include e₀ unif in
theorem next_period (i : ℤ) : u.p (i+(↑(k*b):ℤ)*n) = u.p i + X := by
  have t := a.periodic.knot 0
  rw [unif,unif,zero_mul,zero_add,zero_add] at t
  rw [← e₀ i,Nat.cast_mul,← t]
  ring_nf

end KSVacuum.Haar.Forest.Rect.Mesh
