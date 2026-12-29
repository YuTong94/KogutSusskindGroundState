import KSVacuum.EllipticPeriodicMinimum

/-!
# Actual timed face values of a rectangular minimizer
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
variable {r o : ℕ} [NeZero o] {i₀ : Fin 3} (J : Readback r L o)

theorem Solves.link {F : Coeff} (v : Solves g f F A) (hc : 0 < c) (d : Fin T) (p : i₀ ≠ 2)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    J.link i₀ ((A.path d).reduce.X t) =
      J.link i₀ (path k c t (track h q k c Y d) (track h q k c Y (d-1))) :=
  congrArg (J.edge i₀) ((A.path d).reduce.equal_path hc
    (action_equal hc _ (v.equality hc) d) i₀ p ht)

theorem Solves.space_eq {F : Coeff} (v : Solves g f F A) (hc : 0 < c)
    (s : Level k r R) (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (A.path d).spatialFace J t =
      J.spatialFace k c t (track h q k c Y d) (track h q k c Y (d-1)) := by
  rw [← (A.path d).reduce_spatial J s,Trial.spatialFace,
    v.link J hc d (by decide : (1:Fin 3) ≠ 2) ht,v.link J hc d (by decide : (0:Fin 3) ≠ 2) ht]
  exact rfl

theorem Solves.time_eq {F : Coeff} (v : Solves g f F A) (hc : 0 < c)
    (s : Level k r R) (d : Fin T) (p : i₀ ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    (A.path d).temporalFace J R t i₀ =
      J.temporalFace k c R t i₀ (track h q k c Y d) (track h q k c Y (d-1)) := by
  rw [← (A.path d).reduce_temporal J s p ht hr,Trial.temporalFace,
    v.link J hc d p ⟨add_nonneg ht s.radius.le,hr⟩,v.link J hc d p ⟨ht,by linarith [s.radius]⟩]
  exact rfl

theorem Least.space (v : Least g f m l a A) (hc : 0 < c) (w : Energy.Minimizes g f m l c a X)
    (s : Level k r R) (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (A.path d).spatialFace J t =
      J.spatialFace k c t (track h q k c X d) (track h q k c X (d-1)) := by
  rw [v.space_eq J hc s d ht]
  exact (v.compare hc w).2.spatial J s d ht

theorem Least.time (v : Least g f m l a A) (hc : 0 < c) (w : Energy.Minimizes g f m l c a X)
    (s : Level k r R) (d : Fin T) (p : i₀ ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    (A.path d).temporalFace J R t i₀ =
      J.temporalFace k c R t i₀ (track h q k c X d) (track h q k c X (d-1)) := by
  rw [v.time_eq J hc s d p ht hr]
  exact (v.compare hc w).2.temporal J s d p ht hr

theorem Least.cell (v : Least g f m l a A) (hc : 0 < c) (w : Energy.Minimizes g f m l c a X)
    (Z : Finset (Site L)) (d : Fin T) :
    (A.path d).localValue Z = cellEnergy k c Z (track h q k c X d) (track h q k c X (d-1)) := by
  rw [← (A.path d).reduce_local,(A.path d).reduce.local_equal hc (action_equal hc _ (v.equality hc) d)]
  exact (v.compare hc w).2.local_energy _ d

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
