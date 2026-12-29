import KSVacuum.EllipticPeriodicFormCells

/-!
# Both cut electric components and the magnetic component partition the bilinear density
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

variable (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (m l : ℕ) [NeZero m] [NeZero l]
    {u v : Nodes L}

omit [NeZero N] [NeZero M] in
theorem invariant_at (w : Invariant h q u) (z y : Site L) (b : y ∈ copies h q) :
    u (z+y) = u z := by
  have e := congrArg (fun a : Nodes L => a z) (w y b)
  simpa only [gather_at,sum_singleton] using e.symm

theorem partition_inner (b : Invariant h q u) (p : Invariant h q v) :
    ⟪u,v⟫_ℂ = ((copies h q).card:ℂ) *
      ∑ x : Plane m l, restrictedPair (tile g f N M L x) u v := by
  rw [PiLp.inner_apply]
  simp only [restricted_sum]
  exact sum_tile h q g f m l (fun z => ⟪u z,v z⟫_ℂ) fun z y a => by
    rw [invariant_at h q b z y a,invariant_at h q p z y a]

omit [NeZero N] [NeZero M] in
theorem invariant_mag (X : VectorField (Rect T N M) 2) (k : ℕ) (c t : ℝ) (d : Fin T) :
    let S := track h q k c X
    Invariant h q (Elliptic.magnetic k c t (S d) (S (d-1))) :=
  fun z b => (track_related h q X k c z b d).mag (track_related h q X k c z b (d-1)) k c t

omit [NeZero N] [NeZero M] in
theorem invariant_elec (X : VectorField (Rect T N M) 2) (k : ℕ) (c t : ℝ) (d : Fin T) (p : a ≠ 2) :
    let S := track h q k c X
    Invariant h q (slabVelocity k c t a (S d) (S (d-1))) :=
  fun z b => (track_related h q X k c z b d).speed (track_related h q X k c z b (d-1)) k c t p

theorem partition_density (X Y : VectorField (Rect T N M) 2) (c t : ℝ) (d : Fin T) :
    let S := track h q k c X
    let W := track h q k c Y
    Elliptic.cellDensity k c t univ (S d) (S (d-1)) (W d) (W (d-1)) =
      ((copies h q).card:ℂ) * ∑ x : Plane m l,
        Elliptic.cellDensity k c t (tile g f N M L x) (S d) (S (d-1)) (W d) (W (d-1)) := by
  have s (i : Fin 3) (p : i ≠ 2) := partition_inner h q g f m l
    (invariant_elec h q X k c t d p) (invariant_elec h q Y k c t d p)
  have r := partition_inner h q g f m l (invariant_mag h q X k c t d) (invariant_mag h q Y k c t d)
  dsimp only [Elliptic.cellDensity]
  rw [restrictedPair,restrictedPair,restrictedPair]
  simp only [cut_univ,s 0 (by decide),s 1 (by decide),r,sum_add_distrib,← mul_sum]
  ring

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
