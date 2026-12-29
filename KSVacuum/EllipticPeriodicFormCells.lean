import KSVacuum.EllipticPeriodicFormRepresentatives

/-!
# A half-open rectangular cell on a common square with no repeated sites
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

open Hessian

def region (g f : AxisMap k) (N M : ℕ) [NeZero N] [NeZero M] (x : Plane m l) :=
  univ.filter fun z : Plane N M => inCell g f m l z = x

def tile (g f : AxisMap k) (N M L : ℕ) [NeZero N] [NeZero M] (x : Plane m l) :=
  (region g f N M x).image (near g f L x)

theorem tile_near (w : g.Regular m N) (v : f.Regular l M) (x : Plane m l) :
    tile g f N M L x ⊆ box k 4 (root g f L x) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  rw [mem_box,Grid.flip]
  refine (near_dist _ _ _ _).trans ?_
  rw [← (mem_filter.mp hu).2]
  exact (inCell_dist w.toRepeats v.toRepeats u).trans (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])

omit [NeZero L] in
theorem tile_partition (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (m l : ℕ)
    [NeZero m] [NeZero l] (F : Site L → ℂ) :
    ∑ x : Plane m l, ∑ z ∈ tile g f N M L x, F z =
      ∑ u : Plane N M, F (near g f L (inCell g f m l u) u) := by
  rw [← sum_fiberwise univ (inCell g f m l)
    (fun u : Plane N M => F (near g f L (inCell g f m l u) u))]
  refine sum_congr rfl fun x _ => ?_
  rw [tile,sum_image (near_inj h q _ _ _).injOn]
  exact sum_congr rfl fun u hu => by rw [show inCell g f m l u = x from (mem_filter.mp hu).2]

theorem sum_projection (h : N ∣ L) (q : M ∣ L) (F : Plane N M → ℂ) :
    ∑ z : Site L, F (projection h q z) = ((copies h q).card:ℂ) * ∑ u, F u := by
  have a := sum_copies h q (fun v : Rect 1 N M => F v.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun v : Rect 1 N M => F v.2)] at a
  change (∑ _ : ZMod 1, ∑ z, F (projection h q z)) =
    ((copies h q).card:ℂ) * (∑ _ : ZMod 1, ∑ u, F u) at a
  simpa only [sum_const,card_univ,ZMod.card,one_smul] using a

theorem sum_tile (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (m l : ℕ)
    [NeZero m] [NeZero l] (F : Site L → ℂ) (v : ∀ z y, y ∈ copies h q → F (z+y) = F z) :
    ∑ z, F z = ((copies h q).card:ℂ) * ∑ x : Plane m l, ∑ z ∈ tile g f N M L x, F z := by
  rw [tile_partition h q,← sum_projection h q (fun u => F (near g f L (inCell g f m l u) u))]
  refine sum_congr rfl fun z _ => ?_
  let u := projection h q z
  let y := near g f L (inCell g f m l u) u
  have b : y-z ∈ copies h q := (mem_copies h q _).mpr (by rw [map_sub,project_near,sub_self])
  have e := v z _ b
  rw [add_sub_cancel] at e
  exact e.symm

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
