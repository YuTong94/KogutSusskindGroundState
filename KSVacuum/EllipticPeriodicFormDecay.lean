import KSVacuum.EllipticPeriodicFormCurvature

/-!
# Exponential decay of the column restricted to an actual half-open cell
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

variable (fam : Family g f m l N M c B α) (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
variable (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L)
    (x : Plane m l) (d : Fin T) (U F : Data T m l)

def distanceTo (x : Plane m l) (d : Fin T) (i : Label T m l) :=
  PeriodicGrid.trip (d+i.1) i.2 x

include fam u in
omit [NeZero L] in
theorem distance_bound (i : Label T m l) :
    dropoff h q g f (α/2/2) (d+i.1) i.2 (root g f L x) ≤ exp (-(α/2/2 * distanceTo x d i)) := by
  rw [dropoff,attenuation,cyclic_shift,project_root,neg_mul]
  refine exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (quarter_rate u).pos.le))
  unfold distanceTo PeriodicGrid.trip
  apply add_le_add_left
  rw [le_div_iff₀ (show (0:ℝ) < k by exact_mod_cast g.large),mul_comm,
    Hessian.Grid.flip (grid N M)]
  exact anchor_spacing fam.east fam.north _ _

include fam hc e u in
theorem Columns.curvature (i : Label T m l) :
    let S := D.column h q i
    Curvature k c (tile g f N M L x) (S d) (S (d-1))
      (sitePrice B α * exp (-(α/2/2 * distanceTo x d i))) := by
  obtain ⟨g',f',w,z,b,p,⟨r'⟩⟩ := fam.sources i.2.1 i.2.2.1.val i.2.2.2.val
  have t := (D.column_solves hc h q i).recenter w z hc
  have y := (t.compare hc (r'.minimum b p hc)).2
  have hk : 0 < k := g.large
  let j := root g f L x
  have m := source_curvature r'.control hc e u hk h q (period_lower b) (period_lower p)
    (d+(↑(i.1.val:ℤ):Fin T)) (j + -originSite g f L i.2)
  have v := transfer_shift
    (reindex (h := h) (q := q) (D.field i) d i.1.val i.2.2.1.val i.2.2.2.val g f c)
    (reindex_prev (h := h) (q := q) (D.field i) d i.1.val i.2.2.1.val i.2.2.2.val g f c)
    (z := j) (transfer_eq y _ _ m)
  rw [Int.cast_natCast,Fin.cast_val_eq_self] at v
  have s := v.mono (mul_le_mul_of_nonneg_left (distance_bound fam u h q x d i)
    (sitePrice_nonneg u.positive _))
  have a := tile_near (L := L) fam.east fam.north x
  exact ⟨fun t ht => (cut_mono a _).trans (s.mag t ht),
    fun t ht b h₀ => (cut_mono a _).trans (s.elec t ht b h₀)⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
