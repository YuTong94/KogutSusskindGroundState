import KSVacuum.EllipticCoverEnergyFlowPatch

/-!
# Taking the local square-norm estimate to the full cover
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (p : Source k c B α U) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
  (hk : 0 < k) (s : Small k S) (ht : t ∈ Set.Icc (0:ℝ) 1)

def atOffset (v : Energy.Lattice) (z : Point) : Energy.Lattice :=
  (v.1,z.1+v.2.1,z.2+v.2.2)

include hc e w hk ht in
theorem square_cost [NeZero N] (f : Fits k N S) (q : k ≤ N) (v : Energy.Lattice) (a : Fin 3) :
    ∑ z ∈ S, ‖square N (inside axes k c t (pack p.abs) a) (atOffset v z)‖^2 ≤
      (sitePrice B α * exp (-(α/2/2) * cyclic k (Energy.quotient N N N v)))^2 := by
  let J := track (dvd_refl N) (dvd_refl N) k c (periodicField N N N p.abs)
  let d := -(v.1:Fin N)
  let R := onArc k c (J d) (J (d-1)) t a
  have b := source_curvature p hc e w hk (dvd_refl N) (dvd_refl N) q q d (reduce N v.2)
  have l := f.norm _ R (arc_cut b ht a)
  rw [attenuation,projection_refl] at l
  unfold d at l
  rw [clock_int] at l
  refine le_trans (le_of_eq (sum_congr rfl ?_)) l
  intro u _
  have h := cover_arc (T := N) (dvd_refl N) (dvd_refl N) v.1 k hc t (pack p.abs) a
    (u.1+v.2.1) (u.2+v.2.2)
  rw [Int.cast_add,Int.cast_add] at h
  have d' : square N (inside axes k c t (pack p.abs) a) (atOffset v u) =
      R (reduce N u + reduce N v.2) := by
    change fold (Energy.quotient N N N) _ (v.1,((u.1+v.2.1:ℤ):ZMod N),((u.2+v.2.2:ℤ):ZMod N)) = _
    rw [Int.cast_add,Int.cast_add]
    exact h
  rw [d']

theorem growing_width : Tendsto width atTop atTop :=
  tendsto_atTop_mono (f := id) (fun i => by change i ≤ 4*(i+1); omega) tendsto_id

include hc e w hk ht s in
theorem patch_cost (v : Energy.Lattice) (a : Fin 3) :
    ∑ z ∈ S, ‖inside axes k c t (pack p.abs) a (atOffset v z)‖^2 ≤
      (sitePrice B α * exp (-(α/2/2) * distance k v))^2 := by
  have r := tendsto_finsetSum S (fun z _ =>
    (((square_limit (inside axes k c t (pack p.abs) a) (atOffset v z)).comp growing_width).norm.pow 2))
  apply le_of_tendsto r
  filter_upwards [eventually_fits s,growing_width.eventually (eventually_ge_atTop k),
    wide v.1,wide v.2.1,wide v.2.2] with d h l i j u
  have b := square_cost p hc e w hk ht h l v a
  have f : cyclic k (Energy.quotient (width d) (width d) (width d) v) = distance k v := by
    change cyclic k ((v.1:ZMod (width d)),(v.2.1:ZMod (width d)),(v.2.2:ZMod (width d))) = _
    simp only [cyclic,representative,distance,radius,mod_distance i,mod_distance j,mod_distance u]
  rw [f] at b
  exact b

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
