import KSVacuum.MicroLocalLiftSites
import KSVacuum.RectGaugeLift

/-!
# Injectivity at the comparison radius and exact sums over nearby roots
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l] (h : ParentTiling n m l N M T)
open Locality Finset

theorem same_short {N n R : ℕ} [NeZero n] (f : n ∣ N) (p : 2*(R+1)<n)
    {a b : ZMod N} (w : Around R a b)
    (e : ZMod.castHom f (ZMod n) a = ZMod.castHom f (ZMod n) b) : a = b := by
  obtain ⟨v,hv,rfl⟩ := w
  rw [map_add,map_intCast] at e
  have j : (v : ZMod n) = 0 := (add_left_cancel (e.symm.trans (add_zero _).symm))
  have z := short_cast (z := v) (by omega : v.natAbs ≤ R+1) p
  rw [j,ZMod.valMinAbs_zero] at z
  rw [← z,Int.cast_zero,add_zero]

variable {j : ℕ} {a : SpatialSite N M} {e f : SpatialEdge N M}

omit [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem down_injective (v : FitsWindow n m l (4*j))
    (b : NearSite a j e.1) (c : NearSite a j f.1) (u : downEdge h e = downEdge h f) :
    e = f := by
  have p : Rect.Near (4*j) (point e.1 (0 : ZMod T)) (point f.1 0) :=
    (site_near b _).symm.join (site_near c _) (by omega)
  exact Prod.ext (Prod.ext (same_short h.east v.1 p.east
    (congrArg (fun e => e.1.1) u)) (same_short h.north v.2.1 p.north
    (congrArg (fun e => e.1.2) u))) (congrArg (fun e : SpatialEdge n m => e.2) u)

omit [NeZero T] [NeZero l] in
theorem sum_near {F : SpatialEdge n m → ℂ} (v : FitsWindow n m l (4*j))
    (a : SpatialSite N M) :
    (∑ e ∈ univ.filter (NearSite a j ·.1), F (downEdge h e)) =
      ∑ e ∈ univ.filter (NearSite (downSite h a) j ·.1), F e := by
  apply sum_bij (fun e _ => downEdge h e)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,down_near h (mem_filter.mp he).2⟩
  · intro e he f hf u
    exact down_injective h v (mem_filter.mp he).2 (mem_filter.mp hf).2 u
  · intro e he
    obtain ⟨j',d,k⟩ := near_edge_lifts h (e := e) (mem_filter.mp he).2
    exact ⟨j',mem_filter.mpr ⟨mem_univ _,d⟩,k⟩
  exact fun _ _ => rfl

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
