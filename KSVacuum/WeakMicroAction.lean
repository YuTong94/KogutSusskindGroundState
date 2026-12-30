import KSVacuum.WeakMicroSum
import KSVacuum.WeakMicroSeam
import KSVacuum.WeakMaxwellLower

/-!
# The actual microscopic lifted action in normal and based gauge coordinates
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Physical Physical.MicroEuler PW.Micro Haar.Forest.Rect.TreeChart

open Haar Coordinates
variable {N n M : ℕ} [NeZero n] (hn : 0 < N) (r : Plan N M)
  (Ω : GroupQ) (z : Coordinates.Space hn (Fin n)) (y : Fin n → Mesh.Vector N)
  (u : Fin n → Gauge hn) {x c : ℝ}

open Uneven Uneven.Slab Uneven.Slab.Elliptic Exhaustion.Energy.Flow
variable [NeZero N] {B β ρ : ℝ}
  (hc : 0 < c) (sf : Uneven.Slab.scale c ≤ B) (w : Elliptic.Rate B β)
  (small : 2*β ≤ jointExponent B) (k : Short ρ) (d : c < ρ)
  (D : Responses identityAxis identityAxis c)
include hc sf w small k d

theorem layer_energy (hx : 0 < x)
    (hs : ∀ i, spatial hn z i = Linear.treeMap hn (Y hn r x (y i)))
    (ht : ∀ i v, temporal hn z i v = based hn (u i) v + Linear.primitive hn (Y hn r x (y i)) v -
      Twisted.spin Ω i (Linear.primitive hn (Y hn r x (y (finRotate n i))) v))
    (j : Fin n) :
    (∑ v : Sites N, Twisted.cell hn D Ω z (j.val,liftSite v)) / (x/N) =
      Mesh.action hn r (c/N) 0 (y j) (next (turn hn r Ω) y j) +
        totalMass N (drift hn (u j)) / (2*(c*(x/N))) := by
  rw [← slab_integral hn r (y j) (next (turn hn r Ω) y j) (u j) hx hc,← slab_exchange]
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
  obtain ⟨P,W,Z,h,p,q⟩ := boundary hn r x c (y j) (next (turn hn r Ω) y j) (u j) i
  rw [motion_zero,← hs,last hn r Ω z y u hs ht] at h
  rw [slab hn Ω z i j hc sf w small k d D h,as_integral hn r x c _ _ _ i P W p q]
  simp only [node,liftSite,Int.cast_natCast]

/-- All clock lengths, including a single twisted edge, have the same
microscopic action formula. No approximation remains in this identity. -/
theorem microscopic_action (hx : 0 < x) :
    Matches hn r x (c/N) (c*(x/N)) Ω (Twisted.F (n := n) hn D (x/N) Ω) := by
  intro z y u hs ht
  have h := Twisted.sites_sum (L := N) (n := n)
    (fun j v => Twisted.cell hn D Ω z (j.val,v))
  unfold Twisted.F
  refine (congrArg (fun b : ℝ => b / (x/N)) h.symm).trans ?_
  rw [sum_div,← sum_add_distrib]
  exact sum_congr rfl fun j _ => layer_energy hn r Ω z y u hc sf w small k d D hx hs ht j

end KSVacuum.Weak.Gaussian.Micro
