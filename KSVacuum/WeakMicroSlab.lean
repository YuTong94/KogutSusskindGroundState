import KSVacuum.WeakMicroEnds

/-!
# Exact one-slab formula for the lifted angular energy on the infinite time cover
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval ENNReal
namespace KSVacuum.Weak.Gaussian.Micro

open Haar Physical Physical.MicroEuler Haar.Forest.Rect Haar.Forest.Rect.TreeChart
open Uneven Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy Energy.Flow
open PeriodicGrid.Forms (output prescribed)

open PW.Micro
variable {N n : ℕ} [NeZero N] [NeZero n] (hn : 0 < N)
  (Ω : GroupQ) (z : Coordinates.Space hn (Fin n)) (a : Fin 3)
  {c γ J K B β : ℝ} {D : Responses identityAxis identityAxis c}

variable {r : ℝ} (j : Fin n) {P W Z : PlanePath N N}

/-- Only the two observed spatial slices and the intervening temporal link
enter this local energy. This includes a clock of length one. -/
theorem slab (hc : 0 < c) (sf : scale c ≤ B) (w : Elliptic.Rate B β)
    (small : 2*β ≤ jointExponent B) (u : Short r) (d : c < r)
    (D : Responses identityAxis identityAxis c)
    (h : LinearBoundary c (plane a (Coordinates.spatial hn z j)) (plane a (back hn Ω z j)) P W Z)
    (v : KSVacuum.Site) :
    D.value (j.val,v) (Twisted.data hn Ω z a) = siteEnergy c P W (v.1,v.2) := by
  have s := D.assignment (complete_unit hc sf w small) hc sf w testable_unit
  have l := value_limit hn Ω z a s (half_pos (half_pos (half_pos w.pos))) (j.val,v)
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
  filter_upwards [centered j.val,centered (j.val+1:ℤ)] with t ht hu
  exact (periodic_site (F := sampled hn Ω z a (t+1)) (v := (j.val,v)) (D := D)
    hc sf w small u d (Z := Z) (by
      rw [sample_first hn Ω z a j ht,sample_back hn Ω z a j ht hu]
      exact h)).symm

end KSVacuum.Weak.Gaussian.Micro
