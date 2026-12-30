import KSVacuum.WeakQuotientDifference
import KSVacuum.WeakQuotientForest

/-!
# Unit pivots of the actual rectangular forest including black-cell reversals
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

namespace Aligned
variable (h : Aligned P) (τ : Fin S → Fin S) (R : Circle.Twist S)

def ranking (z : h.anchors.Lost S d) := P.height (h.nodes z).1.val

def orientation (z : h.anchors.Lost S d) : ℝ :=
  if P.blackCell (h.nodes z).1.val then -1 else 1

def matrix : (h.anchors.Lost S d → ℝ) →ₗ[ℝ] (h.anchors.Lost S d → ℝ) :=
  LinearMap.pi fun z =>
    (LinearMap.proj (h.indices (.inl z))).comp (h.anchors.incidence (NeZero.pos d) τ R)

theorem lower (z : h.anchors.Lost S d) (x : h.anchors.Lost S d → ℝ)
    (q : ∀ j, h.ranking j < h.ranking z → x j = 0) :
    h.field x (P.parent (h.nodes z).1.val) (h.nodes z).2 = 0 := by
  let u := (h.nodes z).1
  by_cases p : P.height (P.parent u.val) = 0
  · exact congrFun (h.field_root x _ p) (h.nodes z).2
  let t : P.Internal := ⟨P.parent u.val,p⟩
  obtain ⟨j,e⟩ := h.nodes.surjective (t,(h.nodes z).2)
  have w := h.field_node x j
  rw [e] at w
  refine w.trans (q _ ?_)
  rw [ranking,e]
  exact P.forest.drop u.val u.property

theorem ranked : Ranked (h.matrix τ R) h.ranking h.orientation := by
  intro z x q
  change h.anchors.gradient (NeZero.pos d) τ R x (h.indices (.inl z)) = _
  rw [h.tree_index,h.difference τ R _ _ _ (h.no_seam _)]
  have p := P.link_ends (h.nodes z).1.val
  unfold orientation
  split
  · rename_i e
    rw [ite_eq_left e] at p
    obtain ⟨u,v⟩ := Prod.mk.inj p
    rw [u,v]
    simp only [h.lower z x q,h.field_node]
    ring
  · rename_i e
    rw [ite_eq_right e] at p
    obtain ⟨u,v⟩ := Prod.mk.inj p
    rw [u,v]
    simp only [h.lower z x q,h.field_node]
    ring

def oriented : Branch (h.anchors.Lost S d) where
  matrix := h.matrix τ R
  rank := h.ranking
  sign := h.orientation
  orient z := by unfold orientation; split <;> norm_num
  rows := h.ranked τ R

end Aligned

end KSVacuum.QuotientVolume.Torus
