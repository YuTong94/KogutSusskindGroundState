import KSVacuum.WeakQuotientTravel
import KSVacuum.WeakQuotientClear

/-!
# Signed ports based at the same lift of a black vertex
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock

open scoped Quaternion
open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}

variable (P : Mesh k N M T n m l) (Ω : GroupQ) (A : Edge N M T → ℍ)
    (u : Energy.Lattice) (i : Fin 3) (a b : ℤ)

def liftValue (t : ℤ) (x : Vert N M T) (p : Port) :=
  if p.2 then -turn (sheet T Ω (t - advance p.1)) (A (outgoing x p))
  else turn (sheet T Ω t) (A (outgoing x p))

theorem selected (t : ℤ) (x : Vert N M T) (p : Port) :
    ((outgoingValue (letter Ω A) x p)⁻¹ (t,0)).2 = liftValue Ω A t x p := by
  unfold outgoingValue liftValue
  split
  · rw [inv_inv]
    change (0:ℍ) - turn (sheet T Ω (t-advance p.1)) _ = _
    rw [zero_sub]
  change (0:ℍ) + turn (sheet T Ω t) _ = _
  rw [zero_add]

def sample (u : Energy.Lattice) (i : Fin 3) (a b : ℤ) :=
  bypass (unfoldField Ω A) (blockOrigin P u) i a b (blockSpan P u i)

variable [NeZero n] [NeZero m] [NeZero l]

theorem tracks_parent :
    Tracks (P.word (letter Ω A) a b (project n m l u) (i,false))
      (blockOrigin P u).1 (blockOrigin P (hop u i 1)).1 (sample P Ω A u i a b) := by
  have h := detour_tracks Ω A (blockOrigin P u) i a b (blockSpan P u i)
  rw [blockTip,blockOrigin_project] at h
  unfold Mesh.word
  simp only [Mesh.travel,Bool.false_eq_true,↓reduceIte]
  rw [← blockSpan_project]
  exact h

theorem tracks_reverse :
    Tracks (P.word (letter Ω A) a b (project n m l u) (i,true))
      (blockOrigin P u).1 (blockOrigin P (hop u i (-1))).1
      (-sample P Ω A (hop u i (-1)) i a b) := by
  have h := (tracks_parent P Ω A (hop u i (-1)) i a b).reverse
  rw [hop_add,neg_add_cancel,hop_zero,hop_project,shift_neg_one] at h
  simp only [Mesh.word,Mesh.travel,Bool.false_eq_true,↓reduceIte] at h ⊢
  rw [← Rect.reverse_word,P.reaches,sub_add_cancel] at h
  exact h

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock
