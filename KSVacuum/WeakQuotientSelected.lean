import KSVacuum.WeakQuotientPort
import KSVacuum.RectWordResponse
import KSVacuum.WeakMaxwellRecover

/-!
# Signed parallel-frame readout of data supported on reserved slots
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
    (u : Energy.Lattice) (s : P.Star)

def directed (p : Port) (z : Sample k) :=
  if p.2 then -sample P Ω A (hop u p.1 (-1)) p.1 (KSVacuum.shift z.1) (KSVacuum.shift z.2)
  else sample P Ω A u p.1 (KSVacuum.shift z.1) (KSVacuum.shift z.2)

variable [NeZero n] [NeZero m] [NeZero l]

theorem follows (p : Port) (z : Sample k) :
    ∃ t, Tracks (P.word (letter Ω A) (KSVacuum.shift z.1) (KSVacuum.shift z.2)
      (project n m l u) p) (blockOrigin P u).1 t (directed P Ω A u p z) := by
  obtain ⟨i,e⟩ := p
  cases e
  · exact ⟨_,tracks_parent P Ω A u i _ _⟩
  exact ⟨_,tracks_reverse P Ω A u i _ _⟩

variable [NeZero N] [NeZero M] [NeZero T]

theorem chosen (q : ReservedOnly P A) (x : project n m l u = s.val)
    (p : Port) (z : Sample k) :
    directed P Ω A u p z =
      liftValue Ω A (blockOrigin P u).1 (P.anchor s.val)
        (selectedPort p (KSVacuum.shift z.1) (KSVacuum.shift z.2)) := by
  obtain ⟨_,h⟩ := follows P Ω A u p z
  have bd (a : Draw k) : (KSVacuum.shift a).natAbs < k := by
    have := Uneven.support a
    omega
  rw [x,P.word_factor _ _ _ s p (bd _) (bd _)] at h
  rw [← selected]
  exact value (still_detour (still_clear P Ω A q) _ _ _ _ _) h

omit [NeZero N] [NeZero M] in
theorem read_mean (p : Port) :
    liftValue Ω (read P Ω A) u.1 (project n m l u) p =
      avg (directed P Ω A u p) := by
  have b (v : Energy.Lattice) (i : Fin 3) :
      turn (sheet l Ω v.1) (read P Ω A (project n m l v,i)) =
        avg (fun z : Sample k => sample P Ω A v i (KSVacuum.shift z.1) (KSVacuum.shift z.2)) :=
    congrFun (unfold_read P Ω A) (slotAt v i)
  obtain ⟨i,e⟩ := p
  cases e
  · exact b u i
  have t : (hop u i (-1)).1 = u.1 - advance i := by fin_cases i <;> simp [hop,advance,sub_eq_add_neg]
  have a := b (hop u i (-1)) i
  rw [t,hop_project,shift_neg_one] at a
  simp only [liftValue,outgoing,directed,↓reduceIte,a,avg,Finset.sum_neg_distrib,smul_neg]

theorem on_star (q : ReservedOnly P A) (x : project n m l u = s.val) (p : Port) :
    liftValue Ω (read P Ω A) u.1 s.val p =
      avg (fun z : Sample k => liftValue Ω A (blockOrigin P u).1 (P.anchor s.val)
        (selectedPort p (KSVacuum.shift z.1) (KSVacuum.shift z.2))) := by
  have e := read_mean P Ω A u p
  rw [x] at e
  rw [e]
  exact congrArg avg (funext (chosen P Ω A u s q x p))

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock
