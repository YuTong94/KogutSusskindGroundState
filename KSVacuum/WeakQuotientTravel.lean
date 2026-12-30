import KSVacuum.WeakQuotientTrace

/-!
# The permutation word accumulates the exact lifted bypass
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

variable (Ω : GroupQ) (A : Edge N M T → ℍ) (u : Energy.Lattice) (i : Fin 3)

theorem segment_tracks (d : ℕ) :
    Tracks (segment (letter Ω A) (project N M T u) i d)
      u.1 (hop u i d).1 (ray (unfoldField Ω A) u i d).sum := by
  induction d generalizing u with
  | zero =>
    rw [Nat.cast_zero,hop_zero]
    exact Tracks.one _
  | succ d ih =>
    have h := (step_tracks Ω A u i).join (ih (hop u i 1))
    rw [hop_project,shift_one,hop_add,add_comm (1:ℤ)] at h
    rw [ray,List.sum_cons,segment,Nat.cast_succ]
    exact h

theorem walk_tracks (d : ℤ) :
    Tracks (walk (letter Ω A) (project N M T u) i d)
      u.1 (hop u i d).1 (signedRay (unfoldField Ω A) u i d).sum := by
  cases d with
  | ofNat d => exact segment_tracks Ω A u i d
  | negSucc d =>
    have h := (segment_tracks Ω A (hop u i (.negSucc d)) i (d+1)).reverse
    rw [hop_project,hop_add,show Int.negSucc d + ((d+1:ℕ):ℤ) = 0 by omega,hop_zero] at h
    rw [walk,signedRay,reverse_sum]
    exact h

theorem connector_tracks (a b : ℤ) :
    Tracks (connector (letter Ω A) (project N M T u) a b) u.1 u.1
      (spur (unfoldField Ω A) u a b) := by
  have q := walk_tracks Ω A (hop u 0 a) 1 b
  rw [hop_project] at q
  exact (walk_tracks Ω A u 0 a).join q

theorem detour_tracks (a b d : ℤ) :
    Tracks (detour (letter Ω A) (project N M T u) i a b d) u.1 (hop u i d).1
      (bypass (unfoldField Ω A) u i a b d) := by
  have q := walk_tracks Ω A (hop (hop u 0 a) 1 b) i d
  rw [hop_project,hop_project,hop_interchange (hop u 0 a) 1 i b d,
    hop_interchange u 0 i a d] at q
  have p := (connector_tracks Ω A (hop u i d) a b).reverse
  rw [hop_project] at p
  rw [bypass,sub_eq_add_neg]
  exact ((connector_tracks Ω A u a b).join q).join p

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock
