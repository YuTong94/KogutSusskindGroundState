import KSVacuum.WeakQuotientSelected
import KSVacuum.WeakQuotientParallel
import KSVacuum.WeakMaxwellSeamAction

/-!
# Physical port frames agree on the two meshes at the temporal seam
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

open KSVacuum.QuotientVolume

def phase (S : ℕ) (Ω : GroupQ) (t : ℤ) (p : Port) :=
  if p.2 then sheet S Ω (t-advance p.1) else sheet S Ω t

theorem divide (t r : ℤ) {d : ℕ} (h : 0 < d) (a : r = 0 ∨ r = 1) :
    (t*d-r)/d = t-r := by
  have q : (0:ℤ) < d := by exact_mod_cast h
  rcases a with rfl|rfl
  · rw [sub_zero,sub_zero,Int.mul_ediv_cancel _ q.ne']
  rw [show t*(d:ℤ)-1 = (d-1:ℤ)+(t-1)*d by ring,
    Int.add_mul_ediv_right _ _ q.ne',Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

theorem compatible (S d : ℕ) (Ω : GroupQ) (t : ℤ) (p : Port) (hd : 0 < d) :
    phase (S*d) Ω (t*d) p = phase S Ω t p := by
  have h (r : ℤ) (u : r = 0 ∨ r = 1) :
      sheet (S*d) Ω (t*d-r) = sheet S Ω (t-r) := by
    rw [sheet,sheet,Nat.cast_mul,mul_comm (S:ℤ),← Int.ediv_ediv_of_nonneg (by omega),
      divide _ _ hd u]
  unfold phase
  split
  · exact h _ (by unfold advance; split <;> simp)
  simpa only [sub_zero] using h 0 (Or.inl rfl)

variable [NeZero N] [NeZero T] (Ω : GroupQ) (t : ℤ)
    (x : Vert N N T) (p : Port) (A : Circle.Data N T)

def triple (A : Circle.Data N T) (e : Edge N N T) (i : Fin 3) :=
  A ((circleLabel N T e).1,(circleLabel N T e).2,i)

theorem embed_frame :
    Atlas.embed (QuotientVolume.signed (phase T Ω t p) p.2 (triple A (outgoing x p))) =
      liftValue Ω (fromCircle A) t x p := by
  unfold phase QuotientVolume.signed liftValue
  split
  · rw [LinearMap.neg_apply,map_neg,ContinuousLinearMap.coe_coe,
      Torus.colour_turn]
    rfl
  rw [ContinuousLinearMap.coe_coe,Torus.colour_turn]
  rfl

def frames [NeZero n] [NeZero m] [NeZero l] (P : Mesh k N M T n m l) (Ω : GroupQ) : Star.Frames P.Star :=
  Star.parallel (fun p : P.Star × Fin 6 => phase l Ω (root p.1.val).1 (ports p.2)) (fun p => (ports p.2).2)

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock
