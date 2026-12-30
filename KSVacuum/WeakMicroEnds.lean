import KSVacuum.WeakMicroSample
import KSVacuum.WeakMicroPlane

/-!
# Boundary values of the centered microscopic slabs, including the seam
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval ENNReal
namespace KSVacuum.Weak.Gaussian.Micro

open Haar Physical Physical.MicroEuler Haar.Forest.Rect Haar.Forest.Rect.TreeChart
open Uneven Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy Energy.Flow
open PeriodicGrid.Forms (output prescribed)

open PW.Micro
variable {N n T : ℕ} [NeZero N] [NeZero n] [NeZero T] (hn : 0 < N)
  (Ω : GroupQ) (z : Coordinates.Space hn (Fin n)) (a : Fin 3)
  {c γ J K B β : ℝ} {D : Responses identityAxis identityAxis c}

variable (j : Fin n)

def point (x : SpatialSite N N) : KSVacuum.Site := (x.1.val,x.2.val)

def plane (a : Fin 3) (A : KSVacuum.Links) : MicroEuler.Plane N N :=
  fun e => (Twisted.coord a (A (point e.1) e.2) : ℂ)

def back (j : Fin n) : KSVacuum.Links := fun u i =>
  Twisted.spin Ω j (Coordinates.spatial hn z (finRotate n j) u i) -
    Linear.gradient (Coordinates.temporal hn z j) u i

theorem point_step (x : SpatialSite N N) (i : Axis) :
    Coordinates.index hn (point (x + spatialStep i)) =
      Coordinates.index hn (KSVacuum.move (point x) i 1) := by
  cases i <;> simp [Coordinates.index,← Slices.coord_cast,point,spatialStep,KSVacuum.move]

theorem sample_frame (t : ℤ) (ht : (t:ZMod T).valMinAbs = t) (x : SpatialSite N N)
    (d : Fin 3) : output (sampled hn Ω z a T) d (t,x) =
      Twisted.data hn Ω z a (t,d,point x) := by
  change Twisted.data hn Ω z a
    ((ZMod.finEquiv T ((ZMod.finEquiv T).symm (t:ZMod T))).valMinAbs,d,point x) = _
  rw [RingEquiv.apply_symm_apply,ht]

theorem sample_first (ht : ((j.val:ℤ):ZMod T).valMinAbs = j.val) :
    fieldSlice (output (sampled hn Ω z a T)) ((j.val:ℤ):ZMod T) =
      plane a (Coordinates.spatial hn z j) := by
  funext ⟨x,i⟩
  rw [fieldSlice,sample_frame hn Ω z a _ ht]
  cases i <;> simp [plane,Twisted.data,Twisted.letter,Twisted.sheet_first,
    Twisted.layer_first,Twisted.turn_one,axis_x,axis_y]

theorem sample_temporal (ht : ((j.val:ℤ):ZMod T).valMinAbs = j.val) (x : SpatialSite N N) :
    output (sampled hn Ω z a T) 2 (((j.val:ℤ):ZMod T),x) =
      (Twisted.coord a (Coordinates.temporal hn z j (point x)) : ℂ) := by
  rw [sample_frame hn Ω z a _ ht]
  simp [Twisted.data,Twisted.letter,Twisted.sheet_first,Twisted.layer_first,Twisted.turn_one]

theorem sample_next (ht : (((j.val+1:ℤ)):ZMod T).valMinAbs = (j.val:ℤ)+1)
    (x : SpatialSite N N) (i : Axis) :
    fieldSlice (output (sampled hn Ω z a T)) (((j.val:ℤ):ZMod T)+1) (x,i) =
      (Twisted.coord a (Twisted.spin Ω j
        (Coordinates.spatial hn z (finRotate n j) (point x) i)) : ℂ) := by
  rw [fieldSlice,← Int.cast_one (R := ZMod T),← Int.cast_add,sample_frame hn Ω z a _ ht]
  cases i <;> simp [Twisted.data,Twisted.letter,Twisted.sheet_step,Twisted.layer_step,
    Twisted.sheet_first,Twisted.layer_first,Twisted.spin,axis_x,axis_y]

theorem sample_back (ht : ((j.val:ℤ):ZMod T).valMinAbs = j.val)
    (hu : (((j.val+1:ℤ)):ZMod T).valMinAbs = (j.val:ℤ)+1) :
    transportedEnd (output (sampled hn Ω z a T)) ((j.val:ℤ):ZMod T) =
      plane a (back hn Ω z j) := by
  funext ⟨x,i⟩
  rw [transportedEnd,Pi.sub_apply,sample_next hn Ω z a j hu,temporalGradient,
    sample_temporal hn Ω z a j ht,sample_temporal hn Ω z a j ht]
  simp only [plane,back,Linear.gradient,Coordinates.temporal,point_step,map_sub,
    Complex.ofReal_sub]

end KSVacuum.Weak.Gaussian.Micro
