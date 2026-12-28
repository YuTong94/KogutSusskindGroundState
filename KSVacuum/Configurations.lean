import KSVacuum.QuaternionHaar
import KSVacuum.LinkDirections
import KSVacuum.MeasurableLinks
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Product Haar configuration space for a periodic N by N lattice

Every independent link is a unit quaternion. The vertex gauge action
and the generator flows preserve the actual product probability.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace KSVacuum.Physical
open Haar

abbrev Config (N : ℕ) := Edge N → GroupQ
abbrev Gauge (N : ℕ) := Sites N → GroupQ
abbrev law (N : ℕ) := product probability (Edge N)
abbrev Hilbert (N : ℕ) := Lp ℂ 2 (law N)

variable {N : ℕ} (hn : 0 < N)

def lattice (v : Site) : Sites N := (residue hn v.1,residue hn v.2)

theorem lattice_at (v : Sites N) : lattice hn (liftSite v) = v := by
  simp [lattice,liftSite,residue_nat]

theorem lattice_periodic : Periodic N (lattice hn) := by
  intro v i
  cases i <;> simp [lattice,move,residue_add]

def field (U : Config N) : Links := fun v i => reprQ (U (lattice hn v,i))

theorem unitary (U : Config N) : Unitary (field hn U) := fun _ _ => repr_unit _

theorem periodic (U : Config N) : Periodic N (field hn U) := by
  intro v i
  unfold field
  rw [lattice_periodic hn v i]

theorem field_at (U : Config N) (e : Edge N) : field hn U (liftSite e.1) e.2 = reprQ (U e) := by
  simp [field,lattice_at]

theorem random : Weak.RandomLinks (field hn) :=
  fun v i => measurable_repr.comp (measurable_pi_apply (lattice hn v,i))

def frame (g : Gauge N) : Frame := fun v => reprQ (g (lattice hn v))

theorem isFrame (g : Gauge N) : IsFrame (frame hn g) := fun _ => repr_unit _

theorem frame_periodic (g : Gauge N) : Periodic N (frame hn g) := by
  intro v i
  unfold frame
  rw [lattice_periodic hn v i]

def transform (g : Gauge N) := reframe (fun e : Edge N => g e.1) (fun e => g (target hn e))

theorem transform_preserves (g : Gauge N) :
    MeasurePreserving (transform hn g) (law N) (law N) :=
  reframe_preserves probability _ _

theorem transform_field (g : Gauge N) (U : Config N) :
    field hn (transform hn g U) = gauge (frame hn g) (field hn U) := by
  funext v i
  have e := (periodic_gauge (frame_periodic hn g) (periodic hn U)).restrict hn v
  rw [← congrFun e i]
  change reprQ (g (lattice hn v) * U (lattice hn v,i) *
    (g (target hn (lattice hn v,i)))⁻¹) =
    gauge (frame hn g) (field hn U) (liftSite (lattice hn v)) i
  rw [map_mul,map_mul,gauge,twist,frame,field,lattice_at]
  rfl

def rotation (i : Generator N) (t : ℝ) : Config N := fun e =>
  unit (expLinks (angularField hn (Pi.single i 1)) t (liftSite e.1) e.2)
    (expLinks_unitary (angularField_skew hn _) t _ _)

def shift (i : Generator N) (t : ℝ) (U : Config N) := rotation hn i t * U

theorem shift_preserves (i : Generator N) (t : ℝ) :
    MeasurePreserving (shift hn i t) (law N) (law N) :=
  measurePreserving_pi (fun _ => probability) (fun _ => probability)
    (fun e => measurePreserving_mul_left probability (rotation hn i t e))

theorem shift_field (i : Generator N) (t : ℝ) (U : Config N) :
    field hn (shift hn i t U) = (linkDirections hn (field hn U)).curve i t := by
  funext v j
  change reprQ (rotation hn i t (lattice hn v,j) * U (lattice hn v,j)) =
    expLinks (angularField hn (Pi.single i 1)) t v j * field hn U v j
  rw [map_mul]
  have e : angularField hn (Pi.single i 1) (liftSite (lattice hn v)) =
      angularField hn (Pi.single i 1) v := (angularField_periodic hn _).restrict hn v
  change expLinks (angularField hn (Pi.single i 1)) t (liftSite (lattice hn v)) j * _ = _
  rw [expLinks,expLinks,e]
  rfl

def pull (g : Gauge N) : Hilbert N →ₗᵢ[ℂ] Hilbert N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (transform_preserves hn g)

def flow (i : Generator N) (t : ℝ) : Hilbert N →ₗᵢ[ℂ] Hilbert N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (shift_preserves hn i t)

end KSVacuum.Physical
