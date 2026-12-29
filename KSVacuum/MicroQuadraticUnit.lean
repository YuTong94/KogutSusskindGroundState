import KSVacuum.RectBlockPeriod
import KSVacuum.MicroQuadraticFrame

/-!
# The unit-grid cover assignment as a one-site periodic slab integral
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy Exhaustion.Energy.Flow
open PeriodicGrid.Forms (Columns Data output exists_columns)
open Haar.Forest.Rect.TreeChart Haar.Forest.Rect.Linearized
open scoped ENNReal

variable {T : ℕ} [NeZero T] {c B β : ℝ}

theorem unit_lift (U : Columns identityAxis identityAxis T N M N M c) (F : Data T N M) :
    U.lift F = output F := by
  have j := U.read F
  rw [rectRead,read_id] at j
  exact PeriodicGrid.inflate_inj j

theorem unit_offsets (v : Exhaustion.Energy.Lattice) : offsets identityAxis identityAxis v = {(0,0)} := by
  ext ⟨x,y⟩
  simp only [offsets,identityAxis,id_eq,mem_product,mem_Ico,mem_singleton,Prod.mk.injEq]
  omega

omit [NeZero T] [NeZero N] [NeZero M] in
theorem unit_mass (X : History T N M) (v : Exhaustion.Energy.Lattice) (c t : ℝ) (a : Fin 3) :
    cellMass identityAxis identityAxis X v c t a =
      ‖inside (rectFrame T N M) 1 c t X a (quotient T N M v)‖^2 := by
  have h : atOffset (corner identityAxis identityAxis v) (0,0) = v := by
    simp [corner,identityAxis,atOffset]
  rw [cellMass,unit_offsets,sum_singleton,h]

def framePower (X : History T N M) (τ : ZMod T) (x : SpatialSite N M) (c t : ℝ) :=
  let G := inside (rectFrame T N M) 1 c t X
  c⁻¹ * (‖G 0 (τ,x)‖^2 + ‖G 1 (τ,x)‖^2) + c * ‖G 2 (τ,x)‖^2

theorem unit_power (X : History T N M) (x : Haar.Forest.Rect.Vert N M T) (c t : ℝ) :
    quotientPower identityAxis identityAxis X (root x) c t =
      framePower X x.2.2 (x.1,x.2.1) c t := by
  have j : quotient T N M (root x) = (x.2.2,x.1,x.2.1) := by
    change (((x.2.2.val:ℤ):ZMod T),((x.1.val:ℤ):ZMod N),((x.2.1.val:ℤ):ZMod M)) = _
    simp
  rw [quotientPower,unit_mass,unit_mass,unit_mass,j]
  rfl

theorem unit_value (hc : 0 < c) (sf : scale c ≤ B) (w : Elliptic.Rate B β)
    (small : 2*β ≤ jointExponent B) (D : Responses identityAxis identityAxis c)
    (A : Haar.Forest.Rect.Edge N M T → ℍ) (a : Fin 3) (x : Haar.Forest.Rect.Vert N M T) :
    D.value (root x) (lifted A a) =
      (∫ t in (0:ℝ)..1, framePower (output (data A a)) x.2.2 (x.1,x.2.1) c t) / 2 := by
  have fam : PeriodicGrid.Family identityAxis identityAxis N M N M c B β :=
    PeriodicGrid.unit_family hc sf w small
  obtain ⟨U⟩ := exists_columns fam hc T
  rw [← data_lifted,D.periodic_energy (complete_unit hc sf w small) hc fam sf w U,
    unit_lift]
  simp only [unit_power]

end KSVacuum.Physical.MicroEuler
