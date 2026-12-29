import KSVacuum.RectBlockPotential

/-!
# Three independent rectangular actions and exact preservation under skew gauge changes
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
variable {k n m l r N M T X Y L : ℕ}
  (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero X] [NeZero Y] [NeZero L]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy.Flow
variable {d : ℕ} {g f : AxisMap d} {c B α : ℝ} (D : Responses g f c)
  (grid : CompleteGrid g f c B α) (fam : PeriodicGrid.Family g f N M X Y c B α)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B α)
  (U : PeriodicGrid.Forms.Columns g f T N M X Y c)
  (h : X ∣ L) (q : Y ∣ L) (A : Edge N M T → ℍ)
variable [NeZero n] [NeZero m] [NeZero l]
  (i : Fin 3) (e : Edge n m l) (z : Sample k) (φ : Vert N M T → ℍ)
open Exhaustion.Energy
variable (Z : Edge N M T → ℍ) (F : Fin 3 → Data T N M)
variable (R : Edge n m l → Color)

theorem prescribed_plus : prescribed (data (A + Z) a) =
    prescribed (data A a) + prescribed (data Z a) := by
  funext i
  rw [data_plus,prescribed_at,Pi.add_apply,Pi.add_apply,prescribed_at,prescribed_at]

theorem gauge_equivalent :
    GaugeEq T N M (prescribed (data (A + gradQ φ) a)) (prescribed (data A a)) := by
  exact ⟨colourPotential φ a,by rw [prescribed_plus,gradient_data,coarseGrad]⟩

omit [NeZero N] [NeZero M] [NeZero T] in
theorem plain_equivalent :
    GaugeEq l n m (prescribed (data (plain P A) a)) (prescribed (data (Linearized.read P A) a)) := by
  have t := gauge_equivalent a (Linearized.read P A) (bridge P A)
  rw [read_plain,sub_add_cancel] at t
  rw [read_plain]
  exact t

include grid fam hc sf r₀

theorem leading_amount : leading D A = ∑ a, U.amount (data A a) := by
  let L := X*Y
  let : NeZero L := inferInstanceAs (NeZero (X*Y))
  have h : X ∣ L := dvd_mul_right _ _
  have q : Y ∣ L := dvd_mul_left _ _
  rw [leading_quad D grid fam hc sf r₀ U h q,quad]
  exact sum_congr rfl fun _ _ => U.amount_total _ hc h q

include U in
theorem leading_gauge : leading D (A + gradQ φ) = leading D A := by
  rw [leading_amount D grid fam hc sf r₀ U,leading_amount D grid fam hc sf r₀ U A]
  exact sum_congr rfl fun a _ => U.amount_eq _ hc fam.east.toRepeats fam.north.toRepeats
    (gauge_equivalent a A φ)

theorem leading_realize : leading D (realize F) ≤ ∑ a, U.amount (F a) := by
  rw [leading_amount D grid fam hc sf r₀ U]
  exact sum_le_sum fun a _ => by rw [realize_real]; exact U.amount_real _ hc

end KSVacuum.Haar.Forest.Rect.Linearized
