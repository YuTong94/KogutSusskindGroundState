import KSVacuum.RectBlockEnergy

/-!
# Linear minimization on the exact anchor fiber implies minimization modulo output gradients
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
open Exhaustion (Coeff)
variable {upper : Data T N M → Exhaustion.Coeff}

def LeastLift (P : Mesh k N M T n m l) (D : Responses g f c)
    (R : Edge n m l → Color) (Z : Edge N M T → ℍ) : Prop :=
  Skew Z ∧ Linearized.read P Z = imaginary R ∧
  ∀ Y, Skew Y → Linearized.read P Y = imaginary R → leading D Z ≤ leading D Y

structure Implements (P : Mesh k N M T n m l) (upper : Data T N M → Exhaustion.Coeff) : Prop where
  plain_read : ∀ A a, upper (data A a) = prescribed (data (plain P A) a)
  real_read : ∀ F, upper (realData F) = fun i => ((upper F i).re : ℂ)

omit [NeZero N] [NeZero M] in
theorem Implements.full (b : Implements P upper) :
    GaugeEq l n m (upper (data A a)) (prescribed (data (Linearized.read P A) a)) := by
  rw [b.plain_read]
  exact plain_equivalent P a A

omit [NeZero N] [NeZero M] in
theorem Implements.real (b : Implements P upper)
    (r : GaugeEq l n m (upper (F a)) (prescribed (data (imaginary R) a))) :
    GaugeEq l n m (upper (data (realize F) a)) (prescribed (data (imaginary R) a)) := by
  have q : (fun j => (((prescribed (data (imaginary R) a) j).re):ℂ)) =
      prescribed (data (imaginary R) a) := by
    funext j
    simp only [prescribed_at,data,Complex.ofReal_re]
  rw [realize_real,b.real_read]
  have e := r.real
  rwa [q] at e

include grid fam hc sf r₀
theorem LeastLift.competitor (p : LeastLift P D R Z)
    (a₀ : Skew A) (r : ∀ a, GaugeEq l n m (prescribed (data (Linearized.read P A) a))
      (prescribed (data (imaginary R) a))) :
    ∑ a, U.amount (data Z a) ≤ leading D A := by
  obtain ⟨ψ,w,e⟩ := skew_potential (imaginary R) (Linearized.read P A)
    (exponential_tangent R).real_zero (read_skew P A a₀) (fun i => (r i).symm)
  let φ := ψ ∘ P.parentCell
  rw [← leading_amount D grid fam hc sf r₀ U,← leading_gauge D grid fam hc sf r₀ U A φ]
  apply p.2.2
  · exact fun i => by simp [gradQ,a₀ i,φ,w]
  rw [read_gradient,show φ ∘ P.anchor = ψ from funext fun x => congrArg ψ (P.cell_anchor x),← e]

end KSVacuum.Haar.Forest.Rect.Linearized
