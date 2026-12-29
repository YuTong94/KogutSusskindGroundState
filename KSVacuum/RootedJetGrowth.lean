import KSVacuum.RectBlockEstimate

/-!
# Exponential parent data in the estimate for the three physical curls
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy
variable {k n m l N M T : ℕ}
  (g : Partition k N n) (f : Partition k M m)
  (x y τ : ℤ) (a : Fin 3) (U : Exhaustion.PlaneR)
  (P : Mesh k N M T n m l) (A : Edge N M T → ℍ)
  (i : Fin 3) (v : Vert N M T) (e : Edge n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero k]
  (Q : Mesh k N M (l*k) n m l) (Z : Edge N M (l*k) → ℍ)
  (h : Ordinary Q.east) (d : Ordinary Q.north) (s : ∀ τ, Q.time.axis.t τ = τ*k)
open PeriodicGrid
variable (b : Plane n m) (t : Fin l) (δ β : ℝ) (R : Edge n m l → Color)
  (aβ : 0 < β) (pδ : 0 ≤ δ)
  (m₀ : Mild (b.1,b.2,ZMod.finEquiv l t) δ R)
open Exhaustion.Energy.Flow
variable {X Y L o r p : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v₀ : AxisMap r} {u' v' : AxisMap p} {c B : ℝ}
  (D : Responses u v₀ c) (grid₀ : CompleteGrid u v₀ c B β)
  (child : PeriodicGrid.Family u v₀ N M X Y c B β)
  (parent : PeriodicGrid.Family u' v' n m X Y c B β)
  (east : Cascade u' u Q.east.axis) (north : Cascade v' v₀ Q.north.axis)
  (hX : X ∣ L) (hY : Y ∣ L)
  (a₀ : Tiling u N L o) (a₁ : Tiling v₀ M L o)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B β)
  (w : Vert N M (l*k))
  (m₁ : Mild (Q.parentCell w) δ R) (q₀ : LeastLift Q D R Z)


/-- Exponential growth around a single parent vertex, in the torus distance. -/
def Growing (v : Vert n m l) (β δ : ℝ) (R : Edge n m l → Color) : Prop :=
  ∀ e : Edge n m l, ∀ d : ℕ, Near d v e.1 → ‖R e‖ ≤ δ * Real.exp (β/2/2/2 * d)

theorem exponential_row (e₀ : Growing (b.1,b.2,ZMod.finEquiv l t) β δ R) :
    RowData (data (imaginary R) a) (-t) b β δ := by
  intro z
  let e : Edge n m l := ((z.2.2.1,z.2.2.2,ZMod.finEquiv l z.1),z.2.1)
  have y := (norm_le_pi_norm (R e) a).trans (e₀ e _ (near_trip b t z))
  change ‖(colour (embed (R e)) a:ℂ)‖ ≤ _
  rw [colour_embed,Complex.norm_real]
  rw [Nat.cast_add] at y
  exact y

variable (expR : Growing (Q.parentCell w) β δ R)
include h d s grid₀ child parent east north hX hY a₀ a₁ hc sf r₀

include pδ expR q₀ in
theorem exponential_control :
    let W := δ * (cost29 B β * ((k:ℝ)⁻¹)^2 * loss (k:ℝ)⁻¹)
    |colour (curl w 0 1 Z) a| ≤ W ∧
    ∀ i, i ≠ 2 → |colour (curl w 2 i Z) a| ≤ W := by
  obtain ⟨t,j,hj,e⟩ := time_index (k := k) (l := l) w.2.2.val
  have z := expR
  rw [parentCell,time_owner Q s t w j hj e] at z
  have row := exponential_row a (Q.east.owner w.1,Q.north.owner w.2.1) t δ β R z
  obtain ⟨U⟩ := exists_columns child hc (l*k)
  obtain ⟨W⟩ := exists_columns parent hc l
  have q := q₀.channel Q a D grid₀ child hc sf r₀ U Z R (implements Q h d s)
  have y := q.control hX hY east north w.2.2.val t _ hc W U _
    child.east.toRepeats child.north.toRepeats j a₀ a₁ Q.east.periodic Q.north.periodic
    parent sf r₀ (w.1,w.2.1) _ hj e pδ row
  constructor
  · simpa only [spatial_data,Int.cast_natCast,ZMod.natCast_zmod_val,Complex.norm_real,
      Real.norm_eq_abs] using y.1
  intro i hi
  have z := y.2 i hi
  simp only [time_data i a _ _ _ hi,Int.cast_natCast,ZMod.natCast_zmod_val,Complex.norm_real,
    Real.norm_eq_abs] at z
  have l := Level.of_ratio u'.large Q.east.axis.large east.units
  exact z.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (mul_nonneg (cost29_nonneg r₀) (sq_nonneg _))
      (loss_ge l.radius l.le)) pδ)

end KSVacuum.Haar.Forest.Rect.Linearized
