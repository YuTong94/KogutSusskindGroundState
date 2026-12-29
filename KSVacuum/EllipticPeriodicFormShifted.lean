import KSVacuum.EllipticPeriodicFormTiledFaces

/-!
# Weighted rows for columns observed at an arbitrary retained time
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable {r o : ℕ} [NeZero o] (J : Readback r L o) (j : Site o)
  (h : N ∣ L) (q : M ∣ L) (D : Columns g f T m l N M c)
  (fam : Family g f m l N M c B α)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
  (s : Level k r R) (d₀ : Fin T) (F : Data T m l)
  (C : ℝ)

include u fam in
theorem shifted (b : 0 ≤ C) (fn : Label T m l → ℂ)
    (v : ∀ d i, ‖fn (d,i)‖ ≤ C * dropoff h q g f (α/2/2) (d₀+d) i (J.root j)) :
    let x := inCell g f m l (projection h q (J.root j))
    ∑ z, exp (α/2/2/2 * trip (d₀+z.1) z.2 x) * ‖fn z‖ ≤
      C * exp 1 * shellPrice (α/2/2) := by
  dsimp only
  rw [Fintype.sum_prod_type,← (Equiv.subRight d₀).sum_comp]
  simp only [Equiv.subRight_apply,add_sub_cancel]
  apply weighted_row h q fam.east fam.north (J.root j) (quarter_rate u) b
  intro d i
  simpa only [add_sub_cancel] using v (d-d₀) i

include u fam hc e s

theorem Columns.shifted_rows :
    let x := inCell g f m l (projection h q (J.root j))
    (∀ t ∈ Set.Icc (0:ℝ) 1,
      ∑ z, exp (α/2/2/2 * trip (d₀+z.1) z.2 x) *
        ‖J.spatialFace k c t (D.column h q z d₀) (D.column h q z (d₀-1)) j‖ ≤
        cost29 B α * R^2 * loss R) ∧
    (∀ a, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 →
      ∑ z, exp (α/2/2/2 * trip (d₀+z.1) z.2 x) *
        ‖J.temporalFace k c R t a (D.column h q z d₀) (D.column h q z (d₀-1)) j‖ ≤
        cost29 B α * R^2) := by
  have p := quarter_rate u
  have b := spacePrice_nonneg u.positive α
  have a := timePrice_nonneg u.positive α
  have h₀ := loss_pos s.base s.le
  have h₁ := shellPrice_nonneg p.pos
  constructor
  · intro t ht
    refine le_trans (shifted J j h q fam u d₀ (spacePrice B α * R^2 * loss R)
      (by positivity) (fun z => J.spatialFace k c t (D.column h q z d₀)
        (D.column h q z (d₀-1)) j) ?_) ?_
    swap
    · unfold cost29
      exact (le_add_of_nonneg_right
        (show 0 ≤ timePrice B α * exp 1 * shellPrice (α/2/2) * R^2 * loss R by positivity)).trans_eq
          (by ring)
    intro d i
    have v := D.column_solves hc h q (d,i)
    have a := (fam.entry_at J hc e u d₀ s j d i v).1 t ht
    rw [v.space_eq J hc s d₀ ht] at a
    exact a
  intro i hi t ht hr
  refine le_trans (shifted J j h q fam u d₀ (timePrice B α * R^2)
    (by positivity) (fun z => J.temporalFace k c R t i (D.column h q z d₀)
      (D.column h q z (d₀-1)) j) ?_) ?_
  swap
  · unfold cost29
    exact (le_add_of_nonneg_left
      (show 0 ≤ spacePrice B α * exp 1 * shellPrice (α/2/2) * R^2 by positivity)).trans_eq
        (by ring)
  intro d y
  have v := D.column_solves hc h q (d,y)
  have a := (fam.entry_at J hc e u d₀ s j d y v).2 i hi t ht hr
  rw [v.time_eq J hc s d₀ hi ht hr] at a
  exact a

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
