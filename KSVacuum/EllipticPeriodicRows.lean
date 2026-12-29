import KSVacuum.EllipticPeriodicShell

/-!
# Both inequalities in (29) for arbitrary independent rectangular periods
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
variable {g' f' : AxisMap k} {x y τ : ℤ}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
variable {r o : ℕ} [NeZero o] {i₀ : Fin 3} (J : Readback r L o)
variable [NeZero m] [NeZero l] (fam : Family g f m l N M c B α)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)

def cost29 (B α : ℝ) := (spacePrice B α + timePrice B α) * exp 1 * shellPrice (α/2/2)

theorem quarter_rate (u : Rate B α) : Rate B (α/2/2) :=
  u.smaller (half_pos (half_pos u.pos)) (by linarith [u.pos])

theorem cost29_nonneg (u : Rate B α) : 0 ≤ cost29 B α :=
  mul_nonneg (mul_nonneg (add_nonneg (spacePrice_nonneg u.positive _)
    (timePrice_nonneg u.positive _)) (exp_pos _).le) (shellPrice_nonneg (quarter_rate u).pos)

def RowsUnder (g f : AxisMap k) (m l : ℕ) [NeZero m] [NeZero l]
    (h : N ∣ L) (q : M ∣ L) (c γ C : ℝ)
    (allowed : ∀ {T : ℕ} [NeZero T] {Y : VectorField (Rect T N M) 2},
      Coeff → RectPath h q k c Y → Prop) :=
  ∀ {r o T : ℕ} [NeZero o] [NeZero T] {R : ℝ}, Level k r R →
    ∀ (J : Readback r L o) (j : Site o)
      (X : Fin T → Edge m l → VectorField (Rect T N M) 2)
      (A : ∀ d i, RectPath h q k c (X d i)),
      (∀ d i, allowed (target d i) (A d i)) →
      let x := inCell g f m l (projection h q (J.root j))
      (∀ t ∈ Set.Icc (0:ℝ) 1,
        ∑ d, ∑ i, exp (γ * trip d i x) * ‖((A d i).path 0).spatialFace J t j‖ ≤
          C * R^2 * loss R) ∧
      (∀ a, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 →
        ∑ d, ∑ i, exp (γ * trip d i x) * ‖((A d i).path 0).temporalFace J R t a j‖ ≤ C * R^2)

abbrev Rows (g f : AxisMap k) (m l : ℕ) [NeZero m] [NeZero l]
    (h : N ∣ L) (q : M ∣ L) (c γ C : ℝ) :=
  RowsUnder g f m l h q c γ C (fun F A => Solves g f F A)

include fam hc e u in
theorem Family.rows (h : N ∣ L) (q : M ∣ L) :
    Rows g f m l h q c (α/2/2/2) (cost29 B α) := by
  intro r o T _ _ R s J j X A v
  have z (d : Fin T) (i : Edge m l) := fam.entry J hc e u s j d i (v d i)
  have p := quarter_rate u
  have b := spacePrice_nonneg u.positive α
  have a := timePrice_nonneg u.positive α
  have h₀ := loss_pos s.base s.le
  have h₁ := shellPrice_nonneg p.pos
  constructor
  · intro t ht
    refine (weighted_row h q fam.east fam.north (J.root j) p
      (C := spacePrice B α * R^2 * loss R) (by positivity)
      (fun d i => ((A d i).path 0).spatialFace J t j) (fun d i => (z d i).1 t ht)).trans ?_
    unfold cost29
    exact (le_add_of_nonneg_right
      (show 0 ≤ timePrice B α * exp 1 * shellPrice (α/2/2) * R^2 * loss R by positivity)).trans_eq
        (by ring)
  intro i₀ hi t ht hr
  refine (weighted_row h q fam.east fam.north (J.root j) p
    (C := timePrice B α * R^2) (by positivity)
    (fun d i => ((A d i).path 0).temporalFace J R t i₀ j) (fun d i => (z d i).2 i₀ hi t ht hr)).trans ?_
  unfold cost29
  exact (le_add_of_nonneg_left
    (show 0 ≤ spacePrice B α * exp 1 * shellPrice (α/2/2) * R^2 by positivity)).trans_eq
      (by ring)

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
