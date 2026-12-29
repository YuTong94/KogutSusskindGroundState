import KSVacuum.EllipticPeriodicBoundary

/-!
# Actual interior electric and magnetic estimates for square images of any cover source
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
variable {X Y : VectorField (Rect T N N) 2}

def controlled (k : ℕ) (α H : ℝ) (S : Fin T → Slice N) :=
  ∀ d, Boundary (S d) k α (H * exp (-α * timeDistance d)) (0,0)

def cost (B H : ℝ) := (magneticCost B + electricCost B) * (H * exp 2)

theorem cost_nonneg (p : 0 < B) (q : 0 ≤ H) : 0 ≤ cost B H :=
  mul_nonneg (add_nonneg (magneticCost_pos p).le (electricCost_pos p).le)
    (mul_nonneg q (exp_pos _).le)

omit [NeZero T] in
theorem nearby (r : Rate B α) (p : 0 ≤ H) (j : controlled k α H S)
    (d i : Fin T) (w : timeDistance d ≤ timeDistance i + 2) :
    Boundary (S i) k α (H * exp 2 * exp (-α * timeDistance d)) (0,0) := by
  apply (j i).mono
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) p
  have q : (timeDistance d:ℝ) ≤ timeDistance i + 2 := by exact_mod_cast w
  linarith [mul_le_mul_of_nonneg_left q r.pos.le,r.bound.2]

theorem estimates (hk : 0 < k) (w : k ≤ N) (hc : 0 < c) (e : scale c ≤ B)
    (r : Rate B α) (p : 0 ≤ H) (j : controlled k α H S) (s : Stationary k c S)
    (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let A := cost B H * exp (-α * timeDistance d)
    Squares (Elliptic.magnetic k c t (S d) (S (d-1))) k α A (0,0) ∧
    ∀ i, i ≠ 2 → Fine (slabVelocity k c t i (S d) (S (d-1))) k α A (0,0) := by
  have a := (time_neighbor (d-1)).2
  have b := (time_neighbor (d-1-1)).2
  rw [sub_add_cancel] at a b
  have x := nearby r p j d
  have x₀ := x d (by omega)
  have xm := x (d+1) (by have := (time_neighbor d).1; omega)
  have x₁ := x (d-1) (by omega)
  have x₂ := x (d-1-1) (by omega)
  have z := trace hc (s.spatial (d-1))
  rw [sub_add_cancel] at z
  have n := mul_nonneg (mul_nonneg p (exp_pos 2).le) (exp_pos (-α * timeDistance d)).le
  dsimp only [cost]
  rw [mul_assoc]
  refine ⟨(magnetic_bound hk w r hc e ht xm x₀ x₁ x₂ (trace hc (s.spatial d)) z).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (electricCost_pos r.positive).le) n),?_⟩
  intro i hi
  rw [← velocity_formula s hc d ht hi]
  exact (electric_bound hk w r hc e ht xm x₀ x₁ x₂ i).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (magneticCost_pos r.positive).le) n)

def originCost (B α : ℝ) := √(3*(budget α * globalCost B)) + boundaryCost B * budget α

theorem origin_nonneg (B α : ℝ) : 0 ≤ originCost B α :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (boundaryCost_nonneg _) (budget_nonneg _))

theorem controls {D : Coeff} (a : Energy.Source k c B α D) (u : 0 < α)
    (hk : 0 < k) (w : k ≤ N) (hc : 0 < c) :
    controlled k (α/2) (originCost B α)
      (history k c (periodicField T N N a.abs)) := by
  obtain ⟨v,b⟩ := a.images (T := T) u hk hc w w
  apply plane_boundary hk _ b (mul_nonneg (boundaryCost_nonneg _) (budget_nonneg _))
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact v

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
