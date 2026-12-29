import KSVacuum.EllipticBlockEntries

/-!
# Both absolute weighted row estimates for any intermediate minima at every time
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime

variable {F : (Fin (T*p) → Slice N) → Fin (T*p) → Fields l}
  {H : (Fin T → Slice l) → Fin T → Fields m} {Y : Fin T → Fields m}
  {Z : Fin (T*p) → Fields l} {V : Fin (T*p) → Slice N}
  (w : Level k r (p:ℝ)⁻¹) (hc : 0 < c)
  (h : g.Regular m N) (h' : f.Regular m N) (e : scale c ≤ B)
  (x : u.Regular l N) (y : v.Regular l N)
  (i₀ : Cascade g u a) (i₁ : Cascade f v b)
  (d₀ : a.Regular m l) (d₁ : b.Regular m l)
  (hf : Compatible r F (reads u v l)) (hh : Compatible p H (reads a b m))
variable (mx : ColumnMass u l N) (my : ColumnMass v l N)

def relative (t : Fin T) (s : Source T m) : Source T m := (s.1-t,s.2)

theorem relative_sum (t : Fin T) (U : Fin T → Link m → ℝ) :
    ∑ s : Source T m, U (s.1-t) s.2 = ∑ d, ∑ i, U d i := by
  rw [Fintype.sum_prod_type]
  exact Equiv.sum_comp (Equiv.subRight t) (fun d => ∑ i, U d i)

def Rows (a b : AxisMap p) (γ C : ℝ) (Z : Source T m → Fin (T*p) → Fields l) :=
  ∀ (z : Site l) (t : Fin T) (j : ℕ), j < p →
    let root := cellRoot a b m z
    let w := fun s => exp (γ * trip root (relative t s))
    (∑ s, w s * ‖magneticCurl 1 l (Z s (address p t j)) z‖ ≤
      C * (p:ℝ)⁻¹^2 * (1+log p)) ∧
    ∀ i : Fin 3, i ≠ 2 →
      ∑ s, w s * ‖temporalCurl i (Z s (address p t j)) (Z s (address p t (j+1))) z‖ ≤
        C * (p:ℝ)⁻¹^2

include hc h h' e x y i₀ i₁ d₀ d₁ hh mx my in
theorem rows {γ C : ℝ} (q : Intermediate h h' hc e γ C)
    (Z : Source T m → Fin (T*p) → Fields l)
    (a₀ : ∀ s, Upper x y hc e H (singleSource s) (Z s)) :
    Rows a b γ C Z := by
  intro z t j hj
  let J := coarseRead x y mx my
  have r₀ := q r l p T (NeZero.pos p) i₀.units J z
  have r (s : Source T m) := entries hc h h' e x y i₀ i₁ d₀ d₁ hh mx my s (a₀ s) t hj z
  have j₀ : cellRoot g f m (J.root z) = cellRoot a b m z :=
    cell_root x y i₀ i₁ d₀ d₁ mx my z
  obtain ⟨ht,hr⟩ := time_bounds hj
  have w := scale_level i₀
  constructor
  · have z₀ := r₀.1 _ (show SplitTime.time p j ∈ Set.Icc (0:ℝ) 1 by
      exact ⟨ht,by linarith [w.radius]⟩)
    rw [j₀,← relative_sum t] at z₀
    simp only [fun s => (r s).1]
    exact z₀
  intro i hi
  have z₁ := r₀.2 i hi _ ht hr
  rw [j₀,← relative_sum t] at z₁
  simp only [fun s => (r s).2 i hi]
  exact z₁

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
