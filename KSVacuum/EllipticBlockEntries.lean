import KSVacuum.EllipticBlockIntermediate

/-!
# The two impulse responses at every time and every actual half-open cell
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

theorem time_bounds (hj : j < p) :
    0 ≤ SplitTime.time p j ∧ SplitTime.time p j + (p:ℝ)⁻¹ ≤ 1 := by
  have b := time_mem (NeZero.pos p) hj (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
  rw [mul_one] at b
  exact ⟨by unfold SplitTime.time; positivity,b.2⟩

include hc h h' e x y i₀ i₁ d₀ d₁ hh mx my in
theorem entries (s : Source T m) (q : Upper x y hc e H (singleSource s) Z)
    (t : Fin T) (hj : j < p) (z : Site l) :
    let J := coarseRead x y mx my
    let τ := SplitTime.time p j
    magneticCurl 1 l (Z (address p t j)) z =
      spaceEntry h h' hc e J z τ (s.1-t) s.2 ∧
    ∀ i : Fin 3, i ≠ 2 →
      temporalCurl i (Z (address p t j)) (Z (address p t (j+1))) z =
        timeEntry h h' hc e J z (p:ℝ)⁻¹ τ i (s.1-t) s.2 := by
  let J := coarseRead x y mx my
  obtain ⟨r₀,r₁⟩ := q.circulations hc h h' e x y i₀ i₁ d₀ d₁ hh mx my t hj
  have hq := (lifted_unique h h' hc e (singleSource s)
    ((source_least h h' hc e s).minimizes hc)).symm
  obtain ⟨u,v⟩ := time_bounds hj
  have w := scale_level i₀
  have g : -t + s.1 = s.1-t := by abel
  have f : -t-1+s.1 = s.1-t-1 := by abel
  constructor
  · rw [r₀,hq.spatial J w (-t) ⟨u,by linarith [w.radius]⟩]
    simp only [sourceColumn,g,f,J,spaceEntry]
  intro i hi
  rw [r₁ i hi,hq.temporal J w (-t) hi u v]
  simp only [sourceColumn,g,f,J,timeEntry]

include x y i₀ i₁ d₀ d₁ mx my in
omit [NeZero p] in
theorem cell_root (z : Site l) :
    cellRoot g f m ((coarseRead x y mx my).root z) = cellRoot a b m z := by
  change cellRoot g f m (anchor u v N z) = _
  rw [i₀.nested.root i₁.nested d₀.toRepeats d₁.toRepeats,anchor_cell x.toRepeats y.toRepeats]

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
