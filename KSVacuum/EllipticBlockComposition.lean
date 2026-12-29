import KSVacuum.EllipticBlockRows

/-!
# Composition and the common constants in the two finite-grid estimates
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

structure Composes (h : g.Regular m N) (h' : f.Regular m N)
    (x : u.Regular l N) (y : v.Regular l N) (a b : AxisMap p)
    (hc : 0 < c) (e : scale c ≤ B) (γ C : ℝ) : Prop where
  attain : ∀ (T : ℕ) [NeZero T] (H : (Fin T → Slice l) → Fin T → Fields m),
    Compatible p H (reads a b m) → ∀ Y, ∃ Z : Fin (T*p) → Fields l, Upper x y hc e H Y Z
  bounds : ∀ (T : ℕ) [NeZero T] (H : (Fin T → Slice l) → Fin T → Fields m),
    Compatible p H (reads a b m) → ∀ Z : Source T m → Fin (T*p) → Fields l,
    (∀ s, Upper x y hc e H (singleSource s) (Z s)) → Rows a b γ C Z
  cells : ∀ (T : ℕ) [NeZero T] (H : (Fin T → Slice l) → Fin T → Fields m),
    Compatible p H (reads a b m) → ∀ (Y : Fin T → Fields m) (Z : Fin (T*p) → Fields l),
    Upper x y hc e H Y Z → ∀ (t : Fin T) (s : Site m),
      assignedValue h h' hc e Y s t =
        p * ∑ j ∈ range p, ∑ z ∈ cellSites a b l s, assignedValue x y hc e Z z (address p t j)
  faces : ∀ (T : ℕ) [NeZero T] (H : (Fin T → Slice l) → Fin T → Fields m),
    Compatible p H (reads a b m) → ∀ F : (Fin (T*p) → Slice N) → Fin (T*p) → Fields l,
    Compatible r F (reads u v l) → ∀ (Y : Fin T → Fields m) (Z : Fin (T*p) → Fields l) V,
    Upper x y hc e H Y Z → LeastFor r c F Z V →
    ∀ (L o : ℕ) [NeZero o] (J : Readback L N o) (R : ℝ), Level r L R →
      SameReadings r k c R J V (lifted h h' hc e Y)

include i₀ i₁ d₀ d₁ in
theorem compose {γ C : ℝ} (mx : ColumnMass u l N) (my : ColumnMass v l N)
    (q : Intermediate h h' hc e γ C) : Composes h h' x y a b hc e γ C where
  attain _ _ _ hh := exists_upper hc h h' e x y i₀ i₁ d₀ d₁ hh
  bounds _ _ _ hh := rows hc h h' e x y i₀ i₁ d₀ d₁ hh mx my q
  cells _ _ _ hh _ _ a := a.cells hc h h' e x y i₀ i₁ d₀ d₁ hh
  faces _ _ _ hh _ hf _ _ _ q b _ _ _ J _ d :=
    product_readings hc h h' e x y i₀ i₁ d₀ d₁ hf hh J d q b

theorem finite_composition {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C A : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ A ∧
    ∀ {k r p m l N : ℕ} [NeZero p] [NeZero N] [NeZero m] [NeZero l]
      {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
      (h : g.Regular m N) (h' : f.Regular m N) (x : u.Regular l N) (y : v.Regular l N),
    Cascade g u a → Cascade f v b → a.Regular m l → b.Regular m l →
    ColumnMass g m N → ColumnMass f m N → ColumnMass u l N → ColumnMass v l N →
    ∀ {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      let hc := h₀.trans_le q.1
      let e := (compact_parameters h₀ q 0).aspect
      Composes h h' x y a b hc e γ C ∧ PositiveCells h h' hc e γ A ∧
        PositiveCells x y hc e γ A := by
  have p₀ := h₀.trans_le h₁
  obtain ⟨α,w,u⟩ := boundary_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨α/2,_,_,half_pos w.pos,faceCost_nonneg w,cellNormCost_nonneg w.positive α,?_⟩
  intro k r p m l N _ _ _ _ g f u₀ v₀ a b h h' x y i₀ i₁ d₀ d₁ m₀ m₁ mx my c q
  have j := intermediate h h' (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect w u m₀ m₁
  exact ⟨compose _ h h' _ x y i₀ i₁ d₀ d₁ mx my j,positive_cells _ _ _ _ w u m₀ m₁,
    positive_cells _ _ _ _ w u mx my⟩

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
