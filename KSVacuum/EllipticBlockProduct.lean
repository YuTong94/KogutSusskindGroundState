import KSVacuum.EllipticBlockEffective

/-!
# Existence and uniqueness of intermediate action and curvature for successive lifts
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

omit [NeZero p] in
theorem scale_level (h : Cascade g u a) : Level k r (p:ℝ)⁻¹ :=
  Level.of_ratio g.large a.large h.units

include hc h h' e x y i₀ i₁ d₀ d₁ hh in
theorem exists_upper (Y : Fin T → Fields m) : ∃ Z : Fin (T*p) → Fields l, Upper x y hc e H Y Z := by
  have w := scale_level i₀
  have c₀ := Compatible.plain x y (T*p)
  have q := direct_expand w hc (lifted_minimizes h h' hc e Y)
  obtain ⟨V,a,_⟩ := (direct_compatible (T := T) w h h').transfer
    (through_compatible x y i₀ i₁ d₀ d₁ c₀ hh) hc q
  exact ⟨_,((two_minima hc e x y c₀).mp a).1⟩

include hc h h' e x y i₀ i₁ d₀ d₁ hh in
theorem Upper.direct (q : Upper x y hc e H Y Z) :
    ∃ D, Direct g f r c Y D ∧ SameCurvature r c (lifted x y hc e Z) D := by
  have hf := Compatible.plain x y (T*p)
  have b := successive hc e x y hf q (lifted_minimizes x y hc e Z)
  exact compare (scale_level i₀) hc h h' x y i₀ i₁ d₀ d₁ hf hh b

include hc h h' e x y i₀ i₁ d₀ d₁ hh in
theorem Upper.value (q : Upper x y hc e H Y Z) :
    energy k c (lifted h h' hc e Y) = p * effective x y hc e Z := by
  obtain ⟨D,d,b⟩ := q.direct hc h h' e x y i₀ i₁ d₀ d₁ hh
  obtain ⟨u,a⟩ := (direct_iff (scale_level i₀) hc).mp d
  rw [effective,b.total,← a,(lifted_unique h h' hc e Y u).total,
    ← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p),one_mul]

include hc h h' e x y i₀ i₁ d₀ d₁ hh in
theorem Upper.cells (q : Upper x y hc e H Y Z) (t : Fin T) (s : Site m) :
    assignedValue h h' hc e Y s t =
      p * ∑ j ∈ range p, ∑ z ∈ cellSites a b l s, assignedValue x y hc e Z z (address p t j) := by
  obtain ⟨D,d,b₀⟩ := q.direct hc h h' e x y i₀ i₁ d₀ d₁ hh
  rw [d.assigned (scale_level i₀) hc h h' e,
    i₀.nested.sites i₁.nested d₀.toRepeats d₁.toRepeats]
  refine congrArg ((p:ℝ) * ·) (sum_congr rfl fun j _ => ?_)
  rw [← b₀.local_energy,← energy_group]
  exact sum_congr rfl fun z _ => by
    simpa only [neg_neg] using (assigned_value x y hc e Z z (-address p t j)).symm

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
