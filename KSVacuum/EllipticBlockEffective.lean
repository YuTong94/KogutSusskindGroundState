import KSVacuum.EllipticBlockThrough

/-!
# Exact effective action on intermediate fields and the two minimizing fibers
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

def effective (x : u.Regular l N) (y : v.Regular l N) (hc : 0 < c) (e : scale c ≤ B)
    (Z : Fin (T*p) → Fields l) :=
  energy r c (lifted x y hc e Z)

def Upper (x : u.Regular l N) (y : v.Regular l N) (hc : 0 < c) (e : scale c ≤ B)
    (H : (Fin T → Slice l) → Fin T → Fields m) (Y : Fin T → Fields m)
    (Z : Fin (T*p) → Fields l) :=
  H (pack p Z) = Y ∧ ∀ U, H (pack p U) = Y → effective x y hc e Z ≤ effective x y hc e U

include hf x y hc e in
theorem attain_inner (Z : Fin (T*p) → Fields l) :
    ∃ V, LeastFor r c F Z V ∧ SameCurvature r c (lifted x y hc e Z) V :=
  (Compatible.plain x y (T*p)).transfer hf hc (lifted_minimizes x y hc e Z)

include hf x y hc e in
theorem inner_lower (V : Fin (T*p) → Slice N) :
    effective x y hc e (F V) ≤ energy r c V := by
  obtain ⟨W,q,s⟩ := attain_inner hc e x y hf (F V)
  exact s.total.trans_le (q.2 V rfl)

include hf x y hc e in
theorem inner_value (q : LeastFor r c F Z V) :
    effective x y hc e Z = energy r c V := by
  rw [← q.1]
  obtain ⟨W,b,s⟩ := attain_inner hc e x y hf (F V)
  exact le_antisymm (inner_lower hc e x y hf V) ((q.2 W (b.1.trans q.1)).trans_eq s.total.symm)

include hf x y hc e in
omit [NeZero m] in
theorem two_minima : LeastFor r c (through F H) Y V ↔
    Upper x y hc e H Y (F V) ∧ LeastFor r c F (F V) V := by
  constructor
  · intro a
    have b : LeastFor r c F (F V) V := by
      refine ⟨rfl,fun W hw => a.2 W ?_⟩
      rw [through,hw]
      exact a.1
    refine ⟨⟨a.1,fun Z hz => ?_⟩,b⟩
    obtain ⟨W,q,_⟩ := attain_inner hc e x y hf Z
    rw [inner_value hc e x y hf b,inner_value hc e x y hf q]
    exact a.2 W (by rw [through,q.1]; exact hz)
  rintro ⟨a,b⟩
  refine ⟨a.1,fun W hw => ?_⟩
  rw [← inner_value hc e x y hf b]
  exact (a.2 (F W) hw).trans (inner_lower hc e x y hf W)

include hf x y hc e in
omit [NeZero m] in
theorem successive (q : Upper x y hc e H Y Z) (a : LeastFor r c F Z V) :
    LeastFor r c (through F H) Y V := by
  rw [two_minima hc e x y hf,a.1]
  exact ⟨q,a⟩

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
