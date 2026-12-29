import KSVacuum.EllipticBlockCirculation

/-!
# Composition of successive constrained lifts on both types of faces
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
variable {L o : ℕ} [NeZero o] {R τ : ℝ}
  (J : Readback L N o) (d : Level r L R) (t : Fin T) (hj : j < p)

def SameReadings (r k : ℕ) (c R : ℝ) (J : Readback L N o) (V : Fin (T*p) → Slice N)
    (W : Fin T → Slice N) :=
  ∀ (t : Fin T) (j : ℕ), j < p →
    (∀ τ ∈ Set.Icc (0:ℝ) 1, space r c τ J V t j = J.spatialFace k c (moment p j τ)
      (W (-t)) (W (-t-1))) ∧
    (∀ (i : Fin 3), i ≠ 2 → ∀ τ : ℝ, 0 ≤ τ → τ+R ≤ 1 →
      temporal r c R τ J V t j i =
        J.temporalFace k c ((p:ℝ)⁻¹ * R) (moment p j τ) i (W (-t)) (W (-t-1)))

include hc h h' e d i₀ in
theorem agree {D : Fin (T*p) → Slice N} (q : Direct g f r c Y D) (b : SameCurvature r c V D) :
    SameReadings r k c R J V (lifted h h' hc e Y) := by
  have w := scale_level i₀
  intro t j hj
  constructor
  · intro τ ht
    exact (b.spatial J d (-address p t j) ht).trans (q.space w hc h h' e J d t hj ht)
  intro i hi τ ht hr
  exact (b.temporal J d (-address p t j) hi ht hr).trans (q.time w hc h h' e J d t hj hi ht hr)

include hc h h' e x y i₀ i₁ d₀ d₁ hh d in
theorem Upper.readings (q : Upper x y hc e H Y Z) :
    SameReadings r k c R J (lifted x y hc e Z) (lifted h h' hc e Y) := by
  obtain ⟨D,a,b⟩ := q.direct hc h h' e x y i₀ i₁ d₀ d₁ hh
  exact agree hc h h' e i₀ J d a b

include hc h h' e x y i₀ i₁ d₀ d₁ hf hh d in
theorem product_readings (q : Upper x y hc e H Y Z) (b : LeastFor r c F Z V) :
    SameReadings r k c R J V (lifted h h' hc e Y) := by
  obtain ⟨D,a,v⟩ := compare (scale_level i₀) hc h h' x y i₀ i₁ d₀ d₁ hf hh
    (successive hc e x y hf q b)
  exact agree hc h h' e i₀ J d a v

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
