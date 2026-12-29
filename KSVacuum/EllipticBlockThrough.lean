import KSVacuum.EllipticBlockRule

/-!
# Arbitrary outgoing linear connectors at both stages change only an exact field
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

def through (F : (Fin (T*p) → Slice N) → Fin (T*p) → Fields l)
    (H : (Fin T → Slice l) → Fin T → Fields m) (V : Fin (T*p) → Slice N) :=
  H (pack p (F V))

def directRead (p : ℕ) [NeZero p] (g f : AxisMap k) (m : ℕ) (V : Fin (T*p) → Slice N) :=
  reads g f m (compress p V)

theorem unit_level (p : ℕ) [NeZero p] : Level p 1 (p:ℝ)⁻¹ :=
  Level.of_ratio (NeZero.pos p) (NeZero.pos p) (one_mul p).symm

include w h h' in
theorem direct_compatible :
    Compatible r (directRead p g f m (N := N) (T := T)) (directRead p g f m) where
  difference V := (Compatible.plain h h' T).difference (compress p V)
  onto V z := by
    obtain ⟨q,a⟩ := (Compatible.plain h h' T).onto (compress p V) z
    refine ⟨distribute p q,?_⟩
    rw [directRead,compress_exact V w,retain_onto]
    exact a

include x y i₀ i₁ d₀ d₁ hf hh in
theorem through_compatible :
    Compatible r (through F H) (directRead p g f m) where
  difference V := by
    obtain ⟨z,j⟩ := hf.difference V
    obtain ⟨q,t⟩ := hh.difference (pack p (F V))
    refine ⟨(fun t => M a b l m (retain p z t)) + q,?_⟩
    rw [through,t,j,pack_add,pack_exact (unit_level p),reads_add,gradient_reads d₀ d₁,
      pack_read i₀ i₁ x.toRepeats y.toRepeats,directRead,exact_add,add_assoc]
  onto V z := by
    obtain ⟨q,t⟩ := hh.onto (pack p (F V)) z
    obtain ⟨d,j⟩ := hf.onto V (distribute p q)
    refine ⟨d,?_⟩
    rw [through,j,pack_add,pack_exact (unit_level p),retain_onto,t,through]

include w hc h h' x y i₀ i₁ d₀ d₁ hf hh in
theorem compare (q : LeastFor r c (through F H) Y V) :
    ∃ D, Direct g f r c Y D ∧ SameCurvature r c V D :=
  (through_compatible x y i₀ i₁ d₀ d₁ hf hh).transfer (direct_compatible w h h') hc q

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
