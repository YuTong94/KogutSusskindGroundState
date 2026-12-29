import KSVacuum.EllipticBlockProduct

/-!
# Comparison of all refined circulations with the canonical coarse lift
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

def moment (p j : ℕ) (τ : ℝ) := SplitTime.time p j + (p:ℝ)⁻¹*τ

def space (r : ℕ) (c τ : ℝ) (J : Readback L N o) (V : Fin (T*p) → Slice N) (t : Fin T) (j : ℕ) :=
  J.spatialFace r c τ (V (-address p t j)) (V (-address p t j-1))

def temporal (r : ℕ) (c R τ : ℝ) (J : Readback L N o) (V : Fin (T*p) → Slice N)
    (t : Fin T) (j : ℕ) (i : Fin 3) :=
  J.temporalFace r c R τ i (V (-address p t j)) (V (-address p t j-1))

omit [NeZero p] in
theorem refine_level (w : Level k r (p:ℝ)⁻¹) (d : Level r L R) :
    Level k L ((p:ℝ)⁻¹*R) :=
  ⟨d.pos,d.size.trans w.size,by rw [← mul_assoc,w.units,d.units]⟩

include w hc d hj in
theorem space_from_compression {W : Fin T → Slice N}
    (a : (p:ℝ)⁻¹ * energy k c (compress p V) = energy r c V)
    (b : SameCurvature k c (compress p V) W)
    (ht : τ ∈ Set.Icc (0:ℝ) 1) :
    space r c τ J V t j = J.spatialFace k c (moment p j τ)
      (W (-t)) (W (-t-1)) := by
  have v := b.spatial J (refine_level w d) (-t)
    (time_mem (NeZero.pos p) hj ht)
  refine Eq.trans ?_ v
  let C := pieces r c V t
  let P := compress p V (-t)
  let D := compress p V (-t-1)
  have z := (part w c P D j).spatial J (C.path j) (C.shift P j)
    (fun i s => C.path_eq w hc (joins r c V t) (slab_eq V w hc a t) hj i s) d (show τ ∈ Set.uIcc (0:ℝ) 1 by rwa [Set.uIcc_of_le zero_le_one])
  have n : plane V t (j+1) = V (-address p t j-1) := by
    rw [plane,address_next,neg_add,sub_eq_add_neg]
  change J.spatialFace r c τ (plane V t j) (plane V t (j+1)) =
    J.spatialFace k c (moment p j τ) P D at z
  rw [n] at z
  exact z

include w hc d hj in
theorem time_from_compression {W : Fin T → Slice N}
    (a : (p:ℝ)⁻¹ * energy k c (compress p V) = energy r c V)
    (b : SameCurvature k c (compress p V) W)
    (hi : i ≠ 2) (ht : 0 ≤ τ) (hr : τ+R ≤ 1) :
    temporal r c R τ J V t j i = J.temporalFace k c ((p:ℝ)⁻¹*R) (moment p j τ) i
      (W (-t)) (W (-t-1)) := by
  have v := b.temporal J (refine_level w d) (-t) hi
    (time_mem (NeZero.pos p) hj ⟨ht,by linarith [d.radius]⟩).1
    (time_le (NeZero.pos p) hj ht hr d.radius.le)
  refine Eq.trans ?_ v
  let C := pieces r c V t
  let P := compress p V (-t)
  let D := compress p V (-t-1)
  have z := (part w c P D j).temporal J (C.path j) (C.shift P j)
    (fun i s => C.path_eq w hc (joins r c V t) (slab_eq V w hc a t) hj i s) d hi ht hr
  have n : plane V t (j+1) = V (-address p t j-1) := by
    rw [plane,address_next,neg_add,sub_eq_add_neg]
  change J.temporalFace r c R τ i (plane V t j) (plane V t (j+1)) =
    J.temporalFace k c ((p:ℝ)⁻¹*R) (moment p j τ) i P D at z
  rw [n] at z
  exact z

include w hc h h' e d hj in
theorem Direct.space (q : Direct g f r c Y V) (ht : τ ∈ Set.Icc (0:ℝ) 1) :
    space r c τ J V t j = J.spatialFace k c (moment p j τ)
      (lifted h h' hc e Y (-t)) (lifted h h' hc e Y (-t-1)) := by
  obtain ⟨u,a⟩ := (direct_iff w hc).mp q
  exact space_from_compression w hc J d t hj a (lifted_unique h h' hc e Y u) ht

include w hc h h' e d hj in
theorem Direct.time (q : Direct g f r c Y V) (hi : i ≠ 2) (ht : 0 ≤ τ) (hr : τ+R ≤ 1) :
    temporal r c R τ J V t j i = J.temporalFace k c ((p:ℝ)⁻¹*R) (moment p j τ) i
      (lifted h h' hc e Y (-t)) (lifted h h' hc e Y (-t-1)) := by
  obtain ⟨u,a⟩ := (direct_iff w hc).mp q
  exact time_from_compression w hc J d t hj a (lifted_unique h h' hc e Y u) hi ht hr

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
