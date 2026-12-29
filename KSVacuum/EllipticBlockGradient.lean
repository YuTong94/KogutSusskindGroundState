import KSVacuum.EllipticBlockPacking

/-!
# Temporal aggregation takes exact differences to exact differences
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

omit [NeZero N] in
theorem slice_ext {P Q : Slice N} (a : P.field = Q.field) (b : P.force = Q.force) : P = Q := by
  cases P; cases Q
  congr

variable (X Y : Fin (T*p) → Fields N) (V : Fin (T*p) → Slice N)

omit [NeZero N] in
theorem pack_add : pack p (X+Y) = pack p X + pack p Y := by
  funext d
  have e : forward (pack p (X+Y)) (-d) = forward (pack p X) (-d) + forward (pack p Y) (-d) := by
    apply field_ext
    intro i
    rw [map_add]
    by_cases hi : i = 2
    · subst i
      simp only [pack_time,meanTime,Pi.add_apply,map_add,sum_add_distrib,smul_add]
    rw [pack_space _ _ hi,pack_space _ _ hi,pack_space _ _ hi,Pi.add_apply,map_add]
  simp only [forward,neg_neg] at e
  apply slice_ext
  · exact e
  · change (0:Fields N) = 0 + 0
    rw [add_zero]

omit [NeZero T] [NeZero p] [NeZero N] in
theorem forward_add (U : Fin (T*p) → Slice N) :
    forward (V+U) = forward V + forward U := by
  funext t
  rw [forward,Pi.add_apply,Slice.field_add]
  rfl

def retain (p : ℕ) [NeZero p] (z : Fin (T*p) → Nodes N) (t : Fin T) :=
  (p:ℂ)⁻¹ • z (address p t 0)

def distribute (p : ℕ) [NeZero p] (z : Fin T → Nodes N) :=
  hold p (fun t => (p:ℂ) • z t)

omit [NeZero N] in
theorem retain_onto (z : Fin T → Nodes N) : retain p (distribute p z) = z := by
  funext t
  rw [retain,distribute,hold_at _ _ (NeZero.pos p),inv_smul_smul₀ (by exact_mod_cast NeZero.ne p)]

omit [NeZero N] in
theorem time_sum (z : Fin (T*p) → Nodes N) (t : Fin T) :
    ∑ j ∈ range p, component 2 N (exactField r z (address p t j)) =
      z (address p (t+1) 0) - z (address p t 0) := by
  simp only [exactField,time_gradient,← address_next]
  rw [sum_range_sub (fun j => z (address p t j)),address_last]

omit [NeZero N] in
theorem pack_exact (w : Level k r (p:ℝ)⁻¹) (z : Fin (T*p) → Nodes N) :
    pack p (exactField r z) = exactSlices k (retain p z) := by
  funext d
  apply slice_ext
  · apply field_ext
    intro i
    have a : component i N (forward (pack p (exactField r z)) (-d)) =
        component i N (exactField k (retain p z) (-d)) := by
      by_cases hi : i = 2
      · subst i
        rw [pack_time,meanTime,time_sum,exactField,time_gradient,retain,retain,smul_sub]
      rw [pack_space _ _ hi,exactField,exactField,spatial_gradient _ _ _ hi,
        spatial_gradient _ _ _ hi,w.difference,retain,map_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    rw [forward,neg_neg] at a
    exact a
  · rfl

omit [NeZero N] in
theorem compress_exact (w : Level k r (p:ℝ)⁻¹) (z : Fin (T*p) → Nodes N) :
    compress p (V + exactSlices r z) = compress p V + exactSlices k (retain p z) := by
  have a : forward (exactSlices r z) = exactField r z := by
    funext t
    simp only [forward,exactSlices,neg_neg]
  rw [compress,forward_add,a,pack_add,pack_exact w,compress]

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
