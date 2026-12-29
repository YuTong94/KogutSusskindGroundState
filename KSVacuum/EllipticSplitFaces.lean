import KSVacuum.EllipticSplitTimed

/-!
# Every minimizing subdivision reproduces the same intermediate circulations
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {p : ℕ} {Z : Finset (Site N)}

namespace SplitTime
variable (w : Level k r (p:ℝ)⁻¹)

namespace TimedPieces
variable (A : TimedPieces r c N) (hc : 0 < c) (h : A.Minimal p Q U)

def canonical (c : ℝ) (Q U : Slice N) :=
  realize w c Q U (fun _ => component 2 N Q.field) (fun _ => .flat _)

theorem canonical_joins (c : ℝ) (Q U : Slice N) : (canonical w c Q U).Joins p Q U :=
  realize_joins w c Q U _ _ (by rw [sum_const,card_range])

theorem canonical_value (c : ℝ) (Q U : Slice N) :
    (canonical w c Q U).value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U := realize_value ..

include w hc in
theorem minimal_iff : A.Minimal p Q U ↔
    A.Joins p Q U ∧ A.value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U := by
  constructor
  · intro q
    exact ⟨q.1,le_antisymm ((q.2 _ (canonical_joins w c Q U)).trans_eq (canonical_value w c Q U))
      (A.lower w hc q.1)⟩
  rintro ⟨q,a⟩
  exact ⟨q,fun C e => a.trans_le (C.lower w hc e)⟩

include w hc h in
theorem reduced_min : A.reduce.value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U :=
  (A.reduce_value p).trans (((A.minimal_iff w hc).mp h).2)

include w hc h in
theorem local_minimum (Z : Finset (Site N)) : cellEnergy k c Z Q U = p * A.localValue p Z := by
  rw [← reduce_local,A.reduce.local_minimum w hc h.1 (A.reduced_min w hc h),
    ← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (count w).ne'),one_mul]

variable {m : ℕ} [NeZero m] (J : Readback l N m) (d : Level r l R)
  {j : ℕ} (hj : j < p)

include w hc h d hj in
theorem spatial (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    (A.path j).spatialFace J t =
      J.spatialFace k c (time p j + (p:ℝ)⁻¹*t) Q U := by
  rw [← Timed.reduce_spatial J _ d]
  exact (part w c Q U j).spatial J (A.reduce.path j) (A.reduce.shift Q j)
    (fun hi ht => A.reduce.path_eq w hc h.1 (A.reduced_min w hc h) hj hi ht) d ht

include w hc h d hj in
theorem temporal (hi : i ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    (A.path j).temporalFace J R t i =
      J.temporalFace k c ((p:ℝ)⁻¹*R) (time p j + (p:ℝ)⁻¹*t) i Q U := by
  rw [← Timed.reduce_temporal J _ d hi ht hr]
  exact (part w c Q U j).temporal J (A.reduce.path j) (A.reduce.shift Q j)
    (fun hi ht => A.reduce.path_eq w hc h.1 (A.reduced_min w hc h) hj hi ht) d hi ht hr

end TimedPieces

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
