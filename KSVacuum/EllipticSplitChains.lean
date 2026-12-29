import KSVacuum.EllipticSplitFaces

/-!
# Minimization over cyclic histories of subdivided slabs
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

variable {T : ℕ} [NeZero T] {W : Fin T → Slice N}
  {m : ℕ} [NeZero m] {g f : AxisMap k} {Y : Fin T → Fields m} {P : Fin T → Routes g f m N}

structure Chain (r p : ℕ) (c : ℝ) (W : Fin T → Slice N) where
  trial : Fin T → TimedPieces r c N
  joins : ∀ d, (trial d).Joins p (W d) (W (d-1))

namespace Chain
variable (A : Chain r p c W)

def value := ∑ d, (A.trial d).value p

def canonical (c : ℝ) (W : Fin T → Slice N) : Chain r p c W where
  trial d := TimedPieces.canonical w c (W d) (W (d-1))
  joins _ := TimedPieces.canonical_joins w c _ _

theorem canonical_value (c : ℝ) (W : Fin T → Slice N) :
    (canonical w c W).value = (p:ℝ)⁻¹ * energy k c W := by
  simp only [value,canonical,TimedPieces.canonical_value,energy,Finset.mul_sum]

include w in
theorem lower (hc : 0 < c) : (p:ℝ)⁻¹ * energy k c W ≤ A.value := by
  rw [value,energy,Finset.mul_sum]
  exact sum_le_sum fun d _ => (A.trial d).lower w hc (A.joins d)

include w in
theorem optimal (hc : 0 < c) : A.value = (p:ℝ)⁻¹ * energy k c W ↔
    ∀ d, (A.trial d).Minimal p (W d) (W (d-1)) := by
  rw [value,energy,Finset.mul_sum,eq_comm,
    sum_eq_sum_iff_of_le (fun d _ => (A.trial d).lower w hc (A.joins d))]
  exact ⟨fun u d => ((A.trial d).minimal_iff w hc).mpr
    ⟨A.joins d,(u d (mem_univ _)).symm⟩,fun u d _ =>
      (((A.trial d).minimal_iff w hc).mp (u d)).2.symm⟩

def Least (P : Fin T → Routes g f m N) (Y : Fin T → Fields m) :=
  connectedRead P W = Y ∧ ∀ (V : Fin T → Slice N) (D : Chain r p c V),
    connectedRead P V = Y → A.value ≤ D.value

include w in
omit [NeZero m] in
theorem least_iff (hc : 0 < c) : A.Least P Y ↔
    ConnectedLeast P Y (arcs k c W) ∧ (∀ d, (A.trial d).Minimal p (W d) (W (d-1))) := by
  constructor
  · intro q
    have e : A.value = (p:ℝ)⁻¹ * energy k c W := le_antisymm
      ((q.2 W (canonical w c W) q.1).trans_eq (canonical_value w c W)) (A.lower w hc)
    refine ⟨⟨q.1,fun V C hV => ?_⟩,(A.optimal w hc).mp e⟩
    have b := q.2 V (canonical w c V) hV
    rw [canonical_value,e] at b
    rw [arcs_action]
    exact (le_of_mul_le_mul_left b w.radius).trans (action_lower hc _)
  rintro ⟨q,h⟩
  refine ⟨q.1,fun V D hV => ?_⟩
  have b := q.2 V (arcs k c V) hV
  rw [arcs_action,arcs_action] at b
  rw [(A.optimal w hc).mpr h]
  exact (mul_le_mul_of_nonneg_left b w.radius.le).trans (D.lower w hc)

end Chain

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
