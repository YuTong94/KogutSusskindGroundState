import KSVacuum.EllipticSegmentFaces

/-!
# Arbitrary absolutely continuous child paths and temporal densities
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

structure TimedPieces (r : ℕ) (c : ℝ) (N : ℕ) [NeZero N] where
  plane : ℕ → Slice N
  path : ∀ j, Timed r c (plane j) (plane (j+1))

namespace TimedPieces
variable (A : TimedPieces r c N)

def reduce : Pieces r c N := ⟨A.plane,fun j => (A.path j).reduce⟩

def value (p : ℕ) := ∑ j ∈ range p, (A.path j).value

def localValue (p : ℕ) (Z : Finset (Site N)) := ∑ j ∈ range p, (A.path j).localValue Z

def Joins (p : ℕ) (Q U : Slice N) := A.reduce.Joins p Q U

def Minimal (p : ℕ) (Q U : Slice N) :=
  A.Joins p Q U ∧ ∀ C : TimedPieces r c N, C.Joins p Q U → A.value p ≤ C.value p

theorem reduce_value (p : ℕ) : A.reduce.value p = A.value p := by
  simp only [Pieces.value,reduce,value,Timed.reduce_value]

theorem reduce_local (p : ℕ) (Z : Finset (Site N)) : A.reduce.localValue p Z = A.localValue p Z := by
  simp only [Pieces.localValue,reduce,localValue,Timed.reduce_local]

include w in
theorem lower (hc : 0 < c) (h : A.Joins p Q U) :
    (p:ℝ)⁻¹ * cellEnergy k c univ Q U ≤ A.value p :=
  (A.reduce.lower w hc h).trans_eq (A.reduce_value p)

variable (c : ℝ) (Q U : Slice N) (b : ℕ → Nodes N) (u : ∀ j, TimeProfile (b j))

def realize : TimedPieces r c N where
  plane := sample w c Q U b
  path j :=
    let a : TimeProfile (component 2 N (sample w c Q U b j).field) :=
      u j
    a.lift ((recover w c Q U b).path j)

theorem realize_reduce : (realize w c Q U b u).reduce = recover w c Q U b := by
  have a : (fun j => ((realize w c Q U b u).path j).reduce) = (recover w c Q U b).path :=
    funext fun j => TimeProfile.recover (Q := sample w c Q U b j)
      (U := sample w c Q U b (j+1)) (u j) ((recover w c Q U b).path j)
  rw [reduce,a]
  rfl

theorem realize_density (j : ℕ) :
    ((realize w c Q U b u).path j).profile.density = (u j).density := by
  rfl

theorem realize_value : (realize w c Q U b u).value p =
    (p:ℝ)⁻¹ * cellEnergy k c univ Q U := by
  rw [← reduce_value,realize_reduce,recover_value]

theorem realize_joins (hb : ∑ j ∈ range p, b j = p • component 2 N Q.field) :
    (realize w c Q U b u).Joins p Q U := by
  rw [Joins,realize_reduce]
  exact recover_joins w c Q U b hb

theorem realize_minimum (hc : 0 < c) (hb : ∑ j ∈ range p, b j = p • component 2 N Q.field) :
    (realize w c Q U b u).Minimal p Q U :=
  ⟨realize_joins w c Q U b u hb,fun C h =>
    (realize_value w c Q U b u).trans_le (C.lower w hc h)⟩

end TimedPieces

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
