import KSVacuum.RectTreeGap
import KSVacuum.RectTreeRestriction

/-!
# Rooted real tensor slots on the infinite cover with actual endpoint radius
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Finset Real
variable {d L : ℕ} {α C : ℝ}

abbrev Slot := Index × Fin 3
abbrev Slots (d : ℕ) := Fin d → Slot
abbrev Coefficient (d : ℕ) := Energy.Lattice → Slots d → ℝ

def distance (v : Energy.Lattice) (e : Index) : ℕ :=
  let z := displace v (origin e)
  Finset.univ.sup fun i : Fin 3 =>
    max (z i).natAbs ((advanceAt e.2.1 z 1) i).natAbs

def reach (v : Energy.Lattice) (I : Slots d) :=
  Finset.univ.sup fun i => distance v (I i).1

def weight (α : ℝ) (v : Energy.Lattice) (I : Slots d) :=
  Real.exp (α * reach v I)

def Controlled (F : Coefficient d) (α C : ℝ) : Prop := ∀ v,
  Summable (fun I => weight α v I * |F v I|) ∧
    (∑' I, weight α v I * |F v I|) ≤ C

theorem in_radius (e : Index) :
    Size (displace v (origin e)) e.2.1 (distance v e) := by
  let z := displace v (origin e)
  have w (i : Fin 3) :
      max (z i).natAbs ((advanceAt e.2.1 z 1) i).natAbs ≤ distance v e :=
    Finset.le_sup (f := fun i => max (z i).natAbs ((advanceAt e.2.1 z 1) i).natAbs) (mem_univ i)
  exact ⟨fun i => (max_le_iff.mp (w i)).1, fun i => (max_le_iff.mp (w i)).2⟩

theorem within (I : Slots d) (i : Fin d) :
    Size (displace v (origin (I i).1)) (I i).1.2.1 (reach v I) := by
  have l : distance v (I i).1 ≤ reach v I :=
    Finset.le_sup (f := fun i => distance v (I i).1) (mem_univ i)
  have b := in_radius v (I i).1
  exact ⟨fun i => (b.1 i).trans l,fun i => (b.2 i).trans l⟩

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
