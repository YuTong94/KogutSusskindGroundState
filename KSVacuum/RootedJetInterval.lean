import KSVacuum.RectForestCoordinates

/-!
# The physical children of a lifted cell have unique representatives in the half-open interval
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Partition

open Uneven
variable {k n N : ℕ} (p : Partition k N n) (i : ℤ) {x y : ℤ}

def childrenAt := Ico (p.axis.t i) (p.axis.t (i+1))

theorem mem_childrenAt : x ∈ p.childrenAt i ↔ p.axis.cell x = i := by
  rw [childrenAt,mem_Ico]
  exact ⟨fun e => p.axis.cell_eq e.1 e.2,fun e => e ▸ p.axis.cell_spec x⟩

theorem childrenAt_card : (p.childrenAt i).card ≤ k + 1 := by
  rw [childrenAt,Int.card_Ico]
  have := p.short i
  omega

variable [NeZero N]

theorem childrenAt_owner (e : x ∈ p.childrenAt i) : p.owner x = i := by
  rw [p.owner_cast,(p.mem_childrenAt i).mp e]

theorem childrenAt_injective (h : x ∈ p.childrenAt i) (e : y ∈ p.childrenAt i)
    (u : (x : ZMod N) = y) : x = y := by
  have h₁ := (mem_Ico.mp h).1
  have h₂ := (mem_Ico.mp e).1
  have z := congrArg p.coord u
  rw [p.coord_cast,p.coord_cast,(p.mem_childrenAt i).mp h,(p.mem_childrenAt i).mp e] at z
  omega

variable [NeZero n]

theorem childrenAt_surjective (u : ZMod N) (e : p.owner u = i) :
    ∃ x ∈ p.childrenAt i, (x : ZMod N) = u := by
  have h := p.below u
  rw [e,p.length_cast] at h
  refine ⟨p.axis.t i + p.coord u,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  rw [Int.cast_add,Int.cast_natCast,← p.base_cast,← e,p.reconstruct]

end KSVacuum.Haar.Forest.Rect.Partition
