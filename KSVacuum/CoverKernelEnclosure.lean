import KSVacuum.CoverKernelCopies

/-!
# Exact finite metric models for every lifted section
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {I : Type} {n : ℕ}

theorem exact_cycle [NeZero n] (x y : ℤ) (h : line.dist x y ≤ n/2) :
    (Grid.cycle n).dist x y = line.dist x y := by
  change ((x:ZMod n)-y).valMinAbs.natAbs = (x-y).natAbs
  have e : (((x:ZMod n)-y).valMinAbs : ZMod n) = ((x-y:ℤ) : ZMod n) := by
    rw [ZMod.coe_valMinAbs,Int.cast_sub]
  exact le_antisymm (ZMod.natAbs_min_of_le_div_two _ _ _ e (ZMod.natAbs_valMinAbs_le _))
    (ZMod.natAbs_min_of_le_div_two _ _ _ e.symm h)

theorem exact_lattice [NeZero n] (x y : Sheet) (h : lattice.dist x y ≤ n/2) :
    (Grid.torus n n n).d (residue n x) (residue n y) = lattice.d x y := by
  change max (line.dist x.1 y.1) (max (line.dist x.2.1 y.2.1) (line.dist x.2.2 y.2.2)) ≤ _ at h
  obtain ⟨a,t⟩ := max_le_iff.mp h
  obtain ⟨b,c⟩ := max_le_iff.mp t
  unfold Grid.d
  exact congrArg Nat.cast (congrArg₂ max (exact_cycle _ _ a)
    (congrArg₂ max (exact_cycle _ _ b) (exact_cycle _ _ c)))

/-- Every finite family of lifted sites embeds isometrically in a sufficiently large torus. -/
theorem enclosure [Fintype I] (s : I → Sheet) :
    ∃ m : ℕ, ∃ f : I → Grid.Sites (m+1) (m+1) (m+1),
      ∀ i j, (Grid.torus (m+1) (m+1) (m+1)).d (f i) (f j) = lattice.d (s i) (s j) := by
  let l := fun z : I × I => lattice.dist (s z.1) (s z.2)
  let t := univ.sup l
  refine ⟨2*t,fun i => residue (2*t+1) (s i),fun i j => exact_lattice _ _ ?_⟩
  have h : lattice.dist (s i) (s j) ≤ t := Finset.le_sup (f:=l) (mem_univ (i,j))
  omega

end Sheets

end KSVacuum.Hessian.Cover
