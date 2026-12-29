import KSVacuum.RegularUpperTilePack
import KSVacuum.CoverKernelReflectEarlier

/-!
# Choosing one block around an arbitrary earlier microscopic interval
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

/-- A containing block, with the phase of its first ordinary tile
recorded even if the grouping wraps round the seam. -/
structure Contain (D : Cut N (2*(2*m)) (fun _ => a)) (b : ℕ) (x : ZMod N) where
  blocks : Cut N (2*m) (fun _ => doubled a)
  phase : Bool
  grouping : Packed D blocks phase
  index : ZMod (2*m)
  offset : ℕ
  fit : offset+b ≤ doubled a
  start : blocks.point index + ↑offset = x
  base : blocks.point 0 = D.point 0 + ↑(halfOffset a phase)

namespace Contain

variable [NeZero N] [NeZero m]

theorem exists_of_le (o x : ZMod N) (u : b ≤ a) (h : N = 2*(2*m)*(a+1)) :
    Nonempty (Contain (Cut.uniform o h) b x) := by
  have d : N = 2*m * (2*(a+1)) := by rw [h];ring
  have v : N = 2*m*(doubled a+1) := by rw [doubled_eq,d]
  obtain ⟨p,i,r,k,g⟩ := block_contains d o x
  refine ⟨⟨_,p,Packed.uniform o p h v,i,r,?_,?_,?_⟩⟩
  · unfold doubled
    omega
  · rw [Cut.uniform_point,doubled_eq]
    exact g.symm
  simp [Cut.uniform_point]

variable {D : Cut N (2*(2*m)) (fun _ => a)}
  {E : Cut N (2*(2*n)) (fun _ => b)} [NeZero n]
  {j : ZMod (2*(2*n))} (p : Contain D b (E.point j))

def pieces {D' : Cut N (2*(2*m)) (fun _ => a)} {x : ZMod N} (p : Contain D' b x) := innerFamily p.blocks b p.offset sign p.fit

theorem embedding {h : ℕ} (e : b+1 = 2*h) (d : b+1 ∣ a+1)
    (s : (h:ZMod N) ∣ D.point 0) (t : (h:ZMod N) ∣ E.point 0) :
    ∃ u : ZMod (2*m) ↪ ZMod (2*(2*n)), ∀ k, p.pieces.start k = E.point (u k) := by
  have a₀ : h ∣ a+1 := dvd_trans (by rw [e]; exact dvd_mul_left _ _) d
  have k : (h:ZMod N) ∣ p.blocks.point 0 := by
    rw [p.base]
    refine dvd_add s ?_
    unfold halfOffset
    split
    · obtain ⟨w,v⟩ := a₀
      rw [v,Nat.cast_mul]
      exact dvd_mul_right _ _
    rw [Nat.cast_zero]
    exact dvd_zero _
  exact inner_embedding p.blocks E e (by rw [doubled_eq];exact dvd_mul_of_dvd_right d _)
    p.fit k t p.start sign

end Contain

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
