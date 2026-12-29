import KSVacuum.WeakTerminalEdges
import KSVacuum.HaarCoordinates

/-!
# Reconstruction from the angular coordinates used by the terminal comparison
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

def triples (hl : 0 < L) (z : Space hl (Fin n)) (i : Labels hl n) : Atlas.Color :=
  fun k => z (i.1,i.2,k)

def rotations (hl : 0 < L) (z : Space hl (Fin n)) : Values hl n :=
  fun i => Atlas.rotate (triples hl z i)

def edge (hl : 0 < L) (Ω : GroupQ) (z : Space hl (Fin n)) : Terminal L n :=
  assemble hl Ω (rotations hl z)

theorem rotation_angle (z : Space hl (Fin n)) (i : Labels hl n) :
    reprQ (rotations hl z i) =
      NormedSpace.exp ((1/2:ℝ) • Coordinates.angle hl z i.1 i.2) := by
  change (Atlas.rotate (triples hl z i) : ℍ) = _
  rw [Atlas.rotate_val,Atlas.embed_apply,Fin.sum_univ_three]
  congr 1
  ext <;> simp [triples,Coordinates.angle,Atlas.gen,Atlas.axisQ] <;> ring

theorem edge_space (Ω : GroupQ) (z : Space hl (Fin n)) (i : Fin n) :
    Terminal.spatial hl (edge hl Ω z) i = expLinks (Coordinates.spatial hl z i) 1 := by
  funext v a
  change reprQ (assemble hl Ω (rotations hl z) (i,index hl v,some a)) =
    NormedSpace.exp ((1:ℝ) • ((1/2:ℝ) • branchFill hl z i (index hl v,a)))
  simp only [assemble,branchFill,one_smul]
  split
  · simp
  exact rotation_angle hl z (i,.inl ⟨(index hl v,a),by assumption⟩)

theorem edge_time (Ω : GroupQ) (z : Space hl (Fin n)) (i : Fin n) (v : Site) :
    reprQ (edge hl Ω z (i,Physical.lattice hl v,none)) =
      timeExp (Coordinates.temporal hl z i) (twist Ω i) v := by
  change reprQ (assemble hl Ω (rotations hl z) (i,index hl v,none)) =
    NormedSpace.exp ((1/2:ℝ) • rootFill hl z i (index hl v)) * reprQ (seam Ω i)
  simp only [assemble,rootFill]
  split
  · simp
  rw [map_mul,rotation_angle]

end KSVacuum.Weak.TerminalChart
