import KSVacuum.HaarTree
import KSVacuum.RankDeterminant

/-!
# Indexing a based vertex potential by the incoming spatial tree edge
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis
variable (hn : 0 < N)

def root (hn : 0 < N) : Sites N := (⟨0,hn⟩,⟨0,hn⟩)
def depth (v : Sites N) := v.1.val + v.2.val

def parentEdge (v : Sites N) : Edge N :=
  if v.2.val = 0 then ((⟨v.1.val-1,by omega⟩,v.2),x)
  else ((v.1,⟨v.2.val-1,by omega⟩),y)

theorem depth_root (v : Sites N) : depth v = 0 ↔ v = root hn := by
  simp [depth,root,Prod.ext_iff,Fin.ext_iff]

theorem parent_tree (v : Sites N) (h : v ≠ root hn) :
    onTree (parentEdge v) ∧ depth (parentEdge v).1 + 1 = depth v := by
  have r := mt (depth_root hn v).mp h
  unfold depth at r
  unfold parentEdge
  split <;> simp only [onTree,depth] <;> omega

theorem step (a : Fin N) (e : a.val + 1 < N) : (residue hn (a.val+1)).val = a.val+1 := by
  have h := residue_cast hn (a.val+1)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

theorem branch_parent (e : Edge N) (h : onTree e) :
    parentEdge (target hn e) = e ∧ depth (target hn e) = depth e.1+1 := by
  rcases e with ⟨⟨i,j⟩,a⟩
  cases a with
  | x =>
    simp only [onTree] at h
    simp only [target,move,liftSite,residue_nat]
    simp [parentEdge,h.1,step hn i h.2,depth]
  | y =>
    simp only [onTree] at h
    simp [parentEdge,target,move,liftSite,residue_nat,step hn j h,depth,add_assoc]

theorem target_parent (v : Sites N) (h : v ≠ root hn) :
    target hn (parentEdge v) = v := by
  have q := mt (depth_root hn v).mp h
  unfold depth at q
  unfold parentEdge
  split
  next a =>
    have e := step hn ⟨v.1.val-1,by omega⟩ (by simp; omega)
    simp only [target,move,liftSite,residue_nat]
    exact Prod.ext (Fin.ext (e.trans (by simp; omega))) rfl
  next a =>
    have e := step hn ⟨v.2.val-1,by omega⟩ (by simp; omega)
    simp only [target,move,liftSite,residue_nat]
    exact Prod.ext rfl (Fin.ext (e.trans (by simp; omega)))

end KSVacuum.QuotientVolume
