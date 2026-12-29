import KSVacuum.CoarseFrameFaces
import KSVacuum.RectHessianDistance

/-!
# Distance in time from the origin of an edge to a prescribed band
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open Bands Bands.Geometry
variable {κ : Type} [Fintype κ] [Nonempty κ] {N M T : ℕ} [NeZero T]
  (p : κ → Edge N M T) (e d : Edge N M T)

def clock (e : Edge N M T) := e.1.2.2

def level (p : κ → Edge N M T) (e : Edge N M T) :=
  univ.inf' univ_nonempty fun i => (Hessian.Grid.cycle T).dist (clock e) (clock (p i))

omit [NeZero T] in
theorem level_le (i : κ) :
    level p e ≤ (Hessian.Grid.cycle T).dist (clock e) (clock (p i)) :=
  inf'_le _ (mem_univ i)

omit [NeZero T] in
theorem level_witness : ∃ i, (Hessian.Grid.cycle T).dist (clock e) (clock (p i)) = level p e := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
    (fun j => (Hessian.Grid.cycle T).dist (clock e) (clock (p j)))
  exact ⟨i,h.symm⟩

omit [NeZero T] in
theorem level_self (i : κ) : level p (p i) = 0 := by
  exact Nat.eq_zero_of_le_zero ((level_le p _ i).trans_eq ((Hessian.Grid.cycle T).self _))

theorem level_near (a : Around 1 (clock e) (clock d)) : level p e ≤ level p d + 1 := by
  obtain ⟨i,h⟩ := level_witness p d
  have b := (Mesh.cycle_iff ..).mpr a
  exact (level_le p e i).trans (((Hessian.Grid.cycle T).triangle _ (clock d) _).trans
    (by omega))

def layers : (board N M T).Layers (Set.range p) where
  height e := level p e
  nonnegative _ := Nat.cast_nonneg _
  band e h := by obtain ⟨i,rfl⟩ := h; rw [level_self,Nat.cast_zero]
  localHeight := by
    intro f hf e he d hd
    obtain ⟨x,i,j,rfl⟩ := hf
    have a := face_close he hd
    apply abs_sub_le_iff.mpr
    exact ⟨sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast level_near p e d a),
      sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast level_near p d e a.symm)⟩

end KSVacuum.Haar.Forest.Rect.CoarseFrame
