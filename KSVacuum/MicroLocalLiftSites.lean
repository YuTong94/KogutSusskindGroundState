import KSVacuum.MicroLocalLift
import KSVacuum.MicroLocalField

/-!
# Lifting every short path of the interaction graph through a periodic cover
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l] (h : ParentTiling n m l N M T)
open Locality
variable {a b : SpatialSite N M} {v : SpatialSite n m} {j : ℕ}

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem down_offset (a : SpatialSite N M) (i k : Option Axis) :
    downSite h (a - Locality.shift N M i + Locality.shift N M k) =
      downSite h a - Locality.shift n m i + Locality.shift n m k := by
  cases i <;> cases k <;> simp [Locality.shift,down_plus,down_minus]

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem down_near (u : NearSite a j b) :
    NearSite (downSite h a) j (downSite h b) := by
  induction j generalizing b with
  | zero =>
    change a = b at u
    exact congrArg _ u
  | succ j ih =>
    obtain ⟨i,k,p⟩ := u
    exact ⟨i,k,by rw [← down_offset]; exact ih p⟩

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem near_lifts (u : NearSite (downSite h a) j v) :
    ∃ b, NearSite a j b ∧ downSite h b = v := by
  induction j generalizing v with
  | zero => exact ⟨a,rfl,u⟩
  | succ j ih =>
    obtain ⟨i,k,p⟩ := u
    obtain ⟨b,d,e⟩ := ih p
    refine ⟨b - Locality.shift N M k + Locality.shift N M i,?_,?_⟩
    · rw [sub_add_eq_add_sub]
      exact d.step _ _
    rw [down_offset,e]
    abel

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem near_edge_lifts {e : SpatialEdge n m} (u : NearSite (downSite h a) j e.1) :
    ∃ j' : SpatialEdge N M, NearSite a j j'.1 ∧ downEdge h j' = e := by
  obtain ⟨b,d,f⟩ := near_lifts h u
  exact ⟨(b,e.2),d,Prod.ext f rfl⟩

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
