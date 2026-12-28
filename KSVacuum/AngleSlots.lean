import KSVacuum.UniformTail
import KSVacuum.TreeSlots

/-!
# Real coordinates of the terminal Gaussian integral

There are L²+1 spatial and L²−1 temporal quaternion logarithms per
layer. Only the three imaginary components are integrated.
-/

noncomputable section
open scoped Quaternion
open Finset Module
namespace KSVacuum.Weak.Coordinates
open Haar Hodge
variable {L : ℕ} (hl : 0 < L) {ι : Type*} [Fintype ι]

def origin (hl : 0 < L) : Sites L := (⟨0,hl⟩,⟨0,hl⟩)

abbrev Time (hl : 0 < L) := {v : Sites L // ¬ v = origin hl}
abbrev Slot (hl : 0 < L) := Free L ⊕ Time hl
abbrev Space (hl : 0 < L) (ι : Type*) [Fintype ι] :=
  EuclideanSpace ℝ (ι × Slot hl × Fin 3)

theorem time_count : Fintype.card (Time hl) = L^2-1 := by
  unfold Time
  rw [Fintype.card_subtype_compl]
  simp [Sites,sq]

theorem dimension (ι : Type*) [Fintype ι] :
    finrank ℝ (Space hl ι) = 6*(L^2*Fintype.card ι) := by
  have h : Fintype.card (Slot hl) = 2*L^2 := by
    rw [Fintype.card_sum,free_count hl,time_count]
    have : 0 < L^2 := by positivity
    omega
  rw [finrank_euclideanSpace,Fintype.card_prod,Fintype.card_prod,h,Fintype.card_fin]
  ring

def angle (z : Space hl ι) (j : ι) (s : Slot hl) : ℍ :=
  ⟨0,z (j,s,0),z (j,s,1),z (j,s,2)⟩

theorem angle_sq (z : Space hl ι) (j : ι) (s : Slot hl) :
    ‖angle hl z j s‖^2 = ∑ a : Fin 3, ‖z (j,s,a)‖^2 := by
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  simp [angle,Fin.sum_univ_three,Real.norm_eq_abs]

def index (v : Site) := (residue hl v.1,residue hl v.2)

theorem index_lift (v : Sites L) : index hl (liftSite v) = v := by
  simp [index,liftSite,residue_nat]

theorem index_periodic : Periodic L (index hl) := by
  intro v i
  cases i <;> simp [index,move,residue_add]

def branchFill (z : Space hl ι) (j : ι) (e : Edge L) : ℍ :=
  if h : onTree e then 0 else angle hl z j (.inl ⟨e,h⟩)

def rootFill (z : Space hl ι) (j : ι) (v : Sites L) : ℍ :=
  if h : v = origin hl then 0 else angle hl z j (.inr ⟨v,h⟩)

def spatial (z : Space hl ι) (j : ι) : Links :=
  fun v i => branchFill hl z j (index hl v,i)

def temporal (z : Space hl ι) (j : ι) : Frame :=
  fun v => rootFill hl z j (index hl v)

theorem spatial_periodic (z : Space hl ι) (j : ι) : Periodic L (spatial hl z j) := by
  intro v i
  funext u
  rw [spatial,spatial,index_periodic hl v i]

theorem spatial_angular (z : Space hl ι) (j : ι) : Angular (spatial hl z j) := by
  intro v i
  unfold spatial branchFill
  split <;> rfl

theorem spatial_tree (z : Space hl ι) (j : ι) : ZeroTree L (spatial hl z j) := by
  have e (v : Sites L) (i : Axis) (h : onTree (v,i)) :
      spatial hl z j (liftSite v) i = 0 := by
    rw [spatial,index_lift,branchFill,dite_eq_left h]
  constructor
  · intro a b ha hb
    exact e (⟨a,ha⟩,⟨b,by omega⟩) .y hb
  · intro a ha
    exact e (⟨a,by omega⟩,⟨0,hl⟩) .x ⟨rfl,ha⟩

theorem temporal_root (z : Space hl ι) (j : ι) : temporal hl z j 0 = 0 := by
  change temporal hl z j (liftSite (origin hl)) = 0
  rw [temporal,index_lift,rootFill,dite_eq_left rfl]

end KSVacuum.Weak.Coordinates
