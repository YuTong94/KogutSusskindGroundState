import KSVacuum.ForestJoint

/-!
# The forest on half-open cubes

The abstract set C records coarse cells. The first successor flips parity.
A white cube walks back to its own anchor. An internal point of a black
cube advances to the next white cube before walking back.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest.Cube
variable {C : Type} {n : ℕ} (black : C → Bool) (next : C → C)

abbrev Site (C : Type) (n : ℕ) := C × Fin n × Fin n × Fin n

def anchored (v : Site C n) : Prop := v.2.1.val + v.2.2.1.val + v.2.2.2.val = 0

instance (v : Site C n) : Decidable (anchored v) := by unfold anchored; infer_instance

def height (v : Site C n) :=
  if anchored v then 0
  else if black v.1 then n - v.2.1.val + v.2.2.1.val + v.2.2.2.val
  else v.2.1.val + v.2.2.1.val + v.2.2.2.val

def parent (v : Site C n) : Site C n :=
  let (c,x,y,z) := v
  if black c then
    if h : x.val+1 < n then (c,⟨x.val+1,h⟩,y,z)
    else (next c,⟨0,by omega⟩,y,z)
  else if x.val ≠ 0 then (c,⟨x.val-1,by omega⟩,y,z)
  else if y.val ≠ 0 then (c,x,⟨y.val-1,by omega⟩,z)
  else (c,x,y,⟨z.val-1,by omega⟩)

theorem height_bound (v : Site C n) : height black v ≤ 3*n := by
  unfold height
  split_ifs <;> omega

theorem zero (v : Site C n) : height black v = 0 ↔ anchored v := by
  unfold height anchored
  split_ifs <;> omega

variable (flip : ∀ c, black c = true → black (next c) = false)

include flip in
theorem lower (v : Site C n) (q : height black v ≠ 0) :
    height black (parent black next v) < height black v := by
  rcases v with ⟨c,x,y,z⟩
  rw [ne_eq,zero] at q
  by_cases h : black c = true
  · by_cases k : x.val+1 < n
    · simp [height,parent,anchored,h,k] at q ⊢
      split_ifs <;> omega
    simp [height,parent,anchored,h,k,flip c h] at q ⊢
    split_ifs <;> omega
  by_cases a : x.val = 0 <;> by_cases b : y.val = 0 <;>
    simp [height,parent,anchored,h,a,b] at q ⊢ <;> first | omega | (split_ifs <;> omega)

def forest (flip : ∀ c, black c = true → black (next c) = false) (n : ℕ) : Tree (Site C n) :=
  ⟨parent black next,height black,lower black next flip⟩

end KSVacuum.Haar.Forest.Cube
