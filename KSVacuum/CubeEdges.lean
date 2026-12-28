import KSVacuum.CubeForest

/-!
# Embedding forest edges in the three positive link slots
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest.Cube
variable {C : Type} {n : ℕ} (black : C → Bool) (next : C → C)
variable (yNext zNext : C → C)

abbrev Link (C : Type) (n : ℕ) := Site C n × Fin 3

def tip (e : Link C n) : Site C n :=
  let ((c,x,y,z),i) := e
  if i = 0 then
    if h : x.val+1 < n then (c,⟨x.val+1,h⟩,y,z)
    else (next c,⟨0,by omega⟩,y,z)
  else if i = 1 then
    if h : y.val+1 < n then (c,x,⟨y.val+1,h⟩,z)
    else (yNext c,x,⟨0,by omega⟩,z)
  else
    if h : z.val+1 < n then (c,x,y,⟨z.val+1,h⟩)
    else (zNext c,x,y,⟨0,by omega⟩)

def edge (v : Site C n) : Link C n :=
  if black v.1 then (v,0)
  else (parent black next v,if v.2.1.val ≠ 0 then 0 else if v.2.2.1.val ≠ 0 then 1 else 2)

theorem endpoints (v : Site C n) (hv : ¬anchored v) :
    let e := edge black next v
    (e.1 = v ∧ tip next yNext zNext e = parent black next v) ∨
    (e.1 = parent black next v ∧ tip next yNext zNext e = v) := by
  rcases v with ⟨c,x,y,z⟩
  change ¬x.val+y.val+z.val = 0 at hv
  by_cases h : black c = true
  · left
    simp [edge,tip,parent,h]
  right
  by_cases a : x.val = 0
  · by_cases b : y.val = 0
    · have t : z.val-1+1 = z.val := by omega
      simp [edge,tip,parent,h,a,b,t]
    have t : y.val-1+1 = y.val := by omega
    simp [edge,tip,parent,h,a,b,t]
  have t : x.val-1+1 = x.val := by omega
  simp [edge,tip,parent,h,a,t]

def reserved (e : Link C n) : Prop :=
  (anchored e.1 ∧ black e.1.1 = true) ∨
    (anchored (tip next yNext zNext e) ∧ black (tip next yNext zNext e).1 = true)

variable (flip : ∀ c, black c = true → black (next c) = false)

include flip in
theorem avoids (v : Site C n) (hv : ¬anchored v) :
    ¬reserved black next yNext zNext (edge black next v) := by
  have l : ¬(anchored (parent black next v) ∧ black (parent black next v).1 = true) := by
    rcases v with ⟨c,x,y,z⟩
    by_cases h : black c = true
    · by_cases t : x.val + 1 < n
      · simp [parent,anchored,h,t]
      simp [parent,h,t,flip c h]
    by_cases a : x.val = 0 <;> by_cases b : y.val = 0 <;> simp [parent,h,a,b]
  rcases endpoints black next yNext zNext v hv with ⟨a,b⟩|⟨a,b⟩ <;>
    simp only [reserved,a,b,hv,false_and,l,or_false,not_false_eq_true]

end KSVacuum.Haar.Forest.Cube
