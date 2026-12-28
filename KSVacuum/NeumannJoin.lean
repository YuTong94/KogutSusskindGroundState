import KSVacuum.NeumannTilt

/-!
# Splitting coordinates into pinned and free subboxes
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

abbrev Pins := Subtype p
abbrev Free := {i : I // ¬p i}

def Box.part (B : Box I) (p : I → Prop) : Box (Subtype p) where
  lo i := B.lo i.val
  hi i := B.hi i.val
  lt i := B.lt i.val

def Box.rest (B : Box I) (p : I → Prop) : Box (Free p) := B.part (fun i => ¬p i)

def join (x : Pins p → ℝ) (y : Free p → ℝ) (i : I) : ℝ :=
  if h : p i then x ⟨i,h⟩ else y ⟨i,h⟩

variable (x : Pins p → ℝ) (y : Free p → ℝ)

@[simp] theorem join_pin (i : Pins p) : join p x y i.val = x i := by
  simp [join, i.property]

@[simp] theorem join_free (i : Free p) : join p x y i.val = y i := by
  simp [join, i.property]

theorem join_mem {B : Box I} (hx : x ∈ (B.part p).carrier) (hy : y ∈ (B.rest p).carrier) :
    join p x y ∈ B.carrier := by
  constructor <;> intro i <;> unfold join <;> split
  · exact hx.1 _
  · exact hy.1 _
  · exact hx.2 _
  · exact hy.2 _

theorem continuous_join : Continuous (fun z : (Pins p → ℝ) × (Free p → ℝ) => join p z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases h : p i <;> simp only [join, h, ↓reduceDIte] <;> fun_prop

theorem join_left : Continuous (fun x => join p x y) :=
  (continuous_join p).comp (continuous_id.prodMk continuous_const)

theorem join_right : Continuous (join p x) :=
  (continuous_join p).comp (continuous_const.prodMk continuous_id)

variable [DecidableEq I]

theorem join_update_pin (i : Pins p) (t : ℝ) :
    join p (Function.update x i t) y = Function.update (join p x y) i.val t := by
  funext j
  by_cases e : j = i.val
  · subst j; simp
  rw [Function.update_of_ne e]
  by_cases h : p j
  · have ne : (⟨j,h⟩ : Pins p) ≠ i := fun r => e (congrArg Subtype.val r)
    simp [join, h, Function.update_of_ne ne]
  · simp [join,h]

theorem join_update_free (i : Free p) (t : ℝ) :
    join p x (Function.update y i t) = Function.update (join p x y) i.val t := by
  funext j
  by_cases e : j = i.val
  · subst j; simp
  rw [Function.update_of_ne e]
  by_cases h : p j
  · simp [join,h]
  · have ne : (⟨j,h⟩ : Free p) ≠ i := fun r => e (congrArg Subtype.val r)
    simp [join, h, Function.update_of_ne ne]

def sectionFree (f : Fn I) : Fn (Free p) := ⟨fun y => f (join p x y), f.continuous.comp (join_right _ _)⟩

def sectionPin (f : Fn I) : Fn (Pins p) := ⟨fun x => f (join p x y), f.continuous.comp (join_left _ _)⟩

theorem slope_free (i : Free p) {f g : Fn I} (h : Slope i.val f g) :
    Slope i (sectionFree p x f) (sectionFree p x g) := by
  intro y t
  simp only [sectionFree, ContinuousMap.coe_mk, join_update_free]
  exact h (join p x y) t

theorem slope_pin (i : Pins p) {f g : Fn I} (h : Slope i.val f g) :
    Slope i (sectionPin p y f) (sectionPin p y g) := by
  intro x t
  simp only [sectionPin, ContinuousMap.coe_mk, join_update_pin]
  exact h (join p x y) t

def Potential.pinned (P : Potential I) (p : I → Prop) [DecidablePred p] (x : Pins p → ℝ) :
    Potential (Free p) where
  U := sectionFree p x P.U
  A i := sectionFree p x (P.A i.val)
  H i j := sectionFree p x (P.H i.val j.val)
  dU i := slope_free p x i (P.dU i.val)
  dA i j := slope_free p x i (P.dA i.val j.val)

end KSVacuum.Neumann
