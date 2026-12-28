import KSVacuum.NeumannInterior

/-!
# The geometry of two disjoint sets of coordinates
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

variable {B : Box I} {m : I → ℝ} {d : ℝ}

omit [DecidablePred p] in
theorem project_mem (hm : m ∈ B.carrier) : project p m ∈ (B.part p).carrier :=
  ⟨fun i => hm.1 i.val,fun i => hm.2 i.val⟩

omit [DecidablePred p] in
theorem remaining_mem (hm : m ∈ B.carrier) : remaining p m ∈ (B.rest p).carrier :=
  ⟨fun i => hm.1 i.val,fun i => hm.2 i.val⟩

omit [DecidablePred p] in
theorem remaining_measurable : Measurable (remaining p) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

@[simp] theorem project_join (x : Pins p → ℝ) (y : Free p → ℝ) :
    project p (join p x y) = x := by ext; simp [project]

@[simp] theorem remaining_join (x : Pins p → ℝ) (y : Free p → ℝ) :
    remaining p (join p x y) = y := by ext; simp [remaining]

theorem join_close {x : Pins p → ℝ} {y : Free p → ℝ}
    (a : ∀ i, |x i - project p m i| ≤ d)
    (b : ∀ i, |y i - remaining p m i| ≤ d) (i : I) :
    |join p x y i - m i| ≤ d := by
  by_cases e : p i
  · simpa [project,join,e] using a ⟨i,e⟩
  · simpa [remaining,join,e] using b ⟨i,e⟩

variable (q : Free p → Prop) [DecidablePred q]

def left (z : I → ℝ) := project q (remaining p z)
def pair (z : I → ℝ) := (left p q z, project p z)
def assemble (x : Pins p → ℝ) (y : Pins q → ℝ) (z : Free q → ℝ) :=
  join p x (join q y z)

omit [DecidablePred p] [DecidablePred q] in
theorem left_measurable : Measurable (left p q) :=
  (project_measurable q).comp (remaining_measurable p)

omit [DecidablePred p] [DecidablePred q] in
theorem pair_measurable : Measurable (pair p q) :=
  (left_measurable p q).prodMk (project_measurable p)

omit [DecidablePred p] [DecidablePred q] in
theorem left_mem (hm : m ∈ B.carrier) : left p q m ∈ ((B.rest p).part q).carrier :=
  project_mem q (remaining_mem p hm)

theorem assemble_close {x : Pins p → ℝ} {y : Pins q → ℝ} {z : Free q → ℝ}
    (a : ∀ i, |x i - project p m i| ≤ d)
    (b : ∀ i, |y i - left p q m i| ≤ d)
    (e : ∀ i, |z i - remaining q (remaining p m) i| ≤ d) (i : I) :
    |assemble p q x y z i - m i| ≤ d :=
  join_close p a (join_close q b e) i

@[simp] theorem pair_assemble (x : Pins p → ℝ) (y : Pins q → ℝ) (z : Free q → ℝ) :
    pair p q (assemble p q x y z) = (y,x) := by
  simp [pair,assemble,left]

end KSVacuum.Neumann
