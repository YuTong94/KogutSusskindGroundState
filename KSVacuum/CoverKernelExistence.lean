import KSVacuum.CoverKernelSection

/-!
# Constructing an inverse on the countable cover by finite restrictions
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {F : ℕ → X → X → ℝ}
variable {c V a b : ℝ} {k : ℕ} {s : Finset X}

def localInverse (A : X → X → ℝ) (s : Finset X) := extend s (restrict A s)⁻¹

theorem local_solution (h : IsUnit (restrict A s).det) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    comp A (localInverse A s) x y = unit x y ∧
      comp (localInverse A s) A x y = unit x y := by
  let i : s := ⟨x,hx⟩
  let j : s := ⟨y,hy⟩
  change comp A (extend s (restrict A s)⁻¹) i j = restrict unit s i j ∧
    comp (extend s (restrict A s)⁻¹) A i j = restrict unit s i j
  rw [comp_extend,extend_comp,Matrix.mul_nonsing_inv _ h,Matrix.nonsing_inv_mul _ h,
    restrict_identity]
  exact ⟨rfl,rfl⟩

theorem inverse_exists [Countable X] (a : Rows G α C A)
    (b : Rows G α C (fun x y => A y x))
    (h : ∀ s, IsUnit (restrict A s).det) (d : 0 ≤ D)
    (v : ∀ s, (localGrid G s).Rows α D (restrict A s)⁻¹) :
    ∃ B, Rows G α D B ∧ comp A B = unit ∧ comp B A = unit := by
  have p (s : Finset X) : Rows G α D (localInverse A s) :=
    extend_rows (v s) a.rate d
  obtain ⟨B,S,t,l,u⟩ := Rows.extract p
  have e (x y : X) : ∀ᶠ n in atTop,
      comp A (localInverse A (S n)) x y = unit x y ∧
        comp (localInverse A (S n)) A x y = unit x y := by
    filter_upwards [t.eventually (eventually_ge_atTop ({x,y} : Finset X))] with n hn
    exact local_solution (h (S n)) (hn (by simp)) (hn (by simp))
  refine ⟨B,u,?_,?_⟩
  · ext x y
    have w := a.comp_limit (F := fun n => localInverse A (S n)) (fun n => p _) l x y
    exact tendsto_nhds_unique w (tendsto_const_nhds.congr' ((e x y).mono fun _ he => he.1.symm))
  ext x y
  have w := Rows.limit_comp (A := A) (F := fun n => localInverse A (S n)) b
    (fun n => p _) l x y
  exact tendsto_nhds_unique w (tendsto_const_nhds.congr' ((e x y).mono fun _ he => he.2.symm))

end KSVacuum.Hessian.Cover
