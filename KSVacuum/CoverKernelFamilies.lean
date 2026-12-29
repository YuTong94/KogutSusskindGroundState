import KSVacuum.CoverKernelBlocks

/-!
# Periodizing an absolutely convergent kernel series with nonuniform row bounds
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {T : Type} {K : T → X → X → ℝ} {b : T → X → ℝ}

def accumulated (K : T → X → X → ℝ) (x y : X) := ∑' t, K t x y

/-- Each summand is charged only at its actual marked row. -/
structure Billed (G : Grid X) (α C : ℝ) (K : T → X → X → ℝ) (b : T → X → ℝ) : Prop where
  rate : 0 ≤ α
  cost : 0 ≤ C
  entry : ∀ t x, Mass (charged G α (K t) x) (b t x)
  budget : ∀ x, Mass (fun t => b t x) C

namespace Billed
variable (h : Billed G α C K b)
include h

theorem rows : Rows G α C (accumulated K) :=
  ⟨h.rate,h.cost,fun x => (h.budget x).weighted (w:=fun y => exp (α * G.d x y))
    (u:=fun t => K t x) (fun t => h.entry t x) (fun _ => (exp_pos _).le)⟩

theorem plain (t : T) (x : X) : Mass (fun y => |K t x y|) (b t x) :=
  (h.entry t x).mono (fun _ => abs_nonneg _) fun y =>
    le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (mul_nonneg h.rate (G.nonneg x y)))

variable [DecidableEq I] (q : Period X I)

theorem row (x : X) (j : I) :
    q.row (accumulated K) x j = ∑' t, q.row (K t) x j := by
  let F (t : T) (y : X) := if q.project y = j then K t x y else 0
  have u (t : T) : Mass (fun y => |F t y|) (b t x) := by
    refine (h.plain t x).mono (fun _ => abs_nonneg _) fun y => ?_
    by_cases e : q.project y = j <;> simp [F,e]
  have v := (h.budget x).absolute_blocks (u:=F) u
  have m (y : X) :
      (if q.project y = j then accumulated K x y else 0) = ∑' t, F t y := by
    by_cases e : q.project y = j <;> simp [accumulated,F,e]
  exact (tsum_congr m).trans v.tsum_comm

theorem matrix (i j : I) : q.matrix (accumulated K) i j = ∑' t, q.matrix (K t) i j :=
  h.row q _ _

theorem compatible (j : ∀ t, q.Compatible (K t)) : q.Compatible (accumulated K) := by
  intro x i
  rw [h.row q,h.matrix q]
  exact tsum_congr fun t => j t x i

end Billed

end KSVacuum.Hessian.Cover
