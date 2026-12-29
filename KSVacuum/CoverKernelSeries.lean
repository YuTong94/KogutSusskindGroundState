import KSVacuum.CoverKernelAlgebra

/-!
# Power series in the weighted row algebra of the cover
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {f : ℕ → ℝ}

theorem Mass.collect {b : ℕ → X → ℝ} (h : Mass f D) (k : ∀ n, Mass (b n) (f n)) :
    Mass (Function.uncurry b) D := by
  have v : Mass (fun i => ∑' x, b i x) D :=
    h.mono (fun i => tsum_nonneg (k i).nonneg) (fun i => (k i).bound)
  have u (z : ℕ × X) : 0 ≤ Function.uncurry b z := (k z.1).nonneg z.2
  have t := (summable_prod_of_nonneg (f:=Function.uncurry b) u).mpr
    ⟨fun i => (k i).summable,v.summable⟩
  exact ⟨u,t,t.tsum_prod.trans_le v.bound⟩

def series (A : X → X → ℝ) (f : ℕ → ℝ) (x y : X) :=
  ∑' n, f n * power A n x y

namespace Rows
variable (a : Rows G α C A) (k : Mass (fun n => |f n| * C^n) D)
include a k

theorem series_majorant (x : X) :
    Mass (fun z : ℕ × X => |f z.1| * charged G α (power A z.1) x z.2) D :=
  k.collect (b := fun n y => |f n| * charged G α (power A n) x y)
    (fun n => ((a.power_rows n).total x).scale (abs_nonneg _))

theorem series_summable (x y : X) :
    Summable (fun n => f n * power A n x y) := by
  refine (k.dominates ?_).1
  intro n
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((a.power_rows n).absolute x y) (abs_nonneg _)

theorem series_rows : Rows G α D (series A f) := by
  refine ⟨a.rate,k.pos,fun x => ?_⟩
  refine (a.series_majorant k x).by_second.mono (fun y => mul_nonneg (exp_pos _).le (abs_nonneg _)) ?_
  intro y
  have v := (a.series_majorant k x).summable.prod_symm.prod_factor y
  have b : Mass (fun n => |f n| * charged G α (power A n) x y)
      (∑' n, |f n| * charged G α (power A n) x y) :=
    ⟨fun n => (a.series_majorant k x).nonneg (n,y),v,le_rfl⟩
  rw [charged,series,← abs_of_pos (exp_pos (α * G.d x y)),← abs_mul,← tsum_mul_left]
  refine (b.dominates ?_).2
  intro n
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),charged,mul_left_comm]

theorem series_comp (x z : X) :
    comp (series A f) A x z = ∑' n, f n * power A (n+1) x z := by
  let b (n : ℕ) (y : X) := f n * power A n x y * A y z
  have v : Summable (Function.uncurry b) := by
    refine (((a.series_majorant k x).scale a.pos).dominates ?_).1
    rintro ⟨n,y⟩
    change |f n * power A n x y * A y z| ≤ C * (|f n| * charged G α (power A n) x y)
    rw [abs_mul,abs_mul,mul_comm C]
    refine mul_le_mul ?_ (a.absolute y z) (abs_nonneg _) ((a.series_majorant k x).nonneg (n,y))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_exp (mul_nonneg a.rate (G.nonneg x y)))) (abs_nonneg _)
  have r (n : ℕ) : f n * power A (n+1) x z = ∑' y, b n y := by
    rw [power,comp,← tsum_mul_left]
    exact tsum_congr (fun _ => (mul_assoc ..).symm)
  have l (y : X) : series A f x y * A y z = ∑' n, b n y := by
    rw [series,← tsum_mul_right]
  exact (tsum_congr l).trans (v.tsum_comm.trans (tsum_congr r).symm)

end Rows

end KSVacuum.Hessian.Cover
