import KSVacuum.CoverKernelSeries

/-!
# Power series commute with their generator on the infinite cover
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {f : ℕ → ℝ} {J : X → X → ℝ} {E : ℝ}

namespace Rows

theorem comp_affine (a : Rows G α C A) (b : Rows G α D B) (c : Rows G α E J)
    (t u : ℝ) : comp A (affine B J t u) = affine (comp A B) (comp A J) t u := by
  ext x z
  simp only [affine,comp,← tsum_mul_left,
    ← ((a.inner b x z).mul_left t).tsum_add ((a.inner c x z).mul_left u)]
  exact tsum_congr fun _ => by ring

theorem affine_comp (a : Rows G α C A) (b : Rows G α D B) (c : Rows G α E J)
    (t u : ℝ) : comp (affine A B t u) J = affine (comp A J) (comp B J) t u := by
  ext x z
  simp only [affine,comp,← tsum_mul_left,
    ← ((a.inner c x z).mul_left t).tsum_add ((b.inner c x z).mul_left u)]
  exact tsum_congr fun _ => by ring

theorem power_commutes (a : Rows G α C A) (n : ℕ) :
    comp A (power A n) = power A (n+1) := by
  induction n with
  | zero => simp [power,comp_unit,unit_comp]
  | succ n ih =>
    change comp A (comp (power A n) A) = comp (power A (n+1)) A
    rw [← a.assoc (a.power_rows n) a,ih]

theorem series_commutes (a : Rows G α C A) (k : Mass (fun n => |f n| * C^n) D) :
    comp A (series A f) = comp (series A f) A := by
  ext x z
  let b (y : X) (n : ℕ) := A x y * (f n * power A n y z)
  have v : Summable (Function.uncurry b) := by
    refine (((a.plain x).pairs (b:=fun _ n => |f n| * C^n) k.pos (fun _ => k)).dominates ?_).1
    rintro ⟨y,n⟩
    change |A x y * (f n * power A n y z)| ≤ |A x y| * (|f n| * C^n)
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((a.power_rows n).absolute y z) (abs_nonneg _)) (abs_nonneg _)
  have r (n : ℕ) : f n * power A (n+1) x z = ∑' y, b y n := by
    rw [← a.power_commutes n,comp,← tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm ..
  have l (y : X) : A x y * series A f y z = ∑' n, b y n := by rw [series,← tsum_mul_left]
  rw [a.series_comp k]
  exact (tsum_congr l).trans (v.tsum_comm.symm.trans (tsum_congr r).symm)

end Rows

end KSVacuum.Hessian.Cover
