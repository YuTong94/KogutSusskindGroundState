import KSVacuum.CoverKernelCommute
import KSVacuum.CoverKernelTransfer

/-!
# The full two-sided Neumann resolvent on the infinite cover
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {t : ℝ}


def neumann (A : X → X → ℝ) (t : ℝ) := series A (fun n => (-t)^n)

theorem geometric_bill (c : 0 ≤ C) (h : C < 1) (v : t ∈ Set.Icc (0:ℝ) 1) :
    Mass (fun n : ℕ => |(-t)^n| * C^n) (1-C)⁻¹ := by
  have w := hasSum_geometric_of_lt_one c h
  have b : Mass (fun n : ℕ => C^n) (1-C)⁻¹ :=
    ⟨pow_nonneg c,w.summable,w.tsum_eq.le⟩
  refine b.mono (fun _ => by positivity) fun n => ?_
  rw [abs_pow,abs_neg,abs_of_nonneg v.1]
  exact mul_le_of_le_one_left (pow_nonneg c _) (pow_le_one₀ v.1 v.2)

namespace Rows

variable (a : Rows G α C A) (h : C < 1)
include a h

theorem neumann_rows (t : ℝ) (v : t ∈ Set.Icc (0:ℝ) 1) : Rows G α (1-C)⁻¹ (neumann A t) :=
  a.series_rows (geometric_bill a.pos h v)

theorem neumann_rec (v : t ∈ Set.Icc (0:ℝ) 1) (x y : X) :
    neumann A t x y = unit x y + (-t) * comp (neumann A t) A x y := by
  have b := geometric_bill a.pos h v
  unfold neumann
  rw [a.series_comp b]
  unfold series
  rw [(a.series_summable b x y).tsum_eq_zero_add,pow_zero,one_mul,power,← tsum_mul_left]
  congr 1
  exact tsum_congr fun n => by rw [pow_succ',mul_assoc]

theorem neumann_left (v : t ∈ Set.Icc (0:ℝ) 1) :
    comp (neumann A t) (affine A unit t 1) = unit := by
  rw [(a.neumann_rows h t v).comp_affine a (Rows.unit_rows G a.rate),comp_unit]
  ext x y
  rw [affine,one_mul]
  linarith only [a.neumann_rec h v x y]

theorem neumann_right (v : t ∈ Set.Icc (0:ℝ) 1) :
    comp (affine A unit t 1) (neumann A t) = unit := by
  rw [a.affine_comp (Rows.unit_rows G a.rate) (a.neumann_rows h t v),unit_comp]
  have e : comp A (neumann A t) = comp (neumann A t) A :=
    a.series_commutes (geometric_bill a.pos h v)
  have u := a.neumann_left h v
  rw [(a.neumann_rows h t v).comp_affine a (Rows.unit_rows G a.rate),comp_unit] at u
  rwa [e]

theorem near [DecidableEq I] [Fintype I] {q : Period X I} (j : q.Compatible A) :
    Resolves q G α (1-C)⁻¹ A id (fun _ => 1) (neumann A) := by
  have p : Path id (fun _ => 1) :=
    ⟨continuous_id,continuous_const,fun u v => ⟨v.1,zero_le_one,by simpa using v.1⟩⟩
  exact Resolves.of_inverse a j (a.neumann_rows h) p
    (fun _ v => a.neumann_left h v) (fun _ v => a.neumann_right h v)

end Rows

end KSVacuum.Hessian.Cover
