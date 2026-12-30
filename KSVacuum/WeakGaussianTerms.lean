import KSVacuum.WeakGaussianPush

/-!
# Combining all occurrences of a free slot on the time cover
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

/-- The two columns in a summand of the pulled-back Hessian carry both a
finite label and a lifted cell time. -/
structure Terms (P I : Type) where
  left : P → I × ℤ
  right : P → I × ℤ
  weight : P → ℝ

namespace Terms
variable (t : Terms P I)

def delay (p : P) := (t.right p).2 - (t.left p).2

def tag (p : P) := ((t.right p).1,t.delay p)

def row (i : I) (p : P) := if (t.left p).1 = i then t.weight p else 0

def H : Kernel I :=
  fun m => Matrix.of fun i j => push t.tag (t.row i) (j,m)

def Control (α B : ℝ) :=
  ∀ i, Mass (fun p => exp (α*|(t.delay p:ℝ)|) * |t.row i p|) B

theorem H_entry (m : ℤ) (i j : I) :
    t.H m i j = ∑' p, if (t.left p).1 = i ∧ (t.right p).1 = j ∧ t.delay p = m then
      t.weight p else 0 := by
  unfold H
  rw [Matrix.of_apply,push]
  apply tsum_congr
  intro p
  simp only [tag,Prod.mk.injEq,row]
  split_ifs <;> grind

theorem symmetric (e : P ≃ P) (h : ∀ p, t.left (e p) = t.right p)
    (k : ∀ p, t.right (e p) = t.left p) (w : ∀ p, t.weight (e p) = t.weight p)
    (m : ℤ) (i j : I) : t.H (-m) i j = t.H m j i := by
  rw [H_entry,H_entry,← e.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [delay,delay,h,k,w]
  have d : (t.left p).2 - (t.right p).2 = -m ↔
      (t.right p).2 - (t.left p).2 = m := by omega
  simp only [d,and_left_comm]

variable {t}

theorem Control.localized [Fintype I] (h : t.Control α B) :
    Localized α B (complexKernel t.H) := by
  have q (i : I) : Mass (fun z : I × ℤ =>
      cost α (fun m => complexKernel t.H m i z.1) z.2) B := by
    simp only [cost,complexKernel,cx_apply,Complex.norm_real,Real.norm_eq_abs]
    exact push_bound t.tag (h i) (fun z => exp (α*|(z.2:ℝ)|)) (t.row i)
      (fun _ => (exp_pos _).le) (fun _ => le_rfl)
  constructor
  · intro i j
    exact (q i).summable.prod_factor j
  intro i
  have b := (q i).bound
  rwa [(q i).summable.tsum_prod,tsum_fintype] at b

end Terms

end Cells

end KSVacuum.Weak.Gaussian
