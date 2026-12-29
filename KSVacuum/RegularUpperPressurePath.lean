import KSVacuum.RegularUpperPressureBox

/-!
# Expanding an arbitrary product of finite transfers into paths
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix
namespace MicroSlice
variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def pathWeight (F : Fin (m+1) → Matrix I I ℝ) (a b : I) (y : Fin m → I) :=
  ∏ i, F i (Fin.cons (α := fun _ => I) a y i) (Fin.snoc (α := fun _ => I) y b i)

omit [DecidableEq I] [Fintype I] in
theorem path_cons (F : Fin (m+2) → Matrix I I ℝ) (a b k : I) (y : Fin m → I) :
    pathWeight F a b (Fin.cons (α := fun _ => I) k y) =
      F 0 a k * pathWeight (fun i => F i.succ) k b y := by
  simp only [pathWeight,← Fin.cons_snoc_eq_snoc_cons]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem entry_path (F : Fin (m+1) → Matrix I I ℝ) (a b : I) :
    (List.ofFn F).prod a b = ∑ y : Fin m → I, pathWeight F a b y := by
  induction m generalizing a with
  | zero =>
    simp [List.ofFn_succ,pathWeight,Fin.snoc_zero]
  | succ m ih =>
    rw [List.ofFn_succ,List.prod_cons,Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (m+1) => I)).sum_comp (pathWeight F a b),
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    rw [ih,Finset.mul_sum]
    exact sum_congr rfl fun y _ => (path_cons F a b k y).symm

theorem trace_path (F : Fin (m+1) → Matrix I I ℝ) :
    (List.ofFn F).prod.trace = ∑ a : I, ∑ y : Fin m → I, pathWeight F a a y := by
  exact sum_congr rfl fun a _ => entry_path F a a

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
