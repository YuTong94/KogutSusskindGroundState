import KSVacuum.PWSeries

/-!
# Recovering the Haar Gram matrix from two generating variables
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature
variable {m n : ℕ}

def series (F : At n → GroupQ → ℂ) (z : ℂ) (q : GroupQ) := table (fun i => F i q) z

theorem series_cont {F : At n → GroupQ → ℂ} (hF : ∀ i, Continuous (F i))
    (z : ℂ) : Continuous (series F z) := by
  unfold series table
  fun_prop

theorem bracket_flip (f g : GroupQ → ℂ) : bracket f g = conj (bracket g f) := by
  rw [bracket,bracket,← integral_conj]
  simp only [map_mul,starRingEnd_self_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem bracket_scale (a b : ℂ) (f g : GroupQ → ℂ) :
    bracket (fun q => a*f q) (fun q => b*g q) = conj a * b * bracket f g := by
  rw [bracket,bracket,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp only [map_mul]; ring)

variable {F : At n → GroupQ → ℂ} {G : At m → GroupQ → ℂ}
  (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))

include hG in
theorem second_series {f : GroupQ → ℂ} (hf : Continuous f) (w : ℂ) :
    bracket f (series G w) = table (fun j => bracket f (G j)) w := by
  simp only [bracket,series,table,mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun _ _ => Hopf.int_compact (by fun_prop))]
  simp only [integral_mul_const]

include hF hG in
theorem both_series (z w : ℂ) :
    bracket (series F z) (series G w) =
      table (fun i => table (fun j => bracket (F i) (G j)) w) (conj z) := by
  rw [bracket_flip,second_series hF (series_cont hG _)]
  unfold table
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,← bracket_flip,second_series hG (hF i)]
  rfl

include hF hG in
theorem separate (h : ∀ z w, bracket (series F z) (series G w) = 0)
    (i : At n) (j : At m) : bracket (F i) (G j) = 0 := by
  apply kernel_unique (fun i j => bracket (F i) (G j)) (fun _ _ => 0) _ i j
  intro z w
  rw [← both_series hF hG,h]
  simp [table]

include hF in
theorem separate_eq {R : At n → GroupQ → ℂ} (hR : ∀ i, Continuous (R i)) (c : ℂ)
    (h : ∀ z w, bracket (series F z) (series R w) = (1+conj z*w)^n * c)
    (i j : At n) : bracket (F i) (R j) = diag c i j := by
  apply kernel_unique (fun i j => bracket (F i) (R j)) (diag c) _ i j
  intro z w
  rw [← both_series hF hR,diag_table,h]

end KSVacuum.Physical.PW
