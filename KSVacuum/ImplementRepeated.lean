import KSVacuum.ImplementJoint

/-!
# A linear error bound for repeated tests on the same register
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection.Implementation
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {δ η : ℝ}
variable {A B : β → E →L[ℂ] E} {n : ℕ}

theorem split_sum (f : (Fin (n+1) → β) → ℝ) :
    ∑ w, f w = ∑ y : Fin n → β, ∑ i : β, f (Fin.cons i y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => β)).sum_comp f,
    Fintype.sum_prod_type,sum_comm]
  rfl

def run (A : β → E →L[ℂ] E) (x : E) (y : β) := A y x
def repeatTest (A : β → E →L[ℂ] E) (n : ℕ) (x : E) (w : Fin n → β) :=
  (List.ofFn (fun i => A (w i))).prod x

omit [Fintype β] in
theorem repeat_cons (A : β → E →L[ℂ] E) (x : E) (i : β) (y : Fin n → β) :
    repeatTest A (n+1) x (Fin.cons i y) = A i (repeatTest A n x y) := by
  simp only [repeatTest,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ]
  rfl

theorem iter_contract (h : Contracts (run A)) (n : ℕ) : Contracts (repeatTest A n) := by
  intro v
  induction n with
  | zero => simp [repeatTest]
  | succ n ih =>
    rw [split_sum]
    simp only [repeat_cons]
    exact (sum_le_sum (fun y _ => h (repeatTest A n v y))).trans ih

theorem iter_approx (ha : Contracts (run A)) (hb : Contracts (run B))
    (hd : 0 ≤ δ) (h : Approximates (run A) (run B) δ) (n : ℕ) :
    Approximates (repeatTest A n) (repeatTest B n) (n*δ) := by
  intro v
  induction n with
  | zero => simp [repeatTest]
  | succ n ih =>
    let f (w : Fin (n+1) → β) := A (w 0) (repeatTest B n v (Fin.tail w))
    rw [Nat.cast_succ,add_mul,one_mul,add_mul]
    apply triangle _ f _ (by positivity) (by positivity)
    · rw [split_sum]
      simp only [repeat_cons,f,Fin.cons_zero,Fin.tail_cons,← map_sub]
      exact (sum_le_sum fun y _ => ha (repeatTest A n v y-repeatTest B n v y)).trans ih
    rw [split_sum]
    simp only [repeat_cons,f,Fin.cons_zero,Fin.tail_cons]
    apply (sum_le_sum (s := univ) (fun y _ => h (repeatTest B n v y))).trans
    simp only [mul_pow,← mul_sum]
    exact mul_le_mul_of_nonneg_left (iter_contract hb n v) (sq_nonneg _)

end KSVacuum.Measurement.Selection.Implementation
