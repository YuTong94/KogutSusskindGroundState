import KSVacuum.WeakGaussianTerms

/-!
# Absolute summability of all free-slot occurrences at fixed finite volume
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

namespace Terms
variable {t : Terms P I} (u : t.Control α B) (a : 0 ≤ α)

include u a in
theorem row_mass (i : I) : Mass (fun p => |t.row i p|) B :=
  (u i).mono (fun _ => abs_nonneg _) fun p =>
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))

include u a in
theorem entry_mass (i : I) : Mass (fun q : I × ℤ => |t.H q.2 i q.1|) B := by
  have h := push_bound t.tag (row_mass u a i) (fun _ => 1) (t.row i)
    (fun _ => zero_le_one) (fun _ => (one_mul _).le)
  simp only [one_mul] at h
  exact h

include u a in
theorem all_mass [Fintype I] : Mass (fun p => |t.weight p|) (Fintype.card I * B) := by
  have e (p : P) : |t.weight p| = ∑ i, |t.row i p| := by
    rw [sum_eq_single (t.left p).1]
    · simp [row]
    · intro i _ b
      simp [row,b.symm]
    · simp
  have l (i : I) (_ : i ∈ univ) : Summable (fun p => |t.row i p|) :=
    (row_mass u a i).summable
  refine ⟨fun _ => abs_nonneg _,?_,?_⟩
  · simp_rw [e]
    exact summable_sum l
  simp_rw [e]
  rw [Summable.tsum_finsetSum l]
  exact (sum_le_sum (fun i _ => (row_mass u a i).bound)).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

end Terms

theorem mass_test {w f : P → ℝ} {C : ℝ} (h : Mass (fun p => |w p|) B)
    (p : 0 ≤ C) (e : ∀ i, |f i| ≤ C) :
    Summable (fun i => w i * f i) := by
  refine ((h.scale p).dominates ?_).1
  intro i
  rw [abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (e i) (abs_nonneg _)

theorem Terms.apply_push {t : Terms P I} (u : t.Control α B) (a : 0 ≤ α) (i : I)
    [Fintype I] {C : ℝ} (p : 0 ≤ C) (f : I × ℤ → ℝ) (e : ∀ j, |f j| ≤ C) :
    (∑ j, ∑' m, t.H m i j * f (j,m)) = ∑' z, t.row i z * f (t.tag z) := by
  have r := mass_test (Terms.entry_mass u a i) p e
  have k := r.tsum_prod
  rw [tsum_fintype (fun j : I => ∑' m, t.H m i j * f (j,m))] at k
  refine k.symm.trans ?_
  exact push_integral t.tag ((Terms.row_mass u a i).scale p) (f := t.row i) f
    (fun x => by rw [abs_mul,mul_comm C]; exact mul_le_mul_of_nonneg_left (e _) (abs_nonneg _))

end Cells

end KSVacuum.Weak.Gaussian
