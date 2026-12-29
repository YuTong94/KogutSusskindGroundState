import KSVacuum.CoverKernelPair

/-!
# An exponential Hessian row estimate computed from actual finite local entries
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

theorem weighted_total {X T : Type} [Fintype T] {U : T → X → ℝ} {B : T → ℝ}
    {w : X → ℝ} (p : ∀ x, 0 ≤ w x) (h : ∀ t, Mass (fun x => w x * |U t x|) (B t)) :
    Mass (fun x => w x * |∑ t, U t x|) (∑ t, B t) := by
  have v : Mass (fun x => ∑ t, w x * |U t x|) (∑ t, B t) := by
    refine ⟨fun x => sum_nonneg fun t _ => (h t).nonneg x,
      summable_sum (fun t _ => (h t).summable),?_⟩
    rw [Summable.tsum_finsetSum (fun t _ => (h t).summable)]
    exact sum_le_sum fun t _ => (h t).bound
  refine v.mono (fun x => mul_nonneg (p x) (abs_nonneg _)) (fun x => ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (p x)

namespace Sheets
variable {I A Ω : Type} {r : ℕ}

open Coordinates
variable [Fintype I] [Fintype A] [Fintype Ω]
variable {F : Ω → (A → ℝ) → ℝ} {p : Ω → A → Lift I} {v : I → ℝ}

variable {n m l : ℕ} {α C : ℝ}

def charge (d : I → Grid.Sites n m l) (α : ℝ) (b : Fin 2 → Lift I) (g : ℝ) (i : I) :=
  if (b 1).1 = i then exp (α * (grid d).d (b 1) (b 0)) * |g| else 0

omit [Fintype I] in
theorem pair_charge (d : I → Grid.Sites n m l) (α : ℝ) (b : Fin 2 → Lift I)
    (g : ℝ) (x : Lift I) :
    Mass (fun y => exp (α * (grid d).d x y) * |occurrence b g ![y,x]|)
      (charge d α b g x.1) := by
  let z := x.2 - (b 1).2
  have h : HasSum (fun y => exp (α * (grid d).d x y) * |occurrence b g ![y,x]|)
      (charge d α b g x.1) := by
    refine (hasSum_ite_eq (translate (b 0) z) _).congr_fun fun y => ?_
    rw [pair_value]
    by_cases e : (b 1).1 = x.1
    · have u : translate (b 1) z = x := (translate_eq _ _ _).mpr ⟨e,rfl⟩
      have v := translate_distance d (b 1) (b 0) z
      rw [u] at v
      by_cases m : translate (b 0) z = y
      · subst y
        rw [v]
        simp [z,charge,e]
      change translate (b 0) (x.2 - (b 1).2) ≠ y at m
      simp [z,e,m,Ne.symm m]
    simp [charge,e]
  exact ⟨fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _),h.summable,h.tsum_eq.le⟩

def price (d : I → Grid.Sites n m l) (α : ℝ) (p : Ω → A → Lift I)
    (F : Ω → (A → ℝ) → ℝ) (v : I → ℝ) (i : I) :=
  ∑ u, ∑ b : Fin 2 → A, charge d α (fun a => p u (b a))
    (entry (F u) (sample (p u) v) b) i

omit [Fintype I] in
theorem hessian_rows {d : I → Grid.Sites n m l} (r : 0 ≤ α) (c : 0 ≤ C)
    (h : ∀ i, price d α p F v i ≤ C) : Rows (grid d) α C (hessian p F v) := by
  refine ⟨r,c,fun x => Mass.cost ?_ (h x.1)⟩
  unfold price charged hessian tensor
  apply weighted_total (fun _ => (exp_pos _).le)
  intro u
  apply weighted_total (fun _ => (exp_pos _).le)
  exact fun b => pair_charge d α _ _ x

end Sheets

end KSVacuum.Hessian.Cover
