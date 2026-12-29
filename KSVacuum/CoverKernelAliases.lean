import KSVacuum.CoverKernelLower

/-!
# Joint row bound for all image errors inside an injectively projected region
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Cube.Matrix
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {J : Type} [Fintype J] {q : Period X I} {f : J → X} {R c : ℝ}


namespace Period
variable [DecidableEq I]

def aliases (q : Period X I) (A : X → X → ℝ) (x y z : X) :=
  if q.project z = q.project y ∧ z ≠ y then A x z else 0

theorem image_entry (a : Rows G α C A) (j : q.Compatible A) (x y : X) :
    q.matrix A (q.project x) (q.project y) - A x y = ∑' z, q.aliases A x y z := by
  rw [← j,Period.row,← (hasSum_ite_eq y (A x y)).tsum_eq,
    ← (q.masked a x (q.project y)).tsum_sub (hasSum_ite_eq y _).summable]
  apply tsum_congr
  intro z
  by_cases e : z = y
  · subst z
    simp [aliases]
  simp [aliases,e]

theorem image_majorant (a : Rows G α C A) (s : q.Separated G P)
    (e : Function.Injective (q.project ∘ f)) (x : X) (d : ∀ i, G.d x (f i) ≤ R) :
    Mass (fun z => ∑ i, |q.aliases A x (f i) z|) (exp (-α*(P-R))*C) := by
  refine ((a.total x).scale (exp_pos (-α*(P-R))).le).mono
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (fun z => ?_)
  by_cases h : ∃ i, q.project z = q.project (f i) ∧ z ≠ f i
  · obtain ⟨i,b,u⟩ := h
    rw [sum_eq_single i]
    · have v := (s _ _ b u).trans (G.tri (f i) x z)
      rw [G.flip (f i) x] at v
      have t : P - R ≤ G.d x z := by linarith only [v,d i]
      rw [aliases,ite_eq_left ⟨b,u⟩,charged,← mul_assoc,← exp_add]
      refine le_mul_of_one_le_left (abs_nonneg _) (one_le_exp ?_)
      linarith only [mul_le_mul_of_nonneg_left t a.rate]
    · intro k _ ne
      have l : q.project z ≠ q.project (f k) :=
        fun y => ne (e (y.symm.trans b))
      simp [aliases,l]
    simp
  have t : (∑ i, |q.aliases A x (f i) z|) = 0 :=
    sum_eq_zero fun i _ => by rw [aliases,ite_eq_right (fun u => h ⟨i,u⟩),abs_zero]
  rw [t,charged]
  positivity

theorem image_rows (a : Rows G α C A) (s : q.Separated G P) (j : q.Compatible A)
    (e : Function.Injective (q.project ∘ f)) (x : X) (d : ∀ i, G.d x (f i) ≤ R) :
    ∑ i, |q.matrix A (q.project x) (q.project (f i)) - A x (f i)| ≤ exp (-α*(P-R))*C := by
  have h := image_majorant a s e x d
  have m (i : J) : Summable (fun z => |q.aliases A x (f i) z|) :=
    (h.mono (fun _ => abs_nonneg _) fun z => single_le_sum
      (f:=fun j => |q.aliases A x (f j) z|) (fun _ _ => abs_nonneg _) (mem_univ i)).summable
  have v := h.bound
  rw [Summable.tsum_finsetSum (fun i _ => m i)] at v
  refine (sum_le_sum fun i _ => ?_).trans v
  rw [image_entry a j]
  let u := q.aliases A x (f i)
  have w : Summable (fun z => ‖u z‖) := by simpa only [Real.norm_eq_abs] using m i
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm w

end Period

end KSVacuum.Hessian.Cover
