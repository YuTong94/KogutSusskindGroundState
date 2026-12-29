import KSVacuum.CoverKernelTile

/-!
# The true finite Hessian on every repeated torus is the periodized cover Hessian
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {I A Ω : Type} {r : ℕ}

open Coordinates
variable [Fintype I] [Fintype A] [Fintype Ω]
variable {F : Ω → (A → ℝ) → ℝ} {p : Ω → A → Lift I} {v : I → ℝ}


def tiled (r : ℕ) (p : Ω → A → Lift I) (u : Ω × Grid.Sites r r r)
    (a : A) : Lift (Copies I r) := (placed (p u.1 a) u.2,0)

def repeated (r : ℕ) [NeZero r] (p : Ω → A → Lift I) (F : Ω → (A → ℝ) → ℝ) :=
  action (tiled r p) (fun u => F u.1)

omit [Fintype I] in
theorem hessian_mask {J : Type} [DecidableEq J] (q : Period (Lift I) J)
    (p : Ω → A → Lift I) (F : Ω → (A → ℝ) → ℝ) (v : I → ℝ) (x : Lift I) (j : J) :
    HasSum (fun y => if q.project y = j then hessian p F v x y else 0)
      (∑ u, ∑ b : Fin 2 → A, if (p u (b 1)).1 = x.1 ∧
        q.project (translate (p u (b 0)) (x.2 - (p u (b 1)).2)) = j then
          entry (F u) (sample (p u) v) b else 0) := by
  have t := hasSum_sum (s:=univ) fun u _ => hasSum_sum (s:=univ) fun (b : Fin 2 → A) _ =>
    pair_mask q (fun a => p u (b a)) (entry (F u) (sample (p u) v) b) x j
  refine t.congr_fun fun y => ?_
  by_cases e : q.project y = j <;> simp [e,hessian,tensor]

omit [Fintype I] [Fintype A] [Fintype Ω] in
theorem tiled_sample (r : ℕ) (p : Ω → A → Lift I) (v : I → ℝ) (u : Ω × Grid.Sites r r r) :
    sample (tiled r p u) (fun x => v x.1) = sample (p u.1) v := by
  funext i
  rfl

theorem tiled_terms [NeZero r] {k : ℕ} (h : ∀ u, ContDiffAt ℝ k (F u) (sample (p u) v))
    (j : Fin k → Copies I r) :
    entry (repeated r p F) (fun x => v x.1) j =
      ∑ u, ∑ z : Grid.Sites r r r, ∑ b : Fin k → A,
        if (fun a => placed (p u (b a)) z) = j then
          entry (F u) (sample (p u) v) b else 0 := by
  have s (u : Ω × Grid.Sites r r r) : ContDiffAt ℝ k (F u.1)
      (sample (tiled r p u) (fun x => v x.1)) := by
    rw [tiled_sample]
    exact h _
  rw [repeated,action_entry j (p:=tiled r p) (F:=fun u : Ω × Grid.Sites r r r => F u.1) s,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  exact congrArg (fun x => entry (F u) x b) (tiled_sample r p v (u,z))

theorem tiled_entry [NeZero r] (h : ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) v))
    (i j : Copies I r) :
    Coordinates.matrix (repeated r p F) (fun x => v x.1) i j =
      ∑ u, ∑ z : Grid.Sites r r r, ∑ b : Fin 2 → A,
        if (fun a => placed (p u (b a)) z) = ![j,i] then
          entry (F u) (sample (p u) v) b else 0 := by
  have t := tiled_terms h ![j,i]
  rw [entry,iteratedFDeriv_two_apply] at t
  rw [Coordinates.matrix,Matrix.of_apply]
  exact t

theorem conditional_eq {b c : Prop} {s : Decidable b} {t : Decidable c}
    (h : b ↔ c) (w : ℝ) : @ite ℝ b s w 0 = @ite ℝ c t w 0 := by
  by_cases e : b
  · simp [e,h.mp e]
  simp [e,mt h.mpr e]

theorem tiled_hessian [DecidableEq I] (r : ℕ) [NeZero r]
    (h : ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) v)) :
    (box I r).matrix (hessian p F v) = Coordinates.matrix (repeated r p F) (fun x => v x.1) := by
  ext i j
  rw [tiled_entry h,Period.matrix_apply,Period.row,(hessian_mask _ _ _ _ _ _).tsum_eq]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  refine Eq.trans ?_ (placed_sum (fun a => p u (b a)) (entry (F u) (sample (p u) v) b) i j).symm
  exact conditional_eq Iff.rfl _

end Sheets

end KSVacuum.Hessian.Cover
