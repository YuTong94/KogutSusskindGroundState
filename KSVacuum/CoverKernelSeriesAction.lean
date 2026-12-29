import KSVacuum.CoverKernelFamilies
import KSVacuum.CoverKernelLocalGap
import KSVacuum.RectJetSeries
import KSVacuum.HessianChartNext

/-!
# Termwise action Hessians for summable families of finite stencils
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
open Coordinates Haar.Forest.Rect.Jets
variable {T I : Type} {A Ω : T → Type}
variable [Fintype I] [∀ t, Fintype (A t)] [∀ t, Fintype (Ω t)]
variable {p : ∀ t, Ω t → A t → Lift I} {F : ∀ t, Ω t → (A t → ℝ) → ℝ}
variable {v : I → ℝ} {n m l k r : ℕ} {α c C : ℝ} {d : I → Grid.Sites n m l}


theorem series_entry {f : T → (I → ℝ) → ℝ} {b : ℕ → T → ℝ}
    (h : Majorized n f b) (u : r ≤ n) (v : I → ℝ) (j : Fin r → I) :
    HasSum (fun t => entry (f t) v j) (entry (fun x => ∑' t, f t x) v j) := by
  have t := (h.absolute u v).of_norm.hasSum
  have w := (Coordinates.probe j).hasSum t
  rw [entry,h.exchange u v]
  exact w

theorem series_matrix {f : T → (I → ℝ) → ℝ} {b : ℕ → T → ℝ}
    (h : Majorized 2 f b) (v : I → ℝ) (i j : I) :
    (∑' t, Coordinates.matrix (f t) v i j) =
      Coordinates.matrix (fun x => ∑' t, f t x) v i j := by
  simpa only [Coordinates.pair] using (series_entry h le_rfl v ![j,i]).tsum_eq

omit [Fintype I] in
theorem billed_hessian (a : 0 ≤ α) (c₀ : 0 ≤ C)
    (w : ∀ i, Mass (fun t => price d α (p t) (F t) v i) C) :
    Billed (grid d) α C (fun t => hessian (p t) (F t) v)
      (fun t x => price d α (p t) (F t) v x.1) := by
  refine ⟨a,c₀,?_,fun x => w x.1⟩
  intro t x
  unfold price charged hessian tensor
  apply weighted_total (fun _ => (exp_pos _).le)
  intro u
  apply weighted_total (fun _ => (exp_pos _).le)
  exact fun b => pair_charge d α _ _ x

def full (p : ∀ t, Ω t → A t → Lift I) (F : ∀ t, Ω t → (A t → ℝ) → ℝ)
    (v : I → ℝ) := accumulated (fun t => hessian (p t) (F t) v)

omit [Fintype I] in
theorem full_invariant (p : ∀ t, Ω t → A t → Lift I) (F : ∀ t, Ω t → (A t → ℝ) → ℝ)
    (v : I → ℝ) : Invariant (full p F v) := by
  intro i x j y z
  exact tsum_congr fun t => hessian_invariant (p t) (F t) v i x j y z

variable [DecidableEq I] {b : ℕ → T → ℝ}
variable (h : ∀ t u, ContDiffAt ℝ 2 (F t u) (sample (p t u) v))
  (a : 0 ≤ α) (c₀ : 0 ≤ C) (w : ∀ i, Mass (fun t => price d α (p t) (F t) v i) C)
include h a c₀ w

theorem full_periodic (u : Majorized 2 (fun t => action (p t) (F t)) b) :
    (quotient I).matrix (full p F v) = Coordinates.matrix
      (fun y => ∑' t, action (p t) (F t) y) v := by
  ext i j
  rw [full,(billed_hessian a c₀ w).matrix,← series_matrix u]
  exact tsum_congr fun t => congrArg (fun M : Mat I => M i j) (hessian_periodic (h t))

theorem full_tiled (r : ℕ) [NeZero r]
    (u : Majorized 2 (fun t => repeated r (p t) (F t)) b) :
    (box I r).matrix (full p F v) = Coordinates.matrix
      (fun y => ∑' t, repeated r (p t) (F t) y) (fun x => v x.1) := by
  ext i j
  rw [full,(billed_hessian a c₀ w).matrix,← series_matrix u]
  exact tsum_congr fun t => congrArg (fun M : Mat (Copies I r) => M i j) (tiled_hessian r (h t))

end Sheets

end KSVacuum.Hessian.Cover
