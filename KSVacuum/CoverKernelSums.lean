import KSVacuum.CoverKernelRealized

/-!
# Finite aggregations and equality of the action near the evaluation point
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
open Coordinates
variable {I : Type} [Fintype I] [DecidableEq I] {n m l k : ℕ}
    {α β C D c : ℝ} {G : Grid (Lift I)} {u : I → ℝ}
    {f g : (I → ℝ) → ℝ}

open Filter Topology
variable {T : Tower I}

theorem Realized.zero (a : 0 ≤ α) : Realized G α 0 u (fun _ => 0) (fun _ _ => 0) := by
  have d (J : Type) [Fintype J] [DecidableEq J] (q : Period (Lift I) J) (x : J → ℝ) :
      q.matrix 0 = Coordinates.matrix (fun _ => 0) x := by
    ext i j
    rw [Period.matrix_apply,← pair,entry]
    simp [Period.row]
  refine ⟨contDiffAt_const,fun _ => contDiffAt_const,0,⟨a,le_rfl,?_⟩,
    fun _ _ _ _ _ => rfl,d _ _ _,fun _ => d _ _ _⟩
  intro x
  have y : charged G α 0 x = fun _ => 0 := by funext j; simp [charged]
  rw [y]
  exact ⟨fun _ => le_rfl,summable_zero,by simp⟩

theorem Realized.sum {B : Type} (s : Finset B) (a : 0 ≤ α)
    {F : B → (I → ℝ) → ℝ} {S : B → Tower I} {b : B → ℝ}
    (h : ∀ i ∈ s, Realized G α (b i) u (F i) (S i)) :
    Realized G α (∑ i ∈ s, b i) u (fun x => ∑ i ∈ s, F i x)
      (fun r x => ∑ i ∈ s, S i r x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Realized.zero a
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j e => h j (mem_insert_of_mem e)))

theorem Realized.germ (h : Realized G α C u f T) (e : g =ᶠ[𝓝 u] f) :
    Realized G α C u g T := by
  obtain ⟨K,b,j,t,v⟩ := h.witness
  refine ⟨h.smooth.congr_of_eventuallyEq e,h.tiled,K,b,j,?_,v⟩
  rw [t,Coordinates.matrix,Coordinates.matrix,(e.fderiv (𝕜:=ℝ)).fderiv_eq]

end Sheets

end KSVacuum.Hessian.Cover
