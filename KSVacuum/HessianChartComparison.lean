import KSVacuum.HessianChartWindow

/-!
# Assembling local matrix comparisons with a global Schur perturbation
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix Real
variable {I : Type} [Fintype I] {G : Grid I}
  {H K : Mat I} {A B C L V R E : ℝ} {s : ℕ} (S : Finset I)

def windowCount (V R : ℝ) (s : ℕ) := V * (1 + (⌈R⌉₊:ℝ))^s

theorem window_card (g : G.Volume V s) (i : I) (R : ℝ) :
    G.count R i ≤ windowCount V R s := by
  apply le_trans _ (g i ⌈R⌉₊)
  rw [Grid.count,Grid.count,Nat.cast_le]
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hj).2.trans_le (Nat.le_ceil R)).trans
    (lt_add_one _)⟩

def OnWindows (G : Grid I) (R B : ℝ) (K : Mat I) (D : I → Mat I) :=
  ∀ i j k, G.d i j < R → G.d i k < R → |K j k - D i j k| ≤ B

theorem window_error (g : G.Volume V s) (c : 0 ≤ B) {D : I → Mat I}
    (d : OnWindows G R B K D) (i : I) :
    Schur (mask (G.ball R i) (K - D i)) (windowCount V R s * B) := by
  have t : ∀ j ∈ G.ball R i, G.d i j < R := by
    intro j e
    rw [G.flip]
    exact (mem_filter.mp e).2
  have u := masked (G.ball R i) (H := K - D i) c (fun j hj k hk => d i j k (t j hj) (t k hk))
  have l := mul_le_mul_of_nonneg_right (window_card g i R) c
  exact ⟨fun _ => (u.row _).trans l,fun _ => (u.col _).trans l⟩

def compare (g : G.Volume V s) (c : 0 ≤ B) {D : I → Mat I}
    (d : OnWindows G R B K D) (h : ∀ i, Lower (D i) L) (p : Schur (H-K) E) :
    Frames G R L (E + windowCount V R s * B) H I where
  frame := fun _ x => x
  flat := D
  perturb := fun i => H - K + mask (G.ball R i) (K - D i)
  lower := h
  error := fun i => schur_add p (window_error g c d i)
  orthogonal := fun _ _ => rfl
  local_form := by
    intro i x hx
    have a : ∀ j, j ∉ G.ball R i → x j = 0 := by
      intro j hj
      apply hx
      rw [G.flip]
      exact le_of_not_gt (fun p => hj (mem_filter.mpr ⟨mem_univ _,p⟩))
    have add (A B : Mat I) (j : I) : act (A+B) x j = act A x j + act B x j := by
      simp only [act,Matrix.add_apply,add_mul,sum_add_distrib]
    simp only [add,mul_add,sum_add_distrib]
    rw [masked_form _ _ a]
    simp only [act,Matrix.sub_apply,sub_mul,sum_sub_distrib,mul_sub]
    ring

end KSVacuum.Hessian.Coordinates
