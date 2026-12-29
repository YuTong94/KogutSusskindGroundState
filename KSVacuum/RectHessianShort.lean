import KSVacuum.RectHessianClassical

/-!
# Quantitative support bounds for chart terms of strictly finite range
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}

structure Short (v : Vert n m l) (w : Window k) (r : ℕ) (B : ℝ)
    (F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ) : Prop where
  nonneg : 0 ≤ B
  smooth : ∀ {V u}, Curvature V w.parent → ‖u‖ ≤ w.core → ContDiffAt ℝ r (F V) u
  bound : ∀ {V u}, Curvature V w.parent → ‖u‖ ≤ w.core →
    ‖iteratedFDeriv ℝ r (F V) u‖ ≤ B
  local_eq : ∀ {V W y z}, Agree v 8 V W → P.Same v 4 (P.bundle y) (P.bundle z) → F V y = F W z

variable {P v} (h : P.Short v w r B F) (p : 0 < α)
  (b : Curvature V w.parent) (e : ‖u‖ ≤ w.core)
  (j : Fin r → P.Scalar) (i : Fin r) (L : ℕ)
include h b e

theorem Short.vanish (q : 4 < P.labelRadius v j) : entry (F V) u j = 0 := by
  obtain ⟨a,_,t⟩ := Finset.exists_mem_eq_sup (s := univ)
    (show (univ : Finset (Fin r)).Nonempty from by
      by_contra s
      simp [labelRadius,not_nonempty_iff_eq_empty.mp s] at q)
    (fun a => P.siteDist v (j a))
  apply entry_zero j (h.smooth b e) a
  intro y z hy
  apply h.local_eq (fun _ _ => rfl)
  intro f hf
  funext c
  apply hy (f,c)
  intro eq
  have t' : P.labelRadius v j = P.siteDist v (j a) := t
  rw [← eq] at t'
  have l : P.siteDist v (f,c) ≤ 4 := (torus_iff _ _).mpr hf
  omega

include p

theorem Short.tails :
    |entry (F V) u j| ≤ B * Real.exp (96*α) * Real.exp (-(16*α)*P.labelRadius v j) := by
  have a := h.nonneg
  by_cases l : 4 < P.labelRadius v j
  · rw [h.vanish b e j l,abs_zero]
    positivity
  refine (entry_le j).trans ((h.bound b e).trans ?_)
  rw [mul_assoc,← Real.exp_add]
  apply le_mul_of_one_le_right a
  rw [Real.one_le_exp_iff]
  have d : (P.labelRadius v j:ℝ) ≤ 4 := by exact_mod_cast le_of_not_gt l
  nlinarith

theorem Short.paid :
    |entry (F V) u j| ≤ B * Real.exp (96*α) *
      Real.exp (-(4*α)*diameter P.scalarGrid j) * Real.exp (-α*P.siteDist v (j i)) := by
  have a := h.nonneg
  refine (h.tails p b e j).trans ?_
  simpa only [Nat.cast_zero,mul_zero,sub_zero] using P.reserve v p j i 0
    (B * Real.exp (96*α)) (by positivity) _ le_rfl (Nat.zero_le _)

theorem Short.outside (b' : Curvature W w.parent) (a : Agree (P.location (j i)) L V W) :
    |entry (F V) u j - entry (F W) u j| ≤
      2 * (B * Real.exp (96*α)) * Real.exp (-(4*α)*diameter P.scalarGrid j - α*L) *
        Real.exp (-α*P.siteDist v (j i)) := by
  have c := h.nonneg
  by_cases t : 4 < P.labelRadius v j
  · rw [h.vanish b e j t,h.vanish b' e j t,sub_self,abs_zero]
    positivity
  by_cases l : 12 ≤ L
  · have n : Near 4 (P.location (j i)) v := by
      rw [← torus_iff,Grid.sym]
      exact (P.radius_member v j i).trans (le_of_not_gt t)
    have x : F V = F W := funext fun _ => h.local_eq (a.move n l) (fun _ _ => rfl)
    rw [x,sub_self,abs_zero]
    positivity
  refine le_trans (abs_sub _ _) (le_trans ?_ (P.reserve v p j i L (2*(B * Real.exp (96*α)))
    (by positivity) 6 (by omega) (by omega)))
  have t₁ : B * Real.exp (96*α) * Real.exp (-(16*α)*(6:ℕ)) = B := by
    rw [mul_assoc,← Real.exp_add]
    norm_num
    ring_nf
    simp
  rw [mul_assoc 2,t₁,two_mul]
  exact add_le_add ((entry_le j).trans (h.bound b e)) ((entry_le j).trans (h.bound b' e))

end KSVacuum.Haar.Forest.Rect.Mesh
