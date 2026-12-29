import KSVacuum.VarianceRootSites

/-!
# A bound per root for the factors left in the fourth-order residual
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
open Hessian Hessian.Coordinates
variable {G : Hessian.Grid I} {B C V α β : ℝ} {d t : ℕ}
  (geo : G.Growth V d) (v : 0 ≤ V) (e : 0 < α)
variable {J : Type} [Fintype J] {W : J → Fields I} {ρ : J → I} {D : ℝ}

def slice (U A : Fields I) (r s : ℕ) :=
  if s ≤ r then portion U A s (r-s) else fun _ => 0

theorem Split.slice_regular (h : Split p U W) (j : J) (r s : ℕ) :
    Regular p (slice U (W j) r s) := by
  unfold slice
  split
  · exact h.regular j _ _
  exact Regular.const _

theorem Split.slices (h : Split p U W) (r s : ℕ) :
    layer U r s = fun x => ∑ j, slice U (W j) r s x := by
  by_cases l : s ≤ r
  · simp only [layer,slice,ite_eq_left l,h.components]
  simp only [layer,slice,ite_eq_right l,sum_const_zero]

def factorCost (V α B : ℝ) (d n : ℕ) :=
  B*price V α d + rootPairCost V α B B d n

namespace Tracked
variable (a : Tracked G α (n+2) 3 B x U A i)
include a

theorem local_slice (l : r ≤ 3) (s : ℕ) :
    Test x (n+2) (attenuate G α i) B (slice U A r s) := by
  unfold slice
  split
  · exact a.one s (by omega) _ (by omega)
  exact Test.constant (by simpa using a.all.pos) fun _ => (exp_pos _).le

include geo v e

theorem residual_trace (s : ℕ) :
    Test x n (attenuate G (α/4) i) (factorCost V α B d n) (lap (slice U A 3 s)) := by
  have y := root_lap geo v e (a.local_slice le_rfl s)
  have r := price_nonneg v (half_pos e) d
  have b := a.all.pos
  exact y.weaken le_rfl le_rfl (le_add_of_nonneg_right (by unfold rootPairCost; positivity))

theorem residual_pair {k : ℕ} (l : r ≤ 3) (u : k ≤ 3) (s t : ℕ) :
    Test x n (attenuate G (α/4) i) (factorCost V α B d n)
      (join (slice U A r s) (layer U k t)) := by
  have b := a.all.pos
  have c := price_nonneg v e d
  have y := price_nonneg v (half_pos e) d
  unfold layer
  split
  · have left := (a.local_slice l s).mono (Nat.le_succ (n+1))
    have right := (a.all.previous t (by omega) (k-t) (by omega)).weaken le_rfl
      (Nat.le_succ (n+1)) le_rfl
    exact (root_pair geo v e left right).weaken le_rfl le_rfl
      (le_add_of_nonneg_left (mul_nonneg b c))
  rw [join_zero]
  exact Test.constant (by rw [abs_zero]; unfold factorCost rootPairCost; positivity)
    fun _ => (exp_pos _).le

end Tracked

theorem sum_value {H : J → ℝ} (h : ∀ j, |H j| ≤ B) : |∑ j, H j| ≤ Fintype.card J * B :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h j).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

include geo v e in
theorem Split.price_of_tracking (h : Split p U W)
    (a : ∀ x j, Tracked G α 2 3 B x U (W j) (ρ j)) :
    Price U (Fintype.card J * factorCost V α B d 0) := by
  have tr (s : ℕ) (x : I → ℝ) : |lap (layer U 3 s) x| ≤ Fintype.card J * factorCost V α B d 0 := by
    rw [h.slices,lap_sum (F := fun j => slice U (W j) 3 s)
      (fun j _ => h.slice_regular j 3 s)]
    exact sum_value fun j => ((a x j).residual_trace geo v e s).value
  refine ⟨(abs_nonneg _).trans (tr 0 0),fun s _ x => tr s x,?_⟩
  intro i hi k hk _ s _ t _ x
  rw [h.slices i,join_sum_left (F := fun j => slice U (W j) i s)
    (fun j _ => h.slice_regular j i s)]
  exact sum_value fun j => ((a x j).residual_pair geo v e hi hk s t).value

end KSVacuum.Perturbed.Variance.Roots
