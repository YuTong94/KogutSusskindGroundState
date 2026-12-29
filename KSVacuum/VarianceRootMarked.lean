import KSVacuum.VarianceRootEstimate
import KSVacuum.HessianChartMarked

/-!
# Exponential summability with the root or any derivative direction pinned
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

def amplitude (ρ : J → I) (F : J → (I → ℝ) → ℝ) (x : I → ℝ)
    (u : Fin (r+1) → I) :=
  ∑ j ∈ univ.filter (fun j => ρ j = u (Fin.last r)), |entry (F j) x (Fin.init u)|

include e in
theorem anchored_envelope (u : Fin (r+1) → I) (hr : r ≤ n)
    (h : Test x n (attenuate G α (u (Fin.last r))) B f) :
    |entry f x (Fin.init u)| ≤ envelope G (α/8) B u := by
  let i := u (Fin.last r)
  have w (a : Fin (r+1)) : |entry f x (Fin.init u)| ≤ B*attenuate G α i (u a) := by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · change _ ≤ B*attenuate G α i i
      rw [attenuate_self,mul_one]
      exact h.bound _ hr _
    exact h.leg r hr (Fin.init u) j
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup univ univ_nonempty
    (fun a => G.dist i (u a))
  have d (a : Fin (r+1)) : G.dist i (u a) ≤ G.dist i (u k) :=
    (le_sup (f := fun a => G.dist i (u a)) (mem_univ a)).trans hk.le
  have l : diameter G u ≤ 2 * G.dist i (u k) := by
    apply diameter_le
    intro a b
    rw [two_mul]
    apply (G.triangle _ i _).trans
    rw [G.sym (u a) i]
    exact add_le_add (d a) (d b)
  have v : (diameter G u : ℝ) ≤ 2 * G.d i (u k) := by unfold Hessian.Grid.d; exact_mod_cast l
  apply (w k).trans
  apply mul_le_mul_of_nonneg_left _ h.pos
  rw [attenuate,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left v e.le]

include e in
theorem Occupancy.amplitude_bound (o : Occupancy ρ D) (b : 0 ≤ B)
    {F : J → (I → ℝ) → ℝ} (a : ∀ j, Test x n (attenuate G α (ρ j)) B (F j))
    (u : Fin (r+1) → I) (hr : r ≤ n) :
    amplitude ρ F x u ≤ envelope G (α/8) (D*B) u := by
  have z : 0 ≤ envelope G (α/8) B u := mul_nonneg b (exp_pos _).le
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_right (o (u (Fin.last r))) z) ?_)
  · rw [← nsmul_eq_mul,← sum_const]
    unfold amplitude
    refine sum_le_sum fun j hj => ?_
    have y := a j
    rw [(mem_filter.mp hj).2] at y
    exact anchored_envelope e u hr y
  exact le_of_eq (mul_assoc _ _ _).symm

include v e in
theorem stepCost_nonneg (b : 0 ≤ B) (d n : ℕ) : 0 ≤ stepCost V α B d n := by
  have a := price_nonneg v e d
  have y := price_nonneg v (half_pos e) d
  apply le_trans _ (le_max_right ..)
  unfold rootPairCost
  positivity

include v e in
theorem rootedCost_nonneg (b : 0 ≤ B) (d n : ℕ) : 0 ≤ rootedCost V α B d n :=
  stepCost_nonneg v (by positivity) (stepCost_nonneg v (by positivity)
    (stepCost_nonneg v e b d (n+4)) d (n+2)) d n

include geo v e

theorem Occupancy.marked (o : Occupancy ρ D) (m : 0 ≤ D) (b : 0 ≤ B)
    {F : J → (I → ℝ) → ℝ} (a : ∀ j, Test x n (attenuate G α (ρ j)) B (F j))
    (hr : r ≤ n) :
    Marked G (2*(α/8)) (D*B * pinCost (r+1) V (2*(α/8)) d)
      (amplitude (r := r) ρ F x) := by
  have y := Hessian.Coordinates.marked G geo v (by positivity : 0 < α/8) (mul_nonneg m b) (r+1)
  exact y.mono le_rfl le_rfl (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun u => o.amplitude_bound e b a u hr)

theorem Split.marked (h : Split p U W) (o : Occupancy ρ D) (m : 0 ≤ D) (b : 0 ≤ B)
    (u : ∀ j, ∀ r ≤ 3, Test x (n+6) (attenuate G α (ρ j)) B (W j r))
    {k : ℕ} (hk : k ≤ 3) (hr : r ≤ n) :
    Marked G (2*(decayRate α/8))
      (D*(4 * perRoot V α B D d n)*pinCost (r+1) V (2*(decayRate α/8)) d)
      (amplitude (r := r) ρ (fun j => part U (W j) k) x) := by
  have l : 0 ≤ perRoot V α B D d n := by
    apply rootedCost_nonneg v (by positivity)
    exact b.trans (le_max_left ..)
  exact o.marked geo v (by unfold decayRate; positivity) m (by positivity)
      (fun j => h.estimated_part geo v e o m b u j hk) hr

end KSVacuum.Perturbed.Variance.Roots
