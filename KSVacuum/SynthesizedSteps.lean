import KSVacuum.RampProduct

/-!
# Synthesis errors and successful branch amplitudes

The implemented block can differ from the ideal split by η. The only
other assumption on the implementation is contraction, as holds for
every block of a unitary between isometric input and output embeddings.
-/

noncomputable section
namespace KSVacuum.Simulation
open Adiabatic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {n : ℕ} {T A B M L ξ η : ℝ} {H K V U : ℝ → E →L[ℂ] E} {D : ℝ → F →L[ℂ] F}
  {J : E →ₗᵢ[ℂ] F} {G : ℕ → E →L[ℂ] E}

def ideal (K : ℝ → E →L[ℂ] E) (J : E →ₗᵢ[ℂ] F) (D : ℝ → F →L[ℂ] F)
    (T : ℝ) (n i : ℕ) := split (T/n) (K (clock n i)) J (D (clock n i))

structure Synthesis (P G : ℕ → E →L[ℂ] E) (n : ℕ) (η : ℝ) : Prop where
  contract : ∀ i < n, ‖G i‖ ≤ 1
  precision : ∀ i < n, ‖G i - P i‖ ≤ η

structure Scheme (H K V : ℝ → E →L[ℂ] E) (J : E →ₗᵢ[ℂ] F) (D : ℝ → F →L[ℂ] F)
    (A B ξ : ℝ) : Prop where
  decompose : ∀ t ∈ interval, H t = K t + V t
  localStep : ∀ t ∈ interval, Approximation (K t) (V t) J (D t) A B ξ

namespace Scheme
variable (q : Scheme H K V J D A B ξ)
include q

theorem exact_synthesis (T : ℝ) (n : ℕ) :
    Synthesis (ideal K J D T n) (ideal K J D T n) n 0 := by
  refine ⟨fun i hi => (q.localStep _ (clock_mem (by omega) hi.le)).contract _,?_⟩
  intro i _
  simp

theorem gate (hT : 0 ≤ T) (s : Synthesis (ideal K J D T n) G n η) :
    Gate H G T (A+B) ξ η n := by
  refine ⟨s.contract,fun i hi => ?_⟩
  have k := clock_mem (n := n) (by omega) hi.le
  rw [q.decompose _ k,add_comm _ η]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ideal K J D T n i) _).trans
    (add_le_add (s.precision i hi) ((q.localStep _ k).step (by positivity)))

theorem total (hn : 0 < n) (hT : 0 ≤ T) (u : UnitaryPath H T U)
    (sl : ∀ t ∈ interval, ∃ d, HasDerivWithinAt H d interval t ∧ ‖d‖ ≤ L)
    (s : Synthesis (ideal K J D T n) G n η) :
    ‖chain G n - U 1‖ ≤ error T (A+B) L ξ η n := by
  apply ramp_error hn hT u ⟨?_,sl⟩ (q.gate hT s)
  intro t ht
  rw [q.decompose _ ht]
  have k := q.localStep _ ht
  exact (norm_add_le _ _).trans (add_le_add k.kinetic k.potential)

end Scheme

omit [CompleteSpace E] in
theorem chain_contract (c : ∀ i < n, ‖G i‖ ≤ 1) : ‖chain G n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [chain]
    exact (prod_bound (c n (by omega)) (ih fun i hi => c i (by omega))).trans_eq (one_mul _)

omit [CompleteSpace E] in
theorem step_state {W P : E →L[ℂ] E} {x y : E} {a b : ℝ}
    (c : ‖W‖ ≤ 1) (d : ‖W-P‖ ≤ b) (e : ‖x-y‖ ≤ a) (f : ‖y‖ = 1) :
    ‖W x-P y‖ ≤ a+b := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W y) _).trans
  rw [← map_sub,← sub_apply]
  apply add_le_add
  · exact (W.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) c).trans e)
  · exact ((W-P).le_opNorm _).trans (by rw [f,mul_one]; exact d)

end KSVacuum.Simulation
