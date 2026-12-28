import KSVacuum.CodeTelescope

/-!
# A unitary ideal grid schedule and error budget for arbitrary synthesis
-/

noncomputable section
namespace KSVacuum.Simulation

set_option maxRecDepth 8000

open Adiabatic ContinuousLinearMap
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {K V : ℝ → E →L[ℂ] E} {D : ℝ → F →L[ℂ] F} {h A B ξ η : ℝ}
  {J : E →ₗᵢ[ℂ] F}
variable {n i : ℕ} {T M L : ℝ} {H U : ℝ → E →L[ℂ] E} {G : ℕ → F →L[ℂ] F}

def codeIdeal (K : ℝ → E →L[ℂ] E) (J : E →ₗᵢ[ℂ] F) (D : ℝ → F →L[ℂ] F)
    (T : ℝ) (n i : ℕ) := codeStep (T/n) (K (clock n i)) J (D (clock n i))

theorem chain_unitary (c : ∀ i < n, G i ∈ unitary (F →L[ℂ] F)) :
    chain G n ∈ unitary (F →L[ℂ] F) := by
  induction n with
  | zero => exact (unitary _).one_mem
  | succ n ih =>
    rw [chain]
    exact (unitary _).mul_mem (c n (by omega)) (ih fun i hi => c i (by omega))

namespace Scheme
variable (q : Scheme H K V J D A B ξ)
include q

theorem code_unitary (T : ℝ) {n i : ℕ} (hi : i < n) :
    codeIdeal K J D T n i ∈ unitary (F →L[ℂ] F) := by
  have p := q.localStep _ (clock_mem (by omega : 0 < n) hi.le)
  exact codeStep_unitary J p.ksym p.dsym _

theorem code_exact (T : ℝ) (n : ℕ) (hη : 0 ≤ η) :
    Synthesis (codeIdeal K J D T n) (codeIdeal K J D T n) n η := by
  refine ⟨fun _ hi => CStarRing.norm_le_one_of_mem_unitary (q.code_unitary T hi),?_⟩
  intro i _
  rwa [sub_self,norm_zero]

theorem code_gate (hT : 0 ≤ T) (s : Synthesis (codeIdeal K J D T n) G n η) :
    CodeGate J H G T (A+B) ξ η n := by
  refine ⟨s.contract,fun i hi => ?_⟩
  have k := clock_mem (n := n) (by omega) hi.le
  rw [q.decompose _ k,add_comm _ η]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    ((codeIdeal K J D T n i).comp J.toContinuousLinearMap) _).trans
  rw [← sub_comp]
  exact add_le_add ((norm_code_right J _).trans (s.precision i hi))
    ((q.localStep _ k).code_step (by positivity))

theorem code_total (hn : 0 < n) (hT : 0 ≤ T) (u : UnitaryPath H T U)
    (sl : ∀ t ∈ interval, ∃ d, HasDerivWithinAt H d interval t ∧ ‖d‖ ≤ L)
    (s : Synthesis (codeIdeal K J D T n) G n η) :
    ‖(chain G n).comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp (U 1)‖ ≤
      error T (A+B) L ξ η n := by
  apply code_ramp_error hn hT u ⟨?_,sl⟩ (q.code_gate hT s)
  intro t ht
  rw [q.decompose _ ht]
  have k := q.localStep _ ht
  exact (norm_add_le _ _).trans (add_le_add k.kinetic k.potential)

end Scheme

end KSVacuum.Simulation
