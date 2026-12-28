import KSVacuum.ScheduledOutput
import KSVacuum.CodeReadout

/-!
# Single validity test after two full reflected grid ramps

The initial error is measured on the full spin band, so this theorem
allows leakage into charged states during initialization and synthesis.
-/

noncomputable section
open Module
namespace KSVacuum.Simulation
open Physical Physical.Poly Physical.Ramp Adiabatic
attribute [local instance] Physical.Ramp.complete
set_option maxRecDepth 8000

variable {N m S : ℕ} {hn : 0 < N} {hm : 1 < m} {X e δ : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {J : band hn .full (twiceSpin S) →ₗᵢ[ℂ] F} {Z : ℝ → ℝ → F →L[ℂ] F}
  {P Q : ℕ → F →L[ℂ] F}

def codeRise (hn : 0 < N) (X : ℝ) (S : ℕ) (J : band hn .full (twiceSpin S) →ₗᵢ[ℂ] F)
    (Z : ℝ → ℝ → F →L[ℂ] F) :=
  codeIdeal (fun t => K hn .full (twiceSpin S) (affine (initial X S) X t))
    J (fun t => Z (affine (initial X S) X t) 1) ((S:ℝ)^1000) (steps S)

def codeFall (hn : 0 < N) (X : ℝ) (S : ℕ) (J : band hn .full (twiceSpin S) →ₗᵢ[ℂ] F)
    (Z : ℝ → ℝ → F →L[ℂ] F) :=
  codeIdeal (fun _ => K hn .full (twiceSpin S) X)
    J (fun t => Z X (1-t)) ((S:ℝ)^1000) (steps S)

theorem scheduled_code_output (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (d : Nodes hn hm X S J Z)
    {hd : 2 ≤ finrank ℂ (band hn .physical (twiceSpin S))}
    (f : Follows (embed hn .physical (twiceSpin S)) hm hd (initial X S) X ((S:ℝ)^1000) δ)
    (p : Synthesis (codeRise hn X S J Z) P (steps S) (gateTolerance S))
    (q : Synthesis (codeFall hn X S J Z) Q (steps S) (gateTolerance S))
    {w : band hn .full (twiceSpin S)} (hw : ‖w-target hn hm hd (initial X S) 1‖ ≤ e)
    (small : totalLoss X S e δ < 1) :
    let z := sandwich J (chain Q (steps S) * chain P (steps S)) w
    1-2*totalLoss X S e δ ≤ ‖z‖^2 ∧ z ≠ 0 ∧
      pureDistance (target hn hm hd X 0) (unitVector z) ≤ 2*totalLoss X S e δ := by
  obtain ⟨ha,h⟩ := initial_range hX hS
  have k := f.full ha (h.trans (half_le_self hX.le))
  have s : 0 < steps S := pow_pos (by omega : 0 < S) _
  have v := simulation_power hX hS
  obtain ⟨U,W,hU,hW,z,hz,he⟩ := k.phases
  have hE := (electric_ceiling hn .full _).trans (ceiling_power hS hN)
  have l := ((d.first hX hS hN).code_total s (by positivity) hU
    (fun _ ht => up_speed hm _ hE hX hS hN ht) p).trans v
  have r := ((d.second hX hS hN).code_total s (by positivity) hW
    (fun t _ => down_speed hm _ hX hS t) q).trans v
  have b := readout_state hw (target_unit hd hm _ _) (chain_contract p.contract)
    (chain_contract q.contract) (hU.norm ⟨zero_le_one,le_rfl⟩) l r
  apply flag_distance (target_unit hd hm X 0) hz _ small
  rw [totalLoss,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add b ((norm_sub_rev _ _).le.trans he))

end KSVacuum.Simulation
