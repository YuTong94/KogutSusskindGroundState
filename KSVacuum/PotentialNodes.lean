import KSVacuum.CompressionAccuracy
import KSVacuum.ScheduledOutput
import KSVacuum.ClippingEnergy

/-!
# Quadrature for the actual Kogut–Susskind potential

A single grid works throughout both ramps. At every node the diagonal
entry is the full magnetic plus winding potential divided by x.
-/

noncomputable section
open MeasureTheory
namespace KSVacuum.Quadrature
open Physical Physical.Poly Physical.Test Physical.Ramp Haar Simulation
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m n k d S : ℕ} (hn : 0 < N) (hm : 1 < m) {X x u : ℝ}

def potential (U : Config N) (x u : ℝ) := (mag hn U + u*pin hn hm U)/x

def symbol (x u : ℝ) (U : Config N) : ℂ := potential hn hm U x u

theorem realizes_potential (x u : ℝ) : Realizes (multiplier hn hm x u) (symbol hn hm x u) :=
  multiplier_ae hn hm x u

theorem symbol_bound (hx : 0 < x) (hu : 0 ≤ u) (hu' : u ≤ 1) (U : Config N) :
    ‖symbol hn hm x u U‖ ≤ budget N x := by
  obtain ⟨a,b⟩ := mag_bounds hn U
  obtain ⟨p,q⟩ := pin_bounds hn hm U
  rw [symbol,potential,Complex.norm_real,Real.norm_of_nonneg (by positivity),budget]
  exact div_le_div_of_nonneg_right
    (add_le_add b ((mul_le_of_le_one_left p hu').trans q)) hx.le

theorem V_eq (j : Sector) (n : ℕ) (x u : ℝ) :
    V hn j n hm x u = sandwich (inclusion (embed hn j n)) (multiplier hn hm x u) := by
  rw [V,RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_inv]
  ext1 v
  simp only [smul_apply,raw,sandwich,ContinuousLinearMap.comp_apply,multiplier,map_smul]
  rfl

def Good (hn : 0 < N) (hm : 1 < m) (X : ℝ) (S k : ℕ) :=
  ∀ x, initial X S ≤ x → x ≤ X → ∀ u, 0 ≤ u → u ≤ 1 →
    ∃ g : Functions N, g ∈ cut N k ∧ ∀ U, ‖symbol hn hm x u U-g U‖ ≤ nodeTolerance S/2

namespace Rule
variable (R : Rule d)

def values (x u : ℝ) := R.diag (symbol hn hm x u)

theorem scheduled_nodes (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (hk : k+twiceSpin S+twiceSpin S ≤ d) (hg : Good hn hm X S k) :
    Nodes hn hm X S (R.isometry hn .full (by omega)) (R.values hn hm) := by
  constructor
  · exact fun x u => diagonal_symm (fun i => potential hn hm (R.config i) x u)
  · intro x hx u hu hu'
    have a := (initial_range hX hS).1
    have b := a.trans_le hx
    apply le_trans _ (budget_power hX hS hN)
    have p : budget N x ≤ budget N (initial X S) :=
      div_le_div_of_nonneg_left (by positivity) a hx
    exact (diagonal_bound (z := fun i => symbol hn hm x u (R.config i))
      (by unfold budget; positivity) (fun i => symbol_bound hn hm b hu hu' _)).trans p
  · intro x hx hl u hu hu'
    obtain ⟨g,hg',h⟩ := hg x hx hl u hu hu'
    rw [V_eq]
    exact (R.accuracy (by omega) hk hg' (by unfold nodeTolerance; positivity)
      (realizes_potential hn hm x u) h .full hn).trans_eq (by ring)

end Rule
end KSVacuum.Quadrature
