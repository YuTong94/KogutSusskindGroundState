import KSVacuum.GaussianFidelity
import KSVacuum.SmoothReduction

/-!
# Initialization from actual digits and the one-link conversion
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000
set_option maxHeartbeats 200000

variable {N m S : ℕ} {hm : 1 < m} {X x C K d t g : ℝ} {A : HeatSpectrum}
  {hn : 0 < N}

theorem pinned_gaussian (hN : 2 ≤ N) (hm' : 36 ≤ m) (hx : 0 < x)
    (c : Slice.Constants d K C) (D : Diagonal hn hm .physical x 1 A)
    (k : Well.Fits (1000*C) m N (Well.radius x)) (ht : 0 ≤ t)
    (e : 40/7 * Well.tolerance (1000*C) m N (Well.radius x) ≤ t^2) :
    PhaseClose (unitVector (gaussianSeed c.box hn hm hx)) (D.v 0).val t := by
  have u := Well.radius_pos hx
  have r := Well.radius_pow hx
  generalize Well.radius x = s at u r k e
  subst x
  have a : Slice.Room hn hm d K C s := ⟨c,hm',u,k⟩
  exact a.distance hN D ht e

theorem register_ground (hm : 1 < m) (hm' : 36 ≤ m) (hX : 0 < X) :
    ∀ᶠ S : ℕ in atTop, ∃ (hS : 2 ≤ S) (F : OneConversion S),
      ∀ N, ∀ hN : N ≤ S, ∀ n : Size N, ∀ {A : HeatSpectrum}
        (D : Diagonal n.pos hm .physical (initial X S) 1 A),
        PhaseClose (initialRegister n.pos hm hX hS hN F).val (D.v 0).val (11/(S:ℝ)^7) := by
  obtain ⟨d,h⟩ := Atlas.link_box
  obtain ⟨K,C,c⟩ := Slice.constants h
  have hC : 30000 ≤ 1000*C := by linarith [c.bound]
  filter_upwards [h.ready_eventually,well_scale hX hC m,eventually_ge_atTop 8,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16*(1+X)/X)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (floorConstant m X)⁻¹),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (digitConstant (floorConstant m X)))] with S r z hs hb hc ht
  have h1 : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  obtain ⟨hS,hd,k⟩ := r
  obtain ⟨F,hF⟩ := conversion_exists hS k
  refine ⟨hS,F,?_⟩
  intro N hN n A D
  have l := pinned_gaussian (by have := n.four; omega) hm' (initial_range hX hS).1 c D
    (z N hN).1 (by unfold seedError; positivity) (z N hN).2
  have p := gaussian_digit_error h n.pos hm hX hS hN hd hs hc hb
  have w := conversion_error n.pos hm hX hS hN
    (ht.trans (le_self_pow₀ h1 (by decide : 2 ≠ 0))) hF
  apply (((PhaseClose.of_norm p).trans (PhaseClose.of_norm w)).symm.trans l).mono
  have e : 1/(S:ℝ)^8 + 9/(S:ℝ)^7 + seedError S ≤
      1/(S:ℝ)^7 + 9/(S:ℝ)^7 + 1/(S:ℝ)^7 := by
    unfold seedError
    gcongr <;> decide
  exact e.trans_eq (by ring)

end KSVacuum.Physical
