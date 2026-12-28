import KSVacuum.PacketCongruence
import KSVacuum.CellSeed

/-!
# From a coordinate identity to the seed estimate

The input below specifies the image of the vacuum under the
single-well transfer. It does not refer to a schedule or a digital
approximation of the vacuum.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000

variable {N m S : ℕ} {hm : 1 < m} {X x C d : ℝ} {A : HeatSpectrum}
  {hn : 0 < N} (h : LinkBox d)

def gaussianSeed (hn : 0 < N) (hm : 1 < m) (hx : 0 < x) : Hilbert N :=
  let w := radial hn (Well.radius_pos hx) (by linarith : 2*(Well.radius x/2) ≤ Well.radius x)
  unfix hn (w.packet h (covariance_range hn hm hx))

def LocalData.Formula (e : LocalData hn hm x C A) (hx : 0 < x) :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ c • e.rawSeed.val = gaussianSeed h hn hm hx

def SmoothCharts (hm : 1 < m) (C : ℝ) :=
  ∀ {N : ℕ} (n : Size N) {x : ℝ} (hx : 0 < x), Well.Fits C m N (Well.radius x) →
    ∃ A, ∃ e : LocalData n.pos hm x C A, e.Formula h hx

theorem LocalData.unit_formula (e : LocalData hn hm x C A) {hx : 0 < x}
    (p : e.Formula h hx) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c • e.seed.val = unitVector (gaussianSeed h hn hm hx) := by
  obtain ⟨c,hc,k⟩ := p
  refine ⟨c,hc,?_⟩
  change c • unitVector e.rawSeed.val = _
  rw [← k,unitVector,unitVector,norm_smul,hc,one_mul,smul_comm]

theorem gaussian_digit_error (hn : 0 < N) (hm : 1 < m) (hX : 0 < X) (hS : 2 ≤ S)
    (hN : N ≤ S) (hd : reach S < d) (hs : 8 ≤ S)
    (hc : (floorConstant m X)⁻¹ ≤ S) (hb : 16*(1+X)/X ≤ S) :
    ‖unitVector (gaussianSeed h hn hm (initial_range hX hS).1) -
      idealCells (X := X) hn hm hS (h.cellMap hS hd)‖ ≤ 1/(S:ℝ)^8 := by
  let w := radial hn (Well.radius_pos (initial_range hX hS).1) (bulk_inside hS hX hb)
  let k := scaled_covariance hn hm hX hS hN
  have a := (w.distance hn hS hN h k hd hs (floor_pos hX m) hc).2
  have e : gaussianSeed h hn hm (initial_range hX hS).1 = unfix hn (w.packet h k) := by
    unfold gaussianSeed
    exact congrArg (unfix hn) (packet_congr h _ _ rfl)
  rw [e]
  change ‖unitVector (unfix hn (w.packet h k)) - unfix hn
    (boxes hS h hd (covariance hn hm (initial X S)))‖ ≤ _
  rw [unitVector,LinearIsometry.norm_map,← map_smul,← map_sub,LinearIsometry.norm_map]
  exact a

theorem LocalData.smooth_cells (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (hd : reach S < d) (hs : 8 ≤ S) (hc : (floorConstant m X)⁻¹ ≤ S)
    (hb : 16*(1+X)/X ≤ S) (e : LocalData hn hm (initial X S) C A)
    (p : e.Formula h (initial_range hX hS).1) :
    PhaseClose e.seed.val (idealCells (X := X) hn hm hS (h.cellMap hS hd)) (1/(S:ℝ)^7) := by
  obtain ⟨c,hu,f⟩ := e.unit_formula h p
  refine ⟨c,hu,?_⟩
  rw [f]
  have k : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  exact (gaussian_digit_error h hn hm hX hS hN hd hs hc hb).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ k (by decide)))

end KSVacuum.Physical
