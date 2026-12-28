import KSVacuum.HopfResolution

/-!
# The prescribed midpoint rule meets the Hamiltonian node hypotheses on both ramps
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Finset
open scoped InnerProductSpace ComplexConjugate
variable {M n N : ℕ} [NeZero M]
open Physical.Poly
attribute [local instance] Physical.complete
variable {hn : 0 < N} {r : ℝ}
open Physical.Ramp Simulation
variable {S m : ℕ} {X x u : ℝ}

omit [NeZero M] in
theorem fields_close (a : Mesh M n r) (hn : 0 < N) (p : Points N M) :
    Near (field hn (atNodes (labels p))) (field hn (toConfig p)) (18*r) := by
  refine ⟨(Physical.unitary hn _).ball,(Physical.unitary hn _).ball,fun v i => ?_⟩
  rw [norm_sub_rev]
  exact sample_chord (p (lattice hn v,i)) a.nonneg a.small a.width

theorem symbol_diff (hn : 0 < N) (hm : 1 < m) (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (hx : initial X S ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1) (p : Points N (divisions S)) :
    ‖symbol hn hm x u (atNodes (labels p)) - symbol hn hm x u (toConfig p)‖ ≤
      symbolCost X S := by
  have a := (initial_range hX hS).1
  have b := a.trans_le hx
  have l := fields_close (mesh hS) hn p
  have g := l.nonneg
  rw [symbol,symbol,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,potential,potential,
    ← sub_div,abs_div,abs_of_pos b,div_eq_mul_inv]
  apply (mul_le_mul (numerator_difference hn hm l hu hu') (inv_anti₀ a hx)
    (by positivity) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N)
      (Nat.cast_le (α := ℝ) |>.mpr hN) 6) (by norm_num : (0:ℝ) ≤ 544)) g) (by positivity)).trans_eq
  rw [initial_inv,symbolCost]
  ring

theorem symbol_limit (hn : 0 < N) (hm : 1 < m) (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (hx : initial X S ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1) (U : Config N) :
    ‖symbol hn hm x u U‖ ≤ potentialLimit X S := by
  have a := (initial_range hX hS).1
  have p : budget N x ≤ budget N (initial X S) :=
    div_le_div_of_nonneg_left (by positivity) a hx
  exact (symbol_bound hn hm (a.trans_le hx) hu hu' U).trans (p.trans (budget_power hX hS hN))

def potentials (M : ℕ) (hn : 0 < N) (hm : 1 < m) (x u : ℝ) :
    Register (Edge N) M →L[ℂ] Register (Edge N) M :=
  diagonal (fun i => symbol hn hm x u (atNodes i))

theorem main_nodes [NeZero S] (hn : 0 < N) (hm : 1 < m) (hX : 0 < X)
    (hS : 2 ≤ S) (hN : N ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4) :
    Nodes hn hm X S ((mesh hS).encode hn) (potentials (divisions S) hn hm) := by
  have k : 0 ≤ potentialLimit X S := by unfold potentialLimit D; positivity
  refine ⟨fun x u => diagonal_symm (fun i => potential hn hm (atNodes i) x u),?_,?_⟩
  · intro x hx u hu hu'
    exact diagonal_bound k (fun i => symbol_limit hn hm hX hS hN hx hu hu' _)
  intro x hx _ u hu hu'
  let z (i : Edge N → Label (divisions S)) := potential hn hm (atNodes i) x u
  have hz (i) : |z i| ≤ potentialLimit X S := by
    have b := symbol_limit hn hm hX hS hN hx hu hu' (atNodes i)
    rw [symbol,Complex.norm_real,Real.norm_eq_abs] at b
    exact b
  rw [V_eq]
  have e : 0 ≤ symbolCost X S := by unfold symbolCost D scale; positivity
  exact ((mesh hS).compression hn k hz e (realizes_potential hn hm x u)
    (symbol_diff hn hm hX hS hN hx hu hu')).trans (grid_tolerance hX hS hN hc)

end KSVacuum.Quadrature.Hopf
