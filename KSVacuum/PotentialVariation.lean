import KSVacuum.GridCoordinates
import KSVacuum.PotentialNodes

/-!
# A uniform Lipschitz bound, including all reduction candidates

Use sup link distance, then sum coordinate distances on the cube.
Even the coarse N^6 pin estimate, valid for every m > 1, suffices.
-/

noncomputable section
open Finset
open scoped Quaternion
namespace KSVacuum.Quadrature
open Physical Physical.Ramp Haar
set_option maxRecDepth 4000

variable {N m S : ℕ} {ε X x u : ℝ}

theorem plaque_diff {U V : Links} (h : Near U V ε) (a : Unitary U) (b : Unitary V)
    (v : Site) : ‖plaquette U v - plaquette V v‖ ≤ 4*ε := by
  unfold plaquette
  apply (norm_chain (by rw [norm_mul,a,a,one_mul]) (by rw [Quaternion.norm_star,norm_mul,b,b,one_mul])).trans
  rw [← star_sub,Quaternion.norm_star]
  apply le_trans (b := (ε+ε)+(ε+ε)) _ (by linarith)
  exact add_le_add
    ((norm_chain (h.left _ _) (h.right _ _)).trans (add_le_add (h.diff _ _) (h.diff _ _)))
    ((norm_chain (h.left _ _) (h.right _ _)).trans (add_le_add (h.diff _ _) (h.diff _ _)))

theorem magnetic_difference {U V : Links} (N : ℕ) (h : Near U V ε) (a : Unitary U) (b : Unitary V) :
    |magnetic N U - magnetic N V| ≤ 16*(N:ℝ)^2 * ε := by
  rw [magnetic_eq N a,magnetic_eq N b,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _v : Sites N, 4*(4*ε))
  · refine sum_le_sum fun i _ => ?_
    exact (cost_diff (plaquette_unitary a _).le (plaquette_unitary b _).le).trans
      (mul_le_mul_of_nonneg_left (plaque_diff h a b _) (by norm_num))
  simp only [sum_const,card_univ,nsmul_eq_mul,Sites,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact le_of_eq (by ring)

variable (hn : 0 < N) (hm : 1 < m)

theorem numerator_difference {U V : Config N} (h : Near (field hn U) (field hn V) ε)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |mag hn U + u*pin hn hm U - (mag hn V + u*pin hn hm V)| ≤ 544*(N:ℝ)^6*ε := by
  have p := h.nonneg
  have r := h.pin_all m hm N hn
  have e : (N:ℝ)^4 ≤ (N:ℝ)^6 := pow_le_pow_right₀
    (by exact_mod_cast Nat.succ_le_iff.mpr hn) (by decide)
  rw [add_sub_add_comm,mag,mag,← mul_sub,← mul_sub u]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul u,abs_of_nonneg hu,abs_of_nonneg (by positivity : 0 ≤ 2*(N:ℝ)^2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (magnetic_difference N h
    (unitary hn U) (unitary hn V)) (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg _) hu').trans r)).trans
  linarith only [mul_le_mul_of_nonneg_right e p]

def variation (X : ℝ) (S : ℕ) := 1088*D X*(S:ℝ)^134

theorem symbol_lipschitz (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (hx : initial X S ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1) (U V : Config N) :
    ‖symbol hn hm x u U - symbol hn hm x u V‖ ≤
      variation X S * deviation (cube U) (cube V) := by
  have a := (initial_range hX hS).1
  have b := a.trans_le hx
  have l := fields_near hn U V
  have p := l.nonneg
  rw [symbol,symbol,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,potential,potential,
    ← sub_div,abs_div,abs_of_pos b,div_eq_mul_inv]
  have h := numerator_difference hn hm l hu hu'
  apply (mul_le_mul h (inv_anti₀ a hx) (by positivity) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N)
      (Nat.cast_le (α := ℝ) |>.mpr hN) 6) (by norm_num : (0:ℝ) ≤ 544)) p) (by positivity)).trans_eq
  rw [initial_inv,variation]
  ring

end KSVacuum.Quadrature
