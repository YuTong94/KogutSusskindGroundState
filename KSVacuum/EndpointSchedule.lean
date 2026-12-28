import KSVacuum.FilterEndpoint

/-!
# The warm cutoff also suffices for the spectral filter

Bound the starting spin and the logarithmic extra tail by the
existing cutoff whenever S dominates the lattice size and precision.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical.Poly
open Ramp
set_option maxRecDepth 4000

variable {N m S p c n : ℕ} {hm : 1 < m} {x g ε : ℝ}

theorem start_bound (hx : 0 < x) (hN : N ≤ S) (h : 7/x ≤ S) :
    start N x ≤ 2*(S^3+1) := by
  unfold start
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  rw [Nat.ceil_le,Nat.cast_pow,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ = 48/x^2*(N:ℝ)^4 := by unfold B; ring
    _ ≤ (7/x)^2*(N:ℝ)^4 :=
      mul_le_mul_of_nonneg_right (by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) (by positivity)
    _ ≤ (S:ℝ)^2*(S:ℝ)^4 := by gcongr
    _ = _ := by ring

theorem spin_sufficient (hx : 0 < x) (hS : 4 ≤ S) (hN : N ≤ S) (h : 7/x ≤ S)
    (hp : p ≤ S) (hc : c ≤ S) :
    start N x + extra N p c ≤ twiceSpin S := by
  have e := start_bound hx hN h
  have l := (Nat.log_le_self 2 N).trans hN
  have u : 2*S^4 ≤ twiceSpin S :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_trans _ u
  unfold extra
  have a : 16*S ≤ S^3 := by
    rw [show 3 = 2+1 by decide,pow_succ]
    exact Nat.mul_le_mul_right S (by nlinarith)
  have b := Nat.mul_le_mul_left (S^3) hS
  rw [pow_succ S 3]
  omega

def resolution (S : ℕ) := 1/(S:ℝ)
def window (N n S : ℕ) (x : ℝ) :=
  ⌈200*(bandwidth N n x)^2/(resolution S)^2⌉₊

theorem window_bounds (hx : 0 < x) (hS : 2 ≤ S) (N n : ℕ) :
    0 < window N n S x ∧
    200*(bandwidth N n x)^2/(resolution S)^2 ≤ window N n S x ∧
    (window N n S x:ℝ) < 200*(bandwidth N n x)^2*(S:ℝ)^2 + 1 := by
  have a : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  have b := zero_lt_one.trans_le (bandwidth_one N n hx)
  have k : 0 < resolution S := by unfold resolution; positivity
  rw [window]
  refine ⟨Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity),Nat.le_ceil _,?_⟩
  apply (Nat.ceil_lt_add_one (by positivity)).trans_eq
  rw [resolution,div_pow,one_pow,div_div_eq_mul_div,div_one]

theorem endpoint_eventually (hx : 0 < x) (h : PathBound hm x g) :
    ∀ᶠ S : ℕ in atTop, 4*resolution S < finalGap x g / 2 ∧
      ∀ N ≤ S, ∀ s : Size N, ∀ p ≤ S, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
        Nonempty (Endpoint s.pos hm x (finalGap x g) ε (twiceSpin S)) := by
  obtain ⟨c,hc⟩ := uniform_final hx h
  have a : 0 < finalGap x g := lt_min h.positive (by positivity)
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop c,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (7/x)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (8/finalGap x g))]
    with S hs hcs hb hd
  have t : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  constructor
  · rw [resolution]
    rw [div_lt_iff₀ a] at hd
    field_simp
    linarith
  intro N hn s p hp ε he he'
  exact endpoint_exists (by have := s.four; omega) hx (twiceSpin_pos (by omega))
    (hc s he he' (spin_sufficient hx hs hn hb hp hcs))

end KSVacuum.Physical.Poly
