import KSVacuum.LocalMagnetic

/-!
# The 7N² local summands of the endpoint

The full spin compression has one term per angular generator and
one per face. The pin vanishes identically at this endpoint.
-/

noncomputable section
open Finset
open scoped InnerProductSpace Classical
namespace KSVacuum.Physical.Tensor
open Haar Poly
attribute [local instance] Physical.complete

variable {N m n : ℕ} (hn : 0 < N) (hm : 1 < m) (x : ℝ)

abbrev Term (N : ℕ) := Generator N ⊕ Sites N

theorem term_count (N : ℕ) : Fintype.card (Term N) = 7*N^2 := by
  rw [Fintype.card_sum,generator_count]
  simp only [Sites,Fintype.card_prod,Fintype.card_fin]
  ring

def zone : Term N → Finset (Edge N) := Sum.elim (fun a => {edgeOf a}) (sides hn)

theorem zone_card (a : Term N) : (zone hn a).card ≤ 4 := by
  cases a with
  | inl i => simp [zone]
  | inr v => exact sides_size hn v

def entry : Term N → Multi N n → Multi N n → ℂ :=
  Sum.elim (fun a i j => ((x:ℂ)/2) * electricEntry hn a i j)
    (fun v i j => (x:ℂ)⁻¹ * magneticEntry hn v i j)

theorem Local.scale {s : Finset (Edge N)} {f : Multi N n → Multi N n → ℂ} (h : Local s f) (z : ℂ) :
    Local s (fun i j => z*f i j) := by
  intro i j r t
  dsimp only
  rw [h]
  split <;> simp

theorem term_local (n : ℕ) (a : Term N) : Local (zone hn a) (entry (n := n) hn x a) := by
  cases a with
  | inl i => exact (electric_local hn i n).scale _
  | inr v => exact (magnetic_local hn v n).scale _

def cap (N n : ℕ) (x : ℝ) := x/2*ceiling N n + 8*(N:ℝ)^2/x

variable {x}
theorem cap_nonneg (N n : ℕ) (hx : 0 < x) : 0 ≤ cap N n x := by
  unfold cap ceiling Test.weight
  positivity

theorem term_bound (hx : 0 < x) (a : Term N) (i j : Multi N n) :
    ‖entry hn x a i j‖ ≤ cap N n x := by
  unfold cap
  cases a with
  | inl k =>
    apply le_add_of_le_of_nonneg _ (by positivity)
    change ‖((x:ℂ)/2) * electricEntry hn k i j‖ ≤ _
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (electric_entry_bound _ _ _ _) (by positivity)
  | inr v =>
    apply le_add_of_nonneg_of_le (by unfold ceiling Test.weight; positivity)
    change ‖(x:ℂ)⁻¹ * magneticEntry hn v i j‖ ≤ _
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hx.le,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (magnetic_entry_bound _ _ _ _) (by positivity)

def endpoint (hn : 0 < N) (hm : 1 < m) (x : ℝ) (n : ℕ) :=
  (compressed (embed hn .full n) hm x 0).toContinuousLinearMap

theorem endpoint_symmetric (x : ℝ) (n : ℕ) : (endpoint hn hm x n).toLinearMap.IsSymmetric :=
  compressed_symmetric _ _ _ _

theorem endpoint_terms (x : ℝ) (i j : Multi N n) :
    ⟪state hn i,endpoint hn hm x n (state hn j)⟫_ℂ = ∑ a, entry hn x a i j := by
  change ⟪state hn i,compressed (embed hn .full n) hm x 0 (state hn j)⟫_ℂ = _
  rw [compressed,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,
    inner_smul_right,kinetic_pair,ContinuousLinearMap.coe_coe,sandwich_right,
    multiplier_apply,Complex.ofReal_zero,zero_smul,add_zero,inner_smul_right,
    magnetic_sum,inner_sum,electric,mul_sum,mul_sum,Fintype.sum_sum_type]
  rfl

end KSVacuum.Physical.Tensor
