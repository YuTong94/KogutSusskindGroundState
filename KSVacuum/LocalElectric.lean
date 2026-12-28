import KSVacuum.LocalProduct

/-!
# Support of one electric derivative term

Before differentiation, each of the two translated factors differs
only at the active link. Differentiate the scalar matrix identity
twice using strong differentiability of the individual vectors.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.Tensor
open Haar Poly

variable {N n : ℕ} (hn : 0 < N) (a : Generator N)

theorem Local.derivative {s : Finset (Edge N)} {F : ℝ → Multi N n → Multi N n → ℂ}
    (h : ∀ t, Local s (F t)) :
    Local s (fun x y => deriv (fun t => F t x y) 0) := by
  intro i j r u
  dsimp only
  have e := funext fun t => h t i j r u
  rw [e]
  by_cases k : r = u <;> simp [k]

def translated (t : ℝ) (x : Multi N n) := orbit hn a (wave N (psi x)) t

def turnPair (t u : ℝ) (e : Edge N) (i j : Idx n) (q : GroupQ) :=
  phi j (rotation hn a u e * q) * conj (phi i (rotation hn a t e * q))

theorem translated_formula (t u : ℝ) (x y : Multi N n) :
    ⟪translated hn a t x,translated hn a u y⟫_ℂ =
      integrated (fun _ => 1) (turnPair hn a t u) x y := by
  rw [L2.inner_def,integrated]
  apply integral_congr_ae
  filter_upwards [orbit_value hn a t (psi x),orbit_value hn a u (psi y)] with U hx hy
  rw [translated,translated,hx,hy,RCLike.inner_apply,Function.comp_apply,Function.comp_apply,
    psi_apply,psi_apply,map_prod,← prod_mul_distrib,one_mul]
  rfl

theorem translated_local (n : ℕ) (t u : ℝ) :
    Local {edgeOf a} (fun x y : Multi N n => ⟪translated hn a t x,translated hn a u y⟫_ℂ) := by
  simp_rw [translated_formula]
  apply integrated_local _ _ _ (fun _ _ _ => rfl)
  intro e he i j q
  have k : edgeOf a ≠ e := by simpa [eq_comm] using he
  have h (v : ℝ) : rotation hn a v e = 1 := Subtype.ext (rotate_inactive hn a e k v)
  rw [turnPair,h,h,one_mul]

def fieldState (x : Multi N n) := embed hn .full n (state hn x)
def variation (x : Multi N n) := partialD hn .full a (fieldState hn x)

theorem translated_derivative (x : Multi N n) :
    HasDerivAt (fun t => translated hn a t x) (variation hn a x) 0 :=
  (smooth (fieldState hn x) a).hasDerivAt

theorem local_half (n : ℕ) (t : ℝ) :
    Local {edgeOf a} (fun x y : Multi N n => ⟪translated hn a t x,variation hn a y⟫_ℂ) := by
  have e (x y : Multi N n) :
      deriv (fun u => ⟪translated hn a t x,translated hn a u y⟫_ℂ) 0 =
        ⟪translated hn a t x,variation hn a y⟫_ℂ := by
    simpa using ((hasDerivAt_const (0:ℝ) (translated hn a t x)).inner ℂ
      (translated_derivative hn a y)).deriv
  simp_rw [← e]
  exact Local.derivative (fun u => translated_local hn a n t u)

def electricEntry (x y : Multi N n) := ⟪variation hn a x,variation hn a y⟫_ℂ

theorem electric_local (n : ℕ) : Local {edgeOf a} (electricEntry (n := n) hn a) := by
  have e (x y : Multi N n) :
      deriv (fun t => ⟪translated hn a t x,variation hn a y⟫_ℂ) 0 = electricEntry hn a x y := by
    simpa [electricEntry] using ((translated_derivative hn a x).inner ℂ
      (hasDerivAt_const (0:ℝ) (variation hn a y))).deriv
  change Local _ (fun x y : Multi N n => electricEntry hn a x y)
  simp_rw [← e]
  exact Local.derivative (fun t => local_half hn a n t)

theorem state_norm (x : Multi N n) : ‖state hn x‖ = 1 :=
  (ortho hn n).norm_eq_one x

theorem variation_bound (x : Multi N n) : ‖variation hn a x‖^2 ≤ ceiling N n := by
  have h : ‖variation hn a x‖^2 ≤ casimir (fieldState hn x) :=
    single_le_sum (f := fun i => ‖partialD hn .full i (fieldState hn x)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ a)
  exact h.trans ((embed_bound (state hn x)).trans_eq (by rw [state_norm,one_pow,mul_one]))

theorem electric_entry_bound (x y : Multi N n) : ‖electricEntry hn a x y‖ ≤ ceiling N n := by
  apply (norm_inner_le_norm (𝕜 := ℂ) (variation hn a x) (variation hn a y)).trans
  nlinarith only [variation_bound hn a x,variation_bound hn a y,
    sq_nonneg (‖variation hn a x‖-‖variation hn a y‖)]

end KSVacuum.Physical.Tensor
