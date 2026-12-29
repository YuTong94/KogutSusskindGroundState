import KSVacuum.RegularUpperPressureCycle
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Pointwise products and exponentials of real positive kernels
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {Ω Δ : Type}

/-- The finite-list positivity needed when discretizing the transverse plane. -/
def Gram (K : Ω → Ω → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → Ω), Matrix.PosSemidef (Matrix.of fun i j => K (x i) (x j))

namespace Gram
variable {K L : Ω → Ω → ℝ}

theorem pull (h : Gram K) (g : Δ → Ω) : Gram (fun x y => K (g x) (g y)) :=
  fun I _ x => h I (g ∘ x)

theorem mul (h : Gram K) (k : Gram L) : Gram (fun x y => K x y * L x y) :=
  fun I _ x => (h I x).hadamard (k I x)

theorem add (h : Gram K) (k : Gram L) : Gram (fun x y => K x y + L x y) :=
  fun I _ x => (h I x).add (k I x)

theorem scale (h : Gram K) {a : ℝ} (p : 0 ≤ a) : Gram (fun x y => a * K x y) :=
  fun I _ x => (h I x).smul p

theorem pairing {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Ω → E) :
    Gram (fun x y => ⟪f x,f y⟫_ℝ) :=
  fun _ _ x => Matrix.posSemidef_gram ℝ (f ∘ x)

theorem factor (f : Ω → ℝ) : Gram (fun x y => f x * f y) := by
  simpa only [Real.inner_apply,mul_comm] using pairing f

theorem one : Gram (fun _ _ : Ω => (1:ℝ)) := by
  simpa only [one_mul] using factor (fun _ : Ω => (1:ℝ))

theorem prod {I : Type} [Fintype I] {F : I → Ω → Ω → ℝ} (h : ∀ i, Gram (F i)) :
    Gram (fun x y => ∏ i, F i x y) := by
  generalize (univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (one (Ω := Ω))
  | @insert i s b ih => simp_rw [prod_insert b]; exact (h i).mul ih

theorem pow (h : Gram K) (n : ℕ) : Gram (fun x y => K x y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (Ω := Ω))
  | succ n ih => simp_rw [pow_succ]; exact ih.mul h

theorem exponential (h : Gram K) : Gram (fun x y => exp (K x y)) := by
  intro I _ x
  let A (n : ℕ) := Matrix.of fun i j => (1 + K (x i) (x j) / n) ^ n
  have p (n : ℕ) : (A n).PosSemidef := by
    have d : Gram (fun u v => K u v / n) := by
      simpa only [div_eq_inv_mul] using h.scale (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
    exact ((one.add d).pow n) I x
  have t : Tendsto A atTop (𝓝 (Matrix.of fun i j => exp (K (x i) (x j)))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_one_add_div_pow_exp (K (x i) (x j))
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto t (Eventually.of_forall p)

end Gram

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
