import KSVacuum.ModeCount
import KSVacuum.Oscillator
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One-particle heat sums uniform over the lattice size

Group the modes by the integer part of the frequency. The polynomial
bound for each shell is independent of the cutoff and the pin.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Oscillator
open Hodge

def shell (a : ℝ) (k : ℕ) := 512 * ((k:ℝ)+1)^2 * exp (-a*k)

def heatCap (a : ℝ) := ∑' k, shell a k

theorem shell_summable {a : ℝ} (ha : 0 < a) : Summable (shell a) := by
  have hq : ‖exp (-a)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_lt_one_iff]
    linarith
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2 hq).comp_injective
    (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  apply (h.mul_left (512 * exp a)).congr
  intro k
  simp only [Function.comp_apply, Nat.cast_add,Nat.cast_one,shell,← exp_natCast_mul]
  rw [show -a*k = a+((k:ℝ)+1)*(-a) by ring, exp_add]
  ring

theorem shell_pos (a : ℝ) (k : ℕ) : 0 < shell a k := by unfold shell; positivity

theorem heatCap_pos {a : ℝ} (ha : 0 < a) : 0 < heatCap a :=
  (shell_summable ha).tsum_pos (fun k => (shell_pos a k).le) 0 (shell_pos _ _)

variable {ι : Type*} [Fintype ι] {N M : ℕ} {w : ι → ℝ}

/-- Orthogonal modes of any positive perturbation of the spatial curl
energy, including a restriction to just the nonconstant modes. -/
structure Modes (N : ℕ) (w : ι → ℝ) where
  A : ι → Links
  periodic : ∀ i, Periodic N (A i)
  transverse : ∀ i, Orthogonal N (A i)
  orthonormal : Orthonormal ℝ (fun i => sampleSpace N (A i))
  nonneg : ∀ i, 0 ≤ w i
  stiff : ∀ i, (N:ℝ)^2 * mass N (curl (A i)) ≤ (w i)^2

namespace Modes

theorem shell_size (h : Modes N w) (hn : 0 < N) (k : ℕ) :
    #{i | ⌊w i⌋₊ = k} ≤ 512 * (k+1)^2 := by
  let s := univ.filter (fun i => ⌊w i⌋₊ = k)
  have e (i : s) : (N:ℝ)^2 * mass N (curl (h.A i)) ≤ ((↑(k+1:ℕ)):ℝ)^2 := by
    have he := Nat.lt_floor_add_one (w i)
    rw [(mem_filter.mp i.2).2] at he
    push_cast
    exact (h.stiff _).trans (pow_le_pow_left₀ (h.nonneg _) he.le _)
  have hl := count (A := fun i : s => h.A i) hn (Nat.succ_pos k)
    (fun _ => h.periodic _) (fun _ => h.transverse _)
    (h.orthonormal.comp _ Subtype.val_injective) e
  rwa [Fintype.card_coe] at hl

theorem shell_sum (h : Modes N w) (hn : 0 < N) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∑ i with ⌊w i⌋₊ = k, exp (-a * w i) ≤ shell a k := by
  have e := sum_le_sum (s := univ.filter (fun i => ⌊w i⌋₊ = k))
    (fun i hi => (show exp (-a*w i) ≤ exp (-a*k) by
      rw [← (mem_filter.mp hi).2]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.floor_le (h.nonneg i))
        (neg_nonpos.mpr ha.le))))
  rw [sum_const,nsmul_eq_mul] at e
  apply e.trans
  unfold shell
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact_mod_cast h.shell_size hn k

theorem heat (h : Modes N w) (hn : 0 < N) {a : ℝ} (ha : 0 < a) :
    ∑ i, exp (-a * w i) ≤ heatCap a := by
  let g (i : ι) := ⌊w i⌋₊
  let s := univ.image g
  have h₁ : ∀ i ∈ univ, g i ∈ s := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to h₁]
  exact (sum_le_sum fun k _ => h.shell_sum hn ha k).trans
    ((shell_summable ha).sum_le_tsum _ (fun k _ => (shell_pos a k).le))

omit [Fintype ι] in
/-- The continuum of strengths [1/4,1] has a common positive floor. -/
theorem pinned_floor (h : Modes N w) (hn : 0 < N) (r : Plan N M)
    {α : ℝ} (ha : 1/4 ≤ α) (hu : α ≤ 1)
    (he : ∀ i, stiffness r α (h.A i) = (w i)^2) (i : ι) :
    2/5 ≤ w i := by
  have e := coercive r hn (h.periodic i) (h.transverse i) (by linarith : 0 ≤ α) hu
  rw [← sample_norm,h.orthonormal.norm_eq_one i,he] at e
  nlinarith [h.nonneg i]

end Modes
end KSVacuum.Oscillator
