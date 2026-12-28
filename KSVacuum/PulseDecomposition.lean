import KSVacuum.TaylorSegment
import KSVacuum.Pulse
import KSVacuum.Fidelity

/-!
# Positive unitary decompositions and short time segments

The length of a simulation depends on the total weight. All segments
can use the same coefficients and the same embedding.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace KSVacuum.LCU
open Simulation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} [Fintype ι] {H : E →L[ℂ] E}

theorem polar (z : ℂ) : (‖z‖ : ℂ)*phase z = z := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [phase,ite_eq_right h,mul_div_cancel₀ _ hn]

theorem phase_gate (z : ℂ) (h : H ∈ unitary (E →L[ℂ] E)) :
    phase z • H ∈ unitary (E →L[ℂ] E) := by
  have q : phase z * star (phase z) = 1 := by
    change phase z * conj (phase z) = 1
    rw [RCLike.mul_conj,phase_unit]
    simp
  constructor
  · rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm _ (phase z),q,one_smul]
    exact h.1
  · rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,q,one_smul]
    exact h.2

structure Decomposition (ι : Type) [Fintype ι] (H : E →L[ℂ] E) where
  w : ι → ℝ
  u : ι → E →L[ℂ] E
  nonneg : ∀ i, 0 ≤ w i
  unit : ∀ i, u i ∈ unitary (E →L[ℂ] E)
  eq : combine w u = H

namespace Decomposition
variable (d : Decomposition ι H) (t : ℝ)

def mass := ∑ i, d.w i

def count := ⌈|t| * d.mass/Real.log 2⌉₊ + 1

theorem positive : 0 < d.count t := Nat.succ_pos _

def scalar := -Adiabatic.phase (t/d.count t)

theorem budget : ∑ i, ‖d.scalar t‖*d.w i ≤ Real.log 2 := by
  have hp := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  have hn : 0 < (d.count t:ℝ) := Nat.cast_pos.mpr (d.positive t)
  have hc : |t| * d.mass/Real.log 2 ≤ (d.count t:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_succ _))
  rw [← mul_sum,scalar,norm_neg,Adiabatic.phase,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hn,div_mul_eq_mul_div]
  exact (div_le_iff₀ hn).mpr (by rw [mul_comm (Real.log 2)]; exact (div_le_iff₀ hp).mp hc)

def segment : Segment ι E where
  w i := ‖d.scalar t‖*d.w i
  u i := phase (d.scalar t) • d.u i
  nonneg i := mul_nonneg (norm_nonneg _) (d.nonneg i)
  unit i := phase_gate _ (d.unit i)
  budget := d.budget t

theorem generator : (d.segment t).generator = d.scalar t • H := by
  calc
    _ = d.scalar t • combine d.w d.u := by
      rw [Segment.generator,combine,combine,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [segment,Complex.ofReal_mul,smul_smul]
      rw [mul_right_comm,polar]
    _ = _ := by rw [d.eq]

theorem exact_eq : (d.segment t).exactOp = pulse (t/d.count t) H := by
  rw [Segment.exactOp,generator,pulse,scalar]

theorem exact_repeat : (d.segment t).exactOp ^ d.count t = pulse t H := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hn : (d.count t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d.positive t).ne'
  rw [Segment.exactOp,generator,← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,scalar,pulse,Adiabatic.phase,Adiabatic.phase,Complex.ofReal_div,Complex.ofReal_natCast]
  congr 2
  field_simp

theorem exact_unit [FiniteDimensional ℂ E] (hs : H.toLinearMap.IsSymmetric) :
    (d.segment t).exactOp ∈ unitary (E →L[ℂ] E) := by
  rw [exact_eq,← sweep_last]
  have e := sweep_path hs (t/d.count t)
  constructor
  · rw [ContinuousLinearMap.star_eq_adjoint]
    exact e.left ⟨zero_le_one,le_rfl⟩
  · rw [ContinuousLinearMap.star_eq_adjoint]
    exact e.right ⟨zero_le_one,le_rfl⟩

end Decomposition
end KSVacuum.LCU
