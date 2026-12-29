import KSVacuum.RegularUpperChessStrip
import KSVacuum.RegularUpperPressureCorrection

/-!
# Widths and normalization fractions for a family of disjoint strips
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

/-- Interior steps are unique, while adjacent boundary planes may coincide. -/
structure Family (I : Type) (N w : ℕ) where
  start : I → ZMod N
  facing : I → Bool
  disjoint : Function.Injective (fun p : I × Fin (w+1) => start p.1 + ↑p.2.val)

/-- The repeated torus retains at least half the original period. -/
structure Shorter (N R w m : ℕ) where
  cut : Cut R (2*m) (fun _ => w)
  le : R ≤ N
  half : N ≤ 2*R

variable {R w m : ℕ} {I : Type} [Fintype I] [NeZero N] [NeZero R] [NeZero m]

theorem Family.fits (F : Family I N w) :
    (Fintype.card I:ℝ) ≤ (N:ℝ)/(w+1) := by
  have a := Fintype.card_le_of_injective _ F.disjoint
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card] at a
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast a)

variable (D : Shorter N R w m)
include D

omit [NeZero N] in
theorem Shorter.size : R = 2*m*(w+1) := by
  have h := Fintype.card_congr D.cut.order
  simpa only [Fintype.card_sigma,Fintype.card_fin,sum_const,card_univ,
    smul_eq_mul,ZMod.card] using h.symm

omit [NeZero N] in
theorem Shorter.fits : ((2*m:ℕ):ℝ) ≤ (N:ℝ)/(w+1) := by
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast D.size.symm.trans_le D.le

omit [NeZero N] in
theorem Shorter.lower : (N:ℝ)/(w+1)/2 ≤ ((2*m:ℕ):ℝ) := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by positivity),mul_comm _ (2:ℝ),
    mul_assoc]
  have f := D.half
  rw [D.size] at f
  exact_mod_cast f

theorem Shorter.ratio :
    (((2*m:ℕ):ℝ) / ((N:ℝ)/(w+1))) * N = R := by
  rw [div_div_eq_mul_div,div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N : (N:ℝ) ≠ 0)]
  exact_mod_cast D.size.symm

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
