import KSVacuum.WeakQuotientValues

/-!
# Linearity of twisted gradients of the internal variables
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

namespace Anchors
variable (a : Anchors hn hm)

theorem values_add (x y : a.Lost S d → ℝ) (j : Fin S) (i : Fin d) (v : Sites N) :
    a.values (x+y) j i v = a.values x j i v + a.values y j i v := by
  funext c
  simp only [Pi.add_apply,values]
  split <;> split <;> simp

theorem values_smul (r : ℝ) (x : a.Lost S d → ℝ) (j : Fin S) (i : Fin d) (v : Sites N) :
    a.values (r • x) j i v = r • a.values x j i v := by
  funext c
  simp only [Pi.smul_apply,values]
  split <;> split <;> simp

def incidence (hd : 0 < d) (τ : Fin S → Fin S) (R : Twist S) :
    (a.Lost S d → ℝ) →ₗ[ℝ] Data N (S*d) where
  toFun := a.gradient hd τ R
  map_add' x y := by
    funext s
    obtain ⟨t,e|v,c⟩ := s <;> simp only [gradient,grad,values_add,Pi.add_apply]
    · simp only [Pi.sub_apply,Pi.add_apply]
      ring
    split <;> simp only [map_add,Pi.sub_apply,Pi.add_apply] <;> ring
  map_smul' r x := by
    change a.gradient hd τ R (r • x) = r • a.gradient hd τ R x
    funext s
    obtain ⟨t,e|v,c⟩ := s <;> simp only [gradient,grad,values_smul,Pi.smul_apply]
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    split <;> simp only [map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end Anchors

end KSVacuum.QuotientVolume.Interval
