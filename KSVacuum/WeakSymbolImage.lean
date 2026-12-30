import KSVacuum.WeakSymbolProbe

/-!
# Action of a single twisted cell on the real and imaginary parts of a mode
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab

variable {z : ℤ → ℝ} {α M : ℝ}
  (ha : 0 ≤ α) (e : Summable (cost α fun m => (z m:ℂ)))

include ha e in
theorem series (t : ℝ) (w : ℂ) (i : Fin 3) :
    (colors 1 (rotate t) z 0 *ᵥ triple w) i =
      triple (scalar (fun m => (z m:ℂ)) t * w) i := by
  have p (k : Fin 3) (_ : k ∈ univ) :
      Summable (fun m => portion 1 (rotate t) z 0 i k m * triple w k) := by
    exact (Complex.summable_ofReal.mp
      (summable_portion (T := 1) (rotate t) ha e 0 i k)).mul_right _
  simp only [mulVec,dotProduct,colors,Matrix.of_apply,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum p,scalar,← tsum_mul_right]
  have q := (scalar_sum ha e t).mul_right w
  have r : ∑' m : ℤ, triple (character m t * (z m:ℂ) * w) i =
      triple (∑' m : ℤ, character m t * (z m:ℂ) * w) i := by
    fin_cases i
    · exact (Complex.re_tsum q).symm
    · exact (Complex.im_tsum q).symm
    · simp [triple]
  rw [← r]
  refine tsum_congr fun m => ?_
  simp only [portion,Nat.cast_one,zero_add,one_dvd,↓reduceIte,Int.ediv_one,powers,
    mul_assoc,← Finset.mul_sum]
  change z m * (matrix (character m t) *ᵥ triple w) i = _
  rw [act]
  fin_cases i <;> simp [triple] <;> ring

variable {I : Type} [Fintype I] {H : Kernel I}

def test (w : I → ℂ) (i : Space I 1 × Fin 3) := triple (w i.1.1) i.2

include ha in
theorem image (h : Localized α M (complexKernel H)) (t : ℝ) (w : I → ℂ)
    (i : I) (a : Fin 3) :
    (spatial 1 (rotate t) H *ᵥ test w) ((i,0),a) =
      triple ((symbol (complexKernel H) t *ᵥ w) i) a := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_one,
    spatial,Matrix.of_apply,Fin.val_zero,Nat.cast_zero,sub_zero,test]
  have k (j : I) : (∑ b, colors 1 (rotate t) (fun m => H m i j) 0 a b * triple (w j) b) =
      triple (symbol (complexKernel H) t i j * w j) a :=
    series (z := fun m => H m i j) ha (h.entry i j) t (w j) a
  simp_rw [k]
  fin_cases a <;> simp [triple]

end KSVacuum.CircleLog.Probe
