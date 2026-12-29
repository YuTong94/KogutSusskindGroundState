import KSVacuum.CoverKernelReflectGram

/-!
# Positive test sums before averaging over independent frames
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {Ω X : Type} {K : Ω → Ω → ℝ}

namespace Gram

theorem quadratic (h : Gram K) {I : Type} [Fintype I] (x : I → Ω) (u : I → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * (K (x i) (x j) * u j) := by
  have e := (h I x).dotProduct_mulVec_nonneg u
  simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Matrix.of_apply,mul_sum] using e

theorem of_quadratic (s : ∀ x y, K x y = K y x)
    (p : ∀ (I : Type) [Fintype I] (x : I → Ω) (u : I → ℝ),
      0 ≤ ∑ i, ∑ j, u i * (K (x i) (x j) * u j)) : Gram K := by
  intro I _ x
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [Matrix.of_apply,Matrix.of_apply,star_trivial,s]
  intro u
  simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Matrix.of_apply,mul_sum]
    using p I x u

theorem samples (h : Gram K) {I : Type} [Fintype I] (f : I → X → Ω) (u : I → ℝ)
    (n : ℕ) (y : Fin n → X) :
    0 ≤ ∑ a, ∑ b, ∑ i, ∑ j, u i * (K (f i (y a)) (f j (y b)) * u j) := by
  have e := h.quadratic (fun z : Fin n × I => f z.2 (y z.1)) (fun z => u z.2)
  simp only [Fintype.sum_prod_type] at e
  exact e.trans_eq (sum_congr rfl fun _ _ => sum_comm)

end Gram

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
