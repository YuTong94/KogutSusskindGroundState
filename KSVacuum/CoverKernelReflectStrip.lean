import KSVacuum.CoverKernelReflectJoin
import KSVacuum.CoverKernelReflectFrame

/-!
# Closed strips with independent boundary and crossing coordinates
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

abbrev Strip (N M n : ℕ) :=
  (Fin (n+2) → Layer N M) × (Fin (n+1) → Frames N M)

variable {N M n : ℕ} {K : Layer N M → Layer N M → ℝ}

def stripDensity (K : Layer N M → Layer N M → ℝ) (z : Strip N M n) :=
  ∏ j : Fin (n+1), K (z.1 j.castSucc) (twist (z.2 j) (z.1 j.succ))

def reverseStrip (z : Strip N M n) : Strip N M n :=
  (z.1 ∘ Fin.rev,fun i => (z.2 i.rev)⁻¹)

theorem reverse_measurable : Measurable (@reverseStrip N M n) := by
  unfold reverseStrip
  fun_prop

theorem strip_density_rev (s : ∀ X Y, K X Y = K Y X)
    (q : ∀ X Y g, K (twist g X) (twist g Y) = K X Y) (z : Strip N M n) :
    stripDensity K (reverseStrip z) = stripDensity K z := by
  have a (A B : Layer N M) (g : Frames N M) : K B (twist g⁻¹ A) = K A (twist g B) := by
    rw [← q B _ g,← twist_mul,mul_inv_cancel,twist_one,s]
  unfold stripDensity
  symm
  rw [← Equiv.prod_comp (@Fin.revPerm (n+1))]
  refine prod_congr rfl fun i _ => ?_
  simp only [reverseStrip,Function.comp_apply,Fin.rev_castSucc,Fin.rev_succ,a]
  rfl

theorem Mark.uncurried {Ω : Type} [MeasurableSpace Ω] {f : Ω → Ω → ℝ} (h : Mark f) :
    BoundedMark (uncurry f) := by
  obtain ⟨C,b⟩ := h.bounded
  exact ⟨h.measurable,fun x => h.nonneg _ _,C,fun x => b _ _⟩

theorem strip_bounded (h : Mark K) : BoundedMark (@stripDensity N M n K) := by
  unfold stripDensity
  apply BoundedMark.product
  intro i
  have m : Measurable (fun z : Strip N M n =>
      (z.1 i.castSucc,twist (z.2 i) (z.1 i.succ))) := by
    unfold twist
    fun_prop
  exact h.uncurried.comp m

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
