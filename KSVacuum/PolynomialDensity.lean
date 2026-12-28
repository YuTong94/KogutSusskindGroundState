import KSVacuum.PolynomialDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Density of the union of polynomial cutoffs

The algebra is self-adjoint, contains all constants, and separates any
two configurations on a link where they differ. Stone–Weierstrass
and density of continuous functions give the Hilbert-space result.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Test
open Haar

variable {N n : ℕ} {f : Functions N}

theorem star_coord (e : Edge N) (a : ℍ) : star (coord e a) = coord e a := by
  ext1 U
  simp [coord_eval]

theorem star_word (w : Word N) : star (word w) = word w := by
  induction w with
  | nil => simp [word]
  | cons p w ih => rw [word,star_mul,ih,atom,star_coord,mul_comm]

theorem cut_star (h : f ∈ cut N n) : star f ∈ cut N n := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w,hw,rfl⟩ := ha
    rw [star_word]
    exact word_mem hw
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha

def polynomials (N : ℕ) : StarSubalgebra ℂ (Functions N) where
  carrier := {f | ∃ n, f ∈ cut N n}
  one_mem' := ⟨0,one_mem _ _⟩
  zero_mem' := ⟨0,Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨n,h⟩ ⟨k,l⟩
    exact ⟨max n k,Submodule.add_mem _ (cut_mono (le_max_left _ _) h)
      (cut_mono (le_max_right _ _) l)⟩
  mul_mem' := by
    rintro f g ⟨n,h⟩ ⟨k,l⟩
    exact ⟨_,cut_mul h l⟩
  algebraMap_mem' c := ⟨0,scalar_mem _ _ c⟩
  star_mem' := by
    rintro f ⟨n,h⟩
    exact ⟨n,cut_star h⟩

theorem separates (N : ℕ) : (polynomials N).SeparatesPoints := by
  intro U V h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let a := reprQ (U i) - reprQ (V i)
  have h' : a ≠ 0 := sub_ne_zero.mpr (fun e => hi (Subtype.ext e))
  refine ⟨coord i a,⟨coord i a,⟨1,coord_mem _ _⟩,rfl⟩,?_⟩
  intro e
  rw [coord_eval,coord_eval] at e
  have he : ⟪a,a⟫_ℝ = 0 := by
    change ⟪a,reprQ (U i) - reprQ (V i)⟫_ℝ = 0
    rw [inner_sub_right,Complex.ofReal_injective e,sub_self]
  exact h' (inner_self_eq_zero.mp he)

theorem dense (N : ℕ) : Dense (polynomials N : Set (Functions N)) := by
  rw [dense_iff_closure_eq]
  change ((polynomials N).topologicalClosure : Set (Functions N)) = _
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (separates N)]
  rfl

theorem dense_waves (N : ℕ) : DenseRange (fun f : polynomials N => wave N f) := by
  have h : DenseRange (wave N) :=
    ContinuousMap.toLp_denseRange ℂ (law N) ℂ (by norm_num)
  have k : DenseRange (fun f : polynomials N => f.val) := by
    exact (dense N).mono (fun f hf => ⟨⟨f,hf⟩,rfl⟩)
  exact h.comp k (wave N).continuous

end KSVacuum.Physical.Test
