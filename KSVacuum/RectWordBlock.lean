import KSVacuum.RectWordNormalize
import KSVacuum.RectWordCoordinates

/-!
# The rectangular quaternion block is Borel on the entire link space
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open scoped Quaternion
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (U : Edge N M T → GroupQ)
  (v : Vert n m l) (s : P.Star) (p : Port)
namespace Mesh

def raw := avg (fun z : Sample k => reprQ (P.word U (shift z.1) (shift z.2) v p))

def blockOut := normalize (P.raw U v p) (P.word U 0 0 v p)

def block (e : Edge n m l) := P.blockOut U e.1 (e.2,false)

theorem raw_cont : Continuous (fun V => P.raw V v p) := by
  let f (z : Sample k) (V : Edge N M T → GroupQ) :=
    reprQ (P.word V (shift z.1) (shift z.2) v p)
  have h : ∀ z, Continuous (f z) := fun z =>
    (show Continuous reprQ from continuous_subtypeVal).comp
      (P.word_cont (G := GroupQ) (shift z.1) (shift z.2) v p)
  exact (continuous_finsetSum Finset.univ (fun z _ => h z)).const_smul
    (Fintype.card (Sample k) : ℝ)⁻¹

theorem normalize_of {D : Type} [MeasurableSpace D]
    {f : D → ℍ} {g : D → GroupQ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => normalize (f x) (g x)) :=
  by
    apply Measurable.subtype_mk
    change Measurable (fun x => reprQ (normalize (f x) (g x)))
    simp only [normalize_repr]
    exact Measurable.ite (measurableSet_eq_fun hf.norm measurable_const)
      (measurable_repr.comp hg) (hf.norm.inv.smul hf)

variable [NeZero N] [NeZero M] [NeZero T]

theorem out_measurable : Measurable (fun V => P.blockOut V v p) := by
  unfold blockOut
  apply normalize_of
  · exact (P.raw_cont v p).measurable
  exact (P.word_cont (G := GroupQ) 0 0 v p).measurable

theorem block_measurable : Measurable P.block :=
  Measurable.of_eval fun e => P.out_measurable e.1 (e.2,false)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem block_zero (h : P.raw U v p = 0) :
    P.blockOut U v p = P.word U 0 0 v p := by
  apply repr_injective
  simp [blockOut,normalize_repr,h]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem block_nonzero (h : P.raw U v p ≠ 0) :
    reprQ (P.blockOut U v p) = ‖P.raw U v p‖⁻¹ • P.raw U v p := by
  simp [blockOut,normalize_repr,h]

end Mesh

end KSVacuum.Haar.Forest.Rect
