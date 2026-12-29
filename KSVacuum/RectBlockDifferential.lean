import KSVacuum.RectBlockWords
import KSVacuum.Derivative

/-!
# The exact derivative of the quaternion average, including normalization and the zero branch
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh StarBlock Finset
variable {k n m l r N M T : ℕ}
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A) (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
  (i : Fin 3) (a b d : ℤ) (p : Port)

theorem as_variation {f : ℝ → GroupQ} {q : ℍ} (g : Rate f q) :
    Variation (fun t => reprQ (f t)) q := by
  have c : HasDerivAt (fun t => reprQ (f t)⁻¹) (star q) 0 :=
    conjugation.hasFDerivAt.comp_hasDerivAt 0 g.deriv
  exact ⟨by rw [g.zero,map_one],c.unique g.inv.deriv,g.deriv⟩

include h

theorem raw_tangent : Variation (fun t => P.raw (U t) v p) (avg (additiveWord P A v p)) := by
  have : NeZero k := ⟨by have := P.east.large; omega⟩
  exact Variation.average
    (F := fun z : Sample k => fun t => reprQ (P.word (U t) (shift z.1) (shift z.2) v p))
    (fun z => as_variation (word_tangent h P v p z))

theorem block_rate :
    HasDerivAt (fun t => reprQ (P.blockOut (U t) v p)) (avg (additiveWord P A v p)) 0 := by
  have e := raw_tangent h P v p
  have d : P.raw (U 0) v p ≠ 0 := by rw [e.base]; exact one_ne_zero
  have z := (e.radius.inv (norm_ne_zero_iff.mpr d)).fun_smul e.deriv
  simp only [Pi.inv_apply,e.base,norm_one,inv_one,one_smul,neg_zero,zero_div,zero_smul,add_zero] at z
  apply z.congr_of_eventuallyEq
  filter_upwards [e.deriv.continuousAt.eventually_ne d] with t ht
  exact P.block_nonzero _ v p ht

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem block_tangent : Tangent (fun t => P.block (U t)) (read P A) :=
  ⟨by rw [h.at_zero,P.block_one],fun e => block_rate h P e.1 (e.2,false)⟩

end KSVacuum.Haar.Forest.Rect.Linearized
