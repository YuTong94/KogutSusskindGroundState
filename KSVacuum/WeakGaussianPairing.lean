import KSVacuum.WeakGaussianField

/-!
# Absolute regrouping of the cell Gram forms with two lifted columns
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

open Uneven.Slab.Elliptic.Exhaustion
open Energy.Flow
variable {k : ℕ} {L : Type} {g f : Uneven.AxisMap k}
  {c γ C R A W : ℝ} {D : Responses g f c}
  {roots : L → Energy.Lattice} {U : Index → I × ℤ → ℝ}

theorem lifted_pair (D : Responses g f c) (roots : L → Energy.Lattice)
    (U : Index → I × ℤ → ℝ) (y : I → ℤ → J → ℝ) (s : ℤ) (a : J) (v : L)
    (p : Index × Index)
    (e : Summable (fun z : (I × ℤ) × (I × ℤ) =>
      occurrence (terms D roots U) y s a (reorder L I (v,p,z)))) :
    (∑' z : (I × ℤ) × (I × ℤ), occurrence (terms D roots U) y s a (reorder L I (v,p,z))) =
      2 * (term (D.matrix (roots v)) (field U y s a) (field U y s a)
        (link roots p.1 v,link roots p.2 v)).re := by
  rw [e.tsum_prod]
  simp only [contracted,tsum_mul_left,tsum_mul_right,term,field,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,response]
  ring

theorem at_root (s : Assignment D γ C W) (p : 0 < γ) (y : I → ℤ → J → ℝ)
    (j : ℤ) (a : J) (v : L) (b : BoundedData (field U y j a))
    (e : Summable (fun z : (Index × Index) × (I × ℤ) × (I × ℤ) =>
      occurrence (terms D roots U) y j a (reorder L I (v,z)))) :
    (∑' z : (Index × Index) × (I × ℤ) × (I × ℤ),
      occurrence (terms D roots U) y j a (reorder L I (v,z))) =
      2 * D.value (roots v) (field U y j a) := by
  let f := indexShift (roots v)
  rw [e.tsum_prod]
  conv_rhs =>
    rw [Responses.value,pairing,Complex.re_tsum ((s.weight (roots v)).summable (roots v) p b b),
      ← (f.prodCongr f).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun k => lifted_pair D roots U y j a v k (e.prod_factor k)

theorem sum_roots [Fintype L] (s : Assignment D γ C W) (p : 0 < γ)
    (y : I → ℤ → J → ℝ) (j : ℤ) (a : J) (b : BoundedData (field U y j a))
    (e : Summable (occurrence (terms D roots U) y j a)) :
    (∑' z, occurrence (terms D roots U) y j a z) =
      2 * ∑ v, D.value (roots v) (field U y j a) := by
  let r := reorder L I
  have k : Summable (fun q => occurrence (terms D roots U) y j a (r q)) :=
    r.summable_iff.mpr e
  rw [← r.tsum_eq,k.tsum_prod,tsum_fintype,mul_sum]
  exact sum_congr rfl fun v _ => at_root s p y j a v b (k.prod_factor v)

end Cells

end KSVacuum.Weak.Gaussian
