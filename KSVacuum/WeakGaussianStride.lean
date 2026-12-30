import KSVacuum.WeakGaussianDeck
import KSVacuum.WeakGaussianChartLift

/-!
# Equivariance of the local inverse under translation by a time cell
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog
variable {d n m l q N M T W : ℕ}
  [NeZero N] [NeZero M] [NeZero W] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {P : Mesh d N M W n m 2} {Q : Mesh d N M T n m l}
  (h : MeshTiling P Q) (hl : l = q*2)

open Uneven.Slab.Elliptic.Exhaustion
variable (hq : 0 < q) (straight : ∀ i, Q.time.axis.t i = i*d)

open TreeChart Hessian.Cover
variable (w : Window d)

open TreeChart.Twisted
variable (u : 8 < q) (y : P.Residual → ℤ → Color)

omit [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] [NeZero W] in
theorem shift_times (e : W = 2*d) (hd : 0 < d) (r : Energy.Lattice) (p : Index)
    {t : ℤ} (a : t/2 ∈ times d p) :
    (t+r.1*2)/2 ∈ times d (Energy.offset (Energy.stride W N M r) p) := by
  have c := mem_Icc.mp a
  apply mem_Icc.mpr
  unfold center at *
  change (p.1+r.1*W)/d/2-4 ≤ _ ∧ _ ≤ (p.1+r.1*W)/d/2+4
  have z : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [e,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,Int.add_mul_ediv_right _ _ z]
  omega

omit [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero W] in
include straight in
theorem stride_link (e : W = 2*d) (r : Energy.Lattice) (p : Index) :
    ((linkAt N M T p).1 + h.shift (pairShift n m l r.1),(linkAt N M T p).2) =
      linkAt N M T (Energy.offset (Energy.stride W N M r) p) := by
  rw [shift_value h straight e]
  simp [linkAt,Energy.offset,TreeChart.project,Energy.Flow.origin,Energy.stride]

def translate {I : Type} (y : I → ℤ → Color) (s : ℤ) (i : I) (t : ℤ) := y i (s+t)

include straight u in
theorem chart_stride (e : W = 2*d) (r : Energy.Lattice) (p : Index) :
    chartLift h hl hq w y (Energy.offset (Energy.stride W N M r) p) =
      chartLift h hl hq w (translate y r.1) p := by
  let p' := Energy.offset (Energy.stride W N M r) p
  let Y := localInput h hl hq y 0 p'
  have a := velocity_morph w (h.deckMorph _ (shift_zero h r.1)) Y (linkAt N M T p)
  change Linearized.velocity Q w (Y ∘ h.deckResidual _ (shift_zero h r.1)) (linkAt N M T p) =
    Linearized.velocity Q w Y ((linkAt N M T p).1 + h.shift (pairShift n m l r.1),
      (linkAt N M T p).2) at a
  rw [stride_link h straight e] at a
  refine a.symm.trans (chart_read h hl hq straight w u (translate y r.1) p _ ?_).symm
  intro i t b c
  have z : (t+r.1*2)/2 ∈ times d p' := shift_times e (by have := Q.time.large; omega) r p b
  rw [Function.comp_apply]
  unfold Y localInput
  rw [h.deck_residual,h.deck_address,Prod.snd_add,Prod.snd_add,c]
  change y _ (0 + closeTime d p' hq (position hl ((t:ZMod l) + ↑(r.1*2)))) = _
  rw [← Int.cast_add,position_residue hl hq,close_time hq u z,zero_add,translate,
    Int.add_mul_ediv_right _ _ (by decide : (2:ℤ) ≠ 0),add_comm _ r.1]

end Cells

end KSVacuum.Weak.Gaussian
