import KSVacuum.CoarseFrameParallel
import KSVacuum.CoarseFrameAvoid

/-!
# One perturbation stage for a nonvanishing approximate parallel section
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart
variable {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {δ ε L : ℝ} {U : Edge N M T → GroupQ} {f : Vert N M T → ℍ}
  {S : Finset (Vert N M T)}

variable (a : Regime D δ U) (s : Control U D L f)
  (g : 0 ≤ L) (P : Packing ε (L+5)) (b : ε ≤ 1)
include a s g b

theorem Regime.improve (x : Vert N M T) :
    ∃ q : ℍ, ‖q‖ ≤ ε ∧ ∀ y, Near D x y → P.d ≤ ‖f y + patch U D x q y‖ := by
  have d (q : ℍ) (h : ‖q‖ ≤ ε) :
      Variation D ((L+5)/D)
        (fun z => ‖f (arrive x z) + q * reprQ (ordered x z U)‖) := by
    refine (s.add (a.patch_control x (h.trans b))).variation x _ ?_
    intro z hz
    rw [Pi.add_apply,a.core x q hz]
  obtain ⟨q,h,v⟩ := P.avoid a.pos (by positivity) (fun z => f (arrive x z))
    (fun z => ordered x z U) d
  refine ⟨q,h,fun y t => ?_⟩
  have j := v _ (offset_in t)
  rw [arrive_offset] at j
  rw [patch,bump_one a.pos t,one_smul]
  exact j

theorem Regime.parallel (h : 0 ≤ ε) (v : Sparse (4*D) S) :
    ∃ F : Vert N M T → ℍ, Control U D (L+5) F ∧
      (∀ x ∈ S, ∀ y, Near D x y → P.d ≤ ‖F y‖) ∧
        (∀ y, ‖f y‖ - ε ≤ ‖F y‖) := by
  choose q t u using a.improve s g P b
  refine ⟨f + layer U D S q,s.add (v.control q a (fun x => (t x).trans b)),?_,?_⟩
  · intro x hx y hy
    rw [Pi.add_apply,v.single q U a.pos hx (hy.mono (by omega))]
    exact u x y hy
  intro y
  have d := norm_sub_norm_le (f y) (f y + layer U D S q y)
  rw [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg] at d
  rw [Pi.add_apply]
  linarith only [d,v.size q U a.pos h t y]

end KSVacuum.Haar.Forest.Rect.CoarseFrame
