import KSVacuum.EllipticBlockEnergy

/-!
# Explicit expansion of each coarse history on the refined time circle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime

theorem local_congr {P D : Slice N} (h : P.field = Q.field)
    (d : Vanishes (D.field - U.field)) (k : ℕ) (c : ℝ) (Z : Finset (Site N)) :
    cellEnergy k c Z P D = cellEnergy k c Z Q U := by
  rw [Vanishes,map_sub,map_sub,sub_eq_zero,sub_eq_zero] at d
  have e : magneticCurl k N D.field = magneticCurl k N U.field := by
    simp only [magneticCurl,LinearMap.sub_apply,comp_apply,d.1,d.2]
  simp only [cellEnergy,cellPower,slabVelocity,velocity,magnetic,h,e,d.1,d.2]

theorem energy_congr {V W : Fin T → Slice N} (h : ∀ d, (V d).field = (W d).field)
    (k : ℕ) (c : ℝ) : energy k c V = energy k c W := by
  refine sum_congr rfl fun d _ => local_congr (h d) ?_ _ _ _
  rw [h,sub_self]
  exact vanishes_zero

variable (w : Level k r (p:ℝ)⁻¹) (c : ℝ) (W : Fin T → Slice N)

def chain (t : Fin T) := SplitTime.recover w c (W (-t)) (W (-t-1)) (fun _ => component 2 N (W (-t)).field)

omit [NeZero p] in
theorem chain_joins (t : Fin T) : (chain w c W t).Joins p (W (-t)) (W (-t-1)) :=
  recover_joins w c _ _ _ (by rw [sum_const,card_range])

omit [NeZero p] in
theorem chain_value (t : Fin T) : (chain w c W t).value p =
    (p:ℝ)⁻¹ * cellEnergy k c univ (W (-t)) (W (-t-1)) := recover_value ..

omit [NeZero p] in
theorem chain_time (t : Fin T) (j : ℕ) :
    component 2 N ((chain w c W t).plane j).field = component 2 N (W (-t)).field :=
  sample_time w c _ _ _ j

def expand (d : Fin (T*p)) : Slice N :=
  let q : Fin T × Fin p := finProdFinEquiv.symm (-d)
  (chain w c W q.1).plane q.2.val

theorem expand_at (t : Fin T) (hj : j < p) :
    plane (expand w c W) t j = (chain w c W t).plane j := by
  have a := address_fin t (⟨j,hj⟩ : Fin p)
  rw [plane,expand,neg_neg,show address p t j = _ from a]
  simp only [Equiv.symm_apply_apply]

theorem expand_space (t : Fin T) (hi : i ≠ 2) :
    component i N (plane (expand w c W) t 0).field = component i N (W (-t)).field := by
  rw [expand_at w c W t (NeZero.pos p)]
  exact Pieces.trace_of_vanishes (chain_joins w c W t).first hi

theorem expand_time (t : Fin T) :
    meanTime p (forward (expand w c W)) t = component 2 N (W (-t)).field := by
  have a : ∑ j ∈ range p, component 2 N (forward (expand w c W) (address p t j)) =
      p • component 2 N (W (-t)).field := by
    rw [← (chain_joins w c W t).total]
    exact sum_congr rfl fun j hj => congrArg (fun x => component 2 N x.field)
      (expand_at w c W t (mem_range.mp hj))
  rw [meanTime,a,← Nat.cast_smul_eq_nsmul ℂ p,inv_smul_smul₀ (by exact_mod_cast NeZero.ne p)]

theorem compress_expand (d : Fin T) :
    (compress p (expand w c W) d).field = (W d).field := by
  apply field_ext
  intro i
  rw [compress,pack]
  by_cases hi : i = 2
  · rw [hi,fill_time,expand_time,neg_neg]
  rw [fill_space _ _ hi]
  simpa only [neg_neg,plane,forward] using expand_space w c W (-d) hi

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
