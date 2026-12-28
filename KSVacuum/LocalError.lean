import KSVacuum.PinGenerator

/-!
# Vanishing first-order error on every pinned mode
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

variable {d : ℕ → ℝ} (h : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))

def stepLoss (hd : 0 < δ) (i : ℕ) :=
  δ⁻¹ • (p.bare.stepOp hd p.u (p.basisReal i) - decay p.level δ i • p.basisReal i)

include h hd0 in
theorem step_slope (i : ℕ) : Tendsto
    (fun n => (d n)⁻¹ • (p.basisReal i - p.bare.stepOp (h n) p.u (p.basisReal i)))
    atTop (𝓝 (p.level i • p.basisReal i)) := by
  have w := p.weight_slope.continuousAt.tendsto.comp hd0
  have a := (real_continuous (N := N)).continuousAt.tendsto.comp
    (w.prodMk_nhds (p.generator_limit h hd0 i))
  dsimp only [Function.comp_def] at a
  rw [p.weight_initial,onReal_one] at a
  have b := (p.kick_slope h hd0 (p.basisReal i)).add a
  rw [unpinnedGenerator,add_sub_cancel] at b
  apply b.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [heatDelta]
  rw [map_smul,map_sub,← smul_add,sub_add_sub_cancel]
  rfl

include h hd0 in
theorem step_consistent (i : ℕ) : Tendsto (fun n => p.stepLoss (h n) i) atTop (𝓝 0) := by
  have a := ((slope_limit h hd0 (p.level i)).smul (tendsto_const_nhds (x := p.basisReal i))).sub
    (p.step_slope h hd0 i)
  rw [sub_self] at a
  apply a.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [stepLoss,heatSlope,decay]
  rw [← smul_smul,← smul_sub,sub_smul,one_smul,sub_sub_sub_cancel_left]

theorem power_error (hd : 0 < δ) (i l : ℕ) :
    ‖p.approxOp hd l (p.basisReal i) - decay p.level (l*δ) i • p.basisReal i‖ ≤
      (l*δ) * ‖p.stepLoss hd i‖ := by
  let v := p.basisReal i
  let a := decay p.level δ i
  have t : 0 ≤ a := (exp_pos _).le
  have b : a ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (p.nonneg i))
  induction l with
  | zero => simp [approxOp,decay]
  | succ l ih =>
    have e : p.approxOp hd (l+1) v - decay p.level ((↑(l+1:ℕ):ℝ)*δ) i • v =
        p.approxOp hd l (p.bare.stepOp hd p.u v - a • v) +
        a • (p.approxOp hd l v - decay p.level (l*δ) i • v) := by
      have r : decay p.level ((↑(l+1:ℕ):ℝ)*δ) i = a * decay p.level (l*δ) i := by
        rw [show a = decay p.level δ i from rfl,decay,decay,decay,Nat.cast_succ,← exp_add]
        congr 1
        ring
      rw [r,map_sub,map_smul,smul_sub,smul_smul,sub_add_sub_cancel,approxOp,pow_succ]
      rfl
    refine le_trans (le_of_eq (congrArg norm e)) ((norm_add_le _ _).trans ?_)
    have r : ‖p.bare.stepOp hd p.u v - a • v‖ = δ * ‖p.stepLoss hd i‖ := by
      rw [stepLoss,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
        ← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
    refine (add_le_add ((p.approxOp hd l).le_opNorm _) (le_refl _)).trans ?_
    rw [r,norm_smul,Real.norm_of_nonneg t,Nat.cast_succ]
    exact (add_le_add (mul_le_of_le_one_left (by positivity) (p.approx_norm hd l))
      ((mul_le_of_le_one_left (norm_nonneg _) b).trans ih)).trans (le_of_eq (by ring))

end Problem
end KSVacuum.Physical
