import KSVacuum.CutGrowth

/-!
# Infinite-dimensional doubling from coefficient moments
-/

noncomputable section
open Filter Topology Real
namespace KSVacuum.Insertion

open Matrix TracePower
open scoped Matrix.Norms.Operator

variable {E : ℕ → ℝ} {D B H : Entries} {C δ t α M L L' : ℝ} {l : ℕ}

def sample (E : ℕ → ℝ) (D : Entries) (δ : ℝ) (l : ℕ) :=
  marked (decay E δ) D D l.pred

theorem sampled_limit {b : ℕ → Entries} {r : ℕ → ℝ}
    (h : Envelope (decay E δ) r) (hb : Approx r b B) (hl : 0 < l) :
    Tendsto (fun n => sampled (generator E n) (compress n (b n)) δ l)
      atTop (𝓝 (sample E B δ l)) := by
  have e := h.trace_limit hb hb l.pred
  apply e.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [sampled,flow_generator,mul_assoc,← pow_succ,show l.pred + 1 = l from Nat.succ_pred_eq_of_pos hl]

namespace Moments
variable (h : Moments E D B H C)
include h

theorem approx_square : Approx (radius E (C+1)) (square D) B :=
  ⟨fun n i j => (h.a_bound n i j).trans (h.radius_one i j),h.norm.limit⟩

theorem approx_edge : Approx (radius E (C+1)) (edge D E) (bracket E B H) :=
  ⟨h.endpoint,fun i j => ((h.norm.limit i j).const_mul _).sub (h.energy.limit i j)⟩

theorem limits (hs : ∀ s : ℝ, 0 < s → Summable (decay E s))
    (hd : 0 < δ) (hl : 0 < l)
    (hL : sample E B δ l = exp L) (hL' : sample E D (δ/2) (2*l) = exp L')
    (hM : (l:ℝ) * marked (decay E δ) B (bracket E B H) l.pred =
      -(t*δ*α^2*M/8) * exp L) :
    (cutoffs D E h.symm h.nonzero).converges l t δ α M L L' := by
  have e {s : ℝ} (h' : 0 < s) : Envelope (decay E s) (radius E (C+1)) :=
    envelope h' (by linarith [h.large]) h.nonneg (hs _ (half_pos h'))
  have a := tendsto_add_atTop_nat 1
  change Tendsto (fun n => sampled (generator E (n+1)) (compress (n+1) D ^ 2) δ l) _ _ ∧
    Tendsto (fun n => sampled (generator E (n+1)) (compress (n+1) D) (δ/2) (2*l)) _ _ ∧
    Tendsto (fun n => (l:ℝ) * endpointTerm (generator E (n+1)) (compress (n+1) D) δ l) _ _
  refine ⟨?_,?_,?_⟩
  · rw [← hL]
    apply ((sampled_limit (e hd) h.approx_square hl).comp a).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply,square_cut]
  · rw [← hL']
    have b : Fits (radius E (C+1)) D := fun i j => (h.d_bound i j).trans (h.radius_one i j)
    exact (sampled_limit (e (half_pos hd)) b.approx (by omega : 0 < 2*l)).comp a
  · rw [← hM]
    apply Tendsto.const_mul
    apply (((e hd).trace_limit h.approx_square h.approx_edge l.pred).comp a).congr'
    refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply,endpointTerm,bracket_cut,square_cut,flow_generator]
    rw [← mul_assoc (doubleCommutator _ _),trace_mul_comm (_ * _) (_ ^ _),mul_assoc]

theorem step (hs : ∀ s : ℝ, 0 < s → Summable (decay E s))
    (hd : 0 < δ) (hl : 0 < l) (ht : t = l * δ)
    (hL : sample E B δ l = exp L) (hL' : sample E D (δ/2) (2*l) = exp L')
    (hM : (l:ℝ) * marked (decay E δ) B (bracket E B H) l.pred =
      -(t*δ*α^2*M/8) * exp L) :
    InsertionStep t δ α M L L' :=
  .limit _ l ht (h.limits hs hd hl hL hL' hM)

end Moments
end KSVacuum.Insertion
