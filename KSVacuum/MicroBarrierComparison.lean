import KSVacuum.MicroBarrierFinite
import KSVacuum.MicroBarrierStep

/-!
# Deterministic stopped comparison at the full magnetic kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

theorem subdivision_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => bridgeStep s (2^n-1)) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => bridgeStep_pos hs _⟩
  have d : Tendsto (fun n : ℕ => s / (2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  refine (d.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n => ?_)
  have z : 0 < (2:ℕ)^n := by positivity
  change s / (2:ℝ)^(n+1) = s / (2*(((((2:ℕ)^n-1):ℕ):ℝ)+1))
  rw [Nat.cast_sub z,Nat.cast_one,sub_add_cancel,Nat.cast_pow,Nat.cast_ofNat,pow_succ']

theorem remove_error {x b y : ℝ} {v : ℕ → ℝ} (e : Tendsto v atTop (𝓝 y))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x ≤ v n + b*ε) : x ≤ y := by
  have d : Tendsto (fun ε : ℝ => y + b*ε) (𝓝[>] 0) (𝓝 y) := by
    have k : Tendsto (fun ε : ℝ => y + b*ε) (𝓝[>] 0) (𝓝 (y + b*0)) :=
      (show Continuous (fun ε : ℝ => y + b*ε) by fun_prop).continuousWithinAt
    simpa only [mul_zero,add_zero] using k
  apply ge_of_tendsto d
  filter_upwards [self_mem_nhdsWithin] with ε hε using
    ge_of_tendsto (e.add_const _) (h ε hε)

variable {N M : ℕ} [NeZero N] [NeZero M] {a l c R : ℝ} {A B : Slice N M}
  {U : Profile (SpatialEdge N M)} {P : Slice N M → ℝ}
  (h : Subsolution (balls A R) a l c spatialPotential U)
  (ha : 0 < a) (hl : 0 < l) (hc : l < c) (small : 36*(a*c) ≤ 1) (hb : B ∈ balls A R)
include h ha hl hc small hb

theorem Subsolution.stopped_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      U c B ≤ stopped a (c-l) R (2^n-1) A B (U l) + (c-l)*ε := by
  have z := sub_pos.mpr hc
  have d := h.compare_mesh (balls_measurable A R) ha spatialPotential_continuous
    (fun X => (spatialPotential_range X).1) hc hε
  filter_upwards [(subdivision_limit z).eventually d] with n hd
  let m := (2:ℕ)^n-1
  have t : ((↑(m+m+1):ℝ)+1)*bridgeStep (c-l) m = c-l :=
    (clock_double _ _).trans (bridge_clock _ _)
  have v : a*(c-l) ≤ 1 := by linarith only [small,mul_pos ha hl]
  unfold stopped
  simp_rw [killed_steps ha z v]
  exact hd (m+m+1) t B hb

theorem Subsolution.kernel_upper (cp : Continuous P) (p : ∀ Y, 0 ≤ P Y)
    (b : ∀ Y ∈ balls A R, U l Y ≤ P Y) :
    U c B ≤ act (balls A R) (kernelLimit a (c-l) spatialPotential) P B := by
  have w : 36 * (a*(c-l)) ≤ 1 := by linarith only [small,mul_pos ha hl]
  have f := h.regular.at_time (s := l) ⟨le_rfl,hc.le⟩
  apply remove_error (b := c-l) (walk_integral ha (sub_pos.mpr hc) w B _ cp)
  intro ε hε
  filter_upwards [h.stopped_bound ha hl hc small hb hε] with n hn
  exact hn.trans (add_le_add (stopped_upper ha (sub_pos.mpr hc) w f cp p _ A B b) le_rfl)

theorem Subsolution.kernel_lower (cp : Continuous P) (p : ∀ Y, 0 ≤ P Y)
    (b : ∀ Y ∈ balls A R, U l Y ≤ -P Y) (r : 64*c ≤ R) (cost : exitCost a c R ≤ 1)
    (e : ∀ i, geodesic (A i) (B i) ≤ R/64) :
    (1 - exitCost a c R) ^ Fintype.card (SpatialEdge N M) *
      act (balls A (R/64)) (kernelLimit a (c-l) spatialPotential) P B ≤ -U c B := by
  have w : 36 * (a*(c-l)) ≤ 1 := by linarith only [small,mul_pos ha hl]
  have f := h.regular.at_time (s := l) ⟨le_rfl,hc.le⟩
  have j := walk_integral ha (sub_pos.mpr hc) w B (balls A (R/64)) cp
  have k := (j.const_mul ((1 - exitCost a c R) ^ Fintype.card (SpatialEdge N M))).neg
  suffices u : U c B ≤ -((1 - exitCost a c R) ^ Fintype.card (SpatialEdge N M) *
      act (balls A (R/64)) (kernelLimit a (c-l) spatialPotential) P B) by linarith
  apply remove_error (b := c-l) k
  intro ε hε
  filter_upwards [h.stopped_bound ha hl hc small hb hε] with n hn
  have y := stopped_lower ha (sub_pos.mpr hc) w f cp p (by linarith : c-l ≤ c)
    r cost (2^n-1) A B e b
  exact hn.trans (add_le_add (by linarith only [y]) le_rfl)

end Barrier

end KSVacuum.Physical.PW.Micro
