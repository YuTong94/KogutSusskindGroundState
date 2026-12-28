import KSVacuum.EnergyChange

/-!
# Differentiating a simple eigenvalue on a closed interval

A two-point identity for the mixed matrix element gives the
Hellmann–Feynman formula. Continuity of the ground line follows from
the separation bound. No derivative of an eigenvector is needed.
-/

noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace KSVacuum.Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H R : ℝ → E →L[ℂ] E} {D : E →L[ℂ] E} {a : ℝ → ℝ} {v : ℝ → E}
  {S : Set ℝ} {t L g : ℝ}

def centered (H : ℝ → E →L[ℂ] E) (a : ℝ → ℝ) := fun y => center (H y) (a y)

theorem line_continuous (f : ∀ y ∈ S, IsGround (H y) (a y) g (v y))
    (h : Separated (centered H a) (line ∘ v) R S L)
    (ht : t ∈ S) (hd : ContinuousWithinAt H S t) :
    ContinuousWithinAt (line ∘ v) S t := by
  have ha := energy_continuous f ht hd
  exact (h.continuous ht (hd.sub (ha.smul continuousWithinAt_const))).1

local instance : ContinuousEval (E →L[ℂ] E) E E := ⟨continuous_fst.clm_apply continuous_snd⟩

theorem energy_derivative (f : ∀ y ∈ S, IsGround (H y) (a y) g (v y))
    (h : Separated (centered H a) (line ∘ v) R S L)
    (ht : t ∈ S) (hd : HasDerivWithinAt H D S t) :
    HasDerivWithinAt a (entry (v t) D (v t)) S t := by
  let l := 𝓝[S \ {t}] t
  let w (y : ℝ) := line (v y) (v t)
  let b (y : ℝ) := (⟪v t,w y⟫_ℂ).re
  have hp := line_continuous f h ht hd.continuousWithinAt
  have hw : Tendsto w l (𝓝 (v t)) := by
    have k := (hp.mono (show S \ {t} ⊆ S from sdiff_subset)).tendsto.eval
      (tendsto_const_nhds (x := v t))
    rw [Function.comp_apply,(f t ht).fixes] at k
    exact k
  have hb : Tendsto b l (𝓝 1) := by
    have k := ((tendsto_const_nhds (x := v t)).inner (𝕜 := ℂ) hw).re
    rw [inner_self_eq_norm_sq_to_K,(f t ht).unit] at k
    simpa only [one_pow,map_one,RCLike.ofReal_one,RCLike.one_re] using! k
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd ⊢
  have k : Tendsto (fun y => entry (v t) (slope H t y) (w y)) l
      (𝓝 (entry (v t) D (v t))) :=
    ((tendsto_const_nhds (x := v t)).inner (𝕜 := ℂ) (hd.eval hw)).re
  have q := k.div hb one_ne_zero
  rw [div_one] at q
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin,hb.eventually_ne one_ne_zero] with y hy he
  rw [Pi.div_apply,div_eq_iff he,slope_def_module,entry_scale,
    show entry (v t) (H y-H t) (w y) = (a y-a t)*b y from (f t ht).mixed_change (f y hy.1),
    slope_def_field,div_eq_inv_mul,mul_assoc]

end KSVacuum.Adiabatic
