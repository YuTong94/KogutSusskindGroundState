import KSVacuum.MehlerReturn
import KSVacuum.ChainIntegral

/-!
# Fubini for nonnegative Mehler chains with Lebesgue reference
-/

noncomputable section
open MeasureTheory Real Finset Filter
namespace KSVacuum.Oscillator.Mehler
variable {s t c u : ℝ}
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {δ : ℝ}

theorem uncons {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    {n : ℕ} {F : (Fin (n+1) → E) → ℝ} (h : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hi : ∀ x, Integrable fun z : Fin n → E => F (Fin.cons x z))
    (hj : Integrable fun x => ∫ z : Fin n → E, F (Fin.cons x z)) :
    Integrable F ∧ (∫ z, F z) = ∫ x, ∫ z : Fin n → E, F (Fin.cons x z) := by
  have a := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure E)) 0).symm
  let g : E × (Fin n → E) → ℝ := fun z => F (Fin.cons z.1 z.2)
  have b : F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) 0).symm = g := by
    ext z
    simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero,Fin.zero_succAbove,cast_eq,g]
  have hgm : Measurable g := b ▸ (h.comp a.measurable)
  have k : Integrable g (volume.prod volume) := by
    rw [integrable_prod_iff hgm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hi,?_⟩
    simp only [g,norm_of_nonneg (hp _)]
    exact hj
  have k' := (a.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := F))
  rw [b] at k'
  refine ⟨k'.mp k,?_⟩
  rw [volume_pi,← a.integral_comp' F]
  exact ((congrArg (fun f => ∫ x, f x ∂volume.prod volume) b).trans (integral_prod g k))

variable {n : ℕ}

def chain (w : ι → ℝ) (δ : ℝ) (x y : ι → ℝ) : {n : ℕ} → (Fin n → ι → ℝ) → ℝ
  | 0, _ => productKernel w δ δ x y
  | _+1, z => productKernel w δ δ x (z 0) * chain w δ (z 0) y (Fin.tail z)

theorem chain_cons (x y z : ι → ℝ) (v : Fin n → ι → ℝ) :
    chain w δ x y (Fin.cons z v) = productKernel w δ δ x z * chain w δ z y v := by
  simp only [chain,Fin.cons_zero,Fin.tail_cons]

theorem chain_pos (hw : ∀ i, 0 < w i) (hd : 0 < δ) (x y : ι → ℝ) (v : Fin n → ι → ℝ) :
    0 < chain w δ x y v := by
  induction n generalizing x with
  | zero => exact positive hw hd hd x y
  | succ n ih => exact mul_pos (positive hw hd hd _ _) (ih _ _)

theorem chain_meas {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → ι → ℝ}
    {v : Ω → Fin n → ι → ℝ} (hx : Measurable x) (hy : Measurable y) (hv : Measurable v) :
    Measurable fun z => chain w δ (x z) (y z) (v z) := by
  induction n generalizing x with
  | zero => exact measurable hx hy w δ δ
  | succ n ih =>
    have a := (measurable_pi_apply 0).comp hv
    have b : Measurable fun z => Fin.tail (v z) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hv
    exact (measurable hx a w δ δ).mul (ih a b)

end KSVacuum.Oscillator.Mehler
