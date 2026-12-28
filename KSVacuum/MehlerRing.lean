import KSVacuum.MehlerFubini

/-!
# The exact L-fold Gaussian integral with a twisted seam
-/

noncomputable section
open MeasureTheory Real Finset Filter
namespace KSVacuum.Oscillator.Mehler
variable {s t c u : ℝ}
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {δ : ℝ}

theorem chain_integral (hw : ∀ i, 0 < w i) (hd : 0 < δ) (x y : ι → ℝ) (n : ℕ) :
    Integrable (fun z : Fin n → ι → ℝ => chain w δ x y z) ∧
      (∫ z : Fin n → ι → ℝ, chain w δ x y z) = productKernel w δ ((n+1)*δ) x y := by
  induction n generalizing x with
  | zero =>
    have h : (volume : Measure (Fin 0 → ι → ℝ)) Set.univ = 1 := by
      rw [volume_pi,Measure.pi_univ]
      simp
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → ι → ℝ)) := ⟨h⟩
    simp only [chain,integral_const,probReal_univ,one_smul,Nat.cast_zero,zero_add,one_mul,
      and_true]
    exact integrable_const _
  | succ n ih =>
    have hp : 0 < ((n:ℝ)+1)*δ := by positivity
    have k := convolution hw hd hd hp x y
    have j : Integrable (fun z => productKernel w δ δ x z *
        productKernel w δ ((n+1)*δ) z y) := by
      by_contra h
      rw [integral_undef h] at k
      exact (positive hw hd (add_pos hd hp) _ _).ne k
    have v (z : ι → ℝ) :
        (∫ r : Fin n → ι → ℝ, chain w δ x y (Fin.cons z r)) =
          productKernel w δ δ x z * productKernel w δ ((n+1)*δ) z y := by
      simp only [chain_cons,integral_const_mul,(ih z).2]
    have e := uncons (F := fun z : Fin (n+1) → ι → ℝ => chain w δ x y z)
      (chain_meas measurable_const measurable_const measurable_id')
      (fun z => (chain_pos hw hd x y z).le)
      (fun z => by simp only [chain_cons]; exact (ih z).1.const_mul _)
      (by simp only [v]; exact j)
    refine ⟨e.1, e.2.trans ?_⟩
    simp only [v,k,Nat.cast_succ]
    rw [show δ + ((n:ℝ)+1)*δ = (n+1+1)*δ by ring]

def loop (w : ι → ℝ) (δ : ℝ) (O : (ι → ℝ) → ι → ℝ) {n : ℕ}
    (z : Fin (n+1) → ι → ℝ) := chain w δ (z 0) (O (z 0)) (Fin.tail z)

def ring (w : ι → ℝ) (δ : ℝ) (O : (ι → ℝ) → ι → ℝ) (n : ℕ) :=
  ∫ z : Fin (n.pred+1) → ι → ℝ, loop w δ O z

theorem integrate (hw : ∀ i, 0 < w i) (hd : 0 < δ)
    {O : (ι → ℝ) → ι → ℝ} (h : Preserves w O) (hm : Measurable O)
    {n : ℕ} (hn : 0 < n) :
    ring w δ O n = twisted w δ (n*δ) O := by
  cases n with
  | zero => omega
  | succ n =>
    have a : Measurable fun z : Fin (n+1) → ι → ℝ => loop w δ O z :=
      chain_meas (measurable_pi_apply 0) (hm.comp (measurable_pi_apply 0))
        (Measurable.of_eval fun i => measurable_pi_apply i.succ)
    have q (x : ι → ℝ) (z : Fin n → ι → ℝ) :
        loop w δ O (Fin.cons x z) = chain w δ x (O x) z := by
      simp only [loop,Fin.cons_zero,Fin.tail_cons]
    have k x := chain_integral hw hd x (O x) n
    have u (x : ι → ℝ) := (k x).2
    have e := uncons a (fun z => (chain_pos hw hd _ _ _).le)
      (fun x => by simp only [q]; exact (k x).1)
      (by simp only [q,u]; exact twisted_int hw hd (by positivity) h hm)
    simp only [q,u] at e
    rw [ring,Nat.pred_succ,Nat.cast_succ]
    exact e.2

end KSVacuum.Oscillator.Mehler
