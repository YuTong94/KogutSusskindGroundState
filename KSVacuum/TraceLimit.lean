import KSVacuum.Commutator

/-!
# Passing to limits in the insertion inequality

One route uses pointwise convergence on the interpolation interval.
A second, weaker requirement is convergence of just the two sampled
traces and one commutator trace. It avoids differentiating a limit.
The finite matrices may grow in dimension.
-/

noncomputable section
open Filter Topology Real
namespace KSVacuum
open TracePower

structure HeatCutoffs where
  size : ℕ → ℕ
  A : (n : ℕ) → Mat (Fin (size n))
  D : (n : ℕ) → Mat (Fin (size n))
  symmetricA : ∀ n, (A n).IsHermitian
  symmetricD : ∀ n, (D n).IsHermitian
  nonzero : ∀ n, D n ≠ 0

namespace HeatCutoffs
variable (c : HeatCutoffs) {δ : ℝ} {l : ℕ}

theorem limit_convex {F : ℝ → ℝ}
    (hp : ∀ s ∈ Set.Icc 0 δ, 0 < F s)
    (h : ∀ s ∈ Set.Icc 0 δ,
      Tendsto (fun n => interlace (c.A n) (c.D n) δ l s) atTop (𝓝 (F s))) :
    ConvexOn ℝ (Set.Icc 0 δ) (fun s => log (F s)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Icc 0 δ) hx hy ha hb hab
  have e := (h _ hz).log (hp _ hz).ne'
  have f := ((h x hx).log (hp x hx).ne').const_smul a
  have g := ((h y hy).log (hp y hy).ne').const_smul b
  exact le_of_tendsto_of_tendsto e (f.add g) (Eventually.of_forall fun n =>
    (interlace_log_convex (c.symmetricA n) (c.symmetricD n) (c.nonzero n) δ l).2 hx hy ha hb hab)

def converges (l : ℕ) (t δ α M L L' : ℝ) : Prop :=
  Tendsto (fun n => sampled (c.A n) (c.D n ^ 2) δ l) atTop (𝓝 (exp L)) ∧
  Tendsto (fun n => sampled (c.A n) (c.D n) (δ/2) (2*l)) atTop (𝓝 (exp L')) ∧
  Tendsto (fun n => l * endpointTerm (c.A n) (c.D n) δ l) atTop
    (𝓝 (-(t*δ*α^2*M/8) * exp L))

theorem doubling {t α M L L' : ℝ} (h : c.converges l t δ α M L L') (hd : 0 < δ) :
    0 ≤ L - L' ∧ L - L' ≤ t * α^2 * δ^2 * M / 16 := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  have e := (h₀.log (exp_pos _).ne').sub (h₁.log (exp_pos _).ne')
  rw [log_exp, log_exp] at e
  have k (n : ℕ) := tangent_doubling (c.symmetricA n) (c.symmetricD n) (c.nonzero n) hd l
  refine ⟨ge_of_tendsto e (Eventually.of_forall (fun n => (k n).1)), ?_⟩
  have b := le_of_tendsto_of_tendsto (e.mul h₀) (h₂.const_mul (-(δ/2)))
    (Eventually.of_forall (fun n => (k n).2))
  apply le_of_mul_le_mul_right _ (exp_pos L)
  linarith only [b]

end HeatCutoffs

/-- Either heat-kernel data or a converging sequence of finite cutoffs
can discharge an insertion step. -/
inductive InsertionStep (t δ α M L L' : ℝ) : Prop
  | analytic (h : Interlaced t δ α M L L')
  | limit (c : HeatCutoffs) (l : ℕ) (count : t = l * δ)
      (h : c.converges l t δ α M L L')

theorem InsertionStep.doubling {t δ α M L L' : ℝ} (h : InsertionStep t δ α M L L') (hd : 0 < δ) :
    0 ≤ L - L' ∧ L - L' ≤ t * α^2 * δ^2 * M / 16 := by
  cases h with
  | analytic e => exact e.doubling hd
  | limit c l _ e => exact c.doubling e hd

end KSVacuum
