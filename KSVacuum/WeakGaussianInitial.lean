import KSVacuum.WeakGaussianUnfold

/-!
# Fixed-twist normalization with one common microscopic scalar
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar
variable {N M n k K m : ℕ} {hn : 0 < N} {r : Plan N M}
  {σ δ α x a : ℝ} {Ω : GroupQ}
  {F : Coordinates.Space hn (Fin (n*K)) → ℝ}

def densityRatio (hn : 0 < N) (r : Plan N M) (x σ a : ℝ) :=
  Mesh.amplitude hn r σ / (treeJacobian hn r x * mass (gaugeEnergy hn a))

theorem densityRatio_pos (hn : 0 < N) (r : Plan N M) (hx : 0 < x)
    (hs : 0 < σ) (ha : 0 < a) : 0 < densityRatio hn r x σ a :=
  div_pos (norm_pos hn r hs) (mul_pos (treeJacobian_pos hn r hx) (gaugeVolume_pos hn ha))

def microLog (hn : 0 < N) (r : Plan N M) (x σ a : ℝ) (l K : ℕ) :=
  (l:ℝ)*K*log (densityRatio hn r x σ a)

variable {hm : 1 < m}

theorem Matches.initial_power (h : Matches hn (Plan.manuscript m hm N).2 x σ a Ω F) (hx : 0 < x) (hs : 0 < σ)
    (ha : 0 < a) (t : 0 < n) (p : 0 < K) (e : δ = K*σ) (α : ℝ) :
    Weak.amplitude hn hm n δ α Ω =
      densityRatio hn (Plan.manuscript m hm N).2 x σ a ^ (n*K) * mass (insertPin hn (Plan.manuscript m hm N).2 p α δ x F) := by
  rw [planes hn Ω hm t p hs e,h.integral hx,densityRatio,div_pow,mul_pow]
  have q := treeJacobian_pos hn (Plan.manuscript m hm N).2 hx
  have u := gaugeVolume_pos hn ha
  field_simp

theorem Matches.initial (h : Matches hn (Plan.manuscript m hm N).2 x σ a Ω F) (hx : 0 < x) (hs : 0 < σ)
    (ha : 0 < a) (t : 0 < n) (p : 0 < K) (e : δ = K*σ) (α : ℝ)
    {l : ℕ} (c : n = k*l) :
    Weak.amplitude hn hm n δ α Ω =
      exp (k*microLog hn (Plan.manuscript m hm N).2 x σ a l K) * mass (insertPin hn (Plan.manuscript m hm N).2 p α δ x F) := by
  rw [h.initial_power hx hs ha t p e]
  have b : exp (k*microLog hn (Plan.manuscript m hm N).2 x σ a l K) = densityRatio hn (Plan.manuscript m hm N).2 x σ a ^ (n*K) := by
    rw [microLog,← mul_assoc,← mul_assoc,← Nat.cast_mul,← c,← Nat.cast_mul,
      Real.exp_natCast_mul,Real.exp_log (densityRatio_pos hn (Plan.manuscript m hm N).2 hx hs ha)]
  rw [b]

end KSVacuum.Weak.Gaussian
