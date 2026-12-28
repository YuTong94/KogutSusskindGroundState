import KSVacuum.TraceSqueeze

/-!
# Convergence to the continuously pinned partition function

This works along any vanishing positive mesh with a whole number of
insertion periods. No path-continuity or product formula hypothesis
is used.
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

include h hd0 in
theorem trotter {l : ℕ → ℕ} (ht : 0 < t) (hl : ∀ n, t = l n * d n) :
    Tendsto (fun n => p.bare.inserted (d n) p.u (l n)) atTop (𝓝 (p.spectrum.Z t)) := by
  apply short_interval_squeeze (c := p.shift) ht
  intro τ hp hq
  obtain ⟨k,b,lim,rem,ev⟩ := split_segment h hd0 hl hp hq
  let u (n : ℕ) := (k n:ℝ)*d n
  have hu (n : ℕ) : 0 < u n := hp.trans_le (b n)
  let r (n : ℕ) := l n - k n
  let a (n : ℕ) := (p.heatExpansion (hu n) 0).test (p.approxOp (h n) (r n))
  have e : Tendsto a atTop (𝓝 (p.spectrum.Z t)) := by
    have q := p.mixed_trace_limit (l := r) h hd0 hu hp lim b rem
    rwa [add_sub_cancel] at q
  refine ⟨fun n => exp (-u n*p.shift)*a n,fun n => exp (u n*p.shift)*a n,
    (lim.neg.mul_const _).rexp.mul e,(lim.mul_const _).rexp.mul e,?_⟩
  filter_upwards [ev] with n c
  have g := p.test_segment (hu n) (h n) (k := k n) (l := r n) rfl (Nat.sub_pos_of_lt c)
  rw [show k n + r n = l n from Nat.add_sub_of_le c.le] at g
  refine ⟨g.1,?_⟩
  rw [← inv_mul_le_iff₀ (exp_pos _),← exp_neg,← neg_mul]
  exact g.2

include h hd0 in
theorem log_trotter {l : ℕ → ℕ} (ht : 0 < t) (hl : ∀ n, t = l n * d n) :
    Tendsto (fun n => log (p.bare.inserted (d n) p.u (l n))) atTop
      (𝓝 (p.spectrum.logZ t)) := (p.trotter h hd0 ht hl).log (p.spectrum.Z_pos ht).ne'

theorem dyadic_limit (l : ℕ) (hl : 0 < l) (hd : 0 < δ) :
    Tendsto (fun n => log (p.bare.inserted (Dyadic.mesh δ n) p.u (2^n*l))) atTop
      (𝓝 (p.spectrum.logZ (l*δ))) := by
  have e : Tendsto (Dyadic.mesh δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  apply p.log_trotter (l := fun n => 2^n*l) (Dyadic.mesh_pos hd) e (by positivity)
  intro n
  simp only [Dyadic.mesh,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

end Problem
end KSVacuum.Physical
