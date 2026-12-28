import KSVacuum.LayerNorm

/-!
# A relative lower bound for each twist

Combine the actual dimension, the two contributions to the action,
the mesh count, and the scaling inequality. The assumption on the
quadratic action splits into the Maxwell bound and the pin bound.
-/

noncomputable section
open scoped Quaternion
open MeasureTheory Real
namespace KSVacuum.Weak
open Coordinates Oscillator Hodge

variable {x b c : ℝ} {m N L n : ℕ} {hm : 1 < m} {q : Threshold}

def dimensionCap (q : Threshold) (m : ℕ) (c : ℝ) := 6*(2*(q.T+1)*m^3/c)

theorem dimension_bound (g : GridAt m hm N x b L) (hl : 0 < L) (hx : 0 < x) (hc : 0 < c)
    (hd : 32*(c*b/x) ≤ 1) (hn : n ≤ 2*q.periods (c*b/x)) :
    (Module.finrank ℝ (Coordinates.Space hl (Fin n)):ℝ) ≤ dimensionCap q m c * R x^6 := by
  rw [dimension,Fintype.card_fin, dimensionCap,mul_assoc]
  rw [Nat.cast_mul (6:ℕ), Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (g.vertex_bound q hx hc hd hn) (by norm_num)

def TailReady (q : Threshold) (m : ℕ) (c C B x : ℝ) : Prop :=
  ∀ (d : ℕ) (V : ℝ), 0 ≤ V → (d:ℝ) ≤ dimensionCap q m c * R x^6 →
    V ≤ (120*(m:ℝ)^6*C)*R x^14*x → 2 * (B + d * log 2) * V ≤ (x^ρ)^2

theorem ready (q : Threshold) (m : ℕ) (hc : 0 < c) (C : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    small (TailReady q m c C B) := by
  have ht := zero_lt_one.trans_le q.pos
  exact tail_threshold hB (show 0 ≤ dimensionCap q m c by unfold dimensionCap; positivity) 14

theorem width {C : ℝ} (g : GridAt m hm N x b L) (hx : 0 < x) (hr : 1 ≤ R x)
    (hC : 0 < C) :
    60 * (L:ℝ)^6 * (C*x + C*R x^2*x) ≤ (120*(m:ℝ)^6*C)*R x^14*x := by
  have e : C*x ≤ C*R x^2*x := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hC.le (one_le_pow₀ hr)) hx.le
  calc
    _ ≤ 60*((m:ℝ)*R x^2)^6 * (C*R x^2*x + C*R x^2*x) := by
      have := g.count
      gcongr
    _ = _ := by ring

theorem extension {M : ℕ} (g : GridAt m hm N x b L) (hl : 0 < L)
    (hx : 0 < x) (hr : 1 ≤ R x) (hc : 0 < c) (hd : 32*(c*b/x) ≤ 1)
    (hn : n ≤ 2*q.periods (c*b/x)) (r : Plan L M)
    (τ : Fin n → Fin n) (O : Fin n → ℍ →ₗᵢ[ℝ] ℍ)
    {Q : Coordinates.Space hl (Fin n) → ℝ} (h : Continuous Q)
    (hh : ∀ z, Q ((2:ℝ)⁻¹ • z) = Q z / 4)
    {C B : ℝ} (hC : 0 < C) (ht : TailReady q m c C B x)
    (hf : ∀ z, (∑ j, (layers hl τ O).fieldCost z j) ≤ C*x * Q z)
    (hp : ∀ z, (∑ j, pinMass r (spatial hl z j)) ≤ C*R x^2*x * Q z) :
    (1-exp (-B)) * (∫ z, density Q z) ≤ ∫ z in Metric.ball 0 (x^ρ), density Q z := by
  have he := (layers hl τ O).quadratic r hl h hh (by positivity : 0 < C*x)
    (by positivity : 0 < C*R x^2*x) hf hp
  exact he.relative (by positivity) (ht _ _ he.pos.le
    (dimension_bound g hl hx hc hd hn) (width g hx hr hC))

end KSVacuum.Weak
