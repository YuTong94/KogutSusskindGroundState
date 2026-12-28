import KSVacuum.WeakResolvent

/-!
# Comparing two implicit heat evolutions on the positive cone
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

variable {q : Problem N m} {f g v₁ v₂ : RealSpace N} {c d : ℝ}

/-- Order of the bilinear forms on pairs of nonnegative waves. The
witnesses express compatibility of the domains without transporting
subtypes through a dependent equality of sectors. -/
def FormOrder (q : Problem N m) (c d : ℝ) : Prop :=
  ∀ (z : p.State) (w : q.State), Nonnegative z → Nonnegative w →
    ∃ (a : q.State) (b : p.State), a.val = z.val ∧ b.val = w.val ∧
      (pair p.hm p.x p.u b z).re + c * (⟪b.val,z.val⟫_ℂ).re ≤
        (pair q.hm q.x q.u a w).re + d * (⟪a.val,w.val⟫_ℂ).re

theorem included_positive {z : p.State} (hf : 0 ≤ f) (e : includeReal N f = z.val) :
    Nonnegative z := by
  unfold Nonnegative
  rw [← e]
  filter_upwards [real_value f,(Lp.coeFn_nonneg f).mpr hf] with U a b
  rw [a,Complex.norm_real,Real.norm_of_nonneg b]

theorem step_order (h : p.FormOrder q c d) (hs : 0 < s)
    (e : p.Step s c f v₁) (k : q.Step s d g v₂) :
    ⟪f,v₂⟫_ℝ ≤ ⟪v₁,g⟫_ℝ := by
  obtain ⟨u,z,a,b⟩ := e
  obtain ⟨v,w,l,r⟩ := k
  obtain ⟨y,x,hy,hx,t⟩ := h z w (p.included_positive u a) (q.included_positive v l)
  have g₁ := b x
  have g₂ := r y
  rw [hx,hy,← l,← a,real_pair,real_pair,Complex.ofReal_re,Complex.ofReal_re,
    real_inner_comm v₁ v₂] at t
  rw [hx,← l,← a,real_pair,real_pair,Complex.ofReal_re,Complex.ofReal_re,
    real_inner_comm v₁ v₂,real_inner_comm f v₂] at g₁
  rw [hy,← a,← l,real_pair,real_pair,Complex.ofReal_re,Complex.ofReal_re] at g₂
  linarith only [g₁,g₂,mul_le_mul_of_nonneg_left t hs.le]

open scoped Classical

def advance (hs : 0 < s) (hc : 0 ≤ c) (f : RealSpace N) :=
  if h : 0 ≤ f then (p.step_exists hs hc h).choose else 0

theorem next_step (hs : 0 < s) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    p.Step s c f (p.advance hs hc f) := by
  rw [advance,dite_eq_left hf]
  exact (p.step_exists hs hc hf).choose_spec

theorem iterate_pos (hs : 0 < s) (hc : 0 ≤ c) (hf : 0 ≤ f) (n : ℕ) :
    0 ≤ (p.advance hs hc)^[n] f := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (p.next_step hs hc ih).1

theorem iterate_order (h : p.FormOrder q c d) (hs : 0 < s) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (n : ℕ) :
    ⟪f,(q.advance hs hd)^[n] g⟫_ℝ ≤ ⟪(p.advance hs hc)^[n] f,g⟫_ℝ := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (q.advance hs hd),Function.iterate_succ_apply (p.advance hs hc)]
    exact (p.step_order h hs (p.next_step hs hc hf)
      (q.next_step hs hd (q.iterate_pos hs hd hg n))).trans (ih (p.next_step hs hc hf).1)

end Problem
end KSVacuum.Physical
