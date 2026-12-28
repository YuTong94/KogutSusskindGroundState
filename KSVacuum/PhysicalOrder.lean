import KSVacuum.PinHeatOrder

/-!
# Implicit heat comparison across different couplings at the same physical time
-/

noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

set_option maxRecDepth 8000

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem

variable {q : Problem N m} {s d : ℝ} {f g v₁ v₂ : RealSpace N}

def PhysicalOrder (q : Problem N m) (d : ℝ) : Prop :=
  ∀ (z : p.State) (w : q.State), Nonnegative z → Nonnegative w →
    ∃ (a : q.State) (b : p.State), a.val = z.val ∧ b.val = w.val ∧
      (pair p.hm p.x p.u b z).re / p.x ≤
        (pair q.hm q.x q.u a w).re / q.x + d * (⟪a.val,w.val⟫_ℂ).re

theorem physical_step (h : p.PhysicalOrder q d) (hs : 0 < s)
    (e : p.Step (s/p.x) 0 f v₁) (k : q.Step (s/q.x) (q.x*d) g v₂) :
    ⟪f,v₂⟫_ℝ ≤ ⟪v₁,g⟫_ℝ := by
  obtain ⟨u,z,a,b⟩ := e
  obtain ⟨v,w,l,r⟩ := k
  obtain ⟨y,x,hy,hx,t⟩ := h z w (p.included_positive u a) (q.included_positive v l)
  have g₁ := b x
  have g₂ := r y
  rw [hy,← l,← a,real_pair,Complex.ofReal_re] at t
  rw [hx,← l,← a,real_pair,real_pair,Complex.ofReal_re,Complex.ofReal_re,
    real_inner_comm v₁ v₂,real_inner_comm f v₂] at g₁
  rw [hy,← a,← l,real_pair,real_pair,Complex.ofReal_re,Complex.ofReal_re] at g₂
  have hq := q.hx.ne'
  rw [show s/q.x*(q.x*d) = s*d by field_simp] at g₂
  simp only [mul_zero,add_zero,one_mul,div_mul_eq_mul_div] at g₁ g₂
  rw [mul_div_assoc] at g₁ g₂
  linarith only [g₁,g₂,mul_le_mul_of_nonneg_left t hs.le]

theorem physical_iterate (h : p.PhysicalOrder q d) (hs : 0 < s) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (n : ℕ) :
    ⟪f,(q.advance (div_pos hs q.hx) (mul_nonneg q.hx.le hd))^[n] g⟫_ℝ ≤
      ⟪(p.advance (div_pos hs p.hx) le_rfl)^[n] f,g⟫_ℝ := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (q.advance _ _),Function.iterate_succ_apply (p.advance _ _)]
    exact (p.physical_step h hs (p.next_step _ _ hf)
      (q.next_step _ _ (q.iterate_pos _ _ hg n))).trans (ih (p.next_step _ _ hf).1)

def physicalHeat (ht : 0 < t) := p.heatExpansion (div_pos ht p.hx) 0

theorem physical_compare (h : p.PhysicalOrder q d) (ht : 0 < t) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    exp (-t*d) * ⟪(q.physicalHeat ht).op g,f⟫_ℝ ≤ ⟪(p.physicalHeat ht).op g,f⟫_ℝ := by
  have hx := q.hx.ne'
  have e : -t*d = t/q.x * -(q.x*d) := by field_simp
  unfold physicalHeat
  rw [e,← q.unshift (div_pos ht q.hx), (p.heatExpansion _ 0).symmetric g f,real_inner_comm _ g]
  have a := p.euler_tendsto (div_pos ht p.hx) (le_refl 0) f g
  rw [neg_zero] at a
  refine le_of_tendsto_of_tendsto
    (q.euler_tendsto (div_pos ht q.hx) (mul_nonneg q.hx.le hd) g f) a ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [q.euler_test (div_pos ht q.hx) (mul_nonneg q.hx.le hd) hg f n hn,
    p.euler_test (div_pos ht p.hx) le_rfl hf g n hn,real_inner_comm f]
  convert p.physical_iterate h (show 0 < t/n by positivity) hd hf hg n using 1 <;> congr 3 <;> ring

end Problem

end KSVacuum.Physical
