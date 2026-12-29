import KSVacuum.LocalJetCycle

/-!
# Uniform derivative estimates at every intermediate variance order
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {U : Fields I} {t : ℕ} (geo : G.Growth V s) (hV : 0 ≤ V)
  (p : 0 < α)

namespace Through
variable (h : Through G α (n+2) t B x U)
include geo hV p h

theorem advance : Through G (α/4) n (t+1) (cycleBill V α B s n) x U := by
  have b := h.pos
  have c := price_nonneg hV p s
  have v : 0 ≤ pairBill V α B s n := by unfold pairBill; positivity
  have w : B ≤ cycleBill V α B s n := le_add_of_nonneg_right (by positivity)
  refine ⟨b.trans w,?_⟩
  intro u e r l
  rcases Nat.eq_or_lt_of_le e with a|a
  · subst u
    have m := (h.previous t le_rfl r (by omega)).trace geo hV p
    have d := m.sub (h.pairs geo hV p l)
    have y : |(2*((t:ℝ)+1))⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity),inv_le_one₀ (by positivity)]
      linarith [(Nat.cast_nonneg (α := ℝ) t)]
    rw [coeff]
    simp only [div_eq_inv_mul]
    exact (d.scale _).weaken (le_of_eq (by ring)) le_rfl
      ((mul_le_of_le_one_left d.pos y).trans (le_add_of_nonneg_left b))
  exact (h.previous u (by omega) r l).weaken (by linarith) (by omega) w

end Through

def heatBill (V α B : ℝ) (s n : ℕ) :=
  let B₁ := cycleBill V α B s (n+4)
  let B₂ := cycleBill V (α/4) B₁ s (n+2)
  cycleBill V (α/4/4) B₂ s n

include geo hV p in
theorem heat_derivatives (b : 0 ≤ B)
    (h : ∀ i ≤ 3, Spatial G α (n+6) B x (U i)) :
    Through G (α/4/4/4) n 3 (heatBill V α B s n) x U := by
  have a : Through G α (n+6) 0 B x U := by
    refine ⟨b,?_⟩
    intro u e r l
    rw [Nat.eq_zero_of_le_zero e,initial]
    exact h r (by omega)
  have c := a.advance geo hV p
  have d := c.advance geo hV (by positivity)
  exact d.advance geo hV (by positivity)

end KSVacuum.Hessian.Coordinates
