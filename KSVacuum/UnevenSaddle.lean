import KSVacuum.ConstrainedMinimum

/-!
# Appendix B on arbitrary periodic length patterns, all time frequencies

The scalar gauge equation here uses the exact M. The proof covers the
entire saddle system and characterizes the same unpenalized minimum.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

def UniformMinimum (g f : AxisMap k) (N m : ℕ) [NeZero N] [NeZero m]
    (c τ B : ℝ) : Prop :=
  let D := timePhase τ
  let t := cos τ
  let J := saddle g f D c t N m
  let E := A k D c t N
  Function.Bijective J ∧
  (∀ v : System N m, ∀ X : ℝ, 0 ≤ X → dual k D c t X (J v).1 →
    W k D c t v.1 + ‖v.2.1‖ + ‖v.2.2‖ ≤ inverseBound B * (X + ‖(J v).2.1‖ + ‖(J v).2.2‖)) ∧
  ∃ P : Fields m →ₗ[ℂ] Fields N,
    (∀ b, L g f N m (P b) = b) ∧
    (∀ b, W k D c t (P b) ≤ inverseBound B * ‖b‖) ∧
    (∀ v, E (P (G 1 D m v)) = 0) ∧
    ∀ b Z, L g f N m Z = b →
      ‖E (P b)‖^2 ≤ ‖E Z‖^2 ∧
        (‖E Z‖^2 = ‖E (P b)‖^2 ↔
          ∃ v : Nodes N, M g f N m v = 0 ∧ Z = P b + G k D N v)

include h p' in
theorem uniform_minimum {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (hc : c ∈ Set.Icc c₀ c₁) (τ : ℝ) :
    UniformMinimum g f N m c τ (3/c₀+c₁) := by
  have a := compact_parameters h₀ hc τ
  refine ⟨saddle_bijective h p' a,?_,minimizer h p' a,feasible h p' a,minimizer_bound h p' a,
    minimum_gradient h p' a,minimizes h p' a⟩
  rintro ⟨Y,l,u⟩ X hx r
  exact estimate h p' a (Y := Y) (l := l) (u := u) hx r

theorem patterns {b n : ℕ} (s r : Pattern n) (hb : 0 < b)
    (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (hr : ∀ i : ℤ, r.p (i+b*m) = r.p i + N)
    {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (hc : c ∈ Set.Icc c₀ c₁) (τ : ℝ) :
    UniformMinimum (s.axis hb) (r.axis hb) N m c τ (3/c₀+c₁) :=
  uniform_minimum (s.regular hb hs) (r.regular hb hr) h₀ hc τ

theorem manuscript {b : ℕ} (s : Grid N (b*m)) (hb : 0 < b) (hn : 100 ≤ s.pitch)
    {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (hc : c ∈ Set.Icc c₀ c₁) (τ : ℝ) :
    let r := (Pattern.actual s hn).axis hb
    UniformMinimum r r N m c τ (3/c₀+c₁) := by
  have q : ∀ i : ℤ, (Pattern.actual s hn).p (i+b*m) = (Pattern.actual s hn).p i + N :=
    fun i => by simpa only [Pattern.actual,Nat.cast_mul] using s.knot_period i
  exact patterns _ _ hb q q h₀ hc τ

end KSVacuum.Uneven.Slab
