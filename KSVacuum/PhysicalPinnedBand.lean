import KSVacuum.PhysicalPinnedKinetic

/-!
# Restriction of the electric form to invariant polynomial bands

When one argument belongs to the band, the discarded part of the other
argument pairs to zero in both the electric form and the Haar inner product.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space includeState)
open Poly
attribute [local instance] KSVacuum.Physical.complete
variable {N : ℕ} [NeZero N]

private theorem inner_part {n : ℕ} (v : Space N) (a : band (NeZero.pos N) .physical n) :
    ⟪v.val,a.val⟫_ℂ = ⟪part n v,a⟫_ℂ := by
  have e := Submodule.starProjection_inner_eq_zero (K := Poly.space N n)
    v.val a.val a.property.1
  rw [inner_sub_left] at e
  exact sub_eq_zero.mp e

private theorem electric_part {n : ℕ} (f : Domain N) (a : band (NeZero.pos N) .physical n) :
    electric f (embed (NeZero.pos N) .physical n a) =
      electric (embed (NeZero.pos N) .physical n (part n (includeState f)))
        (embed (NeZero.pos N) .physical n a) := by
  have r : f.val - proj N n f.val ∈ (Poly.space N n)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have e := split_orthogonal (n := n) (v := embed (NeZero.pos N) .physical n a)
    (w := f - embed (NeZero.pos N) .physical n (part n (includeState f))) a.property.1 r
  rw [electric_sub] at e
  exact sub_eq_zero.mp e

/-- Projecting a form-domain equation gives the kinetic equation in every band. -/
theorem FormAction.band_action {v k : Space N} (h : FormAction v k) : BandAction v k := by
  obtain ⟨f,rfl,t⟩ := h
  intro n
  refine ext_inner_right ℂ fun a => ?_
  rw [kinetic_symmetric,kinetic_pair,← electric_part,← electric_flip,t,inner_conj_symm]
  exact inner_part k a

/-- The kinetic image of a finite spin vector represents its electric form
against every physical test in the form domain. -/
theorem finite_action {n : ℕ} (a : band (NeZero.pos N) .physical n) :
    FormAction (includeState (embed (NeZero.pos N) .physical n a))
      (includeState (embed (NeZero.pos N) .physical n
        (kinetic (embed (NeZero.pos N) .physical n) a))) := by
  refine ⟨embed (NeZero.pos N) .physical n a,rfl,fun f => ?_⟩
  rw [electric_part,← kinetic_pair]
  exact (inner_part (includeState f) (kinetic (embed (NeZero.pos N) .physical n) a)).symm

theorem BandAction.form_section {v k : Space N} (h : BandAction v k) (n : ℕ) :
    FormAction (sectionAt n v) (sectionAt n k) := by
  rw [sectionAt,sectionAt,← h n]
  exact finite_action (part n v)

end KSVacuum.Physical.FixedBox.Casimir
