import KSVacuum.PhysicalPinnedKinetic

/-!
# The physical electric operator tested against all product spin modes
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Space)
open Poly Tensor
open PW.Micro.Evolution (coeff)
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N n : ℕ} {hn : 0 < N}

private theorem kinetic_diag {j : Sector} (v : band hn j n) :
    ⟪kinetic (embed hn j n) v,v⟫_ℂ = (casimir (embed hn j n v) : ℂ) := by
  rw [kinetic_symmetric,kinetic_form]

private theorem gauge_kinetic (g : Gauge N) (v : band hn .full n) :
    kinetic (embed hn .full n) (Poly.action g v) =
      Poly.action g (kinetic (embed hn .full n) v) := by
  apply intertwine_forms
  · intro w
    rw [kinetic_diag,kinetic_diag]
    exact congrArg Complex.ofReal (gauge_electric hn g (embed hn .full n w))
  · intro w
    let z := kinetic (embed hn .full n) (Poly.action g w)
    refine ⟨Poly.action g⁻¹ z,Subtype.ext ?_⟩
    change z.val = pull hn g (pull hn g⁻¹ z.val)
    rw [← pull_mul,inv_mul_cancel,pull_one]

private theorem fixed_kinetic (v : band hn .physical n) :
    (kinetic (embed hn .full n) (liftBand hn n v)).val ∈ invariant hn := by
  intro g
  have e : Poly.action g (liftBand hn n v) = liftBand hn n v := Subtype.ext (v.property.2.2 g)
  have a := gauge_kinetic g (liftBand hn n v)
  rw [e] at a
  exact congrArg Subtype.val a.symm

/-- The unrestricted kinetic compression restricts to the physical one. -/
theorem lift_kinetic (v : band hn .physical n) :
    kinetic (embed hn .full n) (liftBand hn n v) =
      liftBand hn n (kinetic (embed hn .physical n) v) := by
  apply intertwine_forms
  · intro w
    rw [kinetic_diag,kinetic_diag]
    rfl
  · intro w
    let z := kinetic (embed hn .full n) (liftBand hn n w)
    exact ⟨⟨z.val,z.property.1,z.property.2,fixed_kinetic w⟩,rfl⟩

variable [NeZero N]

theorem mode_part (v : Space N) (i : Multi N n) :
    ⟪state (NeZero.pos N) i,liftBand (NeZero.pos N) n (part n v)⟫_ℂ = coeff i v.val := by
  have k : v.val - proj N n v.val ∈ (space N n)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have h := (Submodule.mem_orthogonal _ _).mp k _ (state (NeZero.pos N) i).property.1
  rw [inner_sub_right,sub_eq_zero] at h
  exact h.symm

theorem mode_kinetic (v : Space N) (i : Multi N n) :
    ⟪state (NeZero.pos N) i,liftBand (NeZero.pos N) n
      (kinetic (embed (NeZero.pos N) .physical n) (part n v))⟫_ℂ =
        (PW.energy i : ℂ) * coeff i v.val := by
  rw [← lift_kinetic,← kinetic_symmetric (embed (NeZero.pos N) .full n),
    PW.kinetic_state,inner_smul_left (𝕜 := ℂ) (E := band (NeZero.pos N) .full n),
    Complex.conj_ofReal,mode_part]

/-- Testing the physical compressions at every cutoff is equivalent to
the full product Peter–Weyl coefficient equations, with no gauge
restriction on the individual testing modes. -/
theorem band_iff_spin (v k : Space N) : BandAction v k ↔ SpinAction v k := by
  constructor
  · intro h n i
    rw [← mode_part k i,← h n,mode_kinetic]
  · intro h n
    apply (liftBand (NeZero.pos N) n).injective
    apply (fullBasis (NeZero.pos N) n).repr.injective
    ext i : 1
    rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
      fullBasis_apply,mode_kinetic,mode_part,h n i]

end KSVacuum.Physical.FixedBox.Casimir
