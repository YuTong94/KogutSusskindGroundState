import KSVacuum.PhysicalPinnedCore

/-!
# Convergence of the finite Peter–Weyl compressions on their full domain
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space includeState)
open Poly Tensor
open PW.Micro.Evolution (coeff mode)
variable {N m : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}

attribute [local instance] Physical.complete

/-- Project a convergent sequence into increasing physical spin bands. -/
theorem limit_sections {w : ℕ → Space N} {y : Space N} (hw : Tendsto w atTop (𝓝 y)) :
    Tendsto (fun n => sectionAt n (w n)) atTop (𝓝 y) := by
  have l : Tendsto (fun n => ‖w n - y‖) atTop (𝓝 0) := by
    simpa using (hw.sub (tendsto_const_nhds (x := y))).norm
  have a : Tendsto (fun n => sectionAt n (w n) - sectionAt n y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) l
    change ‖proj N n (w n).val - proj N n y.val‖ ≤ ‖(w n).val - y.val‖
    rw [← map_sub]
    exact (space N n).norm_starProjection_apply_le _
  simpa using a.add (limit y)

/-- The finite matrix acts on the projection of the input, with the
interaction projected back into the same physical band. -/
def finiteOutput (hm : 1 < m) (x u : ℝ) (v : Space N) (n : ℕ) : Space N :=
  insertBand (compressed (embed (NeZero.pos N) .physical n) hm x u (part n v))

private theorem project_potential (hm : 1 < m) (x u : ℝ) (v : Space N) (n : ℕ) :
    sandwich (inclusion (embed (NeZero.pos N) .physical n))
      (multiplier (NeZero.pos N) hm x u) (part n v) =
      part n (potential hm x u (sectionAt n v)) := by
  apply ext_inner_left ℂ
  intro a
  rw [sandwich_right]
  let y := potential hm x u (sectionAt n v)
  have h : y.val - proj N n y.val ∈ (space N n)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have e := (Submodule.mem_orthogonal _ _).mp h a.val a.property.1
  rw [inner_sub_right,sub_eq_zero] at e
  exact e

theorem finite_formula (hm : 1 < m) (x u : ℝ) (v : Space N) (n : ℕ) :
    finiteOutput hm x u v n = ((x:ℂ)/2) •
      insertBand (kinetic (embed (NeZero.pos N) .physical n) (part n v)) +
      sectionAt n (potential hm x u (sectionAt n v)) := by
  rw [finiteOutput,compressed,LinearMap.add_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe,project_potential]
  rfl

/-- Exactly the graph pairs arise as limits of the full sequence of
spin-cut Hamiltonians applied to the projected input. -/
theorem graph_limit (d : Resolution hm N x u) (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔ Tendsto (finiteOutput hm x u v) atTop (𝓝 y) := by
  have a := ((potential hm x u).continuous.tendsto v).comp (limit v)
  have t := limit_sections a
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := (graph_bands d hx v y).mp h
    apply (((limit k).const_smul ((x:ℂ)/2)).add t).congr
    intro n
    rw [finite_formula,hk n]
    rfl
  intro h
  have e := (h.sub t).add a
  rw [sub_add_cancel] at e
  rw [← SetLike.mem_coe,← core d hx]
  apply mem_closure_of_tendsto ((limit v).prodMk_nhds e)
  apply Eventually.of_forall
  intro n
  refine ⟨n,part n v,?_⟩
  change (sectionAt n v,finiteOutput hm x u v n -
    sectionAt n (potential hm x u (sectionAt n v)) + potential hm x u (sectionAt n v)) = _
  rw [finite_formula,add_sub_cancel_right]
  rfl

end KSVacuum.Physical.FixedBox.Casimir
