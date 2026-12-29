import KSVacuum.MorsePencil

/-!
# Differentiation of both compact resolvent integrals to arbitrary order
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {H : Mat I} {Q : D → Mat I} {x : D} {u : Set D} {r : ℕ∞}
  {f g : ℝ → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem integral_entry_smooth {F : D → ℝ → Mat I}
    (hu : IsOpen u) (hx : x ∈ u)
    (h : ∀ z ∈ u, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j,
      ContDiffAt ℝ r (fun y : D × ℝ => F y.1 y.2 i j) (z,t)) (i j : I) :
    ContDiffAt ℝ r (fun z => integral (F z) i j) x := by
  let a := fun z t => F z t i j
  have v : ContDiffOn ℝ r a.uncurry (u ×ˢ Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact (h z hz t ht i j).contDiffWithinAt
  exact (v.parametric_intervalIntegral (μ := MeasureTheory.volume) hu).contDiffAt
    (hu.mem_nhds hx)

theorem Path.smooth_integral (e : Path f g)
    (hu : IsOpen u) (hx : x ∈ u) (hp : ∀ z ∈ u, (Q z).PosDef)
    (hq : ∀ z ∈ u, ∀ i j, ContDiffAt ℝ r (fun y => Q y i j) z)
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (i j : I) :
    ContDiffAt ℝ r (fun z => integral (fun t => (pencil (Q z) (f t) (g t))⁻¹) i j) x := by
  refine integral_entry_smooth hu hx ?_ i j
  intro z hz t ht a b
  obtain ⟨h,k,l⟩ := e.positive t ht
  apply inverse_entry_smooth (Q := fun y : D × ℝ => pencil (Q y.1) (f y.2) (g y.2))
    _ (pencil_nonsingular (hp z hz) h k l)
  intro c d
  simp only [pencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((hf.contDiffAt.comp (z,t) contDiffAt_snd).mul ((hq z hz c d).comp (z,t) contDiffAt_fst)).add
    ((hg.contDiffAt.comp (z,t) contDiffAt_snd).mul contDiffAt_const)

end KSVacuum.Hessian
