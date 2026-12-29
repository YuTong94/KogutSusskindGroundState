import KSVacuum.CoverKernelFineCycle

/-!
# Exact product heat density of the microscopic rectangular input law
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Physical.PW.Micro Mesh.MicroSlice
open scoped ENNReal
variable {N T m n j l : ℕ} [NeZero N] [NeZero T] [NeZero l]
  {x c : ℝ} {hm : 1 < m} (d : Size N) (g : Weak.Split m hm N x)
  (hx : 0 < x) (hδ : 0 < c*g.b/x)

def squareConfig (U : SpatialEdge N N → GroupQ) : Config N :=
  U ∘ (spatialEdgeEquiv N).symm

omit [NeZero T] [NeZero l] in
theorem squareConfig_measurable : Measurable (@squareConfig N _) :=
  measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)

omit [NeZero T] [NeZero l] in
theorem squareConfig_spatial (U : Config N) : squareConfig (squareSpatial U) = U := by
  funext i
  exact congrArg U ((spatialEdgeEquiv N).apply_symm_apply i)

def heat (U V : SpatialEdge N N → GroupQ) :=
  (fullProblem (unitBox d hm hx).hN hm hx (le_refl 0)).density
    (Microscopic.spacing_pos g hx hδ) (squareConfig U) (squareConfig V)

attribute [local irreducible] Problem.density

omit [NeZero T] [NeZero l] in
theorem pull_measurable (K : Config N → Config N → ℝ)
    (h : Measurable (fun v : Config N × Config N => K v.1 v.2)) :
    Measurable (Function.uncurry (fun U V => K (squareConfig U) (squareConfig V))) := by
  have m : Measurable (fun z : (SpatialEdge N N → GroupQ) × (SpatialEdge N N → GroupQ) =>
      (squareConfig z.1,squareConfig z.2)) :=
    (squareConfig_measurable.comp measurable_fst).prodMk
      (squareConfig_measurable.comp measurable_snd)
  exact h.comp m

omit [NeZero T] [NeZero l] in
theorem heat_measurable : Measurable (Function.uncurry (heat d g hx hδ)) :=
  pull_measurable ((fullProblem (unitBox d hm hx).hN hm hx (le_refl 0)).density
    (Microscopic.spacing_pos g hx hδ))
      ((fullProblem (unitBox d hm hx).hN hm hx (le_refl 0)).density_measurable
        (Microscopic.spacing_pos g hx hδ))

omit [NeZero l] in
theorem heat_density_measurable :
    Measurable (density (T := T) (heat d g hx hδ)) :=
  density_measurable (heat_measurable d g hx hδ)

/-- All temporal links are retained. Every factor is the unrestricted
heat kernel evaluated at the next plane in the current frame. -/
theorem heat_law (e : T = l*(Microscopic.inside g+1)) :
    MeasurePreserving (flatten N e) (Microscopic.measure d g hx hδ l)
      ((product probability (Rect.Edge N N T)).withDensity (density (heat d g hx hδ))) := by
  refine local_law (heat d g hx hδ) d.pos
    (Projection.factor (unitBox d hm hx).hN hm hx (le_refl 0)
      (Microscopic.spacing_pos g hx hδ)) ?_ e
  intro U V v
  rw [heat,squareConfig_spatial,squareConfig_spatial]
  rfl

end KSVacuum.Haar.Forest.Rect.Slices
