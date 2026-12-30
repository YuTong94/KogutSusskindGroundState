import KSVacuum.PhysicalPinnedGraph
import KSVacuum.PWCasimir
import KSVacuum.CoverKernelSemigroupCut
import KSVacuum.CutoffSymmetry

/-!
# Three descriptions of the physical electric operator
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space includeState)
open Poly Tensor
open PW.Micro.Evolution (coeff mode)
variable {N m : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}

/-- The electric part of the form with no coupling factor. -/
def FormAction (v k : Space N) : Prop :=
  ∃ f : Domain N, includeState f = v ∧
    ∀ a : Domain N, electric a f = ⟪a.val,k.val⟫_ℂ

/-- Orthogonal projection to the invariant polynomial band. -/
def part (n : ℕ) (v : Space N) : band (NeZero.pos N) .physical n :=
  ⟨proj N n v.val,proj_member n _,smooth_of_mem _ (proj_member n _),
    project_fixed n v.property⟩

def sectionAt (n : ℕ) (v : Space N) : Space N :=
  includeState (embed (NeZero.pos N) .physical n (part n v))

theorem limit (v : Space N) : Tendsto (fun n => sectionAt n v) atTop (𝓝 v) :=
  tendsto_subtype_rng.mpr (converges v.val)

/-- Kinetic equations after projecting both the input and its image. -/
def BandAction (v k : Space N) : Prop :=
  ∀ n, kinetic (embed (NeZero.pos N) .physical n) (part n v) = part n k

/-- Test the kinetic action against every product Peter–Weyl mode.
The indices range over the full bands, including noninvariant tests. -/
def SpinAction (v k : Space N) : Prop :=
  ∀ n (i : Multi N n), coeff i k.val = (PW.energy i : ℂ) * coeff i v.val

end KSVacuum.Physical.FixedBox.Casimir
