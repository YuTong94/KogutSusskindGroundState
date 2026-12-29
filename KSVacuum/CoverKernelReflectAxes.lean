import KSVacuum.CoverKernelReflectPhysical
import KSVacuum.CoverKernelReflectCycle

/-!
# Actual transfer representations in all three directions
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

def panelTransfer (N M : ℕ) [NeZero N] [NeZero M] (A B C : Crossing) :=
  transfer (N := N) (M := M) (bareStep C (walls A B))

theorem lattice_cycle (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (A B C : Crossing) :
    latticeMass N M T A B C =
      cycle (planeLaw N M) T (fun _ => panelTransfer N M A B C) := by
  unfold latticeMass
  simp_rw [lattice_torus]
  exact mass_cycle (bare_kernel C (walls A B)).continuous

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : a*s ≤ 1)

theorem physical_mass (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    Z₀ N M T a s =
      latticeMass N M T (timeFace ha hs h) (timeFace ha hs h) (spaceFace ha hs) := by
  unfold Z₀ latticeMass
  simp_rw [lattice_torus,physical_bare]
  exact torus_mass (magnetic_continuous ha hs spatialPotential_continuous)
    (fun U V => (magnetic_range ha hs (fun Z => (spatialPotential_range Z).1) h U V).1)

include ha hs h

theorem time_cycle (N M : ℕ) [NeZero N] [NeZero M] :
    ∃ K, Kernel K ∧ ∀ (T : ℕ) [NeZero T],
      Z₀ N M T a s = cycle (planeLaw N M) T (fun _ => K) := by
  let A := timeFace ha hs h
  let C := spaceFace ha hs
  refine ⟨panelTransfer N M A A C,transfer_kernel C (walls A A),?_⟩
  intro T _
  exact (physical_mass ha hs h N M T).trans (lattice_cycle N M T A A C)

theorem east_cycle (M T : ℕ) [NeZero M] [NeZero T] :
    ∃ K, Kernel K ∧ ∀ (N : ℕ) [NeZero N],
      Z₀ N M T a s = cycle (planeLaw M T) N (fun _ => K) := by
  let A := timeFace ha hs h
  let C := spaceFace ha hs
  refine ⟨panelTransfer M T A C A,transfer_kernel A (walls A C),?_⟩
  intro N _
  exact (physical_mass ha hs h N M T).trans
    ((roll_mass A A C).trans (lattice_cycle M T N A C A))

theorem north_cycle (T N : ℕ) [NeZero T] [NeZero N] :
    ∃ K, Kernel K ∧ ∀ (M : ℕ) [NeZero M],
      Z₀ N M T a s = cycle (planeLaw T N) M (fun _ => K) := by
  let A := timeFace ha hs h
  let C := spaceFace ha hs
  refine ⟨panelTransfer T N C A A,transfer_kernel A (walls C A),?_⟩
  intro M _
  exact (physical_mass ha hs h N M T).trans
    ((roll_mass A A C).trans ((roll_mass A C A).trans (lattice_cycle T N M C A A)))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
