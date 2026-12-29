import KSVacuum.CoverKernelMicroBounds
import KSVacuum.VarianceSymmetryAdmissible
import KSVacuum.VarianceSymmetryCompact
import KSVacuum.VarianceSymmetryPermutation
import KSVacuum.VarianceRootDeckTensors

/-!
# Finite microscopic Taylor jets, all tensor symmetries and a uniform exponential price
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms Perturbed.Variance.Roots
open Exhaustion hiding origin

variable {N M T N' M' T' j d L : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T']
  {r c R δ μ E ν D : ℝ} {K : ℕ → ℕ → ℝ}

def jets (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (r c : ℝ) (L : ℕ) : Entries :=
  fun j => jetTensor (treePick N M T L) (chart N M T r c j)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem shifted_move (z : Vert N M T) (X : Edge N M T → Color) :
    shiftedParent 1 (shiftAngles z X) = fun e => shiftedParent 1 X (e.1+z,e.2) := by
  funext e
  rfl

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

theorem germ (hj : j ≤ 4) (v : Energy.Lattice) (g : GroupQ) :
    chart N M T r c j v ∘ simultaneous g =ᶠ[𝓝 0] chart N M T r c j v := by
  filter_upwards [identity_curvature_germ (n := N) (m := M) (l := T) h.curvature] with X hx
  rw [Function.comp_apply,chart,simultaneous_shift,chart]
  exact (h.gauge j hj _ _ _ hx).symm

theorem translation (hj : j ≤ 4) (v u : Energy.Lattice) :
    chart N M T r c j v ∘ shiftAngles (project N M T u) =ᶠ[𝓝 0] chart N M T r c j (v+u) := by
  filter_upwards [identity_curvature_germ (n := N) (m := M) (l := T) h.curvature] with X hx
  rw [Function.comp_apply,chart,chart,project_plus,shifted_move]
  exact h.shift j hj (shiftedParent 1 X) (project N M T v) (project N M T u) hx

theorem repeats (L X Y Z : ℕ) : RepeatingOutputs X Y Z (jets N M T r c L) := by
  intro j hj d v s q
  exact translate_jet (L := L) (h.translation (N := N) (M := M) (T := T) hj v
    (Energy.stride Z X Y s)) q

theorem bounded (fit : FitsWindow N M T L) :
    BoundedEntries (jets N M T r c L) (tensorRate μ) (tensorPrice 1 R δ μ E K) := by
  constructor
  · intro j d b _
    obtain ⟨hj,hd⟩ := b.orders
    have a := treeJet_controlled (chart N M T r c j) fit (h.influence hj)
      (show 0 < d by have := b.1; omega) (tensorRate_pos h.rate).le (tensorRate_le h.rate hd)
    exact controlled_increase a (by simpa using
      (tensorPrice_bound (k := 1) (R := R) (δ := δ) (μ := μ) (E := E) (K := K) hj hd))
  · exact fun _ _ => jetTensor_isotropic _ _ _ (h.germ (by decide : 0 ≤ 4))
  · exact fun _ b _ _ => jetTensor_isotropic _ _ _ (h.germ (mem_Icc.mp b).2)
  intro j d e _ v q σ
  have p := h.influence (N := N) (M := M) (T := T) e.orders.1 v
  exact jetTensor_permute (treePick N M T L) (chart N M T r c j) v (p.smooth 0 (by rw [norm_zero]; exact p.radius.le) d) q σ

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
