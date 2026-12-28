import KSVacuum.EllipticTraceBound

/-!
# Draft (19) on actual coarse plaquettes for every feasible interpolant
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {P Q U V : Slice N} {a : Fin 3}
open MeasureTheory Hessian
variable {g f : AxisMap k} {D : Readback k N m}
variable {j l : Site m} {Z : Finset (Site N)}

def temporalCurl (a : Fin 3) (V W : Fields m) :=
  component a m W - component a m V - difference 1 a m (component 2 m V)

def coarseRead (h : g.Regular m N) (p : f.Regular m N)
    (v : ColumnMass g m N) (w : ColumnMass f m N) : Readback k N m where
  root := anchor g f N
  get := stencil g f N m
  support := stencil_supported v w
  east := stencil_east h.toRepeats _
  north := stencil_north _ p.toRepeats

variable (h : g.Regular m N) (p : f.Regular m N) (v : ColumnMass g m N) (w : ColumnMass f m N)

theorem coarse_spatial (c : ℝ) (Q U : Slice N) :
    (coarseRead h p v w).spatialFace k c 0 Q U =
      magneticCurl 1 m (L g f N m Q.field) := by
  simp only [Readback.spatialFace,Readback.link,path_zero,magneticCurl,
    LinearMap.sub_apply,comp_apply,stencil_link]
  rfl

theorem coarse_temporal (c : ℝ) (a : Fin 3) (Q U : Slice N) :
    (coarseRead h p v w).temporalFace k c 1 0 a Q U =
      temporalCurl a (L g f N m Q.field) (L g f N m U.field) := by
  simp only [Readback.temporalFace,Readback.link,zero_add,path_one,path_zero,
    temporalCurl,stencil_link]
  rfl

include h p v w in
theorem cell_trace (hc : 0 < c) (e : scale c ≤ B) (j : Site m)
    {A F : Fields m} (q : L g f N m Q.field = A) (u : L g f N m U.field = F) :
    let Y := 8192*B * ∑ x ∈ box 1 7 j, cellEnergy k c (cellSites g f N x) Q U
    ‖magneticCurl 1 m A j‖^2 ≤ Y ∧ ∀ a : Fin 3, a ≠ 2 → ‖temporalCurl a A F j‖^2 ≤ Y := by
  have l := Readback.local_cells (D := coarseRead h p v w) h p rfl j
  have hk : 0 < k := by have := g.large; omega
  rw [← q,← u,energy_group]
  refine ⟨?_,fun a ha => ?_⟩
  · rw [← coarse_spatial h p v w c Q U]
    exact l.spatial hk hc e Q U
  rw [← coarse_temporal h p v w c a Q U]
  exact l.temporal hk hc e ha Q U

end KSVacuum.Uneven.Slab.Elliptic
