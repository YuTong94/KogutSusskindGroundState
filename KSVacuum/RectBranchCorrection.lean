import KSVacuum.RectBranchLogs
import KSVacuum.HessianChartTagCongr

/-!
# The uniform joint force estimate for the corrected energy, including the measure
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets Metric Finset
variable {k n m l r N M T : ℕ}
  {V W : Edge n m l → GroupQ} {X Y : Edge n m l → Color}
  (w : Window k) {ε δ : ℝ}
variable (P : Mesh k N M T n m l) (x : Vert N M T)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {d : ℕ} {α C J R : ℝ}
  (q : Bounds w (r+1) C)
  {u : P.Scalar → ℝ} (b : Curvature V (w.parent/2)) (h : ‖u‖ ≤ w.core)
  (g : ‖X‖ < w.parentRadius)

open ArrayChart Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {g₀ f : Uneven.AxisMap d} {c γ K σ z A₀ : ℝ}
  {D : Responses g₀ f c} {H : Entries} (s : Series.Admissible H α A₀) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ)

include q b h g p

theorem volume_force_bound :
    ForceCost r (P.inParentChart V (P.logVolume w)) (X,u)
      (volumeCost k (r+1) α C) := by
  have d := g.le
  have s := P.star_force_bound w q b h d p
  have t := P.single_force_bound w (V := V) (X := X) q h p
  apply (s.add t).congr
  have e : ∀ᶠ y in 𝓝 u, P.bundle y ∈ coords w.free P.Residual :=
    P.bundle.continuous.continuousAt ((coords_open _ _).mem_nhds (P.in_cube w h))
  have c : ∀ᶠ x in 𝓝 X, x ∈ ball 0 w.parentRadius :=
    isOpen_ball.mem_nhds (by rwa [mem_ball,dist_zero_right])
  filter_upwards [(continuousAt_fst (p := ((X,u) : P.Joint))).eventually c,
    (continuousAt_snd (p := ((X,u) : P.Joint))).eventually e] with y hy ey
  rw [mem_ball,dist_zero_right] at hy
  rw [Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  exact P.volume_eq (shifted_ok w b hy.le) ey

include s in
theorem supplement_force_bound (hz : |z| ≤ 1) :
    ForceCost r (P.inParentChart V (P.supplement w H z)) (X,u)
      (supplementCost k (r+1) α C A₀) := by
  have d := g.le
  have t := (P.force_corrections w q b h d s p hz).add
    ((P.volume_force_bound w q b h g p).scale (-1))
  rw [abs_neg,abs_one,one_mul] at t
  apply t.congr
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,inParentChart,supplement,
    sub_eq_add_neg]

include s a lγ in
theorem force_effective (hz : |z| ≤ 1) (nz : z ≠ 0) :
    ForceCost r (Function.uncurry (fun Y => P.effective w D H z (shiftedParent V Y))) (X,u)
      (totalCost k (r+1) α C A₀ γ J) := by
  have d := g.le
  have x := P.supplement_force_bound w q b h g s p hz
  rw [P.effective_eq nz]
  exact (P.force_classical w q b h d s p a lγ (σ := 1) (by simp)).add
    ((x.scale z).mono (mul_le_of_le_one_left x.nonneg hz))

end KSVacuum.Haar.Forest.Rect.Mesh
