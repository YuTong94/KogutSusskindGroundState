import KSVacuum.HopfCompression

/-!
# The midpoint diagonal on the coupled lattice and its pullback error
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Finset
open scoped InnerProductSpace ComplexConjugate
variable {M n N : ℕ} [NeZero M]
open Physical.Poly
attribute [local instance] Physical.complete
variable {hn : 0 < N} {r : ℝ}
variable {B ε : ℝ} {z : (Edge N → Label M) → ℝ}
  {φ : Config N → ℂ} {A : Hilbert N →L[ℂ] Hilbert N}

def sampledOp (hz : ∀ i, |z i| ≤ B) : Multiplier (Points N M) B where
  f p := z (labels p)
  measurable := (measurable_of_finite z).comp
    (Measurable.of_eval fun i : Edge N => continuous_index.measurable.comp (measurable_pi_apply i))
  bound p := hz (labels p)

theorem sampled_exact (hz : ∀ i, |z i| ≤ B) (v : Register (Edge N) M) :
    readGrid (Edge N) M (diagonal (fun i => (z i:ℂ)) v) =
      (sampledOp hz).op (JointLaw N M) (readGrid (Edge N) M v) := by
  apply Lp.ext
  exact (read_diagonal _ _).trans ((sampledOp hz).value (readGrid (Edge N) M v)).symm

theorem sampled_variation (hz : ∀ i, |z i| ≤ B) (a : Realizes A φ)
    (g : ∀ p : Points N M, ‖(z (labels p):ℂ) - φ (toConfig p)‖ ≤ ε) (v : Hilbert N) :
    ‖(sampledOp hz).op (JointLaw N M) (pull N M v) - pull N M (A v)‖ ≤ ε*‖v‖ := by
  let U := pull N M v
  have e : ‖v‖ = ‖U‖ := ((pull N M).norm_map v).symm
  rw [e]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have k : ⇑((sampledOp hz).op (JointLaw N M) U) =ᵐ[JointLaw N M]
      fun p => (z (labels p):ℂ)*U p := (sampledOp hz).value U
  have l : ⇑(pull N M (A v)) =ᵐ[JointLaw N M] fun p => φ (toConfig p) * U p := by
    have b := toConfig_law (N := N) (M := M)
    have j := (Lp.coeFn_compMeasurePreserving (A v) b).trans
      (b.quasiMeasurePreserving.ae_eq_comp (a v))
    have t : ⇑U =ᵐ[JointLaw N M] v ∘ toConfig := Lp.coeFn_compMeasurePreserving v b
    filter_upwards [j,t] with p hp hp'
    rw [hp']
    exact hp
  filter_upwards [k,l,Lp.coeFn_sub ((sampledOp hz).op (JointLaw N M) U)
      (pull N M (A v))] with p u b e'
  change ‖((sampledOp hz).op (JointLaw N M) U - pull N M (A v)) p‖ ≤ _
  rw [e',Pi.sub_apply,u,b,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (g p) (norm_nonneg _)

theorem Mesh.compression (h : Mesh M n r) (hn : 0 < N)
    (hB : 0 ≤ B) (hz : ∀ i, |z i| ≤ B) (he : 0 ≤ ε) (a : Realizes A φ)
    (g : ∀ p : Points N M, ‖(z (labels p):ℂ) - φ (toConfig p)‖ ≤ ε) :
    ‖sandwich (h.encode hn) (diagonal (fun i => (z i:ℂ))) -
      sandwich (inclusion (embed hn .full n)) A‖ ≤
      2*(Fintype.card (Edge N) * (2*defect n r))*B+ε :=
  coupling_bound _ _ (pull N M) (readGrid (Edge N) M) hB
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (defect_nonneg n h.nonneg)))
    he ((sampledOp hz).norm_bound _ hB) h.tensor_error (sampled_exact hz) (sampled_variation hz a g)

end KSVacuum.Quadrature.Hopf
