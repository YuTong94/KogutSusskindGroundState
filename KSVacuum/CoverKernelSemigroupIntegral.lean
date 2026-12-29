import KSVacuum.MicroHeatConvolution
import KSVacuum.Wave

/-!
# Continuous real kernels acting on complex product Haar space
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Function (uncurry)
variable {N : ℕ} {F G : FieldKernel (Edge N)}
  (h : Continuous (uncurry F)) (k : Continuous (uncurry G)) (u v : Hilbert N)

def complexKernel : C(Config N × Config N,ℂ) :=
  ⟨fun z => F z.1 z.2,Complex.continuous_ofReal.comp h⟩

def row : C(Config N,Hilbert N) :=
  ⟨fun U => Physical.wave N ((complexKernel h).curry U),
    (Physical.wave N).continuous.comp (complexKernel h).curry.continuous⟩

def output (v : Hilbert N) : C(Config N,ℂ) :=
  ⟨fun U => ⟪row h U,v⟫_ℂ,(row h).continuous.inner continuous_const⟩

def operator : Hilbert N →ₗ[ℂ] Hilbert N where
  toFun v := Physical.wave N (output h v)
  map_add' v w := by
    rw [← map_add]
    apply congrArg (Physical.wave N)
    ext1 U
    exact inner_add_right (𝕜 := ℂ) (row h U) v w
  map_smul' z v := by
    change Physical.wave N (output h (z • v)) = z • Physical.wave N (output h v)
    rw [← map_smul]
    apply congrArg (Physical.wave N)
    ext1 U
    exact inner_smul_right (𝕜 := ℂ) (row h U) v z

theorem output_eval (U : Config N) :
    output h v U = ∫ V, (F U V:ℂ) * v V ∂law N := by
  change ⟪Physical.wave N ((complexKernel h).curry U),v⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_value ((complexKernel h).curry U)] with V e
  rw [e,RCLike.inner_apply]
  change v V * conj (F U V:ℂ) = _
  rw [Complex.conj_ofReal,mul_comm]

theorem operator_value : ∀ᵐ U ∂law N, operator h v U =
    ∫ V, (F U V:ℂ) * v V ∂law N := by
  filter_upwards [wave_value (output h v)] with U e
  exact e.trans (output_eval h v U)

theorem bounded_pair (w : C(Config N × Config N,ℂ)) :
    Integrable (fun z : Config N × Config N => w z * v z.2) ((law N).prod (law N)) :=
  (((Lp.memLp v).integrable (by norm_num)).comp_snd (law N)).bdd_mul
    w.continuous.aestronglyMeasurable (Eventually.of_forall w.norm_coe_le_norm)

end KSVacuum.Physical.PW.Micro.Evolution
