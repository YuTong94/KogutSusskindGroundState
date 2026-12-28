import KSVacuum.PWChannel

/-!
# Separation of each magnetic matrix entry into one-link integrals
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature.Hopf Axis
variable {N n : ℕ} {hn : 0 < N}

theorem distance_sq {p : ℍ} (h : ‖p‖ = 1) : ‖p-1‖^2 = 2*(1-p.re) := by
  have e := norm_components p
  rw [h] at e
  rw [norm_components]
  simp only [Quaternion.re_sub,Quaternion.re_one,Quaternion.imI_sub,Quaternion.imJ_sub,
    Quaternion.imK_sub,Quaternion.imI_one,Quaternion.imJ_one,Quaternion.imK_one,sub_zero]
  linarith only [e]

def channel (l : Four (Edge N)) (i : Channel) (U : Config N) :=
  ∏ e, (channelTerm l i e).val (U e)

@[fun_prop] theorem channel_cont (l : Four (Edge N)) (i : Channel) :
    Continuous (channel l i) := by
  unfold channel
  fun_prop

theorem plaquette_sum (hn : 0 < N) (v : Sites N) (U : Config N) :
    ((plaquetteFactor hn v).f U:ℂ) =
      4*(N:ℂ)^2 * (1-∑ i, (sign i:ℂ)*channel (wordLinks hn v) i U) := by
  change Complex.ofReal (2*(N:ℝ)^2 * ‖plaquette (field hn U) (liftSite v)-1‖^2) = _
  rw [distance_sq (plaquette_unitary (Physical.unitary hn U) _),plaquette]
  unfold field
  rw [trace_sum]
  simp only [channel,channel_prod,wordLinks]
  push_cast
  ring

def pairKernel (i j : Multi N n) (U : Config N) :=
  ∏ e, phi (j e) (U e) * conj (phi (i e) (U e))

@[fun_prop] theorem pairKernel_cont (i j : Multi N n) : Continuous (pairKernel i j) := by
  unfold pairKernel
  fun_prop

def channelEntry (i j : Multi N n) (l : Four (Edge N)) (p : Channel) :=
  ∫ U, channel l p U * pairKernel i j U ∂law N

theorem kernel_integral (i j : Multi N n) :
    ∫ U, pairKernel i j U ∂law N = if i = j then 1 else 0 := by
  classical
  unfold pairKernel
  rw [integral_fintype_prod_eq_prod (E := fun _ : Edge N => GroupQ)
    (fun e q => phi (j e) q * conj (phi (i e) q))]
  simp_rw [phi_ortho]
  by_cases h : i = j
  · simp [h]
  obtain ⟨e,he⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ e) (ite_eq_right he)

theorem magnetic_sum_entry (hn : 0 < N) (v : Sites N) (i j : Multi N n) :
    magneticEntry hn v i j = 4*(N:ℂ)^2 *
      ((if i = j then 1 else 0) - ∑ p, (sign p:ℂ) * channelEntry i j (wordLinks hn v) p) := by
  rw [magnetic_formula]
  change (∫ U, ((plaquetteFactor hn v).f U:ℂ)*pairKernel i j U ∂law N) = _
  simp only [plaquette_sum,mul_assoc,sub_mul,one_mul,sum_mul]
  rw [integral_const_mul,integral_const_mul,integral_sub (int_compact (by fun_prop)) (int_compact (by fun_prop)),
    kernel_integral,integral_finsetSum _ (fun _ _ => int_compact (by fun_prop))]
  simp only [integral_const_mul,channelEntry]

end KSVacuum.Physical.PW
