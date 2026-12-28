import KSVacuum.FacePolynomial

/-!
# Arbitrarily large trial spaces in the physical sector

Evaluate the plaquette character at finitely many configurations with
distinct traces. Polynomial interpolation produces independent waves
in the form domain. This includes a proof that the physical sector has
infinite dimension when N ≥ 2.
-/

noncomputable section
open Module Finset
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N n : ℕ} (hn : 0 < N) (hN : 2 ≤ N)

def traceNode (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem traceNode_inj : Function.Injective traceNode := by
  intro i j h
  simpa [traceNode] using h

def rotor (k : ℕ) : ℍ := ⟨traceNode k,Real.sqrt (1-traceNode k^2),0,0⟩

theorem rotor_unit (k : ℕ) : ‖rotor k‖ = 1 := by
  have e : 0 ≤ traceNode k := by unfold traceNode; positivity
  have f : traceNode k ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have p := Real.sq_sqrt (show 0 ≤ 1-traceNode k^2 by nlinarith)
  have h : ‖rotor k‖^2 = 1 := by
    rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    simp [rotor]
    nlinarith
  nlinarith [norm_nonneg (rotor k)]

def sample (k : ℕ) : Config N :=
  fun e => if e = south hn then unit (rotor k) (rotor_unit k) else 1

include hN in
theorem sample_face (k : ℕ) : face hn (sample hn k) = (traceNode k:ℂ) := by
  change ((plaquette (field hn (sample hn k)) 0).re:ℂ) = _
  rw [plaquette_word]
  simp [sample,south,east,west,north,(top_ne hn hN).symm]
  rfl

theorem point_fixed (g : Gauge N) (U : Config N) :
    face hn (transform hn g U) = face hn U := by
  have k := trace_distance (plaquette_unitary (unitary hn (transform hn g U)) 0)
  have e := trace_distance (plaquette_unitary (unitary hn U) 0)
  rw [transform_field,plaquette_gauge (isFrame hn g),twist_dist_one (isFrame hn g)] at k
  change ((plaquette (field hn (transform hn g U)) 0).re:ℂ) = ((plaquette (field hn U) 0).re:ℂ)
  rw [transform_field,plaquette_gauge (isFrame hn g)]
  apply congrArg Complex.ofReal
  unfold fundTrace at k e
  linarith

def lagrange (i : Fin n) : Functions N :=
  ∏ j ∈ univ.erase i, (face hn - ContinuousMap.const _ (traceNode j.val:ℂ))

include hN in
theorem lagrange_diag (i : Fin n) : lagrange hn i (sample hn i.val) ≠ 0 := by
  simp only [lagrange,prod_apply,sub_apply,ContinuousMap.const_apply,sample_face hn hN]
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr fun e => (mem_erase.mp hj).1
    (Fin.ext (traceNode_inj (Complex.ofReal_injective e)).symm)

include hN in
theorem lagrange_off (i j : Fin n) (h : j ≠ i) : lagrange hn i (sample hn j.val) = 0 := by
  simp only [lagrange,prod_apply,sub_apply,ContinuousMap.const_apply,sample_face hn hN]
  exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ j⟩) (sub_self _)

include hN in
theorem lagrange_mem (i : Fin n) : wave N (lagrange hn i) ∈ domain hn .physical := by
  have hp : lagrange hn i ∈ polynomials N := by
    exact (polynomials N).prod_mem fun j _ =>
      (polynomials N).sub_mem ⟨1,face_mem hn hN⟩ ⟨0,scalar_mem _ _ _⟩
  obtain ⟨l,hl⟩ := hp
  exact ⟨smooth_of_mem hn (of_cut hl),wave_fixed hn (by
    intro g U
    simp only [lagrange,prod_apply,sub_apply,point_fixed,ContinuousMap.const_apply])⟩

def trial (j : Sector) (i : Fin n) : States hn j :=
  ⟨wave N (lagrange hn i),by
    cases j with
    | full => exact (lagrange_mem hn hN i).1
    | physical => exact lagrange_mem hn hN i⟩

theorem trial_injective (j : Sector) (z : Fin n → ℂ)
    (h : ∑ i, z i • trial hn hN j i = 0) : z = 0 := by
  have e : wave N (∑ i, z i • lagrange hn i) = wave N 0 := by
    rw [map_zero,map_sum]
    simp_rw [map_smul]
    have k := congrArg Subtype.val h
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,trial] using k
  funext i
  have k := DFunLike.congr_fun (wave_injective N e) (sample hn i.val)
  simp only [sum_apply,smul_apply,smul_eq_mul,zero_apply] at k
  rw [sum_eq_single_of_mem i (mem_univ i) (fun a _ ha => by
    rw [lagrange_off hn hN a i ha.symm,mul_zero])] at k
  exact (mul_eq_zero.mp k).resolve_right (lagrange_diag hn hN i)

end KSVacuum.Physical.Poly
