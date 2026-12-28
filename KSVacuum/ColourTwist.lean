import KSVacuum.ColourRotation
import KSVacuum.SpectralRotation

/-!
# The actual SU(2) closure preserves the sampled normal modes
-/

noncomputable section
open Real Finset
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Oscillator.Colour
open Hodge Haar

variable {N M L : ℕ} (hn : 0 < N) (r : Plan N M)
  (g : GroupQ) (v : Space N)

open Mesh

theorem pin (A : Links) : pinMass r (act g A) = pinMass r A := by
  simp only [pinMass,period,LinearIsometry.norm_map]

theorem stiffness_invariant (α : ℝ) :
    stiffness r α (field hn (rotation hn g v)) = stiffness r α (field hn v) := by
  have a (A : Links) (z : Site) : curl (act g A) z = turn g (curl A z) := by
    simp only [curl,fwd,component,act,map_sub]
  rw [rotated,stiffness,stiffness,pin]
  simp only [mass,siteSum,a,LinearIsometry.norm_map]

theorem free_scale (f : ℝ → ℝ) :
    scale (basis hn r 0) (fun i => f (freq hn r 0 i)) (rotation hn g v) =
      rotation hn g (scale (basis hn r 0) (fun i => f (freq hn r 0 i)) v) := by
  refine spectral_scale _ _ _ (symmetric hn r 0) (eigen hn r le_rfl) ?_ ?_ v
  · exact exchange _ (symmetric hn r 0) fun u => by
      rw [form,form,stiffness_invariant]
  · intro i j e
    exact congrArg f ((sq_eq_sq₀ (freq_nonneg _ _ _ _) (freq_nonneg _ _ _ _)).mp e)

theorem invariant (δ α : ℝ) :
    ⟪rotation hn g v,step hn r δ α (rotation hn g v)⟫_ℝ = ⟪v,step hn r δ α v⟫_ℝ := by
  have a : free hn r δ (rotation hn g v) = rotation hn g (free hn r δ v) :=
    free_scale hn r g v (fun x => cosh (δ*x))
  have b : spread hn r δ (rotation hn g v) = rotation hn g (spread hn r δ v) :=
    free_scale hn r g v (fun x => √(ratio (δ*x)))
  rw [step_form,step_form,a,LinearIsometry.inner_map_map,b,rotated,pin]

def seam (δ α : ℝ) := induced (modes hn r δ α) (rotation hn g)

theorem preserves {δ α : ℝ} (hd : 0 < δ) (ha : 0 ≤ α) :
    Mehler.Preserves (Mesh.rate hn r δ α) (seam hn r g δ α) := by
  refine respects _ _ _ (step_symm hn r δ α) (mode_eigen hn r hd ha)
    (exchange _ (step_symm hn r δ α) (fun v => invariant hn r g v δ α)) ?_
  intro i j h
  rw [cosh_rate hn r hd ha,cosh_rate hn r hd ha] at h
  rw [Mesh.rate,Mesh.rate,h]

theorem continuous_rotation :
    Continuous fun z : GroupQ × Space N => rotation hn z.1 z.2 := by
  let f (z : GroupQ × Space N) (i : Axis × Sites N) :=
    reprQ z.1 * z.2.val i * star (reprQ z.1)
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    have hg : Continuous fun z : GroupQ × Space N => reprQ z.1 :=
      continuous_subtypeVal.comp continuous_fst
    have hv : Continuous fun z : GroupQ × Space N => z.2.val i :=
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Axis × Sites N => ℍ)).comp
        (continuous_subtypeVal.comp continuous_snd))
    exact (hg.mul hv).mul hg.star
  apply Continuous.subtype_mk
  have e (z : GroupQ × Space N) : sampleSpace N (act z.1 (field hn z.2)) =
      WithLp.toLp 2 (f z) := by
    apply PiLp.ext
    intro i
    change turn z.1 (sampleSpace N (field hn z.2) i) = _
    rw [field_sample]
    rfl
  simp only [e]
  exact (PiLp.continuous_toLp 2 (fun _ : Axis × Sites N => ℍ)).comp hc

theorem continuous_seam (δ α : ℝ) : Continuous fun z : GroupQ × (Index N → ℝ) =>
    seam hn r z.1 δ α z.2 := by
  let b := modes hn r δ α
  have a : Continuous fun x : Index N → ℝ => expand b x := by
    unfold expand
    fun_prop
  have k := (continuous_rotation hn).comp (continuous_fst.prodMk (a.comp continuous_snd))
  exact continuous_pi fun i => k.inner (𝕜 := ℝ) (continuous_const (y := b i))

end KSVacuum.Oscillator.Colour
