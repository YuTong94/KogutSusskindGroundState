import KSVacuum.ElectricFloor

/-!
# Gauge actions commute with Haar polynomial projections

Independent left and right multiplications take each letter to a
letter on the same edge. The same proof applies to a generator flow.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test
attribute [local instance] complete

variable {N n : ℕ} {hn : 0 < N} {v : Hilbert N}

theorem inner_right (a q u : ℍ) : ⟪a,q*u⟫_ℝ = ⟪a*star u,q⟫_ℝ := by
  rw [Quaternion.inner_def,Quaternion.inner_def,star_mul,mul_assoc]

def rotateLetter (l r : Config N) (p : Letter N) : Letter N :=
  (p.1,star (reprQ (l p.1)) * p.2 * star (reprQ (r p.1)))

theorem rotate_word (l r U : Config N) (w : Word N) :
    word w (l * U * r) = word (w.map (rotateLetter l r)) U := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons,word,atom,mul_apply,ih,coord_eval,
      Pi.mul_apply,map_mul,rotateLetter]
    rw [mul_assoc,inner_left,inner_right]

theorem rotate_degree (l r : Config N) (w : Word N) :
    degree (w.map (rotateLetter l r)) = degree w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    funext e
    simp only [List.map_cons,degree,rotateLetter,ih]

theorem rotation_preserves {T : Config N → Config N} (h : MeasurePreserving T (law N) (law N))
    (l r : Config N) (e : ∀ U, T U = l*U*r) (hv : v ∈ space N n) :
    Lp.compMeasurePreservingₗᵢ ℂ _ h v ∈ space N n := by
  obtain ⟨f,hf,rfl⟩ := hv
  change Lp.compMeasurePreservingₗᵢ ℂ _ h (wave N f) ∈ _
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,hw,rfl⟩ := hy
    have a : Fits (w.map (rotateLetter l r)) n := by unfold Fits; rw [rotate_degree]; exact hw
    refine Eq.mpr (congrArg (fun u => u ∈ space N n) ?_) (of_cut (word_mem a))
    apply Lp.ext
    exact ((Lp.coeFn_compMeasurePreserving _ h).trans
      (h.quasiMeasurePreserving.ae_eq_comp (wave_value (word w)))).trans (by
        rw [show word w ∘ T = ⇑(word (w.map (rotateLetter l r))) by
          funext U; rw [Function.comp_apply,e,rotate_word]]
        exact (wave_value _).symm)
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ ha

theorem pull_mem (hn : 0 < N) (g : Gauge N) (hv : v ∈ space N n) :
    pull hn g v ∈ space N n :=
  rotation_preserves (transform_preserves hn g) (fun e => g e.1)
    (fun e => (g (target hn e))⁻¹) (fun _ => rfl) hv

theorem flow_mem (hn : 0 < N) (i : Generator N) (t : ℝ) (hv : v ∈ space N n) :
    flow hn i t v ∈ space N n :=
  rotation_preserves (shift_preserves hn i t) (rotation hn i t) 1
    (fun _ => (mul_one _).symm) hv

theorem orth_mem {U : Hilbert N →ₗᵢ[ℂ] Hilbert N} (h : ∀ v ∈ space N n, U v ∈ space N n)
    (ho : v ∈ (space N n)ᗮ) : U v ∈ (space N n)ᗮ := by
  let f : space N n →ₗ[ℂ] space N n := U.toLinearMap.restrict h
  have s : Function.Surjective f := LinearMap.surjective_of_injective fun _ _ e =>
    Subtype.ext (U.injective (congrArg Subtype.val e))
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  obtain ⟨w,e⟩ := s ⟨u,hu⟩
  have k : U w.val = u := congrArg Subtype.val e
  rw [← k,U.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).mp ho w.val w.property

theorem commute {U : Hilbert N →ₗᵢ[ℂ] Hilbert N} (h : ∀ v ∈ space N n, U v ∈ space N n)
    (v : Hilbert N) : (space N n).starProjection (U v) = U ((space N n).starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (h _ ((space N n).orthogonalProjectionOnto v).property)
  rw [← map_sub]
  exact orth_mem h (Submodule.sub_starProjection_mem_orthogonal v)

theorem gauge_projection (hn : 0 < N) (n : ℕ) (g : Gauge N) (v : Hilbert N) :
    (space N n).starProjection (pull hn g v) = pull hn g ((space N n).starProjection v) :=
  commute (fun _ => pull_mem hn g) v

theorem flow_projection (hn : 0 < N) (n : ℕ) (i : Generator N) (t : ℝ) (v : Hilbert N) :
    (space N n).starProjection (flow hn i t v) =
      flow hn i t ((space N n).starProjection v) :=
  commute (fun _ => flow_mem hn i t) v

theorem project_fixed (n : ℕ) (hv : v ∈ invariant hn) :
    (space N n).starProjection v ∈ invariant hn := by
  intro g
  rw [← gauge_projection,hv g]

end KSVacuum.Physical.Poly
