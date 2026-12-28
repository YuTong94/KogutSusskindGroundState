import KSVacuum.PolynomialDensity
import KSVacuum.ElectricPair
import KSVacuum.SpinProjection

/-!
# Polynomial bands in the actual product Haar space

All band vectors have strong derivatives. Integration by parts represents
their electric form against any vector in the form domain by a vector in
the same band. Consequently orthogonal projection also splits the energy.
-/

noncomputable section
open Module
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N n k : ℕ} {hn : 0 < N} {f : Functions N}

def space (N n : ℕ) := (cut N n).map (wave N).toLinearMap

instance finite (N n : ℕ) : FiniteDimensional ℂ (space N n) := by
  unfold space
  infer_instance

theorem dimension (N n : ℕ) : finrank ℂ (space N n) ≤ (n+1)^(8*N^2) :=
  (Submodule.finrank_map_le _ _).trans (cut_dimension N n)

theorem mono (h : n ≤ k) : space N n ≤ space N k :=
  Submodule.map_mono (cut_mono h)

theorem of_cut (h : f ∈ cut N n) : wave N f ∈ space N n :=
  ⟨f,h,rfl⟩

def basisWord (hn : 0 < N) (w : Word N) : States hn .full :=
  ⟨wave N (word w),(word_smooth hn w).sobolev⟩

theorem word_pair (w : Word N) (v : States hn .full) :
    electric v (basisWord hn w) = ⟪v.val,wave N (laplace hn (word w))⟫_ℂ := by
  rw [← (word_smooth hn w).pair v,electric]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : partialD hn .full i (basisWord hn w) = wave N (D hn i (word w)) :=
    (wave_derivative hn i ((word_smooth hn w).first i).deriv).deriv
  rw [e]

theorem regular (hn : 0 < N) (h : f ∈ cut N n) :
    ∃ v : States hn .full, v.val = wave N f ∧ ∃ z ∈ space N n,
      ∀ w : States hn .full, electric w v = ⟪w.val,z⟫_ℂ := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,hw,rfl⟩ := hy
    exact ⟨basisWord hn w,rfl,_,of_cut (laplace_mem hn hw),word_pair w⟩
  | zero =>
    refine ⟨0,(map_zero _).symm,0,Submodule.zero_mem _,?_⟩
    intro w
    rw [electric_zero,inner_zero_right]
  | add a b _ _ ha hb =>
    obtain ⟨v,hv,p,hp,h⟩ := ha
    obtain ⟨u,hu,q,hq,l⟩ := hb
    refine ⟨v+u,by rw [Submodule.coe_add,hv,hu,map_add],p+q,Submodule.add_mem _ hp hq,?_⟩
    intro w
    rw [electric_add,h,l,inner_add_right]
  | smul c a _ ha =>
    obtain ⟨v,hv,p,hp,h⟩ := ha
    refine ⟨c • v,by rw [Submodule.coe_smul_of_tower,hv,map_smul],c • p,
      Submodule.smul_mem _ _ hp,?_⟩
    intro w
    rw [electric_smul,h,inner_smul_right]

theorem smooth_of_mem (hn : 0 < N) : space N n ≤ sobolev hn := by
  rintro _ ⟨f,h,rfl⟩
  obtain ⟨v,hv,_⟩ := regular hn h
  exact hv ▸ v.property

def encode (hn : 0 < N) (n : ℕ) : space N n →ₗᵢ[ℂ] States hn .full where
  toFun v := ⟨v.val,smooth_of_mem hn v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem repr {v : States hn .full} (hv : v.val ∈ space N n) :
    ∃ z ∈ space N n, ∀ w : States hn .full, electric w v = ⟪w.val,z⟫_ℂ := by
  obtain ⟨f,h,e⟩ := hv
  obtain ⟨u,hu,z,hz,g⟩ := regular hn h
  have he : u = v := Subtype.ext (hu.trans e)
  exact ⟨z,hz,he ▸ g⟩

theorem electric_orthogonal {v w : States hn .full}
    (hv : v.val ∈ space N n) (hw : w.val ∈ (space N n)ᗮ) : electric w v = 0 := by
  obtain ⟨z,hz,e⟩ := repr hv
  rw [e,← inner_conj_symm,(Submodule.mem_orthogonal _ _).mp hw z hz,map_zero]

theorem retained (n : ℕ) (v : States hn .full) :
    (kept (encode hn n) v).val ∈ space N n :=
  (projection (encode hn n) v).property

theorem discarded (n : ℕ) (v : States hn .full) :
    (dropped (encode hn n) v).val ∈ (space N n)ᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun u hu => dropped_orthogonal (encode hn n) v ⟨u,hu⟩

theorem split (n : ℕ) (v : States hn .full) :
    casimir (kept (encode hn n) v) + casimir (dropped (encode hn n) v) = casimir v := by
  rw [← electric_split (electric_orthogonal (retained n v) (discarded n v)),recombine]

end KSVacuum.Physical.Poly
