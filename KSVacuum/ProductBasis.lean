import KSVacuum.TensorCut

/-!
# Product basis of the full cutoff

The basis vectors are genuine finite-energy vectors in product Haar
L². The spanning argument expands the polynomial on each edge and
does not need a dimension formula for spherical harmonics.
-/

noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Test Haar Poly

abbrev Multi (N n : ℕ) := Edge N → Idx n
variable {N n : ℕ} (hn : 0 < N)

def psi (i : Multi N n) : Functions N := product (fun e => phi (i e))

theorem psi_apply (i : Multi N n) (U : Config N) :
    psi i U = ∏ e, phi (i e) (U e) := product_apply _ _

theorem psi_mem (i : Multi N n) : psi i ∈ cut N n := product_mem fun _ => phi_mem _

theorem psi_span (N n : ℕ) :
    cut N n ≤ Submodule.span ℂ (Set.range (psi (N := N) (n := n))) := by
  apply Submodule.span_le.mpr
  rintro f ⟨w,hw,rfl⟩
  choose c hc using fun e => expand (polys_mono (hw e) (piece_mem e w))
  have k : word w = ∑ i : Multi N n, (∏ e, c e (i e)) • psi i := by
    rw [← product_piece w]
    ext1 U
    rw [product_apply]
    simp_rw [hc,Fintype.prod_sum]
    rw [sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [prod_mul_distrib,smul_apply,smul_eq_mul,psi_apply]
  rw [k]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

def state (i : Multi N n) : band hn .full n :=
  ⟨wave N (psi i),of_cut (psi_mem i),smooth_of_mem hn (of_cut (psi_mem i))⟩

theorem ortho (n : ℕ) : Orthonormal ℂ (state (n := n) hn) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  change ⟪wave N (psi i),wave N (psi j)⟫_ℂ = _
  rw [L2.inner_def]
  let f (e : Edge N) (q : GroupQ) := phi (j e) q * conj (phi (i e) q)
  calc
    _ = ∫ U, ∏ e, f e (U e) ∂law N := by
      apply integral_congr_ae
      filter_upwards [wave_value (psi i),wave_value (psi j)] with U a b
      rw [a,b,RCLike.inner_apply,psi_apply,psi_apply,map_prod,← prod_mul_distrib]
    _ = ∏ e, (if i e = j e then (1:ℂ) else 0) := by
      rw [integral_fintype_prod_eq_prod (E := fun _ : Edge N => GroupQ) f]
      exact prod_congr rfl fun e _ => phi_ortho _ _
    _ = _ := by
      by_cases h : i = j
      · simp [h]
      obtain ⟨e,he⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      exact prod_eq_zero (mem_univ e) (ite_eq_right he)

theorem spanning (n : ℕ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (state (n := n) hn)) := by
  intro v _
  let S := Submodule.span ℂ (Set.range (state (n := n) hn))
  obtain ⟨f,hf,h⟩ := Quadrature.represents v
  have g : wave N f ∈ S.map (band hn .full n).subtype := by
    apply (show Submodule.span ℂ (Set.range (psi (N := N) (n := n))) ≤
      (S.map (band hn .full n).subtype).comap (wave N).toLinearMap from ?_) (psi_span N n hf)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨state hn i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  obtain ⟨u,hu,e⟩ := g
  exact (show u = v from Subtype.ext (e.trans h)) ▸ hu

def fullBasis (n : ℕ) : OrthonormalBasis (Multi N n) ℂ (band hn .full n) :=
  OrthonormalBasis.mk (ortho hn n) (spanning hn n)

theorem fullBasis_apply (i : Multi N n) : fullBasis hn n i = state hn i := by
  rw [fullBasis,OrthonormalBasis.coe_mk]

end KSVacuum.Physical.Tensor
