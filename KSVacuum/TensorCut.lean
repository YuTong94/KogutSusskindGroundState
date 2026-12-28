import KSVacuum.LinkBasis

/-!
# Products of one-link polynomials

The total degree on any link is unaffected by all other factors.
A lattice word in turn factors into such one-link polynomials.
-/

noncomputable section
open Finset
open scoped Quaternion
namespace KSVacuum.Physical.Tensor
open Test Haar Quadrature

variable {N n : ℕ} (e : Edge N) {f : Functions₁}

def put : Functions₁ →ₗ[ℂ] Functions N where
  toFun f := ⟨fun U => f (U e),f.continuous.comp (continuous_apply _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def limit (e : Edge N) (n : ℕ) (t : Edge N) := if e = t then n else 0

theorem put_power (d : Fin 4 → ℕ) :
    put e (power d) = ∏ i, coord e (frame4 i) ^ d i := by
  ext1 U
  change power d (U e) = _
  simp only [power,prod_apply,pow_apply]
  rfl

theorem put_mem (h : f ∈ polys n) : put e f ∈ degrees (limit e n) := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,hd,rfl⟩ := hy
    rw [put_power]
    have h₀ (i : Fin 4) := degrees_pow (coordinate_degree (e,i)) (d i)
    have h₁ := degrees_prod (v := fun i => coord e (frame4 i)^d i)
      (r := fun i => d i • count (e,i)) univ h₀
    suffices h₂ : degrees (∑ i, d i • count (e,i)) ≤ degrees (limit e n) from h₂ h₁
    apply Submodule.span_le.mpr
    rintro g ⟨w,hw,rfl⟩
    apply Submodule.subset_span
    refine ⟨w,hw.trans ?_,rfl⟩
    intro t
    by_cases ht : e = t
    · simpa [limit,ht,count] using hd
    simp [limit,count,ht]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

def product (f : Edge N → Functions₁) := ∏ i, put i (f i)

theorem product_apply (f : Edge N → Functions₁) (U : Config N) :
    product f U = ∏ i, f i (U i) := by rw [product,prod_apply]; rfl

theorem product_mem {g : Edge N → Functions₁} (h : ∀ i, g i ∈ polys n) :
    product g ∈ cut N n := by
  apply degrees_cut _ (degrees_prod (r := fun i => limit i n) (v := fun i => put i (g i))
    univ (fun i => put_mem i (h i)))
  intro i
  simp [limit]

def piece : Word N → Edge N → Functions₁
  | [], _ => 1
  | p::w, t => (if p.1 = t then letter p.2 else 1) * piece w t

theorem piece_mem (w : Word N) : piece w e ∈ polys (degree w e) := by
  induction w with
  | nil => exact const_mem _
  | cons p w ih =>
    by_cases h : p.1 = e
    · rw [piece,ite_eq_left h,degree,ite_eq_left h,add_comm]
      exact letter_mul _ ih
    simpa [piece,degree,h] using ih

theorem product_piece (w : Word N) : product (piece w) = word w := by
  induction w with
  | nil => ext1 U; simp [word,product_apply,piece]
  | cons p w ih =>
    rw [word,← ih]
    ext1 U
    rw [product_apply,mul_apply,product_apply]
    simp only [piece,mul_apply,prod_mul_distrib]
    congr 1
    rw [prod_eq_single_of_mem p.1 (mem_univ _) (fun j _ h => by
      rw [ite_eq_right h.symm]; rfl),ite_eq_left rfl]
    rfl

theorem polys_mono {k : ℕ} (h : n ≤ k) : polys n ≤ polys k := by
  apply Submodule.span_le.mpr
  rintro g ⟨d,hd,rfl⟩
  exact Submodule.subset_span ⟨d,hd.trans h,rfl⟩

end KSVacuum.Physical.Tensor
