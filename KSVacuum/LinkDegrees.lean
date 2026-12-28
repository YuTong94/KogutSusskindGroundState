import KSVacuum.PolynomialDimension

/-!
# Keeping track of degrees separately by link

Tensor products of the grid weights have degree at most 4k at
each link, independently of the number of links.
-/

noncomputable section
open Finset
namespace KSVacuum.Quadrature
open Physical Physical.Test Haar

variable {N k : ℕ} {w : Word N} {p q : Edge N → ℕ} {f g : Functions N}

def degrees (p : Edge N → ℕ) : Submodule ℂ (Functions N) :=
  Submodule.span ℂ {f | ∃ w : Word N, degree w ≤ p ∧ f = word w}

theorem degrees_cut (h : ∀ e, p e ≤ k) : degrees p ≤ cut N k := by
  apply Submodule.span_le.mpr
  rintro f ⟨w,hw,rfl⟩
  exact word_mem fun e => (hw e).trans (h e)

theorem degrees_one (p : Edge N → ℕ) : (1 : Functions N) ∈ degrees p :=
  Submodule.subset_span ⟨[],fun _ => Nat.zero_le _,rfl⟩

theorem degrees_word_mul (h : degree w ≤ p) (hg : g ∈ degrees q) :
    word w * g ∈ degrees (p+q) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    rw [← word_append]
    exact Submodule.subset_span ⟨_,fun e => by
      rw [degree_append]; exact Nat.add_le_add (h e) (hv e),rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem degrees_mul (hf : f ∈ degrees p) (hg : g ∈ degrees q) :
    f*g ∈ degrees (p+q) := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,h,rfl⟩ := hy
    exact degrees_word_mul h hg
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem degrees_pow (hf : f ∈ degrees p) (j : ℕ) : f^j ∈ degrees (j • p) := by
  induction j with
  | zero => rw [pow_zero]; exact degrees_one _
  | succ j ih => rw [pow_succ,succ_nsmul]; exact degrees_mul ih hf

theorem degrees_prod {ι : Type} (s : Finset ι) {v : ι → Functions N} {r : ι → Edge N → ℕ}
    (h : ∀ i, v i ∈ degrees (r i)) :
    ∏ i ∈ s, v i ∈ degrees (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact degrees_one _
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi]; exact degrees_mul (h i) ih

def count (t : Position N) (e : Edge N) := if t.1 = e then 1 else 0

theorem coordinate_degree (t : Position N) :
    coord t.1 (frame4 t.2) ∈ degrees (count t) := by
  apply Submodule.subset_span
  refine ⟨[(t.1,frame4 t.2)],?_,by simp [word,atom]⟩
  intro e
  simp [degree,count]

theorem tensor_degree {v : Position N → Functions N} (h : ∀ t, v t ∈ degrees (k • count t)) :
    ∏ t, v t ∈ cut N (4*k) := by
  apply degrees_cut _ (degrees_prod univ h)
  intro e
  rw [Finset.sum_apply,Fintype.sum_prod_type]
  simp [count,mul_comm]

end KSVacuum.Quadrature
