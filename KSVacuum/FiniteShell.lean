import KSVacuum.PolynomialEigenvalues

/-!
# Energy bounds on a finite shell between two link cutoffs
-/

noncomputable section
open Finset Module
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N n m : ℕ} {hn : 0 < N} {a l u : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {U : E →ₗᵢ[ℂ] States hn .full}

theorem eigen_pair {v : E} (e : kinetic U v = (a:ℂ) • v) (w : E) :
    electric (U v) (U w) = (a:ℂ) * ⟪(U v).val,(U w).val⟫_ℂ := by
  rw [← kinetic_pair,← kinetic_symmetric U,e,inner_smul_left,Complex.conj_ofReal,← U.inner_map_map v w]
  rfl

theorem interval (h : ∀ a : ℝ, ∀ v : E, v ≠ 0 → kinetic U v = (a:ℂ) • v → l ≤ a ∧ a ≤ u)
    (v : E) : l*‖v‖^2 ≤ casimir (U v) ∧ casimir (U v) ≤ u*‖v‖^2 := by
  let t := kinetic_symmetric U
  let b := t.eigenvectorBasis rfl
  have s (i : Fin (finrank ℂ E)) : l ≤ t.eigenvalues rfl i ∧ t.eigenvalues rfl i ≤ u :=
    h _ _ (b.orthonormal.ne_zero i) (t.apply_eigenvectorBasis rfl i)
  have e := Variational.expansion t rfl v
  rw [kinetic_form,Complex.ofReal_re] at e
  rw [e,← b.sum_sq_norm_inner_right v,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (s i).1 (sq_nonneg _),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (s i).2 (sq_nonneg _)⟩

theorem encode_level {v : space N n} (e : kinetic (encode hn n) v = (a:ℂ) • v) :
    IsLevel n a (encode hn n v) :=
  fun w hw => eigen_pair e ⟨w.val,hw⟩

theorem encode_bound (hn : 0 < N) (v : space N n) :
    casimir (encode hn n v) ≤ ceiling N n * ‖v‖^2 := by
  suffices h : ∀ a : ℝ, ∀ v : space N n, v ≠ 0 → kinetic (encode hn n) v = (a:ℂ) • v →
      0 ≤ a ∧ a ≤ ceiling N n from (interval h v).2
  intro a v hv e
  have h := encode_level e
  have ne : encode hn n v ≠ 0 := (map_ne_zero_iff _ (encode hn n).injective).mpr hv
  obtain ⟨w,_,_,rfl⟩ := weight_witness v.property ne h
  exact ⟨sum_nonneg fun _ _ => weight_nonneg _,high v.property ne h⟩

def shell (N m n : ℕ) := space N n ⊓ (space N m)ᗮ

instance finite_shell (N m n : ℕ) : FiniteDimensional ℂ (shell N m n) :=
  Submodule.finiteDimensional_of_le (show shell N m n ≤ space N n from inf_le_left)

def insertShell (hn : 0 < N) (m n : ℕ) : shell N m n →ₗᵢ[ℂ] States hn .full where
  toFun v := ⟨v.val,smooth_of_mem hn v.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem shell_level (hm : m ≤ n) {v : shell N m n}
    (e : kinetic (insertShell hn m n) v = (a:ℂ) • v) :
    IsLevel n a (insertShell hn m n v) := by
  intro w hw
  have p := retained m w
  have q : (dropped (encode hn m) w).val ∈ shell N m n :=
    ⟨(space N n).sub_mem hw (mono hm p),discarded m w⟩
  have k := eigen_pair e ⟨_,q⟩
  have b := electric_orthogonal (v := kept (encode hn m) w)
    (w := insertShell hn m n v) p v.property.2
  have c : ⟪v.val,(kept (encode hn m) w).val⟫_ℂ = 0 := by
    rw [← inner_conj_symm,(Submodule.mem_orthogonal _ _).mp v.property.2 _ p,map_zero]
  rw [← recombine (encode hn m) w,electric_add,b,zero_add,Submodule.coe_add,inner_add_right]
  change _ = _ * (⟪v.val,_⟫_ℂ + _)
  rw [c,zero_add]
  exact k

theorem shell_bound (hm : m ≤ n) {v : States hn .full}
    (hv : v.val ∈ space N n) (ho : v.val ∈ (space N m)ᗮ) :
    weight (m+1)*‖v‖^2 ≤ casimir v := by
  suffices h : ∀ a : ℝ, ∀ v : shell N m n, v ≠ 0 → kinetic (insertShell hn m n) v = (a:ℂ) • v →
      weight (m+1) ≤ a ∧ a ≤ ceiling N n from (interval h ⟨v.val,hv,ho⟩).1
  intro a v hv e
  have h := shell_level hm e
  have ne : insertShell hn m n v ≠ 0 :=
    (map_ne_zero_iff _ (insertShell hn m n).injective).mpr hv
  exact ⟨low v.property.1 ne h v.property.2,high v.property.1 ne h⟩

end KSVacuum.Physical.Poly
