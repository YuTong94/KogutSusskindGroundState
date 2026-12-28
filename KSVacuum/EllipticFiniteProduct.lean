import KSVacuum.EllipticSequence

/-!
# Uniform weighted row estimates for arbitrary finite subproducts
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}

theorem radial_one (k N : ℕ) [NeZero N] :
    radial k N (fun _ => 1) = LinearMap.id := by
  refine LinearMap.ext fun x => (freq N).injective ?_
  funext i j
  rw [radial_freq,Complex.ofReal_one,one_mul,LinearMap.id_apply]

theorem radial_comp (k N : ℕ) [NeZero N] (f g : ℝ → ℝ) :
    radial k N (fun p => f p * g p) = (radial k N f).comp (radial k N g) := by
  refine LinearMap.ext fun x => (freq N).injective ?_
  funext i j
  rw [LinearMap.comp_apply,radial_freq,radial_freq,radial_freq,Complex.ofReal_mul,mul_assoc]

theorem radial_normalized (k N : ℕ) [NeZero N] (a : ℝ) :
    radial k N (normalized a) = normalizedOp k N a := by
  refine LinearMap.ext fun x => (freq N).injective ?_
  funext i j
  rw [normalizedOp,LinearMap.smul_apply,massiveInv,map_smul,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,radial_freq,radial_freq,normalized,div_eq_mul_inv,Complex.ofReal_mul,mul_assoc]

theorem radial_mix (k N : ℕ) [NeZero N] (t a : ℝ) :
    radial k N (mix t a) = mixedOp k N t a := by
  refine LinearMap.ext fun x => (freq N).injective ?_
  funext i j
  rw [mixedOp,← radial_normalized,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.smul_apply,map_add,map_smul,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,radial_freq,mix,Complex.ofReal_add,
    Complex.ofReal_mul,add_mul,mul_assoc]

def partialProduct (k N : ℕ) [NeZero N] (s : ℕ → ℝ) (t : ℝ) (S : Finset ℕ) :=
  radial k N fun p => ∏ i ∈ S, mix t (s i) p

theorem finite_shield (hk : 0 < k) (h : Poles B s) (p : α ∈ Set.Icc (0:ℝ) 1)
    (q : ∀ i, 2*α ≤ s i) (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Finset ℕ) :
    Shielded k α (exp (∑ i ∈ S, 4*α^2/(s i)^2)) (partialProduct k N s t S) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty,exp_zero,partialProduct,prod_empty,radial_one]
    exact Shielded.id _ _
  | @insert i S m ih =>
    have v : partialProduct k N s t (insert i S) =
        (mixedOp k N t (s i)).comp (partialProduct k N s t S) := by
      unfold partialProduct
      simp only [prod_insert m]
      exact (radial_comp k N (mix t (s i)) _).trans (by rw [radial_mix])
    rw [v,sum_insert m,exp_add]
    exact (mixed_shield hk (h.pos _) p.1 p.2 (q i) ht).comp ih (exp_pos _).le

theorem Rows.mono (h : Rows k α C A) (l : C ≤ L) : Rows k α L A := fun z => (h z).trans l

theorem finite_rows (hk : 0 < k) (h : Poles B s) (p : α ∈ Set.Icc (0:ℝ) 1)
    (q : ∀ i, 2*α ≤ s i) (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Finset ℕ) :
    Rows k α (productCost B) (partialProduct k N s t S) :=
  (finite_shield hk h p q ht S).rows.mono (h.price p S)

end KSVacuum.Uneven.Slab.Elliptic
