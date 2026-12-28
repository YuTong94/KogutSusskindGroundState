import KSVacuum.EllipticRowAlgebra

/-!
# A weighted derivative on a selected massive factor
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

theorem normalized_derivative (r : Rate B α) (hk : 0 < k) (q : Admissible B a)
    (i : Fin 3) : DiffRows k N i α (128*a) (normalized a) := by
  apply rows_of_test
  intro z v g
  have d : Away v k z 0 := by
    intro x _
    rw [mul_zero]
    exact (PlaneGrid N).nonneg _ _
  have y := (difference_away hk q.1 (by linarith only [r.small,r.pos])
    (by linarith only [r.mass q,r.pos]) le_rfl zero_le_one g d i).1
  rw [LinearMap.comp_apply,radial_normalized,normalizedOp,LinearMap.smul_apply,map_smul,
    PiLp.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,norm_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left y q.1.le]

theorem Rate.bound (r : Rate B α) : α ∈ Set.Icc (0:ℝ) 1 := ⟨r.pos.le,by linarith [r.small]⟩

theorem Poles.rows (h : Poles B s) (r : Rate B α) (hk : 0 < k)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Finset ℕ) :
    Rows k α (productCost B) (partialProduct k N s t S) :=
  finite_rows hk h r.bound
    (fun i => by linarith only [r.mass (h.admissible i),r.pos]) ht S

theorem normalized_rows (r : Rate B α) (hk : 0 < k) (h : Poles B s) (n : ℕ) :
    Rows k α (productCost B) (radial k N (normalized (s n))) := by
  have q : partialProduct k N s 0 {n} = radial k N (normalized (s n)) := by
    simp [partialProduct,mix_zero]
  exact q ▸ h.rows (N := N) r hk ⟨le_rfl,zero_le_one⟩ {n}

theorem mass_upper (hc : 0 < c) (l : scale c ≤ B) (n : ℕ) :
    mass c n ≤ π*B*((n:ℝ)+1) := by
  have q := (inv_le_scale hc).trans l
  unfold mass
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ ((n:ℝ)+1)*π)).trans_eq (by ring)

def derivativeCost (B : ℝ) := 128*π*B*(1+productCost B * productCost B)

theorem derivativeCost_pos (b : 0 < B) : 0 < derivativeCost B := by
  have := productCost_pos B
  unfold derivativeCost
  positivity

theorem picked (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (l : scale c ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin 3) (j n : ℕ) (S : Finset ℕ) :
    DiffRows k N i α (derivativeCost B*((j:ℝ)+1))
      (fun p => normalized (mass c j) p * normalized (mass c n) p *
        ∏ a ∈ S, mix t (mass c a) p) := by
  have h := ordinary hc ((scale_c hc).trans l)
  have p := productCost_pos B
  have q := normalized_derivative (N := N) r hk (h.admissible j) i
  apply ((q.mul r.pos.le (normalized_rows r hk h n) p.le).mul r.pos.le
    (h.rows r hk ht S) p.le).mono
  unfold derivativeCost
  have z := r.positive
  linarith only [mul_le_mul_of_nonneg_right (mass_upper hc l j) (sq_nonneg (productCost B)),
    show 0 ≤ π*B*((j:ℝ)+1) by positivity]

end KSVacuum.Uneven.Slab.Elliptic
