import KSVacuum.EllipticFiniteProduct

/-!
# Passing weighted row bounds to limits on a fixed finite spectrum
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
open Filter
open scoped Topology

theorem limit_radial {u : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (h : ∀ p, 0 ≤ p → Tendsto (fun n => u n p) atTop (𝓝 (w p)))
    (k : ℕ) (v : Nodes N) :
    Tendsto (fun n => radial k N (u n) v) atTop (𝓝 (radial k N w v)) := by
  let V := fun (f : ℝ → ℝ) (i j : ZMod N) => (f (fineWave k i j):ℂ) * freq N v i j
  have q : Tendsto (fun n => V (u n)) atTop (𝓝 (V w)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr fun j => ?_)
    have g := (Complex.continuous_ofReal.tendsto _).comp (h _ (fineWave_nonneg k i j))
    exact g.mul_const (freq N v i j)
  have g : Continuous ((freq N).symm : CPlane N → Nodes N) :=
    (freq N).symm.toLinearMap.continuous_of_finiteDimensional
  exact (g.tendsto (V w)).comp q

theorem limit_rows {F : ℕ → Nodes N →ₗ[ℂ] Nodes N}
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (A x)))
    (b : ∀ᶠ n in atTop, Rows k α C (F n)) : Rows k α C A := by
  intro z
  have j (x : Site N) : Tendsto (fun n => exp (profile k α z x) * ‖entry (F n) z x‖)
      atTop (𝓝 (exp (profile k α z x) * ‖entry A z x‖)) := by
    have a := ((PiLp.continuous_apply 2 (fun _ : Site N => ℂ) z).tendsto _).comp (h (basis x))
    exact a.norm.const_mul _
  apply le_of_tendsto (tendsto_finsetSum _ (fun i _ => j i))
  exact b.mono fun n q => q z

theorem limit_product (h : Poles B s) (r : Rate B α) (hk : 0 < k)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {w : ℝ → ℝ}
    (l : ∀ p, 0 ≤ p → Tendsto (fun n => product s t n p) atTop (𝓝 (w p))) :
    Rows k α (productCost B) (radial k N w) := by
  apply limit_rows (limit_radial (u := product s t) l k)
  refine Eventually.of_forall fun n => finite_rows hk h ⟨r.pos.le,by linarith [r.small]⟩
    (fun i => ?_) ht (range n)
  linarith only [r.mass (h.admissible i),r.pos]

theorem radial_smul (k N : ℕ) [NeZero N] (t : ℝ) (f : ℝ → ℝ) :
    radial k N (fun p => t * f p) = (t:ℂ) • radial k N f := by
  refine LinearMap.ext fun v => (freq N).injective ?_
  funext i j
  rw [LinearMap.smul_apply,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    radial_freq,radial_freq,Complex.ofReal_mul,mul_assoc]

theorem Rows.smul (h : Rows k α C A) (t : ℂ) : Rows k α (‖t‖*C) (t • A) := by
  intro z
  apply le_trans _ (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  simp only [entry,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,norm_mul,mul_left_comm]

theorem bridge_rows (hk : 0 < k) (r : Rate B α) (hc : 0 < c) (l : c ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rows k α (productCost B) (radial k N (fun p => bridge t (c*p))) := by
  refine limit_rows (F := fun n => radial k N (fun p => t*product (mass c) t n p))
    (limit_radial (fun _ p => bridge_limit hc p ht.1) k) ?_
  refine Eventually.of_forall fun n => ?_
  rw [radial_smul]
  have u : Rows k α (productCost B) (partialProduct k N (mass c) t (range n)) :=
    finite_rows hk (ordinary hc l) ⟨r.pos.le,by linarith [r.small]⟩
      (fun i => by linarith only [r.mass (ordinary_admissible hc l i),r.pos]) ht (range n)
  apply (u.smul (t:ℂ)).mono
  rw [Complex.norm_real,norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (productCost_pos B).le ht.2

end KSVacuum.Uneven.Slab.Elliptic
