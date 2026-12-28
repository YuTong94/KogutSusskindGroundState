import KSVacuum.EllipticSmooth

/-!
# Uniform smoothing of the radial slab traces, with one spatial derivative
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

theorem Rows.smoothing (p : 0 ≤ α) (h : Rows k α C A) (g : Smoothing k α L D)
    (q : 0 ≤ L) : Smoothing k α (C*L) (A.comp D) := by
  intro y v
  rw [mul_div_assoc,mul_assoc]
  exact h.pointwise p (g y v) (by positivity)

theorem Smoothing.limit {F : ℕ → Nodes N →ₗ[ℂ] Nodes N}
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (A x)))
    (b : ∀ᶠ n in atTop, Smoothing k α C (F n)) : Smoothing k α C A := by
  intro y v z
  have a := ((PiLp.continuous_apply 2 (fun _ : Site N => ℂ) z).tendsto _).comp (h v)
  exact le_of_tendsto (a.norm.const_mul _) (b.mono fun n q => q y v z)

structure SmoothTrace (k : ℕ) (α C : ℝ) (A : Nodes N →ₗ[ℂ] Nodes N) : Prop where
  value : Smoothing k α C A
  diff : ∀ i, Smoothing k α C ((difference k i N).comp A)

theorem SmoothTrace.limit {F : ℕ → Nodes N →ₗ[ℂ] Nodes N}
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (A x)))
    (b : ∀ᶠ n in atTop, SmoothTrace k α C (F n)) : SmoothTrace k α C A := by
  refine ⟨Smoothing.limit h (b.mono fun _ g => g.value),fun i => ?_⟩
  exact Smoothing.limit (F := fun n => (difference k i N).comp (F n))
    (fun x => ((difference k i N).continuous_of_finiteDimensional.tendsto _).comp (h x))
    (b.mono fun _ g => g.diff i)

def traceCost (B : ℝ) := (1+128*cap B)*productCost B * pairCost B

theorem traceCost_pos (hb : 0 < B) : 0 < traceCost B :=
  mul_pos (mul_pos (by have := cap_pos hb; positivity) (productCost_pos _)) (pairCost_pos _)

theorem strip_pair (s : ℕ → ℝ) {n : ℕ} (q : 2 ≤ n) :
    radial k N (product s 0 n) =
    (partialProduct k N s 0 (Ico 2 n)).comp (radial k N (pair s)) := by
  rw [partialProduct,← radial_comp]
  congr 1
  funext p
  unfold product pair
  rw [← prod_range_mul_prod_Ico _ q,mul_comm]
  simp only [prod_range_succ,prod_range_zero,one_mul,mix_zero]

theorem strip_third (s : ℕ → ℝ) {n : ℕ} (q : 3 ≤ n) :
    partialProduct k N s 0 (Ico 2 n) =
    (radial k N (normalized (s 2))).comp (partialProduct k N s 0 (Ico 3 n)) := by
  rw [partialProduct,partialProduct,← radial_comp]
  congr 1
  funext p
  rw [prod_eq_prod_Ico_succ_bot (show 2 < n from q),mix_zero]

theorem smooth_finite (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (h : Poles B s)
    (l : Capped B s) {n : ℕ} (hn : 3 ≤ n) :
    SmoothTrace k α (traceCost B) (radial k N (product s 0 n)) := by
  have p := pair_smoothing hk q r h l
  have a := productCost_pos B
  have u := cap_pos r.positive
  have b := (pairCost_pos B).le
  have j (S : Finset ℕ) : Rows k α (productCost B) (partialProduct k N s 0 S) :=
    h.rows r hk ⟨le_rfl,zero_le_one⟩ S
  rw [strip_pair s (by omega : 2 ≤ n)]
  constructor
  · apply Rows.smoothing r.pos.le _ p b
    exact (j _).mono (by nlinarith)
  intro i
  rw [← LinearMap.comp_assoc]
  apply Rows.smoothing r.pos.le _ p b
  rw [strip_third s hn,← LinearMap.comp_assoc]
  exact Rows.comp r.pos.le (Rows.mono (normalized_derivative r hk (h.admissible 2) i)
    (show 128*s 2 ≤ 1+128*cap B by linarith [l 2 le_rfl])) (j _) a.le

theorem smooth_limit (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (h : Poles B s)
    (l : Capped B s) {F : ℝ → ℝ}
    (p : ∀ x, 0 ≤ x → Tendsto (fun n => product s 0 n x) atTop (𝓝 (F x))) :
    SmoothTrace k α (traceCost B) (radial k N F) := by
  apply SmoothTrace.limit (limit_radial (u := product s 0) p k)
  exact (eventually_ge_atTop 3).mono fun _ hn => smooth_finite hk q r h l hn

theorem smooth_damp (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (hc : 0 < c) (l : scale c ≤ B) :
    SmoothTrace k α (traceCost B) (radial k N (fun p => damp (c*p))) :=
  smooth_limit hk q r (ordinary hc ((scale_c hc).trans l)) (ordinary_cap hc l)
    (fun _ hp => damp_limit hc hp)

theorem smooth_reflect (hk : 0 < k) (q : k ≤ N) (r : Rate B α)
    (hc : 0 < c) (l : scale c ≤ B) :
    SmoothTrace k α (traceCost B) (radial k N (fun p => reflect (c*p))) :=
  smooth_limit hk q r (odd_poles hc ((scale_c hc).trans l)) (odd_cap hc l)
    (fun _ hp => reflect_limit hc hp)

end KSVacuum.Uneven.Slab.Elliptic
