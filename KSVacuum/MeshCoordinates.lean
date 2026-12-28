import KSVacuum.MeshVolume

/-!
# Transforming the free-coordinate integral to sampled normal coordinates
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

open Haar MeasureTheory
variable {t : ℝ} {n : ℕ}

theorem expand_inner {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (x y : ι → ℝ) :
    ⟪expand b x,expand b y⟫_ℝ = ∑ i, x i * y i := by
  rw [← b.sum_inner_mul_inner (expand b x) (expand b y)]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm (expand b y) (b i),expand_coeff,expand_coeff]

theorem expand_unique {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (x : ι → ℝ) (v : E)
    (h : ∀ i, x i = ⟪v,b i⟫_ℝ) : expand b x = v := by
  unfold expand
  conv_rhs => rw [← b.sum_repr v]
  exact sum_congr rfl fun i _ => by rw [h,OrthonormalBasis.repr_apply_apply,real_inner_comm]

def radius (δ : ℝ) (i : Index N) := √δ * √(ratio (length hn r δ i))

def jac (δ : ℝ) := ∏ i, radius hn r δ i

theorem radius_pos (hd : 0 < δ) (i : Index N) : 0 < radius hn r δ i :=
  mul_pos (sqrt_pos.mpr hd) (sqrt_pos.mpr (zero_lt_one.trans_le (ratio_ge (length_ge hn r hd i))))

theorem radius_sq (hd : 0 < δ) (i : Index N) :
    (radius hn r δ i)^2 = δ * ratio (length hn r δ i) := by
  rw [radius,mul_pow,sq_sqrt hd.le,sq_sqrt (zero_le_one.trans (ratio_ge (length_ge hn r hd i)))]

theorem jac_pos (hd : 0 < δ) : 0 < jac hn r δ := prod_pos fun i _ => radius_pos hn r hd i

def mapModes (δ α : ℝ) := changeModes (basis hn r 0) (radius hn r δ) (modes hn r δ α)

theorem map_coeff (δ α : ℝ) (x : Index N → ℝ) (i : Index N) :
    mapModes hn r δ α x i = radius hn r δ i * ⟪expand (modes hn r δ α) x,basis hn r 0 i⟫_ℝ :=
  change_modes _ _ _ _ _

theorem det_map (hd : 0 < δ) (α : ℝ) :
    |(mapModes hn r δ α).det| = jac hn r δ :=
  det_modes _ _ _ (radius_pos hn r hd)

theorem radius_inner (δ : ℝ) (v : Space N) (i : Index N) :
    ⟪√δ • spread hn r δ v,basis hn r 0 i⟫_ℝ =
      radius hn r δ i * ⟪v,basis hn r 0 i⟫_ℝ := by
  refine (real_inner_smul_left (spread hn r δ v) (basis hn r 0 i) (√δ)).trans ?_
  rw [spread,scale_coeff,radius,mul_assoc]

theorem expanded (δ α : ℝ) (x : Index N → ℝ) :
    expand (basis hn r 0) (mapModes hn r δ α x) =
      √δ • spread hn r δ (expand (modes hn r δ α) x) := by
  apply expand_unique
  intro i
  rw [map_coeff,radius_inner]

theorem seam_identity (δ α : ℝ) (g : GroupQ) (x : Index N → ℝ) :
    mapModes hn r δ α (Colour.seam hn r g δ α x) =
      induced (basis hn r 0) (Colour.rotation hn g) (mapModes hn r δ α x) := by
  have e : expand (modes hn r δ α) (Colour.seam hn r g δ α x) =
      Colour.rotation hn g (expand (modes hn r δ α) x) :=
    expand_unique _ _ _ (fun _ => rfl)
  have k := Colour.free_scale hn r g (expand (modes hn r δ α) x)
    (fun y => √(ratio (δ*y)))
  change spread hn r δ (Colour.rotation hn g _) = Colour.rotation hn g (spread hn r δ _) at k
  funext i
  rw [map_coeff,e,induced,expanded,map_smul,← k,radius_inner]

end KSVacuum.Oscillator.Mesh
