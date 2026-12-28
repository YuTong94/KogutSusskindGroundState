import KSVacuum.SlabWeightedTime

/-!
# Interpolating between weighted and unweighted square norms
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {I J : Type} [Fintype I] [Fintype J]
open scoped InnerProductSpace ComplexConjugate
open LinearMap

theorem log_convex (ω : I → ℝ) (u : EuclideanSpace ℂ I) :
    ‖scaleMap (fun i => ω i/2) u‖^2 ≤ ‖u‖*‖scaleMap ω u‖ := by
  let w := exponential (fun i => ω i/2)
  have a : w.up (w.up u) = scaleMap ω u := by
    ext i
    change (exp (ω i/2):ℂ) * ((exp (ω i/2):ℂ)*u i) = (exp (ω i):ℂ)*u i
    rw [← mul_assoc, ← Complex.ofReal_mul, ← exp_add, add_halves]
  change ‖w.up u‖^2 ≤ _
  rw [← norm_self,w.move,a]
  exact norm_inner_le_norm _ _

theorem scale_increase (ω : I → ℝ) (p : ∀ i, 0 ≤ ω i) (u : EuclideanSpace ℂ I) :
    ‖u‖ ≤ ‖scaleMap ω u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖u i‖ ≤ ‖(exp (ω i):ℂ) * u i‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (p i))

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {ω : ZMod N × ZMod N → ℝ} {σ : ZMod m × ZMod m → ℝ}

theorem scale_system (u : System N m) (p : ∀ i, 0 ≤ ω i) (q : ∀ i, 0 ≤ σ i) :
    ‖u‖ ≤ forceSize ((spatialWeight ω σ).up u) := by
  have a := scale_increase (fun i : Fin 3 × ZMod N × ZMod N => ω i.2) (fun _ => p _) u.1
  have b := scale_increase (fun i : Fin 3 × ZMod m × ZMod m => σ i.2) (fun _ => q _) u.2.1
  have e := scale_increase σ q u.2.2
  rw [Prod.norm_def,Prod.norm_def,forceSize]
  apply (max_le_max a (max_le_max b e)).trans
  apply max_le
  · exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  apply max_le
  · exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  exact le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem half_system (u : System N m) (ω : ZMod N × ZMod N → ℝ) (σ : ZMod m × ZMod m → ℝ) :
    ‖(spatialWeight (fun i => ω i/2) (fun i => σ i/2)).up u‖^2 ≤
      ‖u‖ * ‖(spatialWeight ω σ).up u‖ := by
  have aux {J : Type} [Fintype J] (s : J → ℝ) (v : EuclideanSpace ℂ J)
      (a : ‖v‖ ≤ ‖u‖) (b : ‖scaleMap s v‖ ≤ ‖(spatialWeight ω σ).up u‖) :
      ‖scaleMap (fun j => s j/2) v‖^2 ≤ ‖u‖ * ‖(spatialWeight ω σ).up u‖ :=
    (log_convex s v).trans (mul_le_mul a b (norm_nonneg _) (norm_nonneg _))
  have pair {A C : Type} [NormedAddCommGroup A] [NormedAddCommGroup C] (x : A × C)
      {z : ℝ} (a : ‖x.1‖^2 ≤ z) (b : ‖x.2‖^2 ≤ z) : ‖x‖^2 ≤ z := by
    rw [Prod.norm_def]
    rcases le_total ‖x.1‖ ‖x.2‖ with l | l
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]
  let v := (spatialWeight ω σ).up u
  refine pair _ ?_ ?_
  · exact aux (fun j : Fin 3 × ZMod N × ZMod N => ω j.2) u.1
      (norm_fst_le u) (norm_fst_le v)
  refine pair _ ?_ ?_
  · exact aux (fun j : Fin 3 × ZMod m × ZMod m => σ j.2) u.2.1
      ((norm_fst_le u.2).trans (norm_snd_le u))
      ((norm_fst_le v.2).trans (norm_snd_le v))
  exact aux σ u.2.2 ((norm_snd_le u.2).trans (norm_snd_le u))
    ((norm_snd_le v.2).trans (norm_snd_le v))

end KSVacuum.Uneven.Slab
