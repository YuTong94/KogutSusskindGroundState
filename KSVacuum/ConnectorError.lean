import KSVacuum.Velocity

/-!
# Cancellation of the two connector derivatives

The two generators are averaged separately. Subtracting the induced gauge
leaves each generator multiplied by the deviation of that word from its
mean. This isolates the term of order curvature before any norm bound.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum

section
variable {ι : Type*} [Fintype ι]

theorem avg_mul_right (v : ι → ℍ) (q : ℍ) : avg (fun i => v i * q) = avg v * q := by
  simp only [avg, smul_mul_assoc, Finset.sum_mul]

theorem avg_mul_left (v : ι → ℍ) (q : ℍ) : avg (fun i => q * v i) = q * avg v := by
  simp only [avg, mul_smul_comm, Finset.mul_sum]

theorem avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  simp only [avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avg_scale (c : ℝ) (f : ι → ℝ) : avg (fun i => c * f i) = c * avg f := by
  simp only [avg, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem avg_swap {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    ∑ k ∈ s, avg (f k) = avg (fun i => ∑ k ∈ s, f k i) := by
  simp only [avg, ← Finset.smul_sum]
  rw [Finset.sum_comm]

theorem avg_sq_norm [Nonempty ι] (f : ι → ℍ) : ‖avg f‖^2 ≤ avg (fun i => ‖f i‖^2) := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  conv_rhs => unfold avg
  rw [smul_eq_mul, le_inv_mul_iff₀ hc]
  exact avg_energy f

def pathMean (f : ι → Path) : Path := fun t => avg fun i => f i t

theorem pathMean_deriv {f : ι → Path} (h : ∀ i, Motion (f i)) :
    HasDerivAt (pathMean f) (avg fun i => deriv (f i) 0) 0 :=
  (HasDerivAt.fun_sum (fun i _ => (h i).diff.hasDerivAt)).fun_const_smul _

theorem velocity_mean {f : ι → Path} (h : ∀ i, Motion (f i)) (u v : ι → ℍ) (l r : ℍ) :
    velocity (pathMean f) (l + avg u) (r + avg v) =
    avg (fun i => velocity (f i) l r - u i * pathMean f 0 + pathMean f 0 * v i) := by
  rw [avg_add, avg_sub, avg_mul_right, avg_mul_left]
  simp only [velocity, (pathMean_deriv h).deriv, avg_sub, avg_mul_right, avg_mul_left,
    add_mul, mul_add]
  unfold pathMean
  abel

end

def excursion (f g k : Path) : Path := fun t => f t * g t * star (k t)

theorem motion_excursion {f g k : Path} (hf : Motion f) (hg : Motion g) (hk : Motion k) :
    Motion (excursion f g k) := (hf.mul hg).mul hk.reverse

theorem velocity_excursion {f g k : Path} (hf : Motion f) (hg : Motion g) (hk : Motion k)
    (l m : ℍ) {n r : ℍ} (hn : Skew n) (hr : Skew r) (y : ℍ) :
    velocity (excursion f g k) l r - generator f l m * y + y * generator k r n =
      f 0 * velocity g m n * star (k 0) +
        generator f l m * (excursion f g k 0 - y) -
        (excursion f g k 0 - y) * generator k r n := by
  unfold excursion
  rw [(hf.mul hg).velocity_mul hk.reverse l n r, hf.velocity_mul hg l m n,
    hk.velocity_reverse hr hn, hk.generator_reverse hr hn, ← hf.generator_apply l m]
  simp only [add_mul, mul_sub, sub_mul, mul_assoc, mul_neg]
  abel

theorem weighted_three (w a b t : ℝ) (ht : 0 ≤ t) :
    (w + t*a + t*b)^2 ≤ (1+2*t)*(w^2 + t*(a^2 + b^2)) := by
  have e : 0 ≤ t*((w-a)^2 + (w-b)^2) + t^2*(a-b)^2 := by positivity
  linarith

theorem excursion_bound {f g k : Path} (hf : Motion f) (hg : Motion g) (hk : Motion k)
    (l m : ℍ) {n r : ℍ} (hn : Skew n) (hr : Skew r)
    {y : ℍ} {t : ℝ} (ht : ‖excursion f g k 0 - y‖ ≤ t) :
    ‖velocity (excursion f g k) l r - generator f l m * y + y * generator k r n‖^2 ≤
      (1+2*t)*(‖velocity g m n‖^2 + t*(‖velocity f l m‖^2 + ‖velocity k r n‖^2)) := by
  have t0 := (norm_nonneg _).trans ht
  rw [velocity_excursion hf hg hk l m hn hr]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    (weighted_three ‖velocity g m n‖ ‖velocity f l m‖ ‖velocity k r n‖ t t0)
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul, norm_mul, norm_mul, Quaternion.norm_star, hf.unit, hk.unit,
      one_mul, mul_one, hf.norm_generator, mul_comm ‖velocity f l m‖]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  · rw [norm_mul, hk.norm_generator]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A single normalized average with arbitrary skew endpoint generators.
The two middle generators may depend on the sampled offset. -/
theorem normalized_excursion_bound {f g k : ι → Path}
    (hf : ∀ i, Motion (f i)) (hg : ∀ i, Motion (g i)) (hk : ∀ i, Motion (k i))
    {l r : ℍ} (hl : Skew l) (hr : Skew r) {m n : ι → ℍ}
    (hm : ∀ i, Skew (m i)) (hn : ∀ i, Skew (n i))
    (p : Profile) (s : Path) {t : ℝ}
    (Y : Path) (he : Y = pathMean (fun i => excursion (f i) (g i) (k i)))
    (hY : 3/5 < ‖Y 0‖)
    (ht : ∀ i, ‖excursion (f i) (g i) (k i) 0 - Y 0‖ ≤ t) :
    (‖Y 0‖ * ‖velocity (fun x => p.normalize (Y x) (s x))
      (l + avg (fun i => generator (f i) l (m i)))
      (r + avg (fun i => generator (k i) r (n i)))‖)^2 ≤
      (1+2*t) * (avg (fun i => ‖velocity (g i) (m i) (n i)‖^2) +
      t * (avg (fun i => ‖velocity (f i) l (m i)‖^2) +
        avg (fun i => ‖velocity (k i) r (n i)‖^2))) := by
  subst Y
  have hd (i : ι) := motion_excursion (hf i) (hg i) (hk i)
  have hu := hl.add (Skew.average fun i => (hf i).skew_generator hl (hm i))
  have hv := hr.add (Skew.average fun i => (hk i).skew_generator hr (hn i))
  have h0 := p.velocity_normalize_le s (pathMean_deriv hd).differentiableAt hY hu hv
  refine (pow_le_pow_left₀ (by positivity) h0 2).trans ?_
  rw [velocity_mean hd]
  apply (avg_sq_norm _).trans
  rw [← avg_add, ← avg_scale, ← avg_add, ← avg_scale]
  exact avg_mono fun i => excursion_bound (hf i) (hg i) (hk i) l (m i) (hn i) hr (ht i)

end
end KSVacuum
