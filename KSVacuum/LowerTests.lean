import KSVacuum.TerminalGaussian

/-!
# The lower Gaussian ball satisfies the retained tests

The estimates use the actual twist on time links and require no
restriction on its angle. The gap between 0.495 and 0.49 absorbs
the growth of the grid size and the reciprocal terminal spacing.
-/

noncomputable section
open scoped Quaternion
open Real
namespace KSVacuum.Weak
variable {x b d : ℝ} {L N M m : ℕ} {hm : 1 < m}

theorem pair_bound {a b c e : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (he : ‖e‖ = 1) (h : ‖a-1‖ ≤ d/2) (k : ‖b-1‖ ≤ d/2)
    (l : ‖c-1‖ ≤ d/2) (p : ‖e-1‖ ≤ d/2) :
    roundDistance (a*b*star (c*e)) ≤ Real.pi*(2*d) := by
  have h₁ : ‖c*e‖ = 1 := by rw [norm_mul,hc,he,one_mul]
  have h₂ : ‖a*b*star (c*e)‖ = 1 := by
    rw [norm_mul,norm_mul,Quaternion.norm_star,ha,hb,h₁,one_mul,one_mul]
  apply (chord_round h₂).2.trans
  rw [← norm_diff_mul h₁,mul_assoc _ (star _) _,star_unit h₁,mul_one,one_mul]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  have u := norm_sub_le_norm_sub_add_norm_sub a 1 c
  have v := norm_sub_le_norm_sub_add_norm_sub b 1 e
  rw [norm_sub_rev 1 c] at u
  rw [norm_sub_rev 1 e] at v
  linarith only [u,v,norm_chain (b := b) (c := c) ha.le he.le,h,k,l,p]

theorem small_segment {A : Links} (ha : Angular A) (h : ∀ v i, ‖A v i‖ ≤ d)
    (v : Site) (i : Axis) : ‖expLinks A 1 v i - 1‖ ≤ d/2 := by
  rw [expLinks,one_smul]
  exact (angular_exp_dist (ha v i) (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (by linarith [h v i])

theorem small_face {A : Links} (ha : Angular A) (h : ∀ v i, ‖A v i‖ ≤ d) (v : Site) :
    roundDistance (plaquette (expLinks A 1) v) ≤ Real.pi*(2*d) := by
  have e := expLinks_unitary ha 1
  have k := small_segment ha h
  exact pair_bound (e _ _) (e _ _) (e _ _) (e _ _) (k _ _) (k _ _) (k _ _) (k _ _)

theorem small_winding (r : Plan L M) (hr : r.Large) (hl : 0 < L)
    {A : Links} (ha : Angular A) (h : ∀ v i, ‖A v i‖ ≤ d) (i : Axis) :
    ‖r.period Smoothing.profile (expLinks A 1) i - 1‖ ≤ (L:ℝ)^2*d := by
  have e : (15:ℝ)^r.depth ≤ L := (pow_le_pow_left₀ (by norm_num) (by norm_num : (15:ℝ) ≤ 20)
    r.depth).trans (hr.twenty hl)
  have he := (norm_nonneg _).trans (h 0 .x)
  apply ((angular_linkApprox ha h).on_period r Smoothing.profile i).dist.trans
  linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ L*d)]

def mixedFace (U V : Links) (W : Frame) (v : Site) (i : Axis) :=
  U v i * W (move v i 1) * star (W v * V v i)

def timeExp (u : Frame) (w : ℍ) : Frame := fun v => NormedSpace.exp ((1/2:ℝ) • u v) * w

theorem small_mixed {A B : Links} {u : Frame} {w : ℍ}
    (ha : Angular A) (hb : Angular B) (hu : ∀ v, (u v).re = 0) (hw : ‖w‖ = 1)
    (h : ∀ v i, ‖A v i‖ ≤ d) (k : ∀ v i, ‖B v i‖ ≤ d) (l : ∀ v, ‖u v‖ ≤ d)
    (v : Site) (i : Axis) :
    roundDistance (mixedFace (expLinks A 1) (expLinks B 1) (timeExp u w) v i) ≤
      Real.pi*(2*d) := by
  let a := expLinks A 1 v i
  let b := expLinks B 1 v i
  let t (s : Site) := NormedSpace.exp ((1/2:ℝ) • u s)
  have ht (s : Site) : ‖t s‖ = 1 := angular_exp_norm (hu s) _
  have e (s : Site) : ‖t s-1‖ ≤ d/2 :=
    (angular_exp_dist (hu s) (by norm_num : (0:ℝ) ≤ 1/2)).trans (by linarith [l s])
  have hw' : ‖w*b*star w‖ = 1 := by
    rw [norm_mul,norm_mul,Quaternion.norm_star,hw,expLinks_unitary hb,one_mul,one_mul]
  have he : ‖w*b*star w-1‖ ≤ d/2 := by
    rw [← norm_diff_mul hw,mul_assoc _ (star w),star_unit hw,mul_one,one_mul]
    simpa using (show ‖w*b-w*1‖ ≤ d/2 from
      (norm_mul_diff hw _ _).trans_le (small_segment hb k v i))
  have eq : mixedFace (expLinks A 1) (expLinks B 1) (timeExp u w) v i =
      a*t (move v i 1)*star (t v * (w*b*star w)) := by
    change a * (t (move v i 1) * w) * star (t v * w * b) = _
    simp only [star_mul,star_star,mul_assoc]
  rw [eq]
  exact pair_bound (expLinks_unitary ha _ _ _) (ht _) (ht _) hw'
    (small_segment ha h v i) (e _) (e _) he

end KSVacuum.Weak
