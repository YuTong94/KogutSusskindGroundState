import KSVacuum.RectFiberControl

/-!
# Positive parent and free radii uniform over all volumes of a fixed pitch
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}

structure Window (k : ℕ) where
  star : Patch k
  parent : ℝ
  free : ℝ
  parent_pos : 0 < parent
  box : LinkBox free
  enough : (5*(k:ℝ)+1)*(3*free) + areaBound k parent ≤ star.free

theorem window_exists (L : Patch k) : ∃ w : Window k, w.star = L := by
  obtain ⟨u,b⟩ := link_box
  have e : ContinuousAt (fun t : ℝ => (5*(k:ℝ)+1)*(3*t) + areaBound k t) 0 := by
    unfold areaBound
    fun_prop
  have h : (5*(k:ℝ)+1)*(3*0) + areaBound k 0 < L.free := by
    simpa [areaBound] using L.free_pos
  obtain ⟨r,hr,g⟩ := Metric.eventually_nhds_iff.mp (e.eventually (gt_mem_nhds h))
  let t := min u (r/2)
  have w : t ≤ u := min_le_left _ _
  have p : 0 < t := lt_min b.pos (by positivity)
  have lt : t < r := (min_le_right ..).trans_lt (half_lt_self hr)
  have a : LinkBox t :=
    ⟨p,fun x hx => b.inverse _ (hx.trans_le w),
      (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 3)).trans_lt b.small,
      fun x hx => b.lower _ (hx.trans_le w),fun x hx => b.upper _ (hx.trans_le w)⟩
  refine ⟨⟨L,t,t,p,a,?_⟩,rfl⟩
  exact (g (show dist t 0 < r by rwa [dist_zero_right, Real.norm_of_nonneg p.le])).le

def window (h : 0 < k) := Classical.choose (window_exists (StarBlock.patch h))

def regular (N M T : ℕ) (δ : ℝ) := {U : Edge N M T → GroupQ | Curvature U δ}

omit [NeZero N] [NeZero M] [NeZero T] in
theorem curvature_iff (U : Edge N M T → GroupQ) :
    Curvature U δ ↔ 0 ≤ δ ∧ ∀ x i j, dist (U (x,i) * U (x+step i,j))
      (U (x,j) * U (x+step j,i)) ≤ δ :=
  ⟨fun c => ⟨c.nonneg,c.face⟩,fun h => ⟨h.1,h.2⟩⟩

omit [NeZero N] [NeZero M] [NeZero T] in
theorem regular_closed (δ : ℝ) : IsClosed (regular N M T δ) := by
  unfold regular
  simp only [curvature_iff,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_const
  refine isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ?_ continuous_const
  fun_prop

end KSVacuum.Haar.Forest.Rect.Mesh
