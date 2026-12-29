import KSVacuum.RectFillOffset

/-!
# Plaquette curvature after one irregular blocking step
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

theorem Curvature.mono (c : Curvature U δ) (h : δ ≤ ε) : Curvature U ε :=
  ⟨c.nonneg.trans h,fun x i j => (c.face x i j).trans h⟩

theorem Curvature.perturb (c : Curvature U δ) (q : 0 ≤ ε)
    (e : ∀ a, dist (W a) (U a) ≤ ε) : Curvature W (δ + 4*ε) := by
  refine ⟨by have := c.nonneg; positivity, ?_⟩
  intro x i j
  have h a b : dist (W a * W b) (U a * U b) ≤ ε+ε :=
    (join_dist ..).trans (add_le_add (e _) (e _))
  refine (dist_triangle _ (U (x,i) * U (x+step i,j)) _).trans ?_
  refine (add_le_add (h _ _) (dist_triangle _ (U (x,j) * U (x+step j,i)) _)).trans ?_
  rw [dist_comm (U (x,j) * _)]
  exact (add_le_add (le_refl _) (add_le_add (c.face x i j) (h _ _))).trans (by linarith)

namespace Mesh

def coarse (U : Edge N M T → GroupQ) (e : Edge n m l) :=
  walk U (P.anchor e.1) e.2 (P.span e.1 e.2)

theorem span_stable (h : i ≠ j) : P.span (v+step i) j = P.span v j := by
  fin_cases i <;> fin_cases j <;> simp_all [span,step]

variable [NeZero n] [NeZero m] [NeZero l]

theorem coarse_curvature (c : Curvature U δ) : Curvature (P.coarse U) ((k+1:ℝ)^2*δ) := by
  have h := c.nonneg
  refine ⟨by positivity, ?_⟩
  intro x i j
  by_cases w : i = j
  · rw [w,dist_self]
    positivity
  simp only [coarse, P.span_stable i j x w, P.span_stable j i x (Ne.symm w),
    ← reaches]
  refine (c.rectangle i j (P.span x i) (P.span x j) (P.anchor x)).trans ?_
  rw [Int.natAbs_natCast,Int.natAbs_natCast,sq,mul_assoc]
  have bound (i) : (P.span x i : ℝ) ≤ k+1 := by exact_mod_cast (P.span_bounds x i).2
  gcongr <;> exact bound _

omit [NeZero n] [NeZero m] [NeZero l] in
theorem output_close (c : Curvature U δ) (e : Edge n m l) :
    dist (P.block U e) (P.coarse U e) ≤ 2 * areaBound k δ :=
  P.block_close e.1 (e.2,false) c

theorem block_curvature (c : Curvature U δ) :
    Curvature (P.block U) (17 * (k+1:ℝ)^2 * δ) := by
  have h := c.nonneg
  refine ((P.coarse_curvature c).perturb ?_ (P.output_close c)).mono ?_
  · unfold areaBound
    positivity
  unfold areaBound
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h]

end Mesh

end KSVacuum.Haar.Forest.Rect
