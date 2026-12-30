import KSVacuum.WeakGaussianFlatten

/-!
# Fixed-closure amplitude on consecutive microscopic intervals
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Oscillator.Mesh Haar
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

theorem refine_slice (k : ℕ) (hs : 0 < σ)
    (e : δ = (k+1)*σ) (α : ℝ) (z : Fin (n+1) → Mesh.Vector N) :
    twisted hn r δ α Ω z =
      ∫ w : Fin (n+1) → Fin k → Mesh.Vector N, product hn r Ω σ δ α (z,w) := by
  rw [pinned_cycle]
  unfold product
  dsimp only
  rw [integral_mul_const,(inside hn r Ω hs z).2,← e]

theorem product_nonneg (hs : 0 < σ) (δ α : ℝ) (v : Split N n k) :
    0 ≤ product hn r Ω σ δ α v := by
  unfold product
  exact mul_nonneg (prod_nonneg fun i _ =>
    (string_pos hn r hs _ _ (v.2 i)).le) (exp_pos _).le

theorem product_inner (k : ℕ) (hs : 0 < σ) (δ α : ℝ) (z : Fin n → Mesh.Vector N) :
    Integrable (fun w : Fin n → Fin k → Mesh.Vector N => product hn r Ω σ δ α (z,w)) := by
  unfold product
  dsimp only
  exact (inside hn r Ω (k := k) hs z).1.mul_const _

theorem refine_ring (n k : ℕ) (hs : 0 < σ) (e : δ = (k+1)*σ) (α : ℝ) :
    (∫ z : Fin (n+1) → Mesh.Vector N, twisted hn r δ α Ω z) =
      ∫ z : Split N (n+1) k, product hn r Ω σ δ α z := by
  rw [disintegrate (product (n := n+1) (k := k) hn r Ω σ δ α)
    (product_measurable hn r Ω hs δ α) (product_nonneg hn r Ω hs δ α)
    (product_inner hn r Ω k hs δ α)]
  exact integral_congr_ae (Filter.Eventually.of_forall (refine_slice hn r Ω k hs e α))

theorem refined (hm : 1 < m) (n k : ℕ) (hs : 0 < σ)
    (e : δ = (k+1)*σ) (α : ℝ) :
    Weak.amplitude hn hm (n+1) δ α Ω =
      ∫ z : Split N (n+1) k, product hn (Plan.manuscript m hm N).2 Ω σ δ α z :=
  refine_ring hn (Plan.manuscript m hm N).2 Ω n k hs e α

end KSVacuum.Weak.Gaussian
