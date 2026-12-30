import KSVacuum.WeakGaussianSegment
import KSVacuum.WeakGaussianRefine
import KSVacuum.WeakGaussianReduction

/-!
# From the free-interval amplitude to one Gaussian on all microscopic planes
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Oscillator.Mesh Haar
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

/-- Inserting the pin only at the left end of each retained interval. -/
def transverse (p : 0 < K) (σ δ α : ℝ) (y : Fin (n*K) → Mesh.Vector N) :=
  (∑ i, Mesh.action hn r σ 0 (y i) (next (turn hn r Ω) y i)) +
    α*δ*∑ i : Fin n, P hn r (retained y i p)

theorem norm_pos (hs : 0 < σ) : 0 < Mesh.amplitude hn r σ :=
  Finset.prod_pos fun i _ => div_pos (by positivity) (radius_pos hn r hs i)

theorem plane_product (σ δ α : ℝ) (y : Fin (n*(k+1)) → Mesh.Vector N) :
    product hn r Ω σ δ α (grouped N n k y) =
    Mesh.amplitude hn r σ ^ (n*(k+1)) *
      exp (-transverse hn r Ω (Nat.succ_pos k) σ δ α y) := by
  rw [grouped_product]
  simp only [transfer,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← Real.exp_sum,Finset.sum_neg_distrib,transverse,neg_add,neg_mul,Real.exp_add,mul_assoc]

theorem planes_succ (hm : 1 < m) (n k : ℕ) (hs : 0 < σ)
    (e : δ = (k+1)*σ) (α : ℝ) :
    Weak.amplitude hn hm (n+1) δ α Ω =
      Mesh.amplitude hn (Plan.manuscript m hm N).2 σ ^ ((n+1)*(k+1)) *
      mass (transverse (n := n+1) hn (Plan.manuscript m hm N).2 Ω (Nat.succ_pos k) σ δ α) := by
  let r := (Plan.manuscript m hm N).2
  rw [refined hn Ω hm n k hs e, ← (grouped_volume N (n+1) k).integral_comp'
    (product hn r Ω σ δ α),mass,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (plane_product hn r Ω σ δ α))

theorem planes (hm : 1 < m) (a : 0 < n) (p : 0 < K) (hs : 0 < σ)
    (e : δ = K*σ) (α : ℝ) :
    Weak.amplitude hn hm n δ α Ω =
      Mesh.amplitude hn (Plan.manuscript m hm N).2 σ ^ (n*K) *
      mass (transverse (n := n) hn (Plan.manuscript m hm N).2 Ω p σ δ α) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [Nat.cast_succ] at e
  exact planes_succ hn Ω hm j k hs e α

end KSVacuum.Weak.Gaussian
