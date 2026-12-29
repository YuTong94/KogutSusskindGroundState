import KSVacuum.CoverKernelMicroEnergy
import KSVacuum.MicroBarrierThirteen
import KSVacuum.RegularUpperLimit

/-!
# Uniform relative kernel comparison for the exact periodic product density
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c a R S C H ρ : ℝ}

open Barrier

/-- A comparison at fixed microscopic spacing, with the same price and
endpoint radius for every pair of spatial periods. -/
def Relative (r c a R H : ℝ) : Prop :=
  ∀ (N M : ℕ) [NeZero N] [NeZero M] (A B : Slice N M),
    (∀ i, geodesic (A i) (B i) ≤ R/64) →
    0 < kernelLimit a c spatialPotential A B ∧ 0 < parametrix r c a A B ∧
    |log (kernelLimit a c spatialPotential A B / parametrix r c a A B)| ≤
      H * (Fintype.card (SpatialEdge N M):ℝ) * a^4

theorem relative_eventually (w : MicroEuler.Slab r S c) (t : TimeWindow c R S physicalDrift)
    (h : 0 ≤ C) (u : UniformCoefficients r c S C) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Relative r c a R (errorPrice C) :=
  uniform_estimate w t h u

theorem Relative.product (h : Relative r c a R H)
    {U : Edge N M T → GroupQ} {δ : ℝ} (w : Round U δ) (k : δ ≤ R/64) :
    let d := density (kernelLimit a c spatialPotential) U
    d ≠ ⊤ ∧ 0 < d.toReal ∧
    |log d.toReal - ∑ t : ZMod T, log (parametrix r c a (plane U t) (back U t))| ≤
      2*H*(Fintype.card (Vert N M T):ℝ)*a^4 := by
  let f (t : ZMod T) := kernelLimit a c spatialPotential (plane U t) (back U t)
  let g (t : ZMod T) := parametrix r c a (plane U t) (back U t)
  have p (t : ZMod T) := h N M (plane U t) (back U t) (fun i => (near_ends w t i).trans k)
  have y (t : ZMod T) : 0 < f t := (p t).1
  have s : 0 < ∏ t, f t := prod_pos fun t _ => y t
  have e : density (kernelLimit a c spatialPotential) U = ENNReal.ofReal (∏ t, f t) :=
    (ENNReal.ofReal_prod_of_nonneg (fun t _ => (y t).le)).symm
  dsimp only
  rw [e,ENNReal.toReal_ofReal s.le]
  refine ⟨ENNReal.ofReal_ne_top,s,?_⟩
  rw [Real.log_prod (fun t _ => (y t).ne'),← sum_sub_distrib]
  have q (t : ZMod T) :
      |log (f t) - log (g t)| ≤ H * (Fintype.card (SpatialEdge N M):ℝ) * a^4 := by
    rw [← Real.log_div (y t).ne' (show 0 < g t from (p t).2.1).ne']
    exact (p t).2.2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun t _ => q t)).trans_eq ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,SpatialEdge,SpatialSite,Vert,Fintype.card_prod,
    show Fintype.card Axis = 2 by decide,Nat.cast_mul,Nat.cast_ofNat]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
