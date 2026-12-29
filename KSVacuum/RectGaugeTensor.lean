import KSVacuum.RectGaugeFields

/-!
# Adjoint invariance for the actual coefficient arrays with colour indices made explicit
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Finset TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d N M T k : ℕ} {α J γ K C c : ℝ}
  {g f : Uneven.AxisMap k} {D : Responses g f c} {A : Coefficient d} {G : Entries}
  (b : Controlled A α C) (p : 0 < α) (v : Energy.Lattice) (h : GroupQ)
  (U : Edge N M T → GroupQ) (H : Vert N M T → GroupQ)

def merge (d : ℕ) : ((Fin d → Index) × (Fin d → Fin 3)) ≃ Slots d where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def colourSum (A : Coefficient d) (v : Energy.Lattice) (e : Fin d → Index)
    (X : Fin d → Color) : ℝ :=
  ∑ a : Fin d → Fin 3, A v (merge d (e,a)) * ∏ i, X i (a i)

def Isotropic (A : Coefficient d) := ∀ v e X (h : GroupQ),
  colourSum A v e (fun i => turn h (X i)) = colourSum A v e X

def ClassicalSymmetry (G : Entries) :=
  ∀ d ∈ Icc 3 10, Isotropic (G 0 d)

def samples (v : Energy.Lattice) (U : Edge N M T → GroupQ) (e : Fin d → Index) (i : Fin d) :=
  chi (project N M T v) (displace v (Energy.Flow.origin (e i))) (e i).2.1 U

include b p

theorem colour_series : evaluate A v U = ∑' e, colourSum A v e (samples v U e) := by
  have s := (b.absolute v p U).of_norm.comp_injective (merge d).injective
  rw [evaluate,← (merge d).tsum_eq]
  refine s.tsum_prod.trans (tsum_congr fun e => ?_)
  rw [tsum_fintype]
  rfl

theorem evaluate_frame (t : Isotropic A) : evaluate A v (changeFrame U H) = evaluate A v U := by
  rw [colour_series b p,colour_series b p]
  refine tsum_congr fun e => ?_
  have q : samples v (changeFrame U H) e = fun i =>
      turn (H (project N M T v))⁻¹ (samples v U e i) := by
    funext i
    exact turn_chi _ _ _ _ _
  rw [q,t]

theorem term_frame [NeZero N] [NeZero M] [NeZero T] (t : Isotropic A) :
    term A (changeFrame U H) = term A U :=
  sum_congr rfl (fun x _ => evaluate_frame b p (root x) U H t)

end KSVacuum.Haar.Forest.Rect.Mesh
