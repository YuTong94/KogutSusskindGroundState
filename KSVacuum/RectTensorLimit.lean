import KSVacuum.RectTensorFlat

/-!
# A common flat coefficient for the full family of classical energies
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Finset Real
variable {d L : ℕ} {α C : ℝ}
variable {V W : Edge N M T → GroupQ} (I : Slots d) {F : Coefficient d}
open Mesh Local
variable {G : Entries} (b : Admissible G α C) (p : 0 < α)
  {X Y : ℕ} {β : ℝ} (r₁ : g.Repeats N X) (r₂ : f.Repeats M Y)
  (j : CompleteGrid g f c B β) (hc : 0 < c)
variable [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh L N M T n m l) (w : Window L) (Z : P.Residual → Color)
  (s : ℝ) (cells : Assignment D γ J (8192*B)) (bB : 0 < B) (lγ : 0 < γ)

def fiberEnergy (P : Mesh L N M T n m l) (w : Window L) (D : Responses g f c)
    (G : Entries) (s : ℝ) (V : Edge n m l → GroupQ) (y : P.Residual → Color) :=
  classicalEnergy D G s (P.fields w V y)

theorem fiber_zero : fiberEnergy P w D G s 1 0 = 0 := by
  rw [fiberEnergy,P.fields_one,classical_flat s (trivial N M T)]

include b p cells lγ
theorem fiber_rate :
    HasDerivAt (fun t : ℝ => fiberEnergy P w D G s 1 (t • Z)) 0 0 :=
  zero_rate (curve_tangent P w Z) s b p cells lγ

include r₁ r₂ j hc bB in
theorem fiber_limit :
    gapConstant L B * euclidean P Z ≤ leading D (Linearized.velocity P w Z) ∧
      Tendsto (fun t : ℝ => t⁻¹^2 * fiberEnergy P w D G s 1 (t • Z)) (𝓝[≠] 0)
        (𝓝 (leading D (Linearized.velocity P w Z))) :=
  ⟨leading_gap r₁ r₂ j hc P w Z cells bB,energy_limit (curve_tangent P w Z) b p cells lγ s⟩

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
