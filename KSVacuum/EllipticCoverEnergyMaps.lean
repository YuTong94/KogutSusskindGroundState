import KSVacuum.EllipticCoverEnergyLinear
import KSVacuum.EllipticCoverEnergyTest
import KSVacuum.EllipticCoverEnergyRectangle

/-!
# Linear finite restrictions and exact bilinear equilibrium for prescribed data
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}

theorem read_add (g f : AxisMap k) (X Y : Coeff) : read g f (X+Y) = read g f X + read g f Y := by
  have t := read_sub g f (X+Y) Y
  rw [add_sub_cancel_right] at t
  exact sub_eq_iff_eq_add.mp t.symm

theorem read_smul (g f : AxisMap k) (b : ℂ) (X : Coeff) : read g f (b • X) = b • read g f X := by
  funext ⟨t,i,x,y⟩
  refine (row_sum g f i (planeAt (b • X) t i) (x,y)).unique ?_
  exact ((row_sum g f i (planeAt X t i) (x,y)).mul_left b).congr_fun
    (fun p => mul_left_comm _ _ _)

def sampleMap (g f : AxisMap k) : VectorField (Rect T N M) 2 →ₗ[ℂ] Coeff where
  toFun := rectRead g f
  map_add' X Y := read_add g f (inflate _ X) (inflate _ Y)
  map_smul' b X := read_smul g f b (inflate _ X)

def onCover (T N M : ℕ) : VectorField (Rect T N M) 2 →ₗ[ℂ] Coeff where
  toFun := inflate (quotient T N M)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Equilibrium (g f : AxisMap k) (c : ℝ)
    (X : VectorField (Rect T N M) 2) (W : VectorField (Rect T m l) 2) :=
  ∀ (Z : VectorField (Rect T N M) 2) (B : VectorField (Rect T m l) 2),
    rectRead g f Z = onCover T m l B →
    work Z (operator (rectFrame T N M) k c X) = -work B W

theorem Equilibrium.minimum {X : VectorField (Rect T N M) 2} {W : VectorField (Rect T m l) 2}
    (v : Equilibrium g f c X W) (hc : 0 < c) (Y : VectorField (Rect T N M) 2)
    (u : rectRead g f Y = rectRead g f X) : rectAction k c X ≤ rectAction k c Y ∧
      (rectAction k c Y ≤ rectAction k c X → EqualFaces (rectFrame T N M) k Y X) := by
  apply Energy.minimum _ _ hc
  have a : rectRead g f (Y-X) = onCover T m l 0 := by
    change sampleMap g f (Y-X) = _
    rw [map_sub,map_zero]
    exact sub_eq_zero.mpr u
  rw [v (Y-X) 0 a]
  simp [work]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
