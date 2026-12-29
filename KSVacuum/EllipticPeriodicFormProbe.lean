import KSVacuum.EllipticPeriodicFormGradient

/-!
# Read a local stencil at arbitrary integer indices independently of output periods
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable {x y : ℤ} {a₀ b₀ : Bool} {v : Nodes L}

theorem readC_sum (g f : AxisMap k) (a b : Bool) (U : PlaneC) (x y : ℤ) :
    HasSum (fun z : Point => (readR g f a b (Exhaustion.basis z) x y:ℂ) * U z.1 z.2)
      (readC g f a b U x y) := by
  rw [Complex.hasSum_iff]
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,readC]
  exact ⟨readR_sum ..,readR_sum ..⟩

def probe (g f : AxisMap k) (L : ℕ) (a b : Bool) (x y : ℤ) : Nodes L →ₗ[ℂ] ℂ where
  toFun v := (k:ℂ) * readC g f a b (Walk.periodic v) x y
  map_add' u v := by
    rw [← mul_add]
    apply congrArg ((k:ℂ)*·)
    refine (readC_sum ..).unique ?_
    exact ((readC_sum g f a b (Walk.periodic u) x y).add
      (readC_sum g f a b (Walk.periodic v) x y)).congr_fun (fun _ => mul_add _ _ _)
  map_smul' r u := by
    change _ = r * _
    rw [mul_left_comm r]
    apply congrArg ((k:ℂ)*·)
    refine (readC_sum ..).unique ?_
    exact ((readC_sum g f a b (Walk.periodic u) x y).mul_left r).congr_fun
      (fun _ => mul_left_comm _ _ _)

omit [NeZero L] in
theorem probe_x (g f : AxisMap k) (b : Bool) (x y : ℤ) (v : Nodes L) :
    probe g f L true b x y (difference k 0 L v) =
      probe g f L false b (x+1) y v - probe g f L false b x y v := by
  simp only [probe,coe_mk,AddHom.coe_mk,← periodic_diff (by decide : (0:Fin 3) ≠ 2),complex_east,mul_sub]

omit [NeZero L] in
theorem probe_y (g f : AxisMap k) (a : Bool) (x y : ℤ) (v : Nodes L) :
    probe g f L a true x y (difference k 1 L v) =
      probe g f L a false x (y+1) v - probe g f L a false x y v := by
  simp only [probe,coe_mk,AddHom.coe_mk,← periodic_diff (by decide : (1:Fin 3) ≠ 2),complex_north,mul_sub]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
