import KSVacuum.EllipticPeriodicFormClockCover

/-!
# Composition of rectangular averages directly on the integer cover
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

variable {p r : ℕ} {u v : AxisMap r} {e w : AxisMap p}
  (hx : Cascade g u e) (hy : Cascade f v w)
  (i : Fin 3) (x y τ : ℤ)

def axisAt (g : AxisMap k) (b : Bool) (x : ℤ) : (ℤ → ℝ) →ₗ[ℝ] ℝ where
  toFun U := g.sample b U x
  map_add' U V := by
    have t := sample_sub g b (U+V) V x
    simp only [Pi.add_apply,add_sub_cancel_right] at t
    exact sub_eq_iff_eq_add.mp t.symm
  map_smul' a U := by
    simp only [RingHom.id_apply,Pi.smul_def,smul_eq_mul]
    simpa only [mul_comm a] using sample_scale g b x U a

theorem sample_exchange (u : AxisMap r) (w : AxisMap p) (b d : Bool) (U : PlaneR) :
    w.sample d (fun j => u.sample b (fun i => U i j) x) y =
      u.sample b (fun i => w.sample d (U i) y) x := by
  change axisAt w d y (fun j => u.sample b (fun i => U i j) x) =
    u.sample b (fun i => axisAt w d y (U i)) x
  cases b <;>
    simp only [AxisMap.sample,Bool.false_eq_true,↓reduceIte,AxisMap.M,AxisMap.L,segment,avg,
      ← smul_eq_mul,← map_sum,← map_smul] <;>
    apply congrArg (axisAt w d y) <;> funext j <;> simp only [Pi.smul_apply,Finset.sum_apply]

include hx hy

theorem compose_plane (a b : Bool) (U : PlaneR) :
    readR g f a b U x y = readR e w a b (readR u v a b U) x y := by
  rw [readR,hx.sample,readR]
  simp only [hy.sample]
  refine congrArg (fun A => e.sample a A x) (funext fun z => ?_)
  exact (sample_exchange z y u w a b (fun i => v.sample b (U i))).symm

theorem compose_complex (a b : Bool) (U : PlaneC) :
    readC g f a b U x y = readC e w a b (readC u v a b U) x y := by
  simp only [readC,compose_plane hx hy]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
