import KSVacuum.EllipticPeriodicFormShifted

/-!
# Linearity of the actual magnetic and electric readbacks in the full history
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

variable {r o : ℕ} [NeZero o] (J : Readback r L o) (j : Site o)
  (h : N ∣ L) (q : M ∣ L) (D : Columns g f T m l N M c)
  (fam : Family g f m l N M c B α)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
  (s : Level k r R) (d₀ : Fin T) (F : Data T m l)
  (C : ℝ)

theorem path_add (k : ℕ) (c t : ℝ) (P Q V W : Slice L) :
    path k c t (P+V) (Q+W) = path k c t P Q + path k c t V W := by
  simp only [path,correction,Slice.field_add,map_add,smul_add]
  abel

theorem path_scale (k : ℕ) (c t : ℝ) (z : ℂ) (P Q : Slice L) :
    path k c t (z • P) (z • Q) = z • path k c t P Q := by
  simp only [path,correction,Slice.field_smul,map_smul,map_add,smul_add,smul_sub]
  rw [smul_comm _ z,smul_comm (t:ℂ) z]

def spaceMap (k : ℕ) (c t : ℝ) : (Fin T → Slice L) →ₗ[ℂ] ℂ where
  toFun V := J.spatialFace k c t (V d₀) (V (d₀-1)) j
  map_add' V W := by
    simp only [Pi.add_apply,Readback.spatialFace,Readback.link,path_add,map_add,
      PiLp.sub_apply,PiLp.add_apply]
    abel
  map_smul' z V := by
    simp only [Pi.smul_apply,Readback.spatialFace,Readback.link,path_scale,map_smul,
      PiLp.sub_apply,PiLp.smul_apply,RingHom.id_apply,smul_sub]

def timeMap (k : ℕ) (c R t : ℝ) (a : Fin 3) : (Fin T → Slice L) →ₗ[ℂ] ℂ where
  toFun V := J.temporalFace k c R t a (V d₀) (V (d₀-1)) j
  map_add' V W := by
    simp only [Pi.add_apply,Readback.temporalFace,Readback.link,path_add,map_add,
      Slice.field_add,PiLp.sub_apply,PiLp.add_apply]
    abel
  map_smul' z V := by
    simp only [Pi.smul_apply,Readback.temporalFace,Readback.link,path_scale,map_smul,
      Slice.field_smul,PiLp.sub_apply,PiLp.smul_apply,RingHom.id_apply,smul_sub]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
