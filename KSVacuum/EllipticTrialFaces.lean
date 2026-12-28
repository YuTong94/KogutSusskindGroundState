import KSVacuum.EllipticAction

/-!
# Intermediate spatial and temporal circulations are independent of minimizing representatives
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {T : ℕ} [NeZero T] {S S' : Fin T → Slice N}
variable {m : ℕ} [NeZero m] {g f : AxisMap k} {Y : Fin T → Fields m} {W : Fin T → Slice N}
variable {X : Fin T → Fields m}
variable {r l : ℕ} [NeZero l] (J : Readback r N l) {R : ℝ} {A : Paths k c W}

theorem SameCurvature.spatial (q : SameCurvature k c W S) (e : Level k r R)
    (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    J.spatialFace k c t (W d) (W (d-1)) = J.spatialFace k c t (S d) (S (d-1)) := by
  rw [J.spatial_read e,J.spatial_read e,(q d t ht).2.2]

theorem SameCurvature.temporal (q : SameCurvature k c W S) (e : Level k r R)
    (d : Fin T) (hi : i ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    J.temporalFace k c R t i (W d) (W (d-1)) = J.temporalFace k c R t i (S d) (S (d-1)) := by
  rw [J.temporal_read e c t hi,J.temporal_read e c t hi]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le (le_add_of_nonneg_right e.radius.le)] at hv
  obtain ⟨a,b,_⟩ := q d v ⟨ht.trans hv.1,hv.2.trans hr⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact congrArg (J.edge 0) a
  exact congrArg (J.edge 1) b

namespace Trial
variable (V : Trial k c Q U)

def spatialFace (t : ℝ) :=
  difference 1 0 l (J.link 1 (V.X t)) - difference 1 1 l (J.link 0 (V.X t))

def temporalFace (R t : ℝ) (i : Fin 3) :=
  J.link i (V.X (t+R)) - J.link i (V.X t) -
    difference 1 i l (J.get false false (component 2 N Q.field))

end Trial

omit [NeZero m] in
theorem LeastAction.link (hc : 0 < c) (q : LeastAction g f Y A) (d : Fin T) (hi : i ≠ 2)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    J.link i ((A d).X t) = J.link i (path k c t (W d) (W (d-1))) :=
  congrArg (J.edge i) (q.spatial hc d i hi ht)

omit [NeZero m] in
theorem LeastAction.spatial_face (hc : 0 < c) (q : LeastAction g f Y A) (d : Fin T)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (A d).spatialFace J t = J.spatialFace k c t (W d) (W (d-1)) := by
  rw [Trial.spatialFace,q.link J hc d (by decide : (1:Fin 3) ≠ 2) ht,
    q.link J hc d (by decide : (0:Fin 3) ≠ 2) ht,Readback.spatialFace]

omit [NeZero m] in
theorem LeastAction.temporal_face (hc : 0 < c) (q : LeastAction g f Y A) (d : Fin T)
    (hi : i ≠ 2) (p : 0 < R) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    (A d).temporalFace J R t i = J.temporalFace k c R t i (W d) (W (d-1)) := by
  rw [Trial.temporalFace,q.link J hc d hi ⟨add_nonneg ht p.le,hr⟩,
    q.link J hc d hi ⟨ht,by linarith⟩,Readback.temporalFace]

end KSVacuum.Uneven.Slab.Elliptic
