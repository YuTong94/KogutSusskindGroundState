import KSVacuum.EllipticProfileAction

/-!
# Intermediate time intervals and invariance of both face circulations
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}

namespace TimeProfile
variable {b : Nodes N} (p : TimeProfile b)

def piece (R t : ℝ) := ∫ s in t..t+R, p.density s

theorem increment (ht : 0 ≤ t) (hr : t+R ≤ 1) (hp : 0 ≤ R) :
    p.correction (t+R) - p.correction t = R • b - p.piece R t := by
  have a := p.integrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (show t + R ∈ Set.uIcc (0:ℝ) 1 by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨add_nonneg ht hp,hr⟩))
  have u := p.integrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (show t ∈ Set.uIcc (0:ℝ) 1 by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht,by linarith⟩))
  have h : p.accumulated (t+R) - p.accumulated t = p.piece R t :=
    intervalIntegral.integral_interval_sub_left a u
  rw [correction,correction,← h,add_smul]
  abel

end TimeProfile

variable [NeZero l] (J : Readback r N l)

theorem Readback.part (w : Level k r R) (hi : i ≠ 2) (u : Nodes N) :
    difference 1 i l (J.get false false ((R:ℂ)⁻¹ • u)) = J.edge i (difference k i N u) := by
  have h : (R:ℂ) ≠ 0 := by exact_mod_cast w.radius.ne'
  rw [← J.edge_gradient hi,w.difference,map_smul,map_smul,map_smul,smul_inv_smul₀ h]

namespace Timed
variable (A : Timed k c Q U)

def spatialFace (t : ℝ) :=
  difference 1 0 l (J.link 1 (A.X t)) - difference 1 1 l (J.link 0 (A.X t))

def temporalFace (R t : ℝ) (i : Fin 3) :=
  J.link i (A.X (t+R)) - J.link i (A.X t) -
    difference 1 i l (J.get false false ((R:ℂ)⁻¹ • A.profile.piece R t))

theorem reduce_spatial (w : Level k r R) (t : ℝ) :
    A.reduce.spatialFace J t = A.spatialFace J t := by
  simp only [Trial.spatialFace,spatialFace,Readback.link,← J.spatial_curl,w.curl,
    reduce,TimeProfile.magnetic]

theorem reduce_link (i : Fin 3) (t : ℝ) :
    J.link i (A.reduce.X t) =
      J.link i (A.X t) + J.edge i (difference k i N (A.profile.correction t)) := by
  simp only [Readback.link,reduce,TimeProfile.adjust,map_add]
  rfl

theorem reduce_temporal (w : Level k r R) (hi : i ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    A.reduce.temporalFace J R t i = A.temporalFace J R t i := by
  rw [Trial.temporalFace,A.reduce_link,A.reduce_link,add_sub_add_comm,← map_sub,← map_sub,
    A.profile.increment ht hr w.radius.le,map_sub,map_sub,← Complex.coe_smul,
    map_smul,← w.difference,J.edge_gradient hi,temporalFace,J.part w hi]
  abel

end Timed

end KSVacuum.Uneven.Slab.Elliptic
