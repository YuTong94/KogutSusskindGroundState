import KSVacuum.EllipticSplitTraces

/-!
# Readback on any scale inside a child interval
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {P D : Slice N} {s : ℝ} {Z : Finset (Site N)}
namespace Segment
variable (B : Segment k r c Q U)

variable {m : ℕ} [NeZero m] (J : Readback l N m) (A : Trial r c P D) (v : Nodes N)
  (h : ∀ {i : Fin 3} {t : ℝ}, i ≠ 2 → t ∈ Set.uIcc (0:ℝ) 1 →
      component i N (A.X t) = component i N (B.fieldAt P v t))

omit [NeZero m] in
theorem match_curl (h : ∀ {i : Fin 3} {t : ℝ}, i ≠ 2 → t ∈ Set.uIcc (0:ℝ) 1 →
    component i N (A.X t) = component i N (B.fieldAt P v t)) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    magneticCurl l N (A.X t) = magneticCurl l N (B.fieldAt P v t) := by
  simp only [magneticCurl,LinearMap.sub_apply,comp_apply,h (by decide : (1:Fin 3) ≠ 2) ht,
    h (by decide : (0:Fin 3) ≠ 2) ht]

omit [NeZero N] in
theorem clock_add (t R : ℝ) : B.clock (t+R) = B.clock t + B.width*R := by
  rw [clock,clock,mul_add,add_assoc]

include h in
theorem spatial (d : Level r l R) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    A.spatialFace J t = J.spatialFace k c (B.clock t) Q U := by
  simp only [Trial.spatialFace,Readback.spatialFace,Readback.link,← J.spatial_curl]
  rw [B.match_curl A v h ht,fieldAt,map_sub,d.curl (G r 0 N _),curl_gradient,smul_zero,sub_zero]
  rfl

include h in
theorem link (hi : i ≠ 2) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    J.link i (A.X t) = J.link i (B.X t) -
      J.edge i (difference r i N (v + t • step Q P)) := by
  rw [Readback.link,h hi ht,fieldAt,map_sub,map_sub]
  rfl

include h in
theorem temporal (d : Level r l R) (hi : i ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    A.temporalFace J R t i = J.temporalFace k c (B.width*R) (B.clock t) i Q U := by
  have a : t+R ∈ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨add_nonneg ht d.radius.le,hr⟩
  have b : t ∈ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨ht,by linarith [d.radius]⟩
  rw [Trial.temporalFace,B.link J A v h hi a,B.link J A v h hi b,sub_sub_sub_comm,
    ← map_sub,← map_sub,add_sub_add_left_eq_sub,add_smul,add_sub_cancel_left,
    ← Complex.coe_smul,map_smul,← d.difference,J.edge_gradient hi,step,
    map_sub,map_sub,Readback.temporalFace,← B.clock_add]
  unfold X
  abel

end Segment

end KSVacuum.Uneven.Slab.Elliptic
