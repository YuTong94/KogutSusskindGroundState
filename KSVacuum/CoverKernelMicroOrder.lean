import KSVacuum.CoverKernelMicroEnergy
import KSVacuum.MicroLocalPhysical
import KSVacuum.MicroBarrierWKB

/-!
# Five rooted microscopic orders and their exact spacetime sum
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c a R S C H ρ : ℝ}

open Barrier

/-- The classical part and four corrections carry the signs of the action. -/
def rootOrder (r c : ℝ) (U : Edge N M T → GroupQ) : ℕ → Vert N M T → ℝ
  | 0 => energyAt r c U
  | j+1 => fun x =>
    -MicroEuler.rootProfile r (plane U x.2.2) j c (back U x.2.2) (x.1,x.2.1)

def expansionAt (r c a : ℝ) (U : Edge N M T → GroupQ) (x : Vert N M T) :=
  a⁻¹ * rootOrder r c U 0 x + ∑ j ∈ range 4, a^j * rootOrder r c U (j+1) x

def heatScalar (a c : ℝ) := 2 * log (2 * heatScale (a*c))

omit [NeZero T] in
theorem profile_plane {δ : ℝ} {U : Edge N M T → GroupQ} (w : MicroEuler.Slab r S c)
    (h : Round U δ) (k : δ < S) (t : ZMod T) (j : ℕ) :
    ∑ x : SpatialSite N M, rootOrder r c U (j+1) (point x t) =
      -MicroEuler.profiles r (plane U t) j c (back U t) := by
  have q : back U t ∈ balls (plane U t) S :=
    balls_iff.mpr fun i => (near_ends h t i).trans_lt k
  rw [← MicroEuler.rootProfile_sum (w.on_ball ⟨w.time.le,le_rfl⟩ q),← sum_neg_distrib]
  rfl

omit [NeZero T] in
theorem expansion_plane {δ : ℝ} {U : Edge N M T → GroupQ} (w : MicroEuler.Slab r S c)
    (h : Round U δ) (k : δ < S) (t : ZMod T) :
    log (parametrix r c a (plane U t) (back U t)) =
      normalization (SpatialEdge N M) a c -
        ∑ x : SpatialSite N M, expansionAt r c a U (point x t) := by
  have e : ∑ x : SpatialSite N M, rootOrder r c U 0 (point x t) =
      MicroEuler.energy r c (plane U t) (back U t) :=
    MicroEuler.rootEnergy_sum r c (plane U t) (back U t)
  rw [parametrix_log]
  simp only [expansionAt,sum_add_distrib,← mul_sum,e]
  rw [sum_comm (s := univ) (t := range 4)]
  simp only [← mul_sum,profile_plane w h k,mul_neg,sum_neg_distrib]
  ring

theorem expansion_sum {δ : ℝ} {U : Edge N M T → GroupQ} (w : MicroEuler.Slab r S c)
    (h : Round U δ) (k : δ < S) :
    ∑ t, log (parametrix r c a (plane U t) (back U t)) =
      heatScalar a c * (Fintype.card (Vert N M T):ℝ) - ∑ x, expansionAt r c a U x := by
  rw [sum_spacetime (expansionAt r c a U)]
  simp only [expansion_plane w h k,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    normalization,heatScalar,SpatialEdge,SpatialSite,Vert,Fintype.card_prod,
    show Fintype.card Axis = 2 by decide,Nat.cast_mul,Nat.cast_ofNat]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
