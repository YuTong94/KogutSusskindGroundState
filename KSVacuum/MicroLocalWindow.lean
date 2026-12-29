import KSVacuum.MicroLocalReach

/-!
# Uniform counting of all links within a fixed propagation radius
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ}
open Finset
variable {a b c : SpatialSite N M} {m n : ℕ}
variable [NeZero N] [NeZero M]

def sitesAt (a : SpatialSite N M) (n : ℕ) : Finset (SpatialSite N M) :=
  univ.filter (NearSite a n)

def edgesAt (a : SpatialSite N M) (n : ℕ) : Finset (SpatialEdge N M) :=
  sitesAt a n ×ˢ univ

theorem sitesAt_iff : b ∈ sitesAt a n ↔ NearSite a n b := by simp [sitesAt]

theorem edgesAt_iff {e : SpatialEdge N M} :
    e ∈ edgesAt a n ↔ NearSite a n e.1 := by simp [edgesAt,sitesAt_iff]

theorem sitesAt_card (a : SpatialSite N M) (n : ℕ) :
    (sitesAt a n).card ≤ 9^n := by
  induction n with
  | zero =>
    have : sitesAt a 0 = {a} := by ext; simp [sitesAt_iff,NearSite,eq_comm]
    simp [this]
  | succ n ih =>
    let U := (univ : Finset (Option Axis × Option Axis))
    let f (v : SpatialSite N M × (Option Axis × Option Axis)) :=
      v.1+shift N M v.2.1-shift N M v.2.2
    have h : sitesAt a (n+1) ⊆ ((sitesAt a n) ×ˢ U).image f := by
      intro b hb
      obtain ⟨i,j,p⟩ := sitesAt_iff.mp hb
      refine mem_image.mpr ⟨(b-shift N M i+shift N M j,i,j),
        mem_product.mpr ⟨sitesAt_iff.mpr p,mem_univ _⟩,?_⟩
      dsimp [f]
      abel
    refine (card_le_card h).trans (card_image_le.trans ?_)
    rw [card_product,pow_succ,show U.card = 9 by
      simp [U,Fintype.card_option,show Fintype.card Axis = 2 by decide]]
    exact Nat.mul_le_mul_right _ ih

theorem edgesAt_card (a : SpatialSite N M) (n : ℕ) :
    (edgesAt a n).card ≤ 9^n*2 := by
  rw [edgesAt,card_product,card_univ,show Fintype.card Axis = 2 by decide]
  exact Nat.mul_le_mul_right _ (sitesAt_card a n)

end KSVacuum.Physical.MicroEuler.Locality
