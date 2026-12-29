import KSVacuum.CoverKernelFineEndpoint
import KSVacuum.RegularUpperFaces

/-!
# Identifying a selected plane and every single plaquette on that plane
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}

def rectRead {M T : ℕ} (U : Rect.Edge N M T → GroupQ) (t : ℤ) : Links :=
  fun v i => reprQ (U ((v.1,v.2,t),axis i))

theorem angle {X Y : ℕ} [NeZero X] [NeZero Y] {B β : ℝ}
    (U : GridLevel X Y c B β) (y : U.Links) (v : Site) (t : ℤ) :
    roundDistance (plaquette (rectRead y t) v) =
      U.faceAngle y ((v.1,v.2,t),0,1) := by
  simp [GridLevel.faceAngle,plaquette,rectRead,step,axis,directions,move,inv_repr]

theorem start {K : ℕ} (P : Plan N K) (U : Links) (z : ℝ) :
    P.atSize U N = U ∧ P.nominal z N = z := by
  cases P <;> simp [Plan.atSize,Plan.nominal,Plan.factor]

namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))
local notation "P₀" => Sigma.snd (Plan.manuscript m hm N)

theorem locate (d : Size N) (b : Fin l) (k : ℕ) (hk : k ∈ (P₀).inputs) (h : g.L ≤ k) :
    ∃ i, ∃ hi : i ≤ j+1, ∃ t : ℤ, s₀ i = (P₀).nominal (x/N) k ∧
      ∀ z : Microscopic.SampleSpace g l,
        rectRead ((t₀).historyField i hi (a.source z)) t =
          (P₀).atSize (field d.pos (z.1 b)) k := by
  by_cases e : k = N
  · subst k
    refine ⟨0,Nat.zero_le _,b.val*(↑(n*m^j):ℤ),
      (start (P₀) (field d.pos 1) (x/N)).2.symm,fun z => ?_⟩
    exact (a.source_spatial d.pos z b).trans (start _ _ 0).1.symm
  obtain ⟨i,u,y,f⟩ := a.shape.label hk e h
  refine ⟨i+1,Nat.succ_le_succ u,(b.val:ℤ)*(m:ℤ)^(j-i),?_,fun z => ?_⟩
  · rw [spacing,Plan.nominal,f,Nat.cast_mul,Nat.cast_pow]
    ring
  refine (retained a.shape a.plan hc sf r₀ small (a.source z) u
    ((b.val:ℤ)*(m:ℤ)^(j-i))).trans ?_
  have p : (b.val:ℤ)*(m:ℤ)^(j-i)*m^i*n = b.val*(↑(n*m^j):ℤ) := by
    rw [mul_assoc _ _ ((m:ℤ)^i),← pow_add,Nat.sub_add_cancel u,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [p,a.source_spatial d.pos,y]

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
