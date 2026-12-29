import KSVacuum.CoverKernelFineLocate
import KSVacuum.CoverKernelFineProbability
import KSVacuum.RegularUpperTailFace

/-!
# The physical insertion and regularity tests at every selected level
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))
local notation "P₀" => Sigma.snd (Plan.manuscript m hm N)
variable (d : Size N) (hx : 0 < x) (hδ : 0 < c*g.b/x)
  {φ : ((a.plan.run hc sf r₀ small).level 0).Links → ℝ≥0∞}
  (q : MeasurePreserving a.source (Microscopic.measure d g hx hδ l)
    (((a.plan.run hc sf r₀ small).level 0).haar.withDensity φ))
variable {ρ κ : ℝ} {θ : Oscillator.Threshold} (p : Weak.Constants m θ c)

theorem passes (u : ρ ≤ 1) :
    a.event hc sf r₀ small ρ ⊆ Microscopic.passes d g l := by
  intro z hz b k hk r v
  obtain ⟨i,hi,t,s,y⟩ := a.locate hc sf r₀ small d b k hk r.le
  have f := (chord_round (plaquette_unitary ((P₀).atSize_unitary
    (unitary d.pos (z.1 b)) k) v)).1
  refine (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
    (f.trans ?_)
  rw [← y z,angle ((t₀).level i)]
  have h : Round ((t₀).historyField i hi (a.source z)) (Mesh.threshold ρ (s₀ i)) :=
    hz i hi
  refine (h.2 (v.1,v.2,t) 0 1).trans ?_
  rw [Mesh.threshold,s]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (g.grid.spacing k hk).1.le _) u

include q in
theorem tails (hl : 2 ≤ l) (u : ρ ≤ 1) (v : p.a ≤ κ)
    (bound : (t₀).FaceBound s₀ ρ κ (((t₀).level 0).law φ)) (b : Fin l) :
    Microscopic.Tail d g hx hδ p b := by
  intro k hk r w
  obtain ⟨i,hi,t,s,y⟩ := a.locate hc sf r₀ small d b k hk r
  have h := (g.grid.spacing k hk).1
  have e := bound i hi (((liftSite w).1,(liftSite w).2,t),0,1)
  refine a.transfer hc sf r₀ small d hx hδ q hl (e.trans ?_) ?_
  · rw [s,Scales.tail,Scales.tail]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg v)
      (Real.rpow_nonneg h.le _))
  intro z f
  change (P₀).nominal (x/N) k ^ Weak.η <
    roundDistance (plaquette ((P₀).atSize (field d.pos (z.1 b)) k) (liftSite w)) at f
  rw [← y z,angle ((t₀).level i)] at f
  exact lt_of_le_of_lt (show Mesh.threshold ρ (s₀ i) ≤ _ by
    rw [Mesh.threshold,s]
    exact mul_le_of_le_one_left (Real.rpow_nonneg h.le _) u) f

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
