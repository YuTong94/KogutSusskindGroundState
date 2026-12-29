import KSVacuum.EllipticCoverData

/-!
# A simultaneous diagonal limit solves the exact readout constraint on the cover
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open Fin.CommRing
variable {B c α R : ℝ} {z x y t : ℤ} {a i₀ : Fin 3} {σ : ℕ → ℕ}
open Metric

theorem diagonal {F : ℕ → Pair} (u : ∀ d z, ‖F d z‖ ≤ R) :
    ∃ (D : Pair) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (F ∘ σ) atTop (𝓝 D) := by
  have c : IsCompact {D : Pair | ∀ z, D z ∈ closedBall 0 R} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  obtain ⟨D,_,σ,h,t⟩ := c.tendsto_subseq (x := F) (fun d z =>
    mem_closedBall_zero_iff.mpr (u d z))
  exact ⟨D,σ,h,t⟩

theorem pulse_agrees [NeZero m] (ht : 2*t.natAbs ≤ m) (hx : 2*x.natAbs ≤ m)
    (hy : 2*y.natAbs ≤ m) (a i : Fin 3) :
    repeatField (fun d : Fin m => if d = 0 then pulse (origin m a) else 0) (t,i,x,y) =
      unitAt a (t,i,x,y) := by
  simp only [repeatField,unitAt,Prod.mk.injEq,clock_zero ht]
  by_cases et : t = 0
  · simp [et,pulse,origin,mod_zero hx,mod_zero hy]
  simp [et]

theorem pulse_limit (a : Fin 3) :
    Tendsto (fun d => repeatField (fun j : Fin (width d) =>
      if j = 0 then pulse (origin (width d) a) else 0)) atTop (𝓝 (unitAt a)) := by
  rw [tendsto_pi_nhds]
  rintro ⟨t,i,x,y⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [wide t,wide x,wide y] with d ht hx hy
  exact (pulse_agrees ht hx hy a i).symm

variable [NeZero b] (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)

def sequence (d : ℕ) : Pair :=
  data (regular s hb d) (regular r hb d) hc e a (width d)

theorem extract :
    ∃ (D : Pair) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (sequence s r hb hc e a ∘ σ) atTop (𝓝 D) :=
  diagonal fun d z => uniform (regular s hb d) (regular r hb d) hc e a (width d) z

omit [NeZero b] in
theorem read_limit {F : ℕ → Pair} {D : Pair} (q : Tendsto σ atTop atTop)
    (h : Tendsto F atTop (𝓝 D)) :
    Tendsto (fun d => read ((stage s b (σ d)).axis hb) ((stage r b (σ d)).axis hb)
      (potential (F d))) atTop (𝓝 (read (s.axis hb) (r.axis hb) (potential D))) := by
  rw [tendsto_pi_nhds]
  rintro ⟨t,i,x,y⟩
  exact tendsto_const_nhds.mul
    (complex_limit s r hb q (decide (i=0)) (decide (i=1)) x y
      (fun u v => (continuous_fst.tendsto _).comp ((tendsto_pi_nhds.mp h) (t,i,u,v))))

theorem feasible {D : Pair} (q : Tendsto σ atTop atTop)
    (h : Tendsto (sequence s r hb hc e a ∘ σ) atTop (𝓝 D)) :
    read (s.axis hb) (r.axis hb) (potential D) = unitAt a := by
  apply tendsto_nhds_unique (read_limit s r hb q h)
  exact ((pulse_limit a).comp q).congr' (Eventually.of_forall fun d =>
    (periodic (regular s hb (σ d)) (regular r hb (σ d)) hc e a (width (σ d))).symm)

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
