import KSVacuum.EllipticCoverDual

/-!
# Simultaneous pulse and stationarity equations on the full cover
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
variable [NeZero b] (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)
variable {D : Pair} (q : Tendsto σ atTop atTop)
  (h : Tendsto (sequence s r hb hc e a ∘ σ) atTop (𝓝 D))
  (s₀ : s.p 0 = 0) (r₀ : r.p 0 = 0)

omit [NeZero b] in
theorem entry_real (i : Fin 3) (p z : Point) :
    conj (entry (s.axis hb) (r.axis hb) i p z) = entry (s.axis hb) (r.axis hb) i p z := by
  let : NeZero b := ⟨hb.ne'⟩
  have t := matrix_limit s r hb i p z
  refine tendsto_nhds_unique ((continuous_star.tendsto _).comp t) (t.congr ?_)
  intro d
  exact (Complex.conj_ofReal _).symm

omit [NeZero b] in
theorem entry_norm (i : Fin 3) (p z : Point) :
    ‖entry (s.axis hb) (r.axis hb) i p z‖ ≤ 1 := by
  let : NeZero b := ⟨hb.ne'⟩
  exact le_of_tendsto (matrix_limit s r hb i p z).norm
    (Eventually.of_forall (fun d => padded_bound s r hb i p d _))

include q h in
theorem equilibrium :
    elastic (b*n) c (potential D) = -pull (s.axis hb) (r.axis hb) (multiplier D) := by
  have p (d : ℕ) (z : Index) :
      ‖potential ((sequence s r hb hc e a ∘ σ) d) z‖ ≤ jointBound B :=
    (norm_fst_le _).trans (uniform _ _ hc e a _ z)
  funext v
  refine tendsto_nhds_unique (elastic_limit p (potential_limit h) hc (b*n) v)
    ((dual_limit s r hb hc e a q h v).neg.congr ?_)
  exact fun d => (repeated_dual s r hb hc e a v (σ d)).symm

variable {s r hb hc e a}

theorem Limit.dual_sum (w : Limit s r hb hc e a D) (v : Index) :
    Summable (twin (s.axis hb) (r.axis hb) (multiplier D) v) := by
  have hu : Function.Injective (fun z : Point => (v.1,v.2.1,z)) :=
    fun _ _ r => congrArg (fun z : Index => z.2.2) r
  apply Summable.of_norm_bounded (g := fun z => ‖multiplier D (v.1,v.2.1,z)‖)
    (w.multiplierSum.norm.comp_injective hu)
  intro z
  rw [twin,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm ..)

theorem Limit.stationary (w : Limit s r hb hc e a D) :
    elastic (b*n) c (potential D) = -pull (s.axis hb) (r.axis hb) (multiplier D) := by
  obtain ⟨σ,u,q⟩ := w.approximation
  exact equilibrium s r hb hc e a u.tendsto_atTop q

theorem cover_equations (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B)
    (a : Fin 3) (x y : ℤ) :
    let g := (center s x).axis hb
    let f := (center r y).axis hb
    ∃ D, Limit (center s x) (center r y) hb hc e a D ∧
      read g f (potential D) = unitAt a ∧ elastic (b*n) c (potential D) = -pull g f (multiplier D) ∧
        ∀ v, Summable (twin g f (multiplier D) v) := by
  obtain ⟨D,w⟩ := centered_limit s r hb hc e a x y
  exact ⟨D,w,w.constraint,w.stationary,w.dual_sum⟩

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
