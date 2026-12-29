import KSVacuum.EllipticCoverLimit

/-!
# The diagonal limit inherits the pointwise field and multiplier estimates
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

def radius (x y : ℤ) : ℝ := (max x.natAbs y.natAbs : ℕ)

def fineDecay (k : ℕ) (B : ℝ) (z : Index) :=
  spatialExponent B / k * radius z.2.2.1 z.2.2.2 + timeRate B * z.1.natAbs

def coarseDecay (B : ℝ) (z : Index) :=
  jointExponent B * (radius z.2.2.1 z.2.2.2 + z.1.natAbs)

include s₀ r₀ in
omit [NeZero b] in
theorem anchor_zero (d : ℕ) (m N : ℕ) :
    anchor ((stage s b d).axis hb) ((stage r b d).axis hb) N ((0,0) : Site m) = (0,0) := by
  simp [anchor,knot,Pattern.axis,stage,pad_zero,s₀,r₀]

include s₀ r₀ in
theorem fine_stage (z : Index) : ∀ᶠ d in atTop,
    ‖potential (sequence s r hb hc e a d) z‖ ≤ jointBound B * exp (-fineDecay (b*n) B z) := by
  obtain ⟨t,i,x,y⟩ := z
  filter_upwards [wide_fine n hb x,wide_fine n hb y,wide t] with d hx hy ht
  have a₀ := fine_bound (regular s hb d) (regular r hb d) hc e
    (origin (width d) a) (i,x,y) 0 (-(t:Fin (width d)))
  simp only [profile,origin,anchor_zero s r hb s₀ r₀,plane_distance hx hy,clock_distance ht] at a₀
  exact a₀

theorem coarse_stage (z : Index) : ∀ᶠ d in atTop,
    ‖multiplier (sequence s r hb hc e a d) z‖ ≤ jointBound B * exp (-coarseDecay B z) := by
  obtain ⟨t,i,x,y⟩ := z
  filter_upwards [wide x,wide y,wide t] with d hx hy ht
  have a₁ := link_bound (regular s hb d) (regular r hb d) hc e
    (origin (width d) a) (i,x,y) 0 (-(t:Fin (width d)))
  simp only [travel,origin,plane_distance hx hy,clock_distance ht] at a₁
  exact a₁

theorem potential_limit {F : ℕ → Pair} (u : Tendsto F atTop (𝓝 D)) (z : Index) :
    Tendsto (fun d => potential (F d) z) atTop (𝓝 (potential D z)) :=
  (continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp u z)

theorem multiplier_limit {F : ℕ → Pair} (u : Tendsto F atTop (𝓝 D)) (z : Index) :
    Tendsto (fun d => multiplier (F d) z) atTop (𝓝 (multiplier D z)) :=
  (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp u z)

include q h s₀ r₀ in
theorem fine_bound_limit (z : Index) :
    ‖potential D z‖ ≤ jointBound B * exp (-fineDecay (b*n) B z) :=
  le_of_tendsto (potential_limit h z).norm
    (q.eventually (fine_stage s r hb hc e a s₀ r₀ z))

include q h in
theorem coarse_bound_limit (z : Index) :
    ‖multiplier D z‖ ≤ jointBound B * exp (-coarseDecay B z) :=
  le_of_tendsto (multiplier_limit h z).norm (q.eventually (coarse_stage s r hb hc e a z))

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
