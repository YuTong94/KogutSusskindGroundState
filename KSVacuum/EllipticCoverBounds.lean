import KSVacuum.EllipticCoverFiniteSet

/-!
# Uniform weighted square bounds for all finite windows as the periods grow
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

def squared (α : ℝ) (U : Coeff) (t : ℤ) (i : Place) :=
  (exp (α * radius i.2.1 i.2.2) * ‖U (t,i)‖)^2

def cost (B : ℝ) (t : ℤ) := (jointBound B * exp (-timeRate B * t.natAbs))^2

include s₀ r₀ in
theorem eventual_fine_sq (S : Finset Place) (t : ℤ) : ∀ᶠ d in atTop,
    ∑ i ∈ S, squared (spatialExponent B / (b*n:ℕ)) (potential (sequence s r hb hc e a d)) t i ≤
      cost B t := by
  filter_upwards [eventually_unique (f := fineCount n b) (wide_fine n hb) S,
    eventual_radius (f := fineCount n b) (wide_fine n hb) S,wide t] with d inj a₀ ht
  let g := (stage s b d).axis hb
  let f := (stage r b d).axis hb
  let z := anchor g f (fineCount n b d) (origin (width d) a).2
  let u := columnResponse (regular s hb d) (regular r hb d) hc e (origin (width d) a) 0
    (-(t:Fin (width d)))
  let w := weights g f (spatialExponent B) z (width d)
  have a₁ := (norm_fst_le (w.up u)).trans (columnResponse_norm (regular s hb d)
    (regular r hb d) hc e (origin (width d) a) 0 (-(t:Fin (width d))))
  rw [clock_distance ht] at a₁
  have m : z = (0,0) := anchor_zero s r hb s₀ r₀ d _ _
  have v := window_sum S (fun i => profile (b*n) (spatialExponent B) z i.2) u.1
    (fun i => spatialExponent B / (b*n:ℕ) * radius i.2.1 i.2.2) inj
    (fun i hi => by rw [profile,m,a₀ i hi])
  exact v.trans (pow_le_pow_left₀ (norm_nonneg _) a₁ 2)

theorem eventual_coarse_sq (S : Finset Place) (t : ℤ) : ∀ᶠ d in atTop,
    ∑ i ∈ S, squared (spatialExponent B) (multiplier (sequence s r hb hc e a d)) t i ≤
      cost B t := by
  filter_upwards [eventually_unique (f := width) wide S,eventual_radius (f := width) wide S,
    wide t] with d inj a₀ ht
  let g := (stage s b d).axis hb
  let f := (stage r b d).axis hb
  let z := anchor g f (fineCount n b d) (origin (width d) a).2
  let u := columnResponse (regular s hb d) (regular r hb d) hc e (origin (width d) a) 0
    (-(t:Fin (width d)))
  let w := weights g f (spatialExponent B) z (width d)
  have a₁ := (norm_fst_le (w.up u).2).trans ((norm_snd_le (w.up u)).trans
    (columnResponse_norm (regular s hb d) (regular r hb d) hc e
      (origin (width d) a) 0 (-(t:Fin (width d)))))
  rw [clock_distance ht] at a₁
  have a₂ : 0 < spatialExponent B := half_pos (spatialRate_pos ((scale_pos hc).trans_le e))
  have v := window_sum S (fun i => coarseProfile g f (spatialExponent B) z i.2) u.2.1
    (fun i => spatialExponent B * radius i.2.1 i.2.2) inj
    (fun i hi => by
      rw [← a₀ i hi]
      exact coarse_profile_lower (regular s hb d) (regular r hb d) a₂.le (0,0) _)
  exact v.trans (pow_le_pow_left₀ (norm_nonneg _) a₁ 2)

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
