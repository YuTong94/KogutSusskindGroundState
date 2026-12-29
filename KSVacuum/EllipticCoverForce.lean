import KSVacuum.EllipticCoverStationary

/-!
# The uniform pointwise exponential bound for the physical force on the cover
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

def length (k : ℕ) (z : Index) := radius z.2.2.1 z.2.2.2 / k + z.1.natAbs

include s₀ r₀ in
theorem eventual_force (u : Rate B α) (l : α ≤ jointExponent B) (v : Index) :
    ∀ᶠ d in atTop, exp (α/(b*n:ℕ) * radius v.2.2.1 v.2.2.2) *
      ‖elastic (b*n) c (potential (sequence s r hb hc e a d)) v‖ ≤
        boundaryCost B * exp (-α * v.1.natAbs) / (b*n:ℕ) := by
  obtain ⟨t,i,x,y⟩ := v
  filter_upwards [wide_fine n hb x,wide_fine n hb y,wide t] with d hx hy ht
  have w := (sampled_boundary (regular s hb d) (regular r hb d) hc e u l
    (mass s hb d) (mass r hb d) (origin (width d) a) 0 (-(t:Fin (width d)))).force i (x,y)
  simp only [profile,origin,anchor_zero s r hb s₀ r₀,plane_distance hx hy,clock_distance ht] at w
  rw [sequence,finite_equation]
  exact w

include q h s₀ r₀ in
theorem force_bound (u : Rate B α) (l : α ≤ jointExponent B) (v : Index) :
    ((b*n:ℕ):ℝ) * ‖elastic (b*n) c (potential D) v‖ ≤
      boundaryCost B * exp (-α * length (b*n) v) := by
  have p (d : ℕ) (z : Index) :
      ‖potential ((sequence s r hb hc e a ∘ σ) d) z‖ ≤ jointBound B :=
    (norm_fst_le _).trans (uniform _ _ hc e a _ z)
  have w := le_of_tendsto ((elastic_limit p (potential_limit h) hc (b*n) v).norm.const_mul _)
    (q.eventually (eventual_force s r hb hc e a s₀ r₀ u l v))
  have k : 0 < ((b*n:ℕ):ℝ) := by exact_mod_cast (s.axis hb).large
  rw [le_div_iff₀' k,mul_left_comm] at w
  rw [length,mul_add,show -α * (radius v.2.2.1 v.2.2.2 / (b*n:ℕ)) =
    -(α/(b*n:ℕ) * radius v.2.2.1 v.2.2.2) by ring,exp_add,exp_neg]
  rw [mul_left_comm,← div_eq_inv_mul,le_div_iff₀' (exp_pos _)]
  exact w

variable {s r hb hc e a}

theorem Limit.force (w : Limit s r hb hc e a D) (s₀ : s.p 0 = 0) (r₀ : r.p 0 = 0)
    (u : Rate B α) (l : α ≤ jointExponent B) (v : Index) :
    ((b*n:ℕ):ℝ) * ‖elastic (b*n) c (potential D) v‖ ≤
      boundaryCost B * exp (-α * length (b*n) v) := by
  obtain ⟨σ,t,h⟩ := w.approximation
  exact force_bound s r hb hc e a t.tendsto_atTop h s₀ r₀ u l v

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
