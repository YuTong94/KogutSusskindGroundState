import KSVacuum.RectMarginLater

/-!
# Grid hypotheses for arbitrary later factors after the original two words
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k n m l N M T X Y r b : ℕ}
  (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable [NeZero b] [NeZero X] [NeZero Y]
  (u v : Pattern r) (hb : 0 < b)
  (e₀ : ∀ i : ℤ, u.p (i+b*N) = u.p i + X)
  (e₁ : ∀ i : ℤ, v.p (i+b*M) = v.p i + Y)

def tilePattern {L o z : ℕ} [NeZero L] [NeZero o] [NeZero z]
    (h : X*z = L) (q : N*z ∣ o)
    (t : ∀ i : ℤ, u.p (i+b*N) = u.p i + X) : Tiling (u.axis hb) N L o :=
  let v : ∀ i : ℤ, u.p (i+b*(N*z:ℕ)) = u.p i + L := h ▸ PeriodicGrid.tile_word u t z
  ⟨N*z,inferInstance,u.repeats hb v,pattern_mass u hb v,q,
    (Nat.le_mul_of_pos_right _ (NeZero.pos z)).trans (Nat.le_of_dvd (NeZero.pos o) q)⟩

variable (h : Ordinary P.east) (d : Ordinary P.north)
  (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k)
variable (ax : ∀ i : ℤ, P.east.axis.t i = i*k) (ay : ∀ i : ℤ, P.north.axis.t i = i*k)

omit [NeZero l] [NeZero T] in
include h d s sz ax ay hc sf r₀ small e₀ e₁ in
theorem later_successor : P.Successor (u.axis hb) (v.axis hb) X Y c B β := by
  have hk : 0 < k := by have := P.east.large; omega
  have z := Nat.mul_pos hk hb
  let : NeZero (k*b) := ⟨z.ne'⟩
  refine ⟨h,d,s,sz,PeriodicGrid.pattern_family hc sf r₀ small u v hb e₀ e₁,?_,?_⟩
  · exact ⟨_,_,_,PeriodicGrid.pattern_family hc sf r₀ small u v z
      (next_period u e₀ P.east ax) (next_period v e₁ P.north ay),
      next_coupling u hb P.east ax h z,next_coupling v hb P.north ay d z⟩
  exact ⟨X*Y,N*Y*(M*X),inferInstance,inferInstance,dvd_mul_right _ _,dvd_mul_left _ _,
    ⟨tilePattern u hb (rfl : X*Y = X*Y) (dvd_mul_right _ _) e₀⟩,
    ⟨tilePattern v hb (Nat.mul_comm Y X) (dvd_mul_left _ _) e₁⟩⟩

end KSVacuum.Haar.Forest.Rect.Mesh
