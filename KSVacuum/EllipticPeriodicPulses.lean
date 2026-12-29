import KSVacuum.EllipticPeriodicCirculations

/-!
# Common cover solutions for every rectangular pulse and the unit lattice
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}

structure Response (g f : AxisMap k) (c B α : ℝ) (a : Fin 3) where
  U : Coeff
  V : Coeff
  control : Energy.Source k c B α U
  summable : Summable V
  constraint : read g f U = unitAt a
  forces : Exhaustion.elastic k c U = -pull g f V

theorem common_rate (p : 0 < B) : ∃ α, Rate B α ∧ 2*α ≤ jointExponent B := by
  obtain ⟨α,u,v⟩ := rate_exists p (half_pos (joint_positive p))
  exact ⟨α,u,by linarith⟩

theorem single_response (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
    (z : 2*α ≤ jointExponent B) (a : Fin 3) :
    Nonempty (Response identityAxis identityAxis c B α a) := by
  have l : α ≤ jointExponent B := by linarith [u.pos]
  obtain ⟨V,v,t⟩ := unit_equation hc e u l a
  exact ⟨⟨unitAt a,V,single_source hc e u l a,v,read_id _,t⟩⟩

theorem patterned_response [NeZero b] (s r : Pattern n) (hb : 0 < b) (hc : 0 < c)
    (e : scale c ≤ B) (u : Rate B α) (z : 2*α ≤ jointExponent B) (a : Fin 3) (x y : ℤ) :
    Nonempty (Response ((Exhaustion.center s x).axis hb) ((Exhaustion.center r y).axis hb) c B α a) := by
  obtain ⟨D,w⟩ := centered_limit s r hb hc e a x y
  exact ⟨⟨Exhaustion.potential D,Exhaustion.multiplier D,from_limit w (centered s x) (centered r y) u z,
    w.multiplierSum,w.constraint,w.stationary⟩⟩

variable [NeZero m] [NeZero l] (p : Response g f c B α a)
  (w : g.Repeats m N) (w' : f.Repeats l M) (hc : 0 < c)

def Response.field (p : Response g f c B α a) (T N M : ℕ) :=
  periodicField T N M p.control.abs

include w w' hc in
theorem Response.minimum (p : Response g f c B α a) :
    Energy.Minimizes g f m l c a (p.field T N M) :=
  rectangular_minimum w w' hc p.control.abs p.summable p.constraint p.forces

include w w' hc in
theorem Response.least (p : Response g f c B α a)
    (u : Profiles (track h q k c (p.field T N M))) (b : PeriodicProfiles h q u) :
    ∃ A : RectPath h q k c (p.field T N M), Least g f m l a A ∧ ∀ d, (A.path d).profile = u d :=
  ⟨rectangularArc h q b,attain hc (p.minimum w w' hc) b,fun _ => rfl⟩

include w w' hc p in
theorem pulse_readings (e : scale c ≤ B) (u : Rate B α) (v : Least g f m l a A) :
    Readings A (α/2/2) (spacePrice B α) (timePrice B α) :=
  v.readings p.control (p.minimum w w' hc) (period_lower w) (period_lower w') hc e u

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
