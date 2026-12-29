import KSVacuum.EllipticCoverBalance

/-!
# Pointwise convergence of the elastic operator at fixed pitch
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {c H : ℝ} {F : ℕ → Coeff} {V : Coeff}
  (hb : ∀ d z, ‖F d z‖ ≤ H) (h : ∀ z, Tendsto (fun d => F d z) atTop (𝓝 (V z)))

def PlaneLimit (S : ℕ → PlaneC) (U : PlaneC) :=
  ∀ x y, Tendsto (fun d => S d x y) atTop (𝓝 (U x y))

variable {S T : ℕ → PlaneC} {U W : PlaneC}

theorem PlaneLimit.add (r : PlaneLimit S U) (s : PlaneLimit T W) :
    PlaneLimit (fun d => S d + T d) (U + W) := fun x y => (r x y).add (s x y)

theorem PlaneLimit.sub (r : PlaneLimit S U) (s : PlaneLimit T W) :
    PlaneLimit (fun d => S d - T d) (U - W) := fun x y => (r x y).sub (s x y)

theorem PlaneLimit.diff (r : PlaneLimit S U) (k : ℕ) (a : Fin 3) (j : ℤ) :
    PlaneLimit (fun d => Exhaustion.diff k a j (S d)) (Exhaustion.diff k a j U) := by
  intro x y
  apply Tendsto.const_mul
  refine Tendsto.sub ?_ (r x y)
  by_cases p : a = 0
  · simpa only [shift,p,ite_true] using r (x+j) y
  simpa only [shift,p,ite_false] using r x (y+j)

theorem PlaneLimit.spin (r : PlaneLimit S U) (k : ℕ) (a : Fin 3) :
    PlaneLimit (fun d => Exhaustion.spin k a (S d)) (Exhaustion.spin k a U) := by
  by_cases p : a = 0
  · simp only [Exhaustion.spin,p,ite_true]
    exact fun x y => (r.diff k 1 (-1) x y).neg
  simpa only [Exhaustion.spin,p,ite_false] using r.diff k 0 (-1)

theorem diff_bound (r : Bounded U H) (k : ℕ) (a : Fin 3) (j : ℤ) :
    Bounded (diff k a j U) (k * (H+H)) := by
  intro x y
  rw [diff,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (r x y))
  unfold shift
  split <;> exact r _ _

include hb in
theorem curl_bound (k : ℕ) (t : ℤ) (d : ℕ) :
    Bounded (curl k (F d) t) (k*(H+H)+k*(H+H)) :=
  fun x y => (norm_sub_le _ _).trans
    (add_le_add (diff_bound (U := planeAt (F d) t 1) (fun _ _ => hb d _) k 0 1 x y)
      (diff_bound (U := planeAt (F d) t 0) (fun _ _ => hb d _) k 1 1 x y))

include h

theorem planeAt_limit (t : ℤ) (a : Fin 3) :
    PlaneLimit (fun d => planeAt (F d) t a) (planeAt V t a) := fun x y => h (t,a,x,y)

theorem flux_limit (k : ℕ) (t : ℤ) (a : Fin 3) :
    PlaneLimit (fun d => flux k (F d) t a) (flux k V t a) :=
  ((planeAt_limit h (t+1) a).sub (planeAt_limit h t a)).sub ((planeAt_limit h t 2).diff k a 1)

theorem curl_limit (k : ℕ) (t : ℤ) :
    PlaneLimit (fun d => curl k (F d) t) (curl k V t) :=
  ((planeAt_limit h t 1).diff k 0 1).sub ((planeAt_limit h t 0).diff k 1 1)

include hb

theorem stress_limit (hc : 0 < c) (k : ℕ) (t : ℤ) :
    PlaneLimit (fun d => stress k c (F d) t) (stress k c V t) := by
  intro x y
  apply Tendsto.add
  · exact (Spectrum.result_limit hc (A := fun _ => 2) (D := 2) (fun _ => by norm_num)
      (curl_bound hb k t) (curl_limit h k t) k x y).const_mul 2
  exact Spectrum.result_limit hc Spectrum.sign_bound
    (fun d z w => (norm_add_le _ _).trans (add_le_add (curl_bound hb k (t-1) d z w)
      (curl_bound hb k (t+1) d z w)))
    ((curl_limit h k (t-1)).add (curl_limit h k (t+1))) k x y

theorem elastic_limit (hc : 0 < c) (k : ℕ) (z : Index) :
    Tendsto (fun d => elastic k c (F d) z) atTop (𝓝 (elastic k c V z)) := by
  obtain ⟨t,a,x,y⟩ := z
  simp only [elastic]
  apply Tendsto.div_const
  by_cases w : a = 2
  · simp only [w,ite_true]
    exact (((flux_limit h k t 0).diff k 0 (-1)).add
      ((flux_limit h k t 1).diff k 1 (-1)) x y).neg
  simp only [w,ite_false]
  exact (((flux_limit h k (t-1) a).sub (flux_limit h k t a)).add
    ((stress_limit hb h hc k t).spin k a)) x y

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
