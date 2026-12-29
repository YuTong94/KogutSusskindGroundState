import KSVacuum.MicroHeatKilled

/-!
# A backward barrier for the maximum on a finite observation grid
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

theorem free_chain {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    chain probability (oneLink s) (oneLink t) = oneLink (s+t) :=
  funext fun p => funext fun q => oneLink_add hs ht p q

variable {D E : Set GroupQ} {s T r : ℝ} (hs : 0 < s) (v : 36*T ≤ 1) (hr : 0 ≤ r)
  (hD : MeasurableSet D) (hE : MeasurableSet E) (i : E ⊆ D)
  (gap : ∀ q ∉ D, ∀ z ∈ E, r ≤ geodesic q z)
include hs v hr hD hE i gap

/-- Comparing with a smaller terminal set bounds the full exit cost by a
single endpoint tail, regardless of how many observations there are. -/
theorem motion_barrier (n : ℕ) (u : clock s n ≤ T) (p : GroupQ) :
    mass (probability.restrict E) (oneLink (clock s n)) p - endpointCost T r ≤
      surviving D s n p := by
  induction n generalizing p with
  | zero =>
    rw [clock_zero] at u ⊢
    have h : s ≤ 1 := by linarith
    have m : Integrable (oneLink s p) probability := int_compact (oneLink_left hs p)
    apply (sub_le_self _ (endpointCost_pos T r).le).trans
    exact setIntegral_mono_set m.integrableOn
      (ae_of_all _ fun z => (oneLink_pos hs h p z).le) (Eventually.of_forall i)
  | succ n ih =>
    have h : s ≤ 1 := by linarith [(clock_ge hs (n+1)).trans u]
    rw [clock_step] at u ⊢
    have a : clock s n ≤ T := by linarith
    have b := oneLink_continuous (clock_pos hs n)
    rw [← free_chain hs (clock_pos hs n),mass_chain _ _ (oneLink_continuous hs) b]
    have e : surviving D s (n+1) p =
        ∫ q in D, oneLink s p q * surviving D s n q ∂probability :=
      skeleton_mass _ (oneLink_continuous hs) n p
    rw [e]
    exact restrict_step hD _ (oneLink_left hs p) (continuous_mass _ b)
      (surviving_continuous hs D n) (fun q => (oneLink_pos hs h p q).le)
      (oneLink_mass hs p) (ih a)
      (fun q j => endpoint_tail (clock_pos hs n) a v hr q hE (gap q j))

theorem motion_maximum (n : ℕ) (u : clock s n ≤ T) (p : GroupQ)
    (near : ∀ z ∉ E, r ≤ geodesic p z) :
    1 - 2 * endpointCost T r ≤ surviving D s n p := by
  apply le_trans _ (motion_barrier hs v hr hD hE i gap n u p)
  have d := clock_pos hs n
  have z := endpoint_tail d u v hr p hE.compl near
  have m := (integral_add_compl hE (int_compact (oneLink_left d p)
    (μ := probability))).trans (oneLink_mass d p)
  unfold mass at *
  linarith only [m,z]

end KSVacuum.Physical.PW.Micro
