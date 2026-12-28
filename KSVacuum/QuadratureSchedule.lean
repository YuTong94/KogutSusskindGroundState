import KSVacuum.GridPolynomials
import KSVacuum.PotentialVariation

/-!
# A single tensor grid throughout both ramps

The prescribed degree suffices even with the coarser Lipschitz
constant for arbitrary m > 1. The row count is polynomial per link.
-/

noncomputable section
open Filter
namespace KSVacuum.Quadrature
open Physical Physical.Ramp Simulation
set_option maxRecDepth 8000

variable {N m S : ℕ} {X : ℝ}

def polynomialDegree (S : ℕ) := 4*S^2360
def order (S : ℕ) := polynomialDegree S + twiceSpin S + twiceSpin S

theorem grid_budget (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    (hc : 34816*D X ≤ (S:ℝ)^4) :
    2*variation X S*(8*(N:ℝ)^2/(S:ℝ)^1180) ≤ nodeTolerance S/2 := by
  have p : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  have e : 0 ≤ D X := by unfold D; positivity
  calc
    _ ≤ 2*variation X S*(8*(S:ℝ)^2/(S:ℝ)^1180) := by
      unfold variation
      gcongr
    _ = 17408*D X/(S:ℝ)^1044 := by
      field_simp
      unfold variation
      ring
    _ = (34816*D X/(S:ℝ)^4)/(S:ℝ)^1040/2 := by
      rw [show 1044 = 4+1040 by decide,pow_add,div_mul_eq_div_div]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hc)
        (by positivity : 0 ≤ (S:ℝ)^1040)) (by norm_num)

theorem approximate_symbol (hn : 0 < N) (hm : 1 < m) (hX : 0 < X)
    (hS : 2 ≤ S) (hN : N ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4) :
    Good hn hm X S (polynomialDegree S) := by
  have p : 0 < S := by omega
  have h : ((S:ℝ)^1180)^2 = ((S^2360:ℕ):ℝ) := by rw [Nat.cast_pow,← pow_mul]
  intro x hx _ u hu hu'
  obtain ⟨g,hg,he⟩ := polynomial_approximation (by positivity) (by positivity) h
    (by unfold variation D; positivity) (symbol_lipschitz hn hm hX hS hN hx hu hu')
  exact ⟨g,hg,fun U => (he U).trans (grid_budget hX hS hN hc)⟩

theorem degree_enough (S : ℕ) : twiceSpin S + twiceSpin S ≤ order S := by
  rw [order,add_assoc]
  exact Nat.le_add_left _ _

def table (S : ℕ) : Rule (order S) := rule (order S)

theorem rows (S : ℕ) : Fintype.card (table S).Row ≤ (4*S^2360 + 4*S^236 + 1)^4+1 := by
  apply (table S).size.trans
  simp only [order,polynomialDegree,twiceSpin]
  exact le_of_eq (by ring)

theorem table_works (hn : 0 < N) (hm : 1 < m) (hX : 0 < X)
    (hS : 2 ≤ S) (hN : N ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4) :
    Nodes hn hm X S ((table S).isometry hn .full (degree_enough S)) ((table S).values hn hm) :=
  (table S).scheduled_nodes hn hm hX hS hN le_rfl (approximate_symbol hn hm hX hS hN hc)

theorem table_eventually (hX : 0 < X) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ hn : 0 < N, ∀ m, ∀ hm : 1 < m,
      Nodes hn hm X S ((table S).isometry hn .full (degree_enough S)) ((table S).values hn hm) := by
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (34816*D X))] with S hs hc
  have u : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  intro N hN hn m hm
  exact table_works hn hm hX hs hN (hc.trans (le_self_pow₀ u (by decide)))

end KSVacuum.Quadrature
