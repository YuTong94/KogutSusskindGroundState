import KSVacuum.FiniteQuadrature
import KSVacuum.PolynomialDimension

/-!
# Quaternion moments and a one-link quadrature

Each real coordinate can occur at most d times. The extra constant
moment makes the number of nodes at most (d+1)^4 + 1.
-/

noncomputable section
open MeasureTheory Module Finset
open scoped InnerProductSpace Quaternion
namespace KSVacuum.Quadrature
open Physical Physical.Test Haar

abbrev Index (d : ℕ) := Fin 4 → Fin (d+1)

variable {N d : ℕ}

def position (i : Fin 4) (q : GroupQ) := ⟪frame4 i, reprQ q⟫_ℝ
def moments (d : ℕ) (q : GroupQ) (r : Index d) :=
  ∏ i, position i q ^ (r i).val

theorem moments_continuous (d : ℕ) : Continuous (moments d) := by
  apply continuous_pi
  intro r
  exact continuous_finsetProd _ fun i _ =>
    (continuous_const.inner (show Continuous reprQ from continuous_subtypeVal)).pow _

structure Rule (d : ℕ) where
  Row : Type
  finite : Fintype Row
  node : Row → GroupQ
  weight : Row → ℝ
  size : Fintype.card Row ≤ (d+1)^4+1
  pos : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1
  exactness : ∀ r, ∫ q, moments d q r ∂probability = ∑ i, weight i * moments d (node i) r

attribute [instance] Rule.finite

theorem rule_exists (d : ℕ) : Nonempty (Rule d) := by
  obtain ⟨ι,inst,y,w,hsize,hp,hs,he⟩ := positive probability (moments_continuous d)
  refine ⟨⟨ι,inst,y,w,?_,hp,hs,?_⟩⟩
  · simpa only [finrank_pi,Index,Fintype.card_fun,Fintype.card_fin] using hsize
  intro r
  let L : (Index d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj r
  have h : Integrable (moments d) probability :=
    (moments_continuous d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ q, L (moments d q) ∂probability = _
  rw [L.integral_comp_comm h,← he,map_sum]
  exact sum_congr rfl fun i _ => rfl

def rule (d : ℕ) := Classical.choice (rule_exists d)

namespace Rule

variable (R : Rule d)

theorem exact_complex (r : Index d) :
    ∫ q, (moments d q r:ℂ) ∂probability =
      ∑ i, (R.weight i:ℂ) * (moments d (R.node i) r:ℂ) := by
  rw [integral_complex_ofReal,R.exactness]
  push_cast
  rfl

abbrev Label (R : Rule d) (N : ℕ) := Edge N → R.Row

def config (i : R.Label N) : Config N := fun e => R.node (i e)

def mass (i : R.Label N) := ∏ e, R.weight (i e)

theorem mass_pos (i : R.Label N) : 0 < R.mass i :=
  prod_pos fun _ _ => R.pos _

theorem mass_total (N : ℕ) : ∑ i : R.Label N, R.mass i = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Edge N) i => R.weight i)]
  simp [R.total]

end Rule
end KSVacuum.Quadrature
