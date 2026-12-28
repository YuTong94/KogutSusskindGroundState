import KSVacuum.SlabCurl

/-!
# Splitting the exact slab factor into local curls and one radial multiplier
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N m : ℕ} [NeZero N]
variable {a c t : ℝ}

def electricRoot (k : ℕ) (D : ℂ) (c : ℝ) (a : Fin 3) (N : ℕ) :=
  ((√c⁻¹:ℝ):ℂ) • electricCurl k D a N

def magneticRoot (k N : ℕ) [NeZero N] (c t : ℝ) :=
  (magRoot k N c t).comp (magneticCurl k N)

theorem electric_component (k : ℕ) (D : ℂ) (c t : ℝ) (a : Fin 3) (ha : a ≠ 2)
    (x : Fields N) :
    component a N (A k D c t N x) = electricRoot k D c a N x := by
  apply (freq N).injective
  funext i j
  rw [component_freq,A_apply,modes_factor,electricRoot,LinearMap.smul_apply,map_smul,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,elec_freq]
  fin_cases a
  · rfl
  · rfl
  exact False.elim (ha rfl)

theorem magnetic_component (k : ℕ) (D : ℂ) (c t : ℝ) (x : Fields N) :
    component 2 N (A k D c t N x) = magneticRoot k N c t x := by
  apply (freq N).injective
  funext i j
  rw [component_freq,A_apply,modes_factor,magneticRoot,comp_apply,magRoot,radial_freq,
    mag_freq D]
  rfl

theorem pair_components (x y : Fields N) :
    ⟪x,y⟫_ℂ = ⟪component 0 N x,component 0 N y⟫_ℂ +
      ⟪component 1 N x,component 1 N y⟫_ℂ + ⟪component 2 N x,component 2 N y⟫_ℂ := by
  rw [field_inner,Fin.sum_univ_three,node_inner,node_inner,node_inner]
  rfl

theorem pair_split (k : ℕ) (D : ℂ) (c t : ℝ) (x y : Fields N) :
    ⟪A k D c t N x,A k D c t N y⟫_ℂ =
      ⟪electricRoot k D c 0 N x,electricRoot k D c 0 N y⟫_ℂ +
      ⟪electricRoot k D c 1 N x,electricRoot k D c 1 N y⟫_ℂ +
      ⟪magneticRoot k N c t x,magneticRoot k N c t y⟫_ℂ := by
  rw [pair_components, electric_component _ _ _ _ 0 (by decide),
    electric_component _ _ _ _ 0 (by decide), electric_component _ _ _ _ 1 (by decide),
    electric_component _ _ _ _ 1 (by decide), magnetic_component, magnetic_component]

end KSVacuum.Uneven.Slab
