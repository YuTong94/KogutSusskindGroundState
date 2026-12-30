import KSVacuum.PhysicalPinnedKinetic

/-!
# The pinned Hamiltonian is the sum of the electric and potential operators
-/

noncomputable section
open scoped InnerProductSpace LinearPMap
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space includeState)
variable {N m : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}

/-- The bounded magnetic and pin multiplier preserves the invariant sector. -/
def potential (hm : 1 < m) (x u : ℝ) : Space N →L[ℂ] Space N :=
  (multiplier (NeZero.pos N) hm x u).restrict
    (p := invariant (NeZero.pos N)) (q := invariant (NeZero.pos N)) (by
      intro v hv g
      rw [pull_multiplier,hv g])

theorem potential_val (v : Space N) :
    (potential hm x u v).val = multiplier (NeZero.pos N) hm x u v.val := rfl

private theorem pair_potential (a w : Domain N) :
    pair hm x u a w = (x:ℂ)/2 * electric a w +
      ⟪includeState a,potential hm x u (includeState w)⟫_ℂ := rfl

/-- The operator domain is exactly the electric domain. The positive
coupling lets us recover the electric image from the graph pair. -/
theorem graph_sum (d : Resolution hm N x u) (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔ ∃ k : Space N, FormAction v k ∧
      y = ((x:ℂ)/2) • k + potential hm x u v := by
  rw [d.graph_iff hx]
  constructor
  · rintro ⟨w,rfl,h⟩
    have c : (x:ℂ)/2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (by norm_num)
    let k := ((x:ℂ)/2)⁻¹ • (y - potential hm x u (includeState w))
    have e : y = ((x:ℂ)/2) • k + potential hm x u (includeState w) := by
      dsimp only [k]
      rw [smul_inv_smul₀ c,sub_add_cancel]
    refine ⟨k,⟨w,rfl,?_⟩,e⟩
    intro a
    have b := h a
    rw [pair_potential,e,inner_add_right,inner_smul_right (𝕜 := ℂ) (E := Space N)] at b
    exact mul_left_cancel₀ c (add_right_cancel b)
  · rintro ⟨k,⟨w,rfl,h⟩,rfl⟩
    refine ⟨w,rfl,?_⟩
    intro a
    have b : electric a w = ⟪includeState a,k⟫_ℂ := h a
    rw [pair_potential,inner_add_right,inner_smul_right (𝕜 := ℂ) (E := Space N),b]

end KSVacuum.Physical.FixedBox.Casimir
