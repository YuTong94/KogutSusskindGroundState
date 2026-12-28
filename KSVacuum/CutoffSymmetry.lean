import KSVacuum.RampGround

/-!
# The unrestricted compression preserves the physical subspace

Polarization turns invariance of the energy into an operator identity.
On the physical subspace the restriction agrees with the separately
defined physical compression.
-/

noncomputable section
open Module
open scoped InnerProductSpace
namespace KSVacuum.Physical

theorem intertwine_forms {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (J : E →ₗᵢ[ℂ] F)
    (A : E →ₗ[ℂ] E) (B : F →ₗ[ℂ] F) (h : ∀ v, ⟪B (J v),J v⟫_ℂ = ⟪A v,v⟫_ℂ)
    (k : ∀ v, ∃ w, B (J v) = J w) (v : E) :
    B (J v) = J (A v) := by
  obtain ⟨w,hw⟩ := k v
  have eq (z : E) : ⟪B (J v),J z⟫_ℂ = ⟪A v,z⟫_ℂ := by
    rw [inner_map_polarization',inner_map_polarization' A]
    simp only [← map_add,← map_sub,← map_smul,h]
  rw [hw]
  congr 1
  apply ext_inner_right ℂ
  intro z
  rw [← J.inner_map_map,← hw]
  exact eq z

namespace Poly
variable {N m n : ℕ} {hn : 0 < N} (hm : 1 < m) (x u : ℝ)

def action (g : Gauge N) : band hn .full n →ₗᵢ[ℂ] band hn .full n where
  toFun := bandGauge g
  map_add' v w := Subtype.ext (map_add (pull hn g) v.val w.val)
  map_smul' c v := Subtype.ext (map_smul (pull hn g) c v.val)
  norm_map' v := (pull hn g).norm_map v.val

def liftBand (hn : 0 < N) (n : ℕ) : band hn .physical n →ₗᵢ[ℂ] band hn .full n where
  toFun v := ⟨v.val,v.property.1,v.property.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem quadratic {j : Sector} (v : band hn j n) :
    ⟪compressed (embed hn j n) hm x u v,v⟫_ℂ = (energy (embed hn j n) hm x u v : ℂ) := by
  rw [compressed_symmetric,compressed_form]

theorem commutes (g : Gauge N) (v : band hn .full n) :
    compressed (embed hn .full n) hm x u (action g v) =
      action g (compressed (embed hn .full n) hm x u v) := by
  apply intertwine_forms
  · intro w
    rw [quadratic,quadratic]
    exact congrArg Complex.ofReal (gauge_form hn hm g x u (embed hn .full n w))
  · intro w
    let z := compressed (embed hn .full n) hm x u (action g w)
    refine ⟨action g⁻¹ z,Subtype.ext ?_⟩
    change z.val = pull hn g (pull hn g⁻¹ z.val)
    rw [← pull_mul,inv_mul_cancel,pull_one]

theorem compressed_fixed (v : band hn .physical n) :
    (compressed (embed hn .full n) hm x u (liftBand hn n v)).val ∈ invariant hn := by
  intro g
  have e : action g (liftBand hn n v) = liftBand hn n v := Subtype.ext (v.property.2.2 g)
  have a := commutes hm x u g (liftBand hn n v)
  rw [e] at a
  exact congrArg Subtype.val a.symm

theorem intertwine (v : band hn .physical n) :
    compressed (embed hn .full n) hm x u (liftBand hn n v) =
      liftBand hn n (compressed (embed hn .physical n) hm x u v) := by
  apply intertwine_forms
  · intro w
    rw [quadratic,quadratic]
    rfl
  · intro w
    let z := compressed (embed hn .full n) hm x u (liftBand hn n w)
    exact ⟨⟨z.val,z.property.1,z.property.2,compressed_fixed hm x u w⟩,rfl⟩

end Poly
end KSVacuum.Physical
