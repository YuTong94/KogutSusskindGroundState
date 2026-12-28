import KSVacuum.AdiabaticVector
import KSVacuum.RampGround

/-!
# Composing the two physical ramps on the common spin space

Both propagators are constructed. Starting in the compressed ground
state, the final distance in norm, after phase alignment, is bounded
by twice the sum of the two projection errors.
-/

noncomputable section
open Module Set
namespace KSVacuum.Physical.Ramp
open Adiabatic
attribute [local instance] complete

variable {N m n : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j) (hm : 1 < m) (hd : 2 ≤ finrank ℂ E)
  {a X x u g T b M K : ℝ}

structure Along (a X g : ℝ) : Prop where
  positive : 0 < g
  start : 0 < a
  le : a ≤ X
  low : ∀ x u, a ≤ x → x ≤ X → 0 ≤ u → u ≤ 1 → u = 1 ∨ x = X →
    g ≤ Variational.gap (energy U hm x u)

structure Follows (U : E →ₗᵢ[ℂ] States hn j) (hm : 1 < m) (hd : 2 ≤ finrank ℂ E)
    (a X T δ : ℝ) : Prop where
  phases : ∃ F G, UnitaryPath (up U hm a X) T F ∧ UnitaryPath (down U hm X) T G ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖c • vector U hm hd X 0 - G 1 (F 1 (vector U hm hd a 1))‖ ≤ δ

variable {U hm} {V : ℝ → E →L[ℂ] E}

theorem Follows.mono {α β : ℝ} {hd : 2 ≤ finrank ℂ E}
    (h : Follows U hm hd a X T α) (e : α ≤ β) :
    Follows U hm hd a X T β := by
  obtain ⟨F,G,hf,hg,c,hc,l⟩ := h.phases
  exact ⟨F,G,hf,hg,c,hc,l.trans e⟩

theorem Along.first (h : Along U hm a X g) (ht : 0 < T)
    (d : RampData (up U hm a X) V b M K) :
    ∃ F, UnitaryPath (up U hm a X) T F ∧
      pureDistance (vector U hm hd X 1) (F 1 (vector U hm hd a 1)) ≤ loss T g⁻¹ b M K := by
  have f (t) (ht' : t ∈ interval) : IsGround (up U hm a X t)
      (bottom U hm (affine a X t) 1) g (vector U hm hd (affine a X t) 1) := by
    obtain ⟨l,r⟩ := affine_range h.le ht'
    exact ground _ _ _ (h.low _ _ l r zero_le_one le_rfl (Or.inl rfl))
  obtain ⟨F,p,q⟩ := transport_exists h.positive ht f d
  rw [show affine a X 1 = X by simp [affine],show affine a X 0 = a by simp [affine]] at q
  exact ⟨F,p,q⟩

theorem Along.second (h : Along U hm a X g) (ht : 0 < T) :
    ∃ G, UnitaryPath (down U hm X) T G ∧
      pureDistance (vector U hm hd X 0) (G 1 (vector U hm hd X 1)) ≤ loss T g⁻¹ 0 (16/X) 0 := by
  have f (t) (ht' : t ∈ interval) : IsGround (down U hm X t)
      (bottom U hm X (1-t)) g (vector U hm hd X (1-t)) := by
    exact ground _ _ _ (h.low _ _ h.le le_rfl (sub_nonneg.mpr ht'.2)
      (sub_le_self _ ht'.1) (Or.inr rfl))
  obtain ⟨G,p,q⟩ := transport_exists h.positive ht f (down_data _ _ (h.start.trans_le h.le))
  rw [sub_self,sub_zero] at q
  exact ⟨G,p,q⟩

theorem Along.both (h : Along U hm a X g) (ht : 0 < T)
    (d : RampData (up U hm a X) V b M K) :
    Follows U hm hd a X T (2 * loss T g⁻¹ 0 (16/X) 0 + 2 * loss T g⁻¹ b M K) := by
  obtain ⟨F,hF,p⟩ := h.first hd ht d
  obtain ⟨G,hG,q⟩ := h.second hd ht
  have e : 1 ∈ interval := ⟨zero_le_one,le_rfl⟩
  obtain ⟨c,hc,ec⟩ := phase_bound (vector_unit _ _ _ _ _)
    ((hF.isometry e _).trans (vector_unit _ _ _ _ _)) p
  obtain ⟨d',hd',ed⟩ := phase_bound (vector_unit _ _ _ _ _)
    ((hG.isometry e _).trans (vector_unit _ _ _ _ _)) q
  refine ⟨F,G,hF,hG,c*d',by rw [norm_mul,hc,hd',one_mul],?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c • G 1 (vector U hm hd X 1)) _).trans
  rw [mul_smul,← smul_sub,norm_smul,hc,one_mul,← map_smul,← map_sub,hG.isometry e]
  exact add_le_add ed ec

end KSVacuum.Physical.Ramp
