import KSVacuum.TemporalTree

/-!
# Coercivity of the terminal linear problem with a twisted seam

The tree condition gives a particularly simple temporal bound. On
each tree edge both spatial angles vanish. The mixed curl on that edge
is precisely the vertex difference, even at the twist. This isolates
the temporal variables without using an inverse for the twisted action.
-/

noncomputable section
open Real Finset
open scoped Quaternion
namespace KSVacuum.Weak
open Axis Hodge
variable {L M : ℕ} {A B : Links} {u : Frame}

def mixed (A B : Links) (u : Frame) (O : ℍ →ₗ[ℝ] ℍ) : Links :=
  fun v i => A v i + u (move v i 1) - O (B v i) - u v

theorem tree_spatial (r : Plan L M) (hl : 0 < L) (hp : Periodic L A) (ha : Angular A)
    (hz : ZeroTree L A) :
    totalMass L A ≤ 60 * (L:ℝ)^6 * (mass L (curl A) + pinMass r A) := by
  obtain ⟨V,⟨h₁,_,h₂,h₃,_,h₄⟩,_⟩ := treeMap_inverse hl hp ha (hz.fixed hl)
  have e := Linear.stiffness_treeMap hl r 1 V
  rw [h₃] at e
  have h := (coercive r hl h₁ h₂ zero_le_one le_rfl).trans_eq e.symm
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hk : 0 ≤ pinMass r A := by unfold pinMass; positivity
  refine h₄.trans ?_
  calc
    _ ≤ 60 * (L:ℝ)^4 * stiffness r 1 A := by
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (L:ℝ)^4)]
    _ ≤ _ := by
      unfold stiffness
      have e' : 1 ≤ (L:ℝ)^2 := one_le_pow₀ hL
      linarith only [mul_le_mul_of_nonneg_right e' (by positivity : 0 ≤ (L:ℝ)^4 * pinMass r A)]

theorem tree_vertex (hz : ZeroTree L A) (hw : ZeroTree L B)
    (hu : u 0 = 0) (O : ℍ →ₗ[ℝ] ℍ) (v : Sites L) :
    ‖u (liftSite v)‖ ≤ 2*L*sqrt (totalMass L (mixed A B u O)) := by
  let d := sqrt (totalMass L (mixed A B u O))
  have hd : 0 ≤ d := sqrt_nonneg _
  have hpoint (C : Links) (w : Sites L) (i : Axis) :
      ‖C (liftSite w) i‖ ≤ sqrt (totalMass L C) := by
    apply le_sqrt_of_sq_le
    have h : ‖C (liftSite w) i‖^2 ≤ mass L (component C i) := by
      unfold mass component siteSum
      exact single_le_sum (f := fun z : Sites L => ‖C (liftSite z) i‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ w)
    apply h.trans
    cases i
    · exact le_add_of_nonneg_right (mass_nonneg _ _)
    · exact le_add_of_nonneg_left (mass_nonneg _ _)
  have e (a b : ℕ) (ha : a < L) (hb : b < L) (i : Axis) :
      ‖mixed A B u O (a,b) i‖ ≤ d :=
    hpoint (mixed A B u O) (⟨a,ha⟩,⟨b,hb⟩) i
  have bottom (a : ℕ) (ha : a < L) : ‖u (a,0)‖ ≤ a*d := by
    induction a with
    | zero =>
      change ‖u 0‖ ≤ _
      simp [hu]
    | succ a ih =>
      have h := e a 0 (by omega) (by omega) x
      rw [mixed,Nat.cast_zero,hz.2 a ha,hw.2 a ha,map_zero,sub_zero,zero_add] at h
      rw [Nat.cast_succ,Nat.cast_succ]
      apply (norm_le_norm_sub_add _ (u (a,0))).trans
      exact (add_le_add h (ih (by omega))).trans_eq (by ring)
  have column (a b : ℕ) (ha : a < L) (hb : b < L) :
      ‖u (a,b)‖ ≤ (a+(b:ℝ))*d := by
    induction b with
    | zero => simpa using bottom a ha
    | succ b ih =>
      have h := e a b ha (by omega) y
      rw [mixed,hz.1 a b ha hb,hw.1 a b ha hb,map_zero,sub_zero,zero_add] at h
      rw [Nat.cast_succ,Nat.cast_succ]
      apply (norm_le_norm_sub_add _ (u (a,b))).trans
      exact (add_le_add h (ih (by omega))).trans_eq (by ring)
  apply (column v.1.val v.2.val v.1.isLt v.2.isLt).trans
  apply mul_le_mul_of_nonneg_right _ hd
  rw [two_mul]
  exact_mod_cast Nat.add_le_add v.1.isLt.le v.2.isLt.le

theorem tree_temporal (hz : ZeroTree L A) (hw : ZeroTree L B)
    (hu : u 0 = 0) (O : ℍ →ₗ[ℝ] ℍ) :
    mass L u ≤ 4 * (L:ℝ)^4 * totalMass L (mixed A B u O) := by
  unfold mass siteSum
  apply (sum_le_card_nsmul _ _ _ (fun v _ =>
    pow_le_pow_left₀ (norm_nonneg _) (tree_vertex hz hw hu O v) 2)).trans_eq
  simp only [card_univ,Sites,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  rw [mul_pow,sq_sqrt (Linear.totalMass_nonneg _ _)]
  ring

theorem layer (r : Plan L M) (hl : 0 < L) (hp : Periodic L A) (ha : Angular A)
    (hz : ZeroTree L A) (hw : ZeroTree L B) (hu : u 0 = 0) (O : ℍ →ₗ[ℝ] ℍ) :
    totalMass L A + mass L u ≤ 60 * (L:ℝ)^6 *
      (mass L (curl A) + totalMass L (mixed A B u O) + pinMass r A) := by
  refine (add_le_add (tree_spatial r hl hp ha hz) (tree_temporal hz hw hu O)).trans ?_
  have hn : (1:ℝ) ≤ L := by exact_mod_cast hl
  have he : 4 * (L:ℝ)^4 ≤ 60 * (L:ℝ)^6 := by gcongr <;> norm_num
  linarith only [mul_le_mul_of_nonneg_right he (Linear.totalMass_nonneg L (mixed A B u O))]

end KSVacuum.Weak
