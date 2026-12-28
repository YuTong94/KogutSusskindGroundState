import KSVacuum.OuterWell

/-!
# Linear tree coordinates

We use the based frame from the nonlinear tree construction. Its
differential subtracts a periodic gradient. The resulting idempotent
kills precisely those gradients, and preserves the two quadratic forms.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
namespace Linear
open Axis Hodge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N M : ℕ} (hn : 0 < N)

def primitive (A : Cochain E) (v : Site) :=
  connector A 0 (liftSite (residue hn v.1, residue hn v.2))

omit [InnerProductSpace ℝ E] in
theorem primitive_periodic (A : Cochain E) : Periodic N (primitive hn A) := by
  intro v i
  cases i <;> simp [primitive, move, residue_add]

/-- B₀, including the zero slots at the tree edges. -/
def treeMap : Cochain E →ₗ[ℝ] Cochain E where
  toFun A := A - gradient (primitive hn A)
  map_add' A B := by
    funext v i
    simp only [Pi.sub_apply, Pi.add_apply, gradient, primitive, connector, line_add]
    abel
  map_smul' c A := by
    funext v i
    simp only [RingHom.id_apply, Pi.sub_apply, Pi.smul_apply, gradient, primitive, connector,
      line_smul, smul_add, smul_sub]

theorem treeMap_apply (A : Cochain E) (v : Site) (i : Axis) :
    treeMap hn A v i = primitive hn A v + A v i - primitive hn A (move v i 1) := by
  change A v i - (_ - _) = _
  abel

omit [InnerProductSpace ℝ E] in
theorem periodic_gradient {φ : Site → E} (h : Periodic N φ) :
    Periodic N (gradient φ) := by
  intro v i
  funext j
  simp only [gradient, move_swap v i j (N:ℤ) 1, h _ i]

theorem periodic_treeMap {A : Cochain E} (h : Periodic N A) :
    Periodic N (treeMap hn A) := by
  intro v i
  change A _ - gradient (primitive hn A) _ = A _ - gradient (primitive hn A) _
  rw [h v i, periodic_gradient (primitive_periodic hn A) v i]

omit [InnerProductSpace ℝ E] in
theorem primitive_gradient {φ : Site → E} (h : Periodic N φ) (v : Site) :
    primitive hn (gradient φ) v = φ v - φ 0 := by
  rw [primitive, connector_gradient, zero_add, h.restrict hn v]

theorem treeMap_gradient {φ : Site → E} (h : Periodic N φ) :
    treeMap hn (gradient φ) = 0 := by
  funext v i
  rw [treeMap_apply, primitive_gradient hn h, primitive_gradient hn h]
  simp only [gradient, Pi.zero_apply]
  abel

theorem treeMap_eq_zero (A : Cochain E) :
    treeMap hn A = 0 ↔ ∃ φ, Periodic N φ ∧ A = gradient φ := by
  constructor
  · exact fun h => ⟨_, primitive_periodic hn A, sub_eq_zero.mp h⟩
  · rintro ⟨φ, h, rfl⟩
    exact treeMap_gradient hn h

theorem treeMap_idem (A : Cochain E) : treeMap hn (treeMap hn A) = treeMap hn A := by
  change treeMap hn (A - gradient (primitive hn A)) = _
  rw [map_sub, treeMap_gradient hn (primitive_periodic hn A), sub_zero]

theorem B_treeMap (r : Plan N M) (A : Cochain E) (i : Axis) :
    B r (treeMap hn A) i = B r A i := by
  have e : treeMap hn A + gradient (primitive hn A) = A := sub_add_cancel _ _
  exact (B_mod_gradient r (primitive_periodic hn A) (treeMap hn A) i).symm.trans
    (congrArg (fun D => B r D i) e)

theorem curl_treeMap (A : Cochain E) : curl (treeMap hn A) = curl A := by
  funext v
  simp only [curl, fwd, component, treeMap_apply, move_swap v x y 1 1]
  abel

theorem stiffness_treeMap (r : Plan N M) (α : ℝ) (A : Cochain E) :
    stiffness r α (treeMap hn A) = stiffness r α A := by
  simp only [stiffness, curl_treeMap, pinMass, B_treeMap]

theorem mass_gradient_add {A : Cochain E} (ho : Orthogonal N A)
    {φ : Site → E} (hp : Periodic N φ) :
    totalMass N (gradient φ + A) = totalMass N (gradient φ) + totalMass N A := by
  have e (i : Axis) : component (gradient φ + A) i =
      fun v => component (gradient φ) i v + component A i v := rfl
  unfold totalMass
  rw [e, e, mass_add, mass_add]
  linarith [ho _ hp]

omit [InnerProductSpace ℝ E] in
theorem totalMass_nonneg (N : ℕ) (A : Cochain E) : 0 ≤ totalMass N A :=
  add_nonneg (mass_nonneg _ _) (mass_nonneg _ _)

theorem mass_treeMap_lower {A : Cochain E} (ho : Orthogonal N A) :
    totalMass N A ≤ totalMass N (treeMap hn A) := by
  let φ := primitive hn A
  have hp : Periodic N (-φ) := by
    intro v i
    simp only [Pi.neg_apply, primitive_periodic hn A v i, φ]
  have e : treeMap hn A = gradient (-φ) + A := by
    funext v i
    simp only [treeMap_apply, gradient, Pi.add_apply, Pi.neg_apply, φ]
    abel
  rw [e, mass_gradient_add ho hp]
  exact le_add_of_nonneg_left (totalMass_nonneg _ _)

omit [InnerProductSpace ℝ E] in
include hn in
theorem pointwise_bound {A : Cochain E} (h : Periodic N A) (v : Site) (i : Axis) :
    ‖A v i‖ ≤ Real.sqrt (totalMass N A) := by
  apply Real.le_sqrt_of_sq_le
  have e : ‖A v i‖^2 ≤ mass N (component A i) := by
    rw [← h.restrict hn v]
    exact Finset.single_le_sum (f := fun w : Sites N => ‖A (liftSite w) i‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  apply e.trans
  cases i
  · exact le_add_of_nonneg_right (mass_nonneg _ _)
  · exact le_add_of_nonneg_left (mass_nonneg _ _)

omit [InnerProductSpace ℝ E] in
theorem primitive_bound {A : Cochain E} (h : Periodic N A) (v : Site) :
    ‖primitive hn A v‖ ≤ 2 * N * Real.sqrt (totalMass N A) := by
  have e (u : Site) (i : Axis) (a : Fin N) :
      ‖line A u i a.val‖ ≤ N * Real.sqrt (totalMass N A) := by
    rw [line, ite_eq_left (by omega), Int.toNat_natCast, segment_sum]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul (Finset.range a.val) _ _ (fun k _ => pointwise_bound hn h (move u i k) i)).trans
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (Real.sqrt_nonneg _)
  rw [primitive, connector, liftSite]
  apply (norm_add_le _ _).trans
  exact (add_le_add (e _ _ _) (e _ _ _)).trans_eq (by ring)

theorem treeMap_bound {A : Cochain E} (h : Periodic N A) (v : Site) (i : Axis) :
    ‖treeMap hn A v i‖ ≤ 5 * N * Real.sqrt (totalMass N A) := by
  rw [treeMap_apply]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add (primitive_bound hn h v)
    (pointwise_bound hn h v i))) (primitive_bound hn h _)).trans
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  nlinarith [Real.sqrt_nonneg (totalMass N A)]

theorem mass_treeMap_upper {A : Cochain E} (h : Periodic N A) :
    totalMass N (treeMap hn A) ≤ 50 * (N:ℝ)^4 * totalMass N A := by
  let d := 5 * N * Real.sqrt (totalMass N A)
  have e (i : Axis) : mass N (component (treeMap hn A) i) ≤ (N:ℝ)^2 * d^2 := by
    unfold mass siteSum
    apply (Finset.sum_le_card_nsmul _ _ (d^2)
      (fun v _ => pow_le_pow_left₀ (norm_nonneg _) (treeMap_bound hn h (liftSite v) i) _)).trans
    simp only [Sites, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, sq]
    exact le_rfl
  apply (add_le_add (e x) (e y)).trans
  simp only [d, mul_pow, Real.sq_sqrt (totalMass_nonneg N A)]
  exact le_of_eq (by ring)

end Linear

theorem Varies.on_tree {N : ℕ} (hn : 0 < N) {U : ℝ → Links} {A : Links} (h : Varies U A) :
    Varies (fun t => gauge (tree hn (U t)) (U t)) (Linear.treeMap hn A) := by
  have e (v : Site) : Variation (fun t => tree hn (U t) v) (Linear.primitive hn A v) :=
    h.on_connector 0 _
  intro v i
  rw [Linear.treeMap_apply, sub_eq_add_neg]
  exact ((e v).mul (h v i)).mul (e (move v i 1)).reverse

theorem tree_derivative {N : ℕ} (hn : 0 < N) {A : Links} (h : Angular A) (v : Site) (i : Axis) :
    HasDerivAt (fun t => gauge (tree hn (expLinks A t)) (expLinks A t) v i)
      ((1/2 : ℝ) • Linear.treeMap hn A v i) 0 := by
  have e := ((expLinks_varies h).on_tree hn v i).deriv
  rw [map_smul, Pi.smul_apply, Pi.smul_apply] at e
  exact e

end KSVacuum
