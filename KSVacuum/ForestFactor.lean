import KSVacuum.ForestRouting

/-!
# Restoration from just the endpoint gauges and the off-forest links
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

variable {V E G : Type} {t : Tree V} (L : Routing t E) [Group G]

theorem Routing.identity (U : E → G) (i : t.Inside) :
    L.fixed U (L.branch i) = 1 := by
  have e := L.endpoints i
  have a := t.inverse_formula (L.oriented U) i
  unfold Routing.fixed Routing.oriented at *
  by_cases h : L.forward i = true
  · simp only [h,↓reduceIte,Prod.mk.injEq] at e a
    dsimp only
    rw [e.1,e.2,← a,inv_mul_cancel_left,inv_mul_cancel]
  simp only [h,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at e a
  have b := congrArg Inv.inv a
  rw [mul_inv_rev,inv_inv,inv_inv] at b
  dsimp only
  rw [e.1,e.2,← b,inv_mul_cancel_left,inv_mul_cancel]

theorem Routing.restore_coordinates (U : E → G) : L.restore (L.coordinates U) = U := by
  let u := L.oriented U
  let z := L.coordinates U
  have g (v : V) : t.extend z.1 v = t.gauge u v := by
    unfold Tree.extend
    split
    · rfl
    next h => exact (t.at_root u v (not_ne_iff.mp h)).symm
  funext e
  have h : (if q : L.used e then (1:G) else z.2 ⟨e,q⟩) = L.fixed U e := by
    split
    · next p =>
      obtain ⟨i,rfl⟩ := p
      exact (L.identity U i).symm
    rfl
  change t.extend z.1 _ * _ * (t.extend z.1 _)⁻¹ = _
  rw [h,g,g]
  change t.gauge u _ * ((t.gauge u _)⁻¹ * U e * t.gauge u _) * _ = _
  simp [← mul_assoc]

variable (z : (t.Inside → G) × (L.Rest → G))

theorem Routing.restore_branch (i : t.Inside) :
    L.oriented (L.restore z) i =
      t.extend z.1 i.val * (t.extend z.1 (t.p i.val))⁻¹ := by
  have h := L.endpoints i
  have b : L.used (L.branch i) := ⟨_,rfl⟩
  by_cases q : L.forward i = true <;>
    simp [q,Prod.mk.injEq] at h <;> simp [Routing.oriented,Routing.restore,q,b,h.1,h.2]

theorem Routing.restore_gauge (v : V) :
    t.gauge (L.oriented (L.restore z)) v = t.extend z.1 v := by
  let u := L.oriented (L.restore z)
  change t.gauge u v = t.extend z.1 v
  induction v using (measure t.d).wf.induction with
  | h v ih =>
    by_cases q : t.d v = 0
    · rw [Tree.at_root _ _ _ q]
      simp [Tree.extend,q]
    let i : t.Inside := ⟨v,q⟩
    have p := t.at_step u i
    rw [ih _ (t.drop v q)] at p
    have a : u i = t.extend z.1 v * (t.extend z.1 (t.p v))⁻¹ := L.restore_branch z i
    rw [a] at p
    exact p.trans (inv_mul_cancel_right _ _)

theorem Routing.coordinates_restore : L.coordinates (L.restore z) = z := by
  apply Prod.ext
  · funext i
    exact (L.restore_gauge z i.val).trans (by rw [Tree.extend,dite_eq_left i.property])
  funext j
  simp only [Routing.coordinates,Tree.fix,Routing.restore_gauge]
  rw [Routing.restore,dite_eq_right j.property]
  simp [← mul_assoc]

def Routing.split : (E → G) ≃ ((t.Inside → G) × (L.Rest → G)) where
  toFun := L.coordinates
  invFun := L.restore
  left_inv := L.restore_coordinates
  right_inv := L.coordinates_restore

end KSVacuum.Haar.Forest
