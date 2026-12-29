import KSVacuum.UnpinnedBox
import KSVacuum.UniformGap

/-!
# Uniformity from compact unpinned boxes
-/

noncomputable section
namespace KSVacuum.Physical
variable {m N : ℕ} {hm : 1 < m} {x₀ X : ℝ}

def mkBox (n : Size N) (hm : 1 < m) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    Problem N m := ⟨by have := n.four; omega,hm,.physical,x,u,hx,hu⟩

structure BareCompact (hm : 1 < m) (x₀ X : ℝ) where
  K : ℕ
  w : Bands.Costs
  bands : ∀ {N : ℕ} (n : Size N), K ≤ N → ∀ {x : ℝ} (hx : 0 < x), x ∈ Set.Icc x₀ X →
    (mkBox n hm hx (le_rfl : (0:ℝ) ≤ 0)).BareBox w x₀

def matchConstant (w : Bands.Costs) (x₀ : ℝ) :=
  Real.exp (-(3*(64/x₀^2))) * w.factor

def intervalBound (K : ℕ) (w : Bands.Costs) (x₀ : ℝ) :=
  x₀ * min (PW.rhoCap K x₀/20)
    (min (1/200) (18/25 * Real.sqrt (matchConstant w x₀ / boxCap w x₀)))

theorem intervalBound_eq (K : ℕ) (w : Bands.Costs) (hx : 0 < x₀) :
    intervalBound K w x₀ = min (finiteBound K x₀) (boxGap w x₀) := by
  unfold intervalBound finiteBound boxGap Transfer.compactConstant Transfer.separation
  rw [mul_min_of_nonneg _ _ hx.le,mul_div_assoc x₀,← min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
  unfold matchConstant boxCap
  ring_nf

theorem intervalBound_pos (K : ℕ) (w : Bands.Costs) (hx : 0 < x₀) :
    0 < intervalBound K w x₀ := by
  rw [intervalBound_eq _ _ hx]
  exact lt_min (finiteBound_pos _ hx) (boxGap_pos _ hx)

theorem BareCompact.explicit (h : BareCompact hm x₀ X) (hx : 0 < x₀) :
    ∀ {N : ℕ} (n : Size N) (p : ℝ × ℝ),
      p ∈ rectangle x₀ X → intervalBound h.K h.w x₀ ≤ gap n.pos hm p.1 p.2 := by
  rw [intervalBound_eq _ _ hx]
  intro N n p hp
  rcases lt_or_ge N h.K with e|e
  · exact (min_le_left _ _).trans (finite_bound hm hx h.K n e p hp)
  let k := mkBox n hm (hx.trans_le hp.1.1) hp.2.1
  have b : k.BareBox h.w x₀ := h.bands n e k.hx hp.1
  change min (finiteBound h.K x₀) (boxGap h.w x₀) ≤ gap n.pos hm k.x k.u
  rw [gap_eq n.pos hm k.diagonal]
  exact (min_le_right _ _).trans (k.bare_gap hx hp.1.1 hp.2.2 b)

theorem BareCompact.uniform (h : BareCompact hm x₀ X) (hx : 0 < x₀) (_hX : x₀ ≤ X) :
    ∃ g : ℝ, 0 < g ∧ ∀ {N : ℕ} (n : Size N) (p : ℝ × ℝ),
      p ∈ rectangle x₀ X → g ≤ gap n.pos hm p.1 p.2 :=
  ⟨_,intervalBound_pos h.K h.w hx,h.explicit hx⟩

theorem bare_path (hX : 0 < X) {g : ℝ} (hg : 0 < g)
    (weak : Weak.small (fun x => ∀ {N : ℕ} (n : Size N), g ≤ gap n.pos hm x 1))
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (BareCompact hm x₀ X)) :
    ∃ g : ℝ, PathBound hm X g := by
  obtain ⟨y,hy,_,h⟩ := weak
  have hp : 0 < min X y := lt_min hX hy
  obtain ⟨c⟩ := cpt (min X y) hp (min_le_left _ _)
  obtain ⟨b,hb,hk⟩ := c.uniform hp (min_le_left _ _)
  refine ⟨min 1 (min g b),lt_min zero_lt_one (lt_min hg hb),
    min_le_left _ _,?_,?_⟩
  · intro N n x hx hu
    apply (min_le_right _ _).trans
    rcases le_total x y with e|e
    · exact (min_le_left _ _).trans (h x hx e n)
    · exact (min_le_right _ _).trans (hk n (x,1)
        ⟨⟨(min_le_right _ _).trans e,hu⟩,zero_le_one,le_rfl⟩)
  · intro N n u hu hu'
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (hk n (X,u) ⟨⟨min_le_left _ _,le_rfl⟩,hu,hu'⟩))

end KSVacuum.Physical
