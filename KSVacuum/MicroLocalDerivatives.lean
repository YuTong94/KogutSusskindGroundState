import KSVacuum.MicroLocalSlice

/-!
# The physical first and second angular bounds with a common constant for every torus
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}
variable {S c s : ℝ} {X Y : State N M}

theorem uniform_coefficients :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ {S c : ℝ}, Slab r S c → c ≤ r/2 →
      Barrier.UniformCoefficients r c S C := by
  obtain ⟨l,hl,kl⟩ := half_level.larger
  obtain ⟨m,hm,lm⟩ := hl.larger
  filter_upwards [small_eventually,uniform_rows 3 hm half_level.faster_level] with r v a
  obtain ⟨A,b⟩ := a
  let G := chargeSum r l m (1/2) A
  let H := chargeMark r (1/2) l G
  have grad {N M : ℕ} [NeZero N] [NeZero M] (j : ℕ) (hj : j ≤ 3)
      (e : SpatialEdge N M) (i : Fin 3) :
      Tame r l (1/2) e.1 G (angularC e i (coeff r j)) :=
    (b j hj).gradient v lm hl half_level e i
  have q : 0 ≤ G := (grad (N := 1) (M := 1) 0 (by decide) (0,.x) 0).nonneg
  refine ⟨max G H,q.trans (le_max_left ..),?_⟩
  intro S c w d N M _ _ X s hs Y hy
  have u : s ∈ Set.Icc 0 c := ⟨hs.1.le,hs.2⟩
  have p := w.on_ball u hy
  have z := inner_box w d u hy
  constructor
  · intro j hj e i
    change |angular e i (profile j (coeff r j) X s) Y| ≤ _
    rw [profile_angular (coeff_real r j) p]
    exact scaled_abs hs.1.le ((Complex.abs_re_le_norm _).trans
      (((grad j hj e i).size (z.mono v kl.le)).trans (le_max_left ..)))
  intro j hj e i
  change |angular e i (angular e i (profile j (coeff r j) X s)) Y| ≤ _
  rw [profile_twice (coeff_real r j) p]
  have t := (grad j hj e i).angular v kl half_level half_level.pos e i
  exact scaled_abs hs.1.le ((Complex.abs_re_le_norm _).trans ((t.size z).trans (le_max_right ..)))

end KSVacuum.Physical.MicroEuler.Locality
