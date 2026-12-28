import KSVacuum.SpatialEvents

/-!
# Marginal estimate under the unpinned trace

The input is one upper tail per exact *spatial plaquette*, measured
at a single insertion with the unnormalized unpinned law. We allow
uneven first steps through the nominal spacings a k ≤ x/k.
-/

noncomputable section
open Real MeasureTheory Finset
namespace KSVacuum.Weak
open Scales
variable {N M D k L : ℕ} {r : Plan N M} {x c U : ℝ} {a : ℕ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Links} {μ : Measure Ω} [IsFiniteMeasure μ]

def test (r : Plan N M) (a : ℕ → ℝ) (A : Ω → Links) (k : ℕ) (v : Sites k) : Set Ω :=
  {ω | a k ^ η < roundDistance (plaquette (r.atSize (A ω) k) (liftSite v))}

structure Marginal (r : Plan N M) (L : ℕ) (a : ℕ → ℝ) (A : Ω → Links)
    (μ : Measure Ω) (x U c : ℝ) : Prop where
  terminal : L ∈ r.inputs
  spacing : ∀ k ∈ r.inputs, L ≤ k → 0 < a k ∧ a k ≤ x / k
  bound : ∀ k ∈ r.inputs, L ≤ k → ∀ v : Sites k,
    μ.real (test r a A k v) ≤ exp U * tail c (a k)

theorem Marginal.union (g : Marginal r L a A μ x U c)
    (h : r.Large) (hm : 0 < M) (hp : r.Pitches D)
    (hx : 0 < x) (hc : x ^ η ≤ cap D) (hu : ∀ ω, Unitary (A ω)) (hper : ∀ ω, Periodic N (A ω))
    (hk : k ∈ r.inputs) (hb : (L:ℝ)^4 * x^η ≤ cap D) :
    μ.real (r.event A (radius D) k) ≤ exp U * ((max L k:ℕ):ℝ)^2 * tail c (a (max L k)) := by
  have hj := max_mem hk g.terminal
  have ha := g.spacing _ hj (le_max_left _ _)
  have e : r.event A (radius D) k ⊆ ⋃ v, test r a A (max L k) v := by
    intro ω hf
    obtain ⟨v,hv⟩ := fail_site h hm hp hx hc (hu ω) (hper ω) hk g.terminal hb hf ha.1 ha.2
    exact Set.mem_iUnion.mpr ⟨v,hv⟩
  refine (measureReal_mono e).trans ((measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (fun v _ => g.bound _ hj (le_max_left _ _) v)).trans_eq ?_))
  simp only [sum_const,card_univ,Sites,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

def envelope (c x : ℝ) (k : ℕ) :=
  constant (c/2) 2 * (k:ℝ)^2 * tail (c/2) (x/k)

theorem envelope_nonneg (hc : 0 < c) (x : ℝ) (k : ℕ) : 0 ≤ envelope c x k :=
  mul_nonneg (mul_nonneg (constant_pos (half_pos hc) _).le (sq_nonneg _)) (exp_pos _).le

theorem Marginal.first (g : Marginal r L a A μ x U c)
    (h : r.Large) (hm : 0 < M) (hp : r.Pitches D) (hc : 0 < c)
    (hx : 0 < x) (hx' : x ≤ 1) (hs : x ^ η ≤ cap D) (hu : ∀ ω, Unitary (A ω))
    (hper : ∀ ω, Periodic N (A ω)) (hb : (L:ℝ)^4 * x^η ≤ cap D)
    (k : ℕ) (hk : k ∈ r.inputs) :
    μ.real (r.event A (radius D) k) ≤ exp U * envelope c x k := by
  let i := max L k
  have hi := max_mem hk g.terminal
  have hk' := r.positive_input hk
  have hi' : 0 < i := r.positive_input hi
  have ha := g.spacing i hi (le_max_left _ _)
  have ht : tail c (a i) = tail (c/2) (a i) * tail (c/2) (a i) := by
    unfold tail
    rw [← exp_add]
    congr 1
    ring
  have e : (i:ℝ)^2 * tail (c/2) (a i) ≤ constant (c/2) 2 * (k:ℝ)^2 := by
    have h₁ := tail_le (half_pos hc) ha.1 2
    have h₂ := constant_pos (half_pos hc) 2
    have h₃ : (i:ℝ) * a i ≤ k := (le_div_iff₀' (by positivity)).mp ha.2 |>.trans
      (hx'.trans (by exact_mod_cast hk'))
    calc
      _ ≤ (i:ℝ)^2 * (constant (c/2) 2 * (a i)^2) :=
        mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = constant (c/2) 2 * ((i:ℝ) * a i)^2 := by ring
      _ ≤ _ := by have := ha.1; gcongr
  have e' : tail (c/2) (a i) ≤ tail (c/2) (x/k) :=
    tail_mono (half_pos hc) ha.1 (ha.2.trans
      (div_le_div_of_nonneg_left hx.le (by positivity) (by exact_mod_cast le_max_right L k)))
  refine (g.union h hm hp hx hs hu hper hk hb).trans ?_
  change exp U * (i:ℝ)^2 * tail c (a i) ≤ _
  rw [ht,← mul_assoc,mul_assoc (exp U) ((i:ℝ)^2),mul_assoc, envelope]
  have h₁ := constant_pos (half_pos hc) 2
  have h₂ : 0 < tail (c/2) (a i) := exp_pos _
  gcongr

end KSVacuum.Weak
