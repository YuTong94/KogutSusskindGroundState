import KSVacuum.ElectricIsometry

/-!
# Edge inversion and vertex gauge actions preserve the electric form
-/

noncomputable section
open MeasureTheory Filter
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical
open Haar Test Poly

variable {N : ℕ} (hn : 0 < N)

theorem pullback_word {T : Config N → Config N} (h : MeasurePreserving T (law N) (law N))
    {v w : Word N} (e : ∀ U, word v (T U) = word w U) :
    Lp.compMeasurePreservingₗᵢ ℂ T h (wave N (word v)) = wave N (word w) := by
  apply Lp.ext
  apply ((Lp.coeFn_compMeasurePreserving _ h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (wave_value (word v)))).trans
  rw [show word v ∘ T = ⇑(word w) from funext e]
  exact (wave_value _).symm

theorem pull_words (g : Gauge N) : PreservesWords (pull hn g) where
  image w :=
    let l := fun e : Edge N => g e.1
    let r := fun e : Edge N => (g (target hn e))⁻¹
    ⟨_,rotate_degree l r w,pullback_word (transform_preserves hn g)
      (fun U => rotate_word l r U w)⟩

def gaugeAct (g : Gauge N) := (pull_words hn g).act hn

theorem gauge_value (g : Gauge N) (v : States hn .full) :
    (gaugeAct hn g v).val = pull hn g v.val := rfl

theorem gauge_electric (g : Gauge N) (v : States hn .full) :
    casimir (gaugeAct hn g v) = casimir v := (pull_words hn g).invariant v

def flipLink (p : Letter N) : Letter N := (p.1,star p.2)

theorem flip_degree (w : Word N) : degree (w.map flipLink) = degree w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    funext e
    simp only [List.map_cons,degree,flipLink,ih]

theorem inner_star_right (a b : ℍ) : ⟪a,star b⟫_ℝ = ⟪star a,b⟫_ℝ := by
  simp [Quaternion.inner_def]

theorem flip_word (w : Word N) (U : Config N) : word w U⁻¹ = word (w.map flipLink) U := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons,word,atom,mul_apply,ih,coord_eval,flipLink]
    rw [show reprQ (U⁻¹ p.1) = star (reprQ (U p.1)) by rfl,inner_star_right]

theorem invert_law (N : ℕ) : MeasurePreserving Inv.inv (law N) (law N) :=
  measurePreserving_pi (fun _ => probability) (fun _ => probability) (fun _ => inv_law probability)

def invert (N : ℕ) : Hilbert N →ₗᵢ[ℂ] Hilbert N := Lp.compMeasurePreservingₗᵢ ℂ _ (invert_law N)

theorem invert_words (N : ℕ) : PreservesWords (invert N) where
  image w := ⟨_,flip_degree w,pullback_word (invert_law N) (flip_word w)⟩

def reverseAll := (invert_words N).act hn

theorem reversed_electric (v : States hn .full) :
    casimir (reverseAll hn v) = casimir v := (invert_words _).invariant v

theorem involutive (v : Hilbert N) : invert N (invert N v) = v := by
  apply Lp.ext
  have h := invert_law N
  apply ((Lp.coeFn_compMeasurePreserving _ h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v h))).trans
  exact Eventually.of_forall fun U => by simp [Function.comp_def]

end KSVacuum.Physical
