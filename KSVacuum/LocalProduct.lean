import KSVacuum.SpectatorIntegral

/-!
# Integrals of products of matrix coefficients

The common form applies both to multiplication and to translated
one-link functions prior to differentiation.
-/

noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate Classical
namespace KSVacuum.Physical.Tensor
open Haar

variable {N n : ℕ} (s : Finset (Edge N)) (f : Config N → ℂ)
  (K : Edge N → Idx n → Idx n → GroupQ → ℂ)

def integrated (x y : Multi N n) :=
  ∫ U, f U * ∏ e, K e (x e) (y e) (U e) ∂law N

def active (i j : Inside s n) (U : Config N) :=
  f U * ∏ e : {e // e ∈ s}, K e (i e) (j e) (U e)

theorem active_depends (hf : Depends s f) (i j : Inside s n) : Depends s (active s f K i j) := by
  intro U V h
  rw [active,active,hf U V h]
  exact congrArg (_ * ·) (prod_congr rfl fun e _ => by rw [h _ e.property])

theorem entry_factor (hf : Depends s f)
    (h : ∀ e ∉ s, ∀ i j q, K e i j q = phi j q * conj (phi i q))
    (i j : Inside s n) (r t : Outside s n) :
    integrated f K (join s i r) (join s j t) =
      if r = t then ∫ U, active s f K i j U ∂law N else 0 := by
  rw [integrated,← supported_factor s (active_depends s f K hf i j)]
  apply integral_congr_ae
  filter_upwards with U
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ s),active,mul_assoc (f U)]
  congr 2
  · exact prod_congr (by ext; simp) fun e _ => by rw [join_mem,join_mem]
  · exact prod_congr (by ext; simp) fun e _ => by rw [join_out,join_out,h _ e.property]

theorem integrated_local (hf : Depends s f)
    (h : ∀ e ∉ s, ∀ i j q, K e i j q = phi j q * conj (phi i q)) :
    Local s (integrated f K) := by
  intro i j r t
  rw [entry_factor s f K hf h,entry_factor s f K hf h,ite_eq_left rfl]

end KSVacuum.Physical.Tensor
