import KSVacuum.ProductOrder

/-!
# Replacing a short positive-time segment by pinned heat
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

theorem heat_join (e : t = δ + τ) (hτ : 0 < τ) :
    p.heatOp hd (p.heatOp hτ v) = p.heatOp ht v := by
  subst t
  exact DFunLike.congr_fun (p.heat_add hd hτ 0) v

theorem approx_succ (l : ℕ) :
    p.approxOp hd (l+1) v =
      onReal (p.bare.weight δ p.u) (p.bare.heatOp hd (p.approxOp hd l v)) := by
  rw [approxOp,pow_succ']
  rfl

theorem approx_bounds {l : ℕ} (h : t = l*δ) (hv : 0 ≤ v) :
    p.approxOp hd l v ∈ Set.Icc (exp (-t*p.shift) • p.bare.heatOp ht v)
      (p.bare.heatOp ht v) := by
  have hl : 0 < l := by by_contra! a; simp [Nat.eq_zero_of_le_zero a] at h; linarith
  induction l,hl using Nat.le_induction generalizing t with
  | base =>
    simp only [Nat.cast_one,one_mul] at h
    subst t
    rw [approxOp,pow_one]
    exact p.kick_bounds hd (p.bare.heat_nonnegative hd hv)
  | succ l hl ih =>
    have hl' : 0 < (l:ℝ)*δ := by positivity
    have e : t = δ + l*δ := by rw [h,Nat.cast_succ]; ring
    obtain ⟨a,b⟩ := ih hl' rfl
    have m := p.kick_bounds hd (p.bare.heat_nonnegative hd (p.approx_pos hd l hv))
    have u := p.bare.heat_monotone hd a
    rw [map_smul,p.bare.heat_join ht hd e hl'] at u
    rw [p.approx_succ]
    constructor
    · apply le_trans _ m.1
      refine le_trans (le_of_eq ?_) (scaled_le (exp_pos _).le u)
      rw [smul_smul,← exp_add,show -δ*p.shift + -((l:ℝ)*δ)*p.shift = -t*p.shift by rw [e]; ring]
    · exact m.2.trans ((p.bare.heat_monotone hd b).trans_eq (p.bare.heat_join ht hd e hl'))

theorem replace_segment {l : ℕ} (h : t = l*δ) (hv : 0 ≤ v) :
    exp (-t*p.shift) • p.heatOp ht v ≤ p.approxOp hd l v ∧
    exp (-t*p.shift) • p.approxOp hd l v ≤ p.heatOp ht v := by
  have a := p.heat_bounds ht hv
  have b := p.approx_bounds ht hd h hv
  exact ⟨(scaled_le (exp_pos _).le a.2).trans b.1,(scaled_le (exp_pos _).le b.2).trans a.1⟩

end Problem
end KSVacuum.Physical
