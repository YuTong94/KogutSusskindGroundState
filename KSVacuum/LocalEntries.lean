import KSVacuum.ProductBasis
import KSVacuum.LocalHamiltonian

/-!
# Active and spectator registers

A matrix supported on a set S has a common active block on each
spectator sector. Its expansion changes at most the labels in S.
-/

noncomputable section
open Finset
open scoped InnerProductSpace Classical
namespace KSVacuum.Physical.Tensor
open Haar Poly

variable {N n : ℕ} (s : Finset (Edge N))

abbrev Inside (s : Finset (Edge N)) (n : ℕ) := (e : {e // e ∈ s}) → Idx n
abbrev Outside (s : Finset (Edge N)) (n : ℕ) := (e : {e // e ∉ s}) → Idx n

def split (s : Finset (Edge N)) (n : ℕ) : Multi N n ≃ Inside s n × Outside s n :=
  Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Idx n)

def join (i : Inside s n) (r : Outside s n) : Multi N n := (split s n).symm (i,r)

theorem join_mem (i : Inside s n) (r : Outside s n) (e : {e // e ∈ s}) :
    join s i r e = i e :=
  congrFun (congrArg Prod.fst ((split s n).apply_symm_apply (i,r))) e

theorem join_out (i : Inside s n) (r : Outside s n) (e : {e // e ∉ s}) :
    join s i r e = r e :=
  congrFun (congrArg Prod.snd ((split s n).apply_symm_apply (i,r))) e

def base (s : Finset (Edge N)) (n : ℕ) : Outside s n := fun _ => Classical.choice (exists_index n)

theorem inside_size (h : s.card ≤ 4) (n : ℕ) :
    Fintype.card (Inside s n) ≤ (n+1)^16 := by
  unfold Inside
  rw [Fintype.card_fun,Fintype.card_coe]
  apply (Nat.pow_le_pow_left (size n) s.card).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

def Local (s : Finset (Edge N)) (f : Multi N n → Multi N n → ℂ) : Prop :=
  ∀ i j r t, f (join s i r) (join s j t) =
    if r = t then f (join s i (base s n)) (join s j (base s n)) else 0

def block (s : Finset (Edge N)) (f : Multi N n → Multi N n → ℂ) (i j : Inside s n) :=
  f (join s i (base s n)) (join s j (base s n))

variable (hn : 0 < N)

def regroup (s : Finset (Edge N)) (n : ℕ) :
    OrthonormalBasis (Inside s n × Outside s n) ℂ (band hn .full n) :=
  (fullBasis hn n).reindex (split s n)

theorem regroup_apply (i : Inside s n) (r : Outside s n) :
    regroup hn s n (i,r) = state hn (join s i r) := by
  rw [regroup,OrthonormalBasis.reindex_apply,fullBasis_apply]
  rfl

theorem local_entry {f : Multi N n → Multi N n → ℂ} (h : Local s f) (x y : Multi N n) :
    ⟪state hn x,LCU.matrixOp (regroup hn s n) (block s f) (state hn y)⟫_ℂ = f x y := by
  obtain ⟨⟨i,r⟩,rfl⟩ := (split s n).symm.surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := (split s n).symm.surjective y
  change ⟪state hn (join s i r),LCU.matrixOp (regroup hn s n) (block s f) (state hn (join s j t))⟫_ℂ =
    f (join s i r) (join s j t)
  rw [← regroup_apply,← regroup_apply,LCU.matrixOp_apply,inner_sum,h]
  simp only [inner_smul_right,OrthonormalBasis.inner_eq_ite,Prod.mk.injEq]
  by_cases e : r = t
  · simp [e,block]
  simp [e]

end KSVacuum.Physical.Tensor
