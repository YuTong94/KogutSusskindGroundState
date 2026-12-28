import KSVacuum.PWRealize

/-!
# Exact composition on a register with successively increased control cutoff
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}
open scoped Classical
variable (u : Branch N → GroupQ) (v : Free N → GroupQ)

def width (n : ℕ) : List (Step N) → ℕ → ℕ
  | [], m => m
  | _::L, m => width n L (m+n)

theorem width_eq (n m : ℕ) (L : List (Step N)) : width n L m = m + L.length*n := by
  induction L generalizing m with
  | nil => simp [width]
  | cons g L ih =>
    rw [width,ih,List.length_cons,add_mul,one_mul]
    omega

def run (n : ℕ) : (L : List (Step N)) → (m : ℕ) →
    Register (Labels N m n) →ₗᵢ[ℂ] Register (Labels N (width n L m) n)
  | [], _ => LinearIsometry.id
  | g::L, m => (run n L (m+n)).comp (g.lift m n)

def follow : List (Step N) → Free N → GroupQ
  | [] => v
  | g::L => g.update u (follow L)

theorem follow_append (L K : List (Step N)) :
    follow u v (L ++ K) = follow u (follow u v K) L := by
  induction L with
  | nil => rfl
  | cons g L ih => simp only [List.cons_append,follow,ih]

theorem run_value (L : List (Step N)) (x : Register (Labels N m n)) :
    realize u v (run n L m x) = realize u (follow u v L) x := by
  induction L generalizing m x with
  | nil => rfl
  | cons g L ih =>
    change realize u v (run n L (m+n) (g.lift m n x)) = _
    rw [ih,g.realize_lift,follow]

def path {ι : Type} (f : Fin k → ι) : ℕ → List ι
  | 0 => []
  | j+1 => if h : j < k then path f j ++ [f ⟨j,h⟩] else path f j

theorem path_length {ι : Type} (f : Fin k → ι) (j : ℕ) : (path f j).length ≤ j := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    rw [path]
    split
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · omega

theorem path_transport (f : Fin k → Branch N) (j : ℕ) :
    ((path f j).map u).prod = transport (fun i => u (f i)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [path,transport]
    split <;> simp [ih]

def route (hn : 0 < N) (z : Sites N) :=
  path (bottom hn) z.1 ++ path (vertical z.1) z.2

theorem route_length (hn : 0 < N) (z : Sites N) :
    (route hn z).length ≤ 2*N := by
  rw [route,List.length_append]
  have := path_length (bottom hn) z.1.val
  have := path_length (vertical z.1) z.2.val
  omega

theorem route_frame (hn : 0 < N) (z : Sites N) :
    ((route hn z).map u).prod = Haar.frame hn u z := by
  rw [route,List.map_append,List.prod_append,path_transport,path_transport,Haar.frame]

end KSVacuum.Physical.PW
