import ProximityPrize.SubmissionLower.FareBook0
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.AxisBook2

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
namespace FareDivide2

def piece (F : ℕ → Bounds) : List Bool → ℕ → ℕ → Bool
  | [], n, x => inspect F n x
  | _::_, 0, _ => false
  | b::bs, n+1, x =>
    let a := F x
    decide a.ready && (decide (a.l = 0) ||
      (decide (a.coarser (F a.l) ∧ a.coarser (F a.r)) &&
       piece F bs n (if b then a.r else a.l)))

theorem glue (F : ℕ → Bounds) (bs : List Bool) (n x : ℕ)
    (p : piece F (bs ++ [false]) n x = true)
    (q : piece F (bs ++ [true]) n x = true) :
    piece F bs n x = true := by
  induction bs generalizing n x with
  | nil =>
    cases n with
    | zero => simp [piece] at p
    | succ n =>
      simp only [List.nil_append,piece,inspect,Bool.false_eq_true,if_false,if_true,
        Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
      refine ⟨p.1,?_⟩
      rcases p.2 with h|⟨a,b⟩
      · exact Or.inl h
      rcases q.2 with h|⟨_,c⟩
      · exact Or.inl h
      exact Or.inr ⟨⟨a,b⟩,c⟩
  | cons b bs ih =>
    cases n with
    | zero => simp [piece] at p
    | succ n =>
      simp only [List.cons_append,piece,Bool.and_eq_true,Bool.or_eq_true] at p q ⊢
      refine ⟨p.1,?_⟩
      rcases p.2 with h|⟨a,b⟩
      · exact Or.inl h
      rcases q.2 with h|⟨_,c⟩
      · exact Or.inl h
      exact Or.inr ⟨a,ih _ _ b c⟩
private theorem n0_root : piece forest2 [] 16 0 = true := by decide +kernel
private theorem n9_0 : piece forest2 [false] 16 9 = true := by decide +kernel
private theorem n9_1 : piece forest2 [true] 16 9 = true := by decide +kernel
private theorem n9_root : piece forest2 [] 16 9 = true :=
  glue forest2 [] 16 9 n9_0 n9_1
private theorem n422_0 : piece forest2 [false] 16 422 = true := by decide +kernel
private theorem n422_1 : piece forest2 [true] 16 422 = true := by decide +kernel
private theorem n422_root : piece forest2 [] 16 422 = true :=
  glue forest2 [] 16 422 n422_0 n422_1
private theorem n605_000 : piece forest2 [false,false,false] 16 605 = true := by decide +kernel
private theorem n605_001 : piece forest2 [false,false,true] 16 605 = true := by decide +kernel
private theorem n605_00 : piece forest2 [false,false] 16 605 = true :=
  glue forest2 [false,false] 16 605 n605_000 n605_001
private theorem n605_010 : piece forest2 [false,true,false] 16 605 = true := by decide +kernel
private theorem n605_011 : piece forest2 [false,true,true] 16 605 = true := by decide +kernel
private theorem n605_01 : piece forest2 [false,true] 16 605 = true :=
  glue forest2 [false,true] 16 605 n605_010 n605_011
private theorem n605_0 : piece forest2 [false] 16 605 = true :=
  glue forest2 [false] 16 605 n605_00 n605_01
private theorem n605_100 : piece forest2 [true,false,false] 16 605 = true := by decide +kernel
private theorem n605_101 : piece forest2 [true,false,true] 16 605 = true := by decide +kernel
private theorem n605_10 : piece forest2 [true,false] 16 605 = true :=
  glue forest2 [true,false] 16 605 n605_100 n605_101
private theorem n605_110 : piece forest2 [true,true,false] 16 605 = true := by decide +kernel
private theorem n605_111 : piece forest2 [true,true,true] 16 605 = true := by decide +kernel
private theorem n605_11 : piece forest2 [true,true] 16 605 = true :=
  glue forest2 [true,true] 16 605 n605_110 n605_111
private theorem n605_1 : piece forest2 [true] 16 605 = true :=
  glue forest2 [true] 16 605 n605_10 n605_11
private theorem n605_root : piece forest2 [] 16 605 = true :=
  glue forest2 [] 16 605 n605_0 n605_1
end FareDivide2
open FareDivide2
theorem audited2 : Licensed forest2 :=
  ⟨n0_root,n9_root,n422_root,n605_root⟩
end Iris71.Certificate.Corridor.Auction
