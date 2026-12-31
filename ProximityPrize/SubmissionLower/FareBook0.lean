import ProximityPrize.SubmissionLower.RevisedKids
import ProximityPrize.SubmissionLower.RevisedPlan
import ProximityPrize.SubmissionLower.RevisedWave
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.AxisBook0

section PackRevisedAward
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def AllRows (k M : ℕ) :=
  ∀ i ∈ Settlement.lane k, (book72 k i).Complete k M i

structure Pressure72 : Prop where
  first : AllRows 0 11912438
  second : AllRows 1 12176043
  third : AllRows 2 12559854
  fourth : AllRows 3 12096628
  last : AllRows 4 13706000

theorem Pressure72.applies (u : Pressure72) (h m : ℕ) :
    AllRows (band h m) (panel h m).mass := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact u.first
  · exact u.second
  · exact u.third
  · exact u.fourth
  exact u.last

def Prices72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut, (venue (band h m) i).Assessed (postedRow N C i plan.terms Δ cut P)

theorem assembled (u : Pressure72) (p : Prices72) : Allocated72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  refine ⟨⟨Δ,rfl,pick,postings_active N C i plan.terms Δ cut,p s cut sel,?_⟩⟩
  intro src a ha hs
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have loc := s.sel.located
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  exact (u.applies h m i loc.row).receipt (plan.ordered i loc.row) plan.limits loc.row
    s.sel.survey loc src reg a ha hs
end Atlas71.Physical.Mixed.Numeric
end
end
end PackRevisedAward

section PackFareBook0
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
namespace FareDivide0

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
private theorem n0_root : piece forest0 [] 16 0 = true := by decide +kernel
private theorem n9_0 : piece forest0 [false] 16 9 = true := by decide +kernel
private theorem n9_1 : piece forest0 [true] 16 9 = true := by decide +kernel
private theorem n9_root : piece forest0 [] 16 9 = true :=
  glue forest0 [] 16 9 n9_0 n9_1
private theorem n422_0 : piece forest0 [false] 16 422 = true := by decide +kernel
private theorem n422_1 : piece forest0 [true] 16 422 = true := by decide +kernel
private theorem n422_root : piece forest0 [] 16 422 = true :=
  glue forest0 [] 16 422 n422_0 n422_1
private theorem n605_000 : piece forest0 [false,false,false] 16 605 = true := by decide +kernel
private theorem n605_001 : piece forest0 [false,false,true] 16 605 = true := by decide +kernel
private theorem n605_00 : piece forest0 [false,false] 16 605 = true :=
  glue forest0 [false,false] 16 605 n605_000 n605_001
private theorem n605_010 : piece forest0 [false,true,false] 16 605 = true := by decide +kernel
private theorem n605_011 : piece forest0 [false,true,true] 16 605 = true := by decide +kernel
private theorem n605_01 : piece forest0 [false,true] 16 605 = true :=
  glue forest0 [false,true] 16 605 n605_010 n605_011
private theorem n605_0 : piece forest0 [false] 16 605 = true :=
  glue forest0 [false] 16 605 n605_00 n605_01
private theorem n605_100 : piece forest0 [true,false,false] 16 605 = true := by decide +kernel
private theorem n605_101 : piece forest0 [true,false,true] 16 605 = true := by decide +kernel
private theorem n605_10 : piece forest0 [true,false] 16 605 = true :=
  glue forest0 [true,false] 16 605 n605_100 n605_101
private theorem n605_110 : piece forest0 [true,true,false] 16 605 = true := by decide +kernel
private theorem n605_111 : piece forest0 [true,true,true] 16 605 = true := by decide +kernel
private theorem n605_11 : piece forest0 [true,true] 16 605 = true :=
  glue forest0 [true,true] 16 605 n605_110 n605_111
private theorem n605_1 : piece forest0 [true] 16 605 = true :=
  glue forest0 [true] 16 605 n605_10 n605_11
private theorem n605_root : piece forest0 [] 16 605 = true :=
  glue forest0 [] 16 605 n605_0 n605_1
end FareDivide0
open FareDivide0
theorem audited0 : Licensed forest0 :=
  ⟨n0_root,n9_root,n422_root,n605_root⟩
end Iris71.Certificate.Corridor.Auction
end PackFareBook0
