import ProximityPrize.SubmissionBinaryLower.GroupOfFourthExpMiss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table B6407Table4Common B6407NativePlace
open B6407ScaledShearPullback (denominator)
open B6407TerminalResultant B6430Wall1Cuts
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

/- With unit cut, pole and denominator every local movement is free.
   The full rebate is still available at the scalar sites. -/
private theorem Core48.unit52 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ar:(wall1RowI x ∧ lossE x ∧ GrowsMove49 0 0 back 0 (x 14) ((x 18-x 19)/2)
           (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)) ∨
        (wall1RowIII x ∧ lossEven72 x ∧ EvenRows49 x z 0 0 ∧ EvenExtra50 x z 0 0 back)):
    325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
      1302626789*x 6+52000000*(x 4+x 5+x 6)+8451200000*400+1220020000*x 4≤
      3390000000000+17766125*back:=by
  have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  rcases ar with ⟨ri,le,ar⟩|⟨ri,le,ar,new⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
  clear ar
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases new <;> simp only [EvenRow50,EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases new <;> simp only [EvenRow50,EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith

theorem unit_price52 {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1330000000*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+52000000*((D.n0:ℤ)+D.n1+D.n3)+8451200000*400+1220020000*(D.n0:ℤ)≤
      3390000000000+17766125*(back49 D 1 1 1:ℤ):=by
  obtain ⟨p,q,r,R,T,A,B,input,short39,tight42,bad,zero,_⟩:=
    Fourth47.Family47.LinearJet.Pencil.move_fit47 h
  have no: ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree:ℚ):=by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right;left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right;right;right;right;right;right;right;right;right;right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  have moved (d:A.TerminalData B r):TSupport51 d 1 1 1:=by
    intro x m kind site pr
    left
    simp [planeMap]
  obtain ⟨_,proof⟩:=(terminal_move_reduction47 1 1 1 one_ne_zero one_ne_zero one_ne_zero moved
    input zero short39 tight42).resolve_left no
  simp only [natDegree_one,Nat.cast_zero] at proof
  have core:=(core_leading48 input zero short39 tight42 no).1
  have paid:=core.unit52 (back:=(rebate49 D 1 1:ℚ)) (by positivity) proof
  simp only [terminalCoordinates] at paid
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [back49,one_pow,mul_one,natDegree_one,mul_zero,add_zero,Nat.sub_zero]
  push_cast at paid ⊢
  norm_num at paid ⊢
  exact paid

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47

theorem Area.unit_price52 (ar:Area D):
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1330000000*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+52000000*((D.n0:ℤ)+D.n1+D.n3)+8451200000*400+1220020000*(D.n0:ℤ)≤
      3390000000000+17766125*(back49 D 1 1 1:ℤ):=by
  rcases ar.ok.1 with ⟨s,h⟩ | h
  · exact AlphaTerminalLog6430.unit_price52 h
  linarith only [h,Int.natCast_nonneg D.n0,Int.natCast_nonneg D.n1,
    Int.natCast_nonneg D.n3,Int.natCast_nonneg (back49 D 1 1 1)]

def LayerBound47 (m:ℕ):ℕ:=
  if m=1 then 490000000000000000
  else if m=2 then 275000000000000000
  else if m=3 then 165000000000000000
  else if m=5 then 94000000000000000
  else if m=7 then 67000000000000000
  else if m=12 then 90000010000
  else 1650000000000000000

def LayerCap47 (m:ℕ):ℤ:=
  if m=1 then 510
  else if m=2 then 501
  else if m=3 then 486
  else if m=5 then 452
  else if m=7 then 427
  else if m=12 then 277
  else 516

def LayerBudget47 (D:KerD45Data) (m loss drop:ℕ):Prop:=
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1330000000*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+7000000*((D.n0:ℤ)+
      (D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ)≤
    LayerCap47 m*10000000000+892780000*(drop:ℤ)+17766125*(back49 D 1 1 1:ℤ)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
