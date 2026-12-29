import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartNative
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
open Polynomial ubi ucn ubY ubl N47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D : ubN} {U : Finset K} {P S : K → K[X]} {r t u g : K[X]}
variable {ix loss : ℕ} {C : Finset I} {M : Finset L} {d : Option L → uc7}
open Ledger
def threshold (D:ubN) (r t u:K[X]) (ix:ℕ):ℚ:=
 -344058128000+1100000*((D.W_F:ℚ)-5242874)+20000*((back49 D r t u:ℚ)+u.natDegree+9*t.natDegree)
  +1400000*zbu D t+3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree
  -9680000*t.natDegree-1120000*u.natDegree-8400000*ix-5519750*ucL D t+
  wg8 D r t u ix D.n0 11
theorem billSplit (D:ubN) (r t u:K[X]) (ix l k:ℕ) :
 uij D r t u ix (2241+l+ucL D t) k 515 ↔
  8100000*(l:ℚ)<=threshold D r t u ix+12000000*k:=by
 unfold uij threshold
 rw [<- Int.cast_le (R:=ℚ)]
 push_cast
 constructor
 ·intro test
  linear_combination test/1000
 intro test
 linear_combination 1000*test
theorem haveFloor {l k:K->ℕ}
 (bills : ∀ i ∈ U,uij D r t u ix (2241+l i+ucL D t) (k i) 515) :
 ∀ i ∈ U,(0:ℚ) ≤ l i/\40*(-threshold D r t u ix/12000000)+27*l i ≤ 40*(k i:ℚ)+27*0:=
 fun i hi => ⟨Nat.cast_nonneg _,by linear_combination ((billSplit ..).mp (bills i hi))/300000⟩
def Endpoint (D:ubN) (r t u:K[X]) (ix:ℕ) (l₀ k₀ : ℚ):Prop:=
 0<=l₀/\l₀<=D.n0/\0<=k₀/\k₀<=r.natDegree/\
 threshold D r t u ix-8100000*l₀+12000000*k₀<=0/\
 ∀ l k:ℕ,l ≤ D.n0->k ≤ r.natDegree->¬ uij D r t u ix (2241+l+ucL D t) k 515->
  k<=k₀/\40*(k:ℚ)+27*l₀<=40*k₀+27*l
theorem endpoint {l k:ℕ} (le:l<=D.n0) (no : ¬ uij D r t u ix (2241+l+ucL D t) k 515) :
 ∃ l₀ k₀,Endpoint D r t u ix l₀ k₀:=by
 have work (l k:ℕ) (no : ¬ uij D r t u ix (2241+l+ucL D t) k 515) :
  threshold D r t u ix-8100000*l+12000000*k<=0:=by
  have test:=not_le.mp (mt (billSplit ..).mpr no)
  linear_combination test
 obtain ⟨l₀,k₀,lp,ln,kp,kn,fee,all⟩:=Ledger77.frontier (Nat.cast_nonneg r.natDegree)
  (Nat.cast_nonneg D.n0) ⟨l,k,Nat.cast_le.mpr le,Nat.cast_nonneg _,work l k no⟩
 exact ⟨l₀,k₀,lp,ln,kp,kn,fee,fun x y xn yd neg =>
  all _ _ (Nat.cast_nonneg x) (Nat.cast_le.mpr xn) (Nat.cast_le.mpr yd) (work x y neg)⟩
theorem haveFloorAt (thr:ℚ) {l k:K->ℕ}
 (h : ∀ i ∈ U,8100000*(l i:ℚ) ≤ thr+12000000*(k i:ℚ)) :
 ∀ i ∈ U,(0:ℚ) ≤ l i/\40*(-thr/12000000)+27*l i ≤ 40*(k i:ℚ)+27*0:=
 fun i hi => ⟨Nat.cast_nonneg _,by linear_combination h i hi/300000⟩
def EndpointAt (D:ubN) (r t u:K[X]) (ix:ℕ) (thr l₀ k₀ : ℚ):Prop:=
 0<=l₀/\l₀<=D.n0/\0<=k₀/\k₀<=r.natDegree/\
 thr-8100000*l₀+12000000*k₀<=0/\
 ∀ l k:ℕ,l ≤ D.n0->k ≤ r.natDegree->thr ≤ 8100000*(l:ℚ)-12000000*(k:ℚ)->
  k<=k₀/\40*(k:ℚ)+27*l₀<=40*k₀+27*l
theorem endpointAt (thr:ℚ) {l k:ℕ} (le:l<=D.n0)
 (ok:thr<=8100000*(l:ℚ)-12000000*(k:ℚ)) :
 ∃ l₀ k₀,EndpointAt D r t u ix thr l₀ k₀:=by
 have work (l k:ℕ) (h:thr<=8100000*(l:ℚ)-12000000*(k:ℚ)) :
  thr-8100000*l+12000000*k<=0:=by linear_combination h
 obtain ⟨l₀,k₀,lp,ln,kp,kn,fee,all⟩:=Ledger77.frontier (Nat.cast_nonneg r.natDegree)
  (Nat.cast_nonneg D.n0) ⟨l,k,Nat.cast_le.mpr le,Nat.cast_nonneg _,work l k ok⟩
 exact ⟨l₀,k₀,lp,ln,kp,kn,fee,fun x y xn yd h =>
  all _ _ (Nat.cast_nonneg x) (Nat.cast_le.mpr xn) (Nat.cast_le.mpr yd) (work x y h)⟩
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
