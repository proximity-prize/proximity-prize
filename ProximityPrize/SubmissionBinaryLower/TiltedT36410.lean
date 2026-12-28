import ProximityPrize.SubmissionBinaryLower.ExtraTilted73Part3
import ProximityPrize.SubmissionBinaryLower.ExtraTilted73Part2
import ProximityPrize.SubmissionBinaryLower.ExtraTilted73Part1
import ProximityPrize.SubmissionBinaryLower.ExtraTilted73Part0
import ProximityPrize.SubmissionBinaryLower.ExtraTilted72Part2
import ProximityPrize.SubmissionBinaryLower.ExtraTilted72Part1
import ProximityPrize.SubmissionBinaryLower.ExtraTilted72Part0
import ProximityPrize.SubmissionBinaryLower.ExtraTilted71Part2
import ProximityPrize.SubmissionBinaryLower.ExtraTilted71Part1
import ProximityPrize.SubmissionBinaryLower.ExtraTilted71Part0
import ProximityPrize.SubmissionBinaryLower.TiltedRows69Part0
import ProximityPrize.SubmissionBinaryLower.TiltedRows69Part1
import ProximityPrize.SubmissionBinaryLower.TiltedRows69Part2
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def kUl {E:Type*} [Fintype E] (WF:ℕ) (k:E->ℕ) (fits:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ) (l u:ℚ),Covers d2 dg d1 ds mode l u/\
  ∃ r:E->ℕ,∃ g:ℚ,l<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=u/\
  (dg:ℚ)<=g/\g<=top d2 dg d1 ((WF:ℚ)/wY)/\Profile d2 dg d1 ds mode k r fits ((WF:ℚ)/wY) g)\/
 ((1138:ℚ)/500<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=29/10/\T2Profile k fits ((WF:ℚ)/wY))
theorem kUq {E:Type*} [Fintype E] (c:T2Cert) (W_F d1 d2:ℕ)
  (k:E->ℕ) (Az:Finset E)
  (recover:ky2 c=true)
  (hcd1:c.d1=d1)
  (aA:(c.cLoNum:ℚ)/c.cLoDen<=(W_F:ℚ)/wY)
  (aB:(W_F:ℚ)/wY<=(c.cHiNum:ℚ)/c.cHiDen)
  (aC:A<=Az.card)
  (aw:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1)
  (av:(∑ i:E,((2*k i-1-c.d1:ℕ):ℚ))<=
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1):
  kUl W_F k Az:=by
 simp only[ky2,Bool.and_eq_true,beq_iff_eq] at recover
 have e1:c.d1=1:=by clear * - recover;tauto
 have loN:c.cLoNum=1138:=by clear * - recover;tauto
 have loD:c.cLoDen=500:=by clear * - recover;tauto
 have aF:c.cHiNum=29:=by clear * - recover;tauto
 have aD:c.cHiDen=10:=by clear * - recover;tauto
 refine Or.inr ⟨?_,?_,⟨aC,aw,?_⟩⟩
 ·simpa only [loN,loD,Nat.cast_ofNat] using aA
 ·simpa only [aF,aD,Nat.cast_ofNat] using aB
 ·rw[e1] at av
  have hsub:((W_F:ℚ)/(wY:ℚ)-1-((1:ℕ):ℚ))=(W_F:ℚ)/(wY:ℚ)-2:=by norm_num;ring
  simpa only [hsub] using av
theorem kUr {E:Type*} [Fintype E] (c:T3Cert) (W_F d2 dg d1:ℕ)
  (k rr:E->ℕ) (Az:Finset E) (cgVal:ℚ)
  (recover:ky1 c=true)
  (aA:c.d2=d2) (av:c.dg=dg) (aB:c.d1=d1)
  (aM:(c.cLoNum:ℚ)/c.cLoDen<=(W_F:ℚ)/wY)
  (aN:(W_F:ℚ)/wY<=(c.cHiNum:ℚ)/c.cHiDen)
  (aJ:(dg:ℚ)<=cgVal)
  (aI:cgVal<=max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (aK: ∀ i,rr i<=2*k i) (aR:A<=Az.card)
  (aL:(∑ i∈Az,(rr i:ℚ))<=cgVal*(wY:ℚ))
  (aG:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1-cgVal)*(wY:ℚ)+1)
  (aH:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2-cgVal)*(wY:ℚ)+2)
  (aF:(∑ i:E,((ul8.charge d2 dg d1 (rr i)):ℚ))<=(cgVal-(dg:ℚ))*(wY:ℚ))
  (aC:(∑ i:E,((2*k i-1-rr i-(d1-dg):ℕ):ℚ))<=
    ((W_F:ℚ)/(wY:ℚ)-1-cgVal-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1)
  (aD:(∑ i:E,((2*k i-2-rr i-(d2-dg):ℕ):ℚ))<=
    ((W_F:ℚ)/(wY:ℚ)-2-cgVal-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2)
  (aQ:c.hasDStar=true →
   let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:E,(uja c.mode c.dg dStarEff (k i) (rr i):ℚ))<=
    ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)):
  kUl W_F k Az:=by
 simp only[ky1,Bool.or_eq_true_iff] at recover
 rcases recover with tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag|tag
 ·simp only[ky3,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=89:=by clear * - tag;tauto
  have aP:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K04,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[ky4,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=11534323:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=11508:=by clear * - tag;tauto
  have aP:c.cHiDen=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K05,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·exact aN.trans (by norm_num [aO,aP])
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[ky5,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=74448821:=by clear * - tag;tauto
  have aP:c.cHiDen=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K06,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[ky6,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=9:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=9437173:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=19:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K07,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[ky7,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=21:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K08,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyd,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=107:=by clear * - tag;tauto
  have aP:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kZz,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kye,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=9:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=9437173:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=9508:=by clear * - tag;tauto
  have aP:c.cHiDen=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kZA,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·exact aN.trans (by norm_num [aO,aP])
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyf,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=17:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kZB,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyg,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=17:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kZC,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyh,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=25:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kZD,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyi,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=25:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kZE,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyj,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=25:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kZF,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyk,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=25:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kRP,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyl,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=25:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kRV,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kym,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=21:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kRW,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyn,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=10510:=by clear * - tag;tauto
  have aP:c.cHiDen=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kRX,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·exact aN.trans (by norm_num [aO,aP])
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyo,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=5:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=6:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=6291448:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=151:=by clear * - tag;tauto
  have aP:c.cHiDen=16:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kRY,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyp,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=25:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kRZ,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyq,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=25:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSa,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyr,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=25:=by clear * - tag;tauto
  have aP:c.cHiDen=2:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSb,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kys,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=7:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=7340023:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=71:=by clear * - tag;tauto
  have aP:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSc,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyt,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=11534323:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=577:=by clear * - tag;tauto
  have aP:c.cHiDen=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSd,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyu,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=13631473:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=13200:=by clear * - tag;tauto
  have aP:c.cHiDen=1000:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSe,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·exact aN.trans (by norm_num [aO,aP])
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyv,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=25:=by clear * - tag;tauto
  have loD:c.cLoDen=2:=by clear * - tag;tauto
  have aO:c.cHiNum=1261:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSf,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyw,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=12582898:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=601:=by clear * - tag;tauto
  have aP:c.cHiDen=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSg,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyx,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=202:=by clear * - tag;tauto
  have aP:c.cHiDen=25:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSh,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyy,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=10510:=by clear * - tag;tauto
  have loD:c.cLoDen=1000:=by clear * - tag;tauto
  have aO:c.cHiNum=263:=by clear * - tag;tauto
  have aP:c.cHiDen=25:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSi,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyz,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=13200:=by clear * - tag;tauto
  have loD:c.cLoDen=1000:=by clear * - tag;tauto
  have aO:c.cHiNum=1321:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSj,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyA,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=8388598:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=403:=by clear * - tag;tauto
  have aP:c.cHiDen=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSk,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyB,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=202:=by clear * - tag;tauto
  have loD:c.cLoDen=25:=by clear * - tag;tauto
  have aO:c.cHiNum=809:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSl,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyC,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=12:=by clear * - tag;tauto
  have e1:c.d1=13:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=14:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=14680048:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=701:=by clear * - tag;tauto
  have aP:c.cHiDen=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSm,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyD,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=263:=by clear * - tag;tauto
  have loD:c.cLoDen=25:=by clear * - tag;tauto
  have aO:c.cHiNum=527:=by clear * - tag;tauto
  have aP:c.cHiDen=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSn,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyE,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=809:=by clear * - tag;tauto
  have loD:c.cLoDen=100:=by clear * - tag;tauto
  have aO:c.cHiNum=81:=by clear * - tag;tauto
  have aP:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSo,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyF,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=601:=by clear * - tag;tauto
  have loD:c.cLoDen=50:=by clear * - tag;tauto
  have aO:c.cHiNum=1203:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSp,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyG,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=1321:=by clear * - tag;tauto
  have loD:c.cLoDen=100:=by clear * - tag;tauto
  have aO:c.cHiNum=661:=by clear * - tag;tauto
  have aP:c.cHiDen=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSq,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyH,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=1261:=by clear * - tag;tauto
  have loD:c.cLoDen=100:=by clear * - tag;tauto
  have aO:c.cHiNum=631:=by clear * - tag;tauto
  have aP:c.cHiDen=50:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,kSr,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyI,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=403:=by clear * - tag;tauto
  have loD:c.cLoDen=50:=by clear * - tag;tauto
  have aO:c.cHiNum=81:=by clear * - tag;tauto
  have aP:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KaU,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyJ,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear * - tag;tauto
  have eg:c.dg=2:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=8:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=81:=by clear * - tag;tauto
  have loD:c.cLoDen=10:=by clear * - tag;tauto
  have aO:c.cHiNum=1979:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KaV,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyK,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=7:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=10485748:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=1979:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KaW,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyL,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=527:=by clear * - tag;tauto
  have loD:c.cLoDen=50:=by clear * - tag;tauto
  have aO:c.cHiNum=74448821:=by clear * - tag;tauto
  have aP:c.cHiDen=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KaX,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyM,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=13631473:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=80740271:=by clear * - tag;tauto
  have aP:c.cHiDen=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K74,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyN,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=13:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=661:=by clear * - tag;tauto
  have loD:c.cLoDen=50:=by clear * - tag;tauto
  have aO:c.cHiNum=45088721:=by clear * - tag;tauto
  have aP:c.cHiDen=2796200:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K75,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyO,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=12:=by clear * - tag;tauto
  have e1:c.d1=13:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=14:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=701:=by clear * - tag;tauto
  have loD:c.cLoDen=50:=by clear * - tag;tauto
  have aO:c.cHiNum=141:=by clear * - tag;tauto
  have aP:c.cHiDen=10:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K76,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyP,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=12:=by clear * - tag;tauto
  have e1:c.d1=13:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=14:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=141:=by clear * - tag;tauto
  have loD:c.cLoDen=10:=by clear * - tag;tauto
  have aO:c.cHiNum=47185871:=by clear * - tag;tauto
  have aP:c.cHiDen=2796200:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K77,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyQ,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=11:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=577:=by clear * - tag;tauto
  have loD:c.cLoDen=50:=by clear * - tag;tauto
  have aO:c.cHiNum=26633801:=by clear * - tag;tauto
  have aP:c.cHiDen=2236960:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KdD,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyR,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=11:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=631:=by clear * - tag;tauto
  have loD:c.cLoDen=50:=by clear * - tag;tauto
  have aO:c.cHiNum=229637897:=by clear * - tag;tauto
  have aP:c.cHiDen=16777200:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KdE,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyS,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=13:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=14:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=14680048:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=82837421:=by clear * - tag;tauto
  have aP:c.cHiDen=4194300:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KdF,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyT,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=6:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=7:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=71:=by clear * - tag;tauto
  have loD:c.cLoDen=10:=by clear * - tag;tauto
  have aO:c.cHiNum=1979:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KdG,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyU,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=4:=by clear * - tag;tauto
  have e1:c.d1=8:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=10:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=21:=by clear * - tag;tauto
  have loD:c.cLoDen=2:=by clear * - tag;tauto
  have aO:c.cHiNum=1979:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KdH,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyV,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=6:=by clear * - tag;tauto
  have e1:c.d1=9:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=12:=by clear * - tag;tauto
  have mode:c.mode=0:=by clear * - tag;tauto
  have loN:c.cLoNum=1203:=by clear * - tag;tauto
  have loD:c.cLoDen=100:=by clear * - tag;tauto
  have aO:c.cHiNum=1979:=by clear * - tag;tauto
  have aP:c.cHiDen=100:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,KdI,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyW,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=13:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=13631473:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=45088721:=by clear * - tag;tauto
  have aP:c.cHiDen=2796200:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K92,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyX,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear * - tag;tauto
  have eg:c.dg=10:=by clear * - tag;tauto
  have e1:c.d1=12:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=14:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=14680048:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=29569811:=by clear * - tag;tauto
  have aP:c.cHiDen=2097150:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K95,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[kyY,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear * - tag;tauto
  have eg:c.dg=8:=by clear * - tag;tauto
  have e1:c.d1=10:=by clear * - tag;tauto
  have aw:c.hasDStar=true:=by clear * - tag;tauto
  have star:c.dStar=11:=by clear * - tag;tauto
  have mode:c.mode=1:=by clear * - tag;tauto
  have loN:c.cLoNum=11534323:=by clear * - tag;tauto
  have loD:c.cLoDen=1048575:=by clear * - tag;tauto
  have aO:c.cHiNum=23278361:=by clear * - tag;tauto
  have aP:c.cHiDen=2097150:=by clear * - tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,K96,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using aM
  ·simpa only [aO,aP,Nat.cast_ofNat] using aN
  ·simpa only [←av,eg,Nat.cast_ofNat] using aJ
  ·simpa only [←aA,←av,←aB,e2,eg,e1,top,Nat.cast_ofNat] using aI
  ·refine ⟨aK,aR,aL,aG,aH,?_,?_,?_,?_⟩
   ·simpa only [←aA,←av,←aB,e2,eg,e1,Nat.cast_ofNat] using aF
   ·simpa only [←aB,←av,e1,eg] using aC
   ·simpa only [←aA,←av,e2,eg] using aD
   ·have b:=aQ aw
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
namespace uhs
structure Window where
 lo:ℚ
 hi:ℚ
 W:ℕ
 T:ℕ
 cap:ℕ
 delta:ℚ
def usZ (k:ℕ):ℕ:=
 uun (mult 21 3 9 k) 8-uun (mult 21 3 9 k-k) 6
theorem x3F (k:ℕ):
  usZ k=Jcl (mult 21 3 9 k) 8-Jcl (mult 21 3 9 k-k) 6:=by
 simp only[usZ,u8M]
private theorem am (k:ℕ) (h:21<=k):usZ k=Jcl 18 8:=by
 rw[x3F]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3<=k)]
 have h0:Jcl 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def x3t (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k-1)+2*(2*k-1-1)
def x3v (k:ℕ) (hit:Bool):Prop:=
 10000000000*usZ k+441*fit hit 2<=35560000000000+441*x3t k hit
instance (k:ℕ) (hit:Bool):Decidable (x3v k hit):=
 inferInstanceAs (Decidable (_<=_))
def x3G:Bool:=
 (List.range 22).all fun k=> decide (x3v k false) && decide (x3v k true)
private theorem ao:x3G=true:=by decide +kernel
private theorem ap (k:ℕ) (hit:Bool):x3v k hit:=by
 have bounded (a:ℕ) (ha:a<=21):x3v a hit:=by
  have h:=(List.all_eq_true.mp ao) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k<=21
 ·exact bounded k hk
 ·have a1:2*21-1<=2*k-1:=by omega
  have a2:2*21-1-1<=2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a<=b):fit hit a<=fit hit b:=by cases hit<;>simp[fit,h]
  have growth:x3t 21 hit<=x3t k hit:=by
   unfold x3t
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold x3v at h ⊢
  rw[am k (by omega),← am 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def u8z (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def u5c (v:Window) (c:ℚ):ℚ:=
 v.delta+(35560000000000:ℚ)/(441*10000000000) +
  u8z c/((N:ℚ)*10000000000)
def u8y (v:Window) (c:ℚ):ℚ:=uwN.vquotLbQ v.W 2 21 8 c
private def a7 (v:Window) :ℕ:=
 udw wY v.W 8*(v.W/(wY-1))+N*Jcl 45 6*(197+8+2*45)
def ul5 (v:Window) :ℕ:=(2*v.W+8*(v.cap-2*(wY-1)))/wY
def ukn (v:Window) :ℕ:=2*v.T+8*197
structure Checks (v:Window):Prop where
 span:v.lo < v.hi
 positive:0 < v.delta
 upper:v.hi*wY<=v.cap
 space:v.cap<=v.W
 globalCap:197+v.W/(wY-1)<=v.T
 localCap:197+(8+2*(21+(9-1)*3))<=v.T
 load:v.W+3*(v.cap-(wY-1)) < (2*21+(2*9-3)*3)*A
 cost:(a7 v:ℚ)<=v.delta*N*441*v.T
 endpoints:u5c v v.lo < u8y v v.lo/\u5c v v.hi < u8y v v.hi
 price:max (ukn v:ℚ) (urM.uhQ 1 (ul5 v) (ukn v))<=0x4563918244f40000
 degree:ul5 v<=99950
 height:ukn v < 2^192
private theorem aq (v:Window) (ok:Checks v) {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E->ℕ) (S:Finset E) (c:ℚ) (lo:v.lo<=c) (hi:c<=v.hi)
  (h:T2Profile k S c):
  v.delta+(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441)<u8y v c:=by
 classical
 let u (i:E):=x3t (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> ap (k i) (decide (i∈S)))
 change (∑ i,(10000000000*usZ (k i)+441*fit (decide (i∈S)) 2))<=
  (∑ i,(35560000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ))+441*(S.card:ℚ)*2<=
   (N:ℚ)*35560000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,usZ (k i))+441*S.card*2<=
   N*35560000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,x3t]
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2<=u8z c:=by
  rw[eq];unfold u8z
  have count:(A:ℚ)<=S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)<=2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)<=2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)<=2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441)<=
   (35560000000000:ℚ)/(441*10000000000)+u8z c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ))<=
    (N:ℚ)*35560000000000+441*u8z c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(usZ (k i):ℚ))*10000000000<=(N:ℚ)*35560000000000+441*u8z c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-v.lo)/(v.hi-v.lo)
 have den:(0:ℚ)<v.hi-v.lo:=sub_pos.mpr ok.span
 have t0:0<=t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t<=1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(v.lo)+t*(v.hi):=by dsimp[t];field_simp[den.ne'];ring
 have aff:u5c v c=(1-t)*u5c v (v.lo)+t*u5c v (v.hi):=by
  rw[cl];unfold u5c u8z;ring
 have sec:(1-t)*u8y v (v.lo)+t*u8y v (v.hi)<=u8y v c:=
  uwN.u9G v.W 2 21 8 (by decide) lo hi ok.span
 have objLt:u5c v c<u8y v c:=by
  rw[aff]
  exact (between t0 t1 ok.endpoints.1 ok.endpoints.2).trans_le sec
 unfold u5c at objLt
 linarith only[objLt,un]
private theorem al (k T H:ℕ) (ht:H<=T) (hh:H<=197):
  JXx (mult 21 3 9 k) 8 1 T-JXx (mult 21 3 9 k-k) 6 1 (T-H)<=
   (usZ k:ℤ)*(T+1)+(Jcl 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
 let μ:=mult 21 3 9 k
 let a:=Jcl (μ-k) 6
 have μmax:μ<=45:=mult_le 21 3 9 k (by decide)
 have hA:a<=Jcl 45 6:=
  u04 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have LL:JQS (μ-k) 6+a*H<=Jcl 45 6*(197+8+2*45):=by
  have h₁:6+2*(μ-k)+H<=197+8+2*45:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(usZ k:ℤ)=(Jcl μ 8:ℤ)-a:=by
  rw[x3F]
  exact Nat.cast_sub ((u04 6 (Nat.sub_le μ k)).trans (Jor μ (by decide)))
 have LC:(JQS (μ-k) 6:ℤ)+a*H<=(Jcl 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)<=JQS μ 8:=Int.natCast_nonneg _
 change JXx μ 8 1 T-JXx (μ-k) 6 1 (T-H)<=_
 unfold JXx
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem uqv (v:Window) (ok:Checks v) {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:v.lo<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=v.hi)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Jas (Polynomial K),R≠0/\R.natDegree<=ul5 v/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn v)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    Jsy (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)<=v.cap:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans ok.upper
 have wf:f.WF<=v.cap:=by exact_mod_cast wfQ
 have ww:f.WF<=v.W:=wf.trans ok.space
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=aq v ok n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=uwN.uAQA v.W 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY<=f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:v.delta+(∑ i,(usZ (f.k i):ℚ))/((N:ℚ)*441) <
   ((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*441):=by
  change _<=((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F<=v.T:=seed.trans ((Nat.le_add_right _ _).trans ok.globalCap)
 have budget:
   (∑ i,(JXx (mult 21 3 9 (f.k i)) 8 1 v.T -
    JXx (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-mixed 1 f.F))) <
   JXB wY v.W 8 1 v.T-JXB wY (v.W-f.WF) 6 1 (v.T-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(udw wY v.W 8:ℤ)-udw wY (v.W-f.WF) 6
  have lc:(∑ i,(JXx (mult 21 3 9 (f.k i)) 8 1 v.T -
    JXx (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H)))<=
    (∑ i,(usZ (f.k i):ℤ))*((v.T:ℤ)+1)+(N:ℤ)*(Jcl 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> al (f.k i) v.T H ht seed)
   simp only[Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((JXx (mult 21 3 9 (f.k i)) 8 1 v.T -
    JXx (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H):ℤ):ℚ))<=
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1) +
    (N:ℚ)*(Jcl 45 6:ℚ)*((197+8+2*45:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(JXN wY v.W 8:ℚ)<=(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ):=by
   exact_mod_cast uAUF v.W 8
  have cof:(udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1)<=
    (udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)<=H:=by positivity
   linarith
  have cm:(0:ℚ)<=(JXN wY (v.W-f.WF) 6:ℚ):=by positivity
  have slack:(a7 v:ℚ)<(v.delta)*N*441*((v.T:ℚ)+1):=by
   have av:(0:ℚ)<(v.delta)*N*441:=by have:=ok.positive;unfold N;positivity
   linarith only[ok.cost,av]
  have lossOK:(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ) +
    (N:ℚ)*(Jcl 45 6:ℚ)*((197+8+2*45:ℕ):ℚ)=(a7 v:ℚ):=by
   unfold a7;push_cast;rfl
  have strict:(v.delta)*N*441*((v.T:ℚ)+1) +
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1)<(V:ℚ)*((v.T:ℚ)+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<(v.T:ℚ)+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((JXB wY v.W 8 1 v.T -
    JXB wY (v.W-f.WF) 6 1 (v.T-H):ℤ):ℚ) =
    (udw wY v.W 8:ℚ)*((v.T:ℚ)+1)-JXN wY v.W 8 -
    ((udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1) -
     JXN wY (v.W-f.WF) 6):=by
   unfold JXB
   have ht':H<=v.T:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:v.W/(wY-1)<=v.T-mixed 1 f.F+1:=by
  have hcap:=ok.globalCap
  omega
 have cl:8+2*(21+(9-1)*3)<=v.T-mixed 1 f.F+1:=by have:=ok.localCap;omega
 exact ukM.KcK f 21 8 3 9 v.W v.T v.cap (by decide) (by decide)
  wf ok.space seed ht cg cl budget ok.load
theorem u4h (v:Window) (ok:Checks v) {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (fits:Finset I) (lo:v.lo<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=v.hi)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=uqv v ok f seed fits lo hi geom
 apply le_trans _ ok.price
 exact urM.un4 u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=> by simpa only [pow_one] using matchP z hz i hi) bad
def x3z:Window:=⟨1138/500,2377/1000,124158632,1020857250,2492463,16071794759/0x4cab13c700000⟩
private theorem a8:Checks x3z:=by
 constructor <;> decide +kernel
def x3A:Window:=⟨2377/1000,62/25,123834623,1016594795,2600466,5560159469/465441400553472⟩
private theorem a9:Checks x3A:=by
 constructor <;> decide +kernel
def x3B:Window:=⟨62/25,1293/500,123501176,1016594795,2711615,5591558300003/0x6861da715300000⟩
private theorem ab:Checks x3B:=by
 constructor <;> decide +kernel
def x3C:Window:=⟨1293/500,337/125,123155144,1016594795,2826959,5581730385647/0x6861da715300000⟩
private theorem ai:Checks x3C:=by
 constructor <;> decide +kernel
def x3D:Window:=⟨337/125,2807/1000,122805968,1016594795,2943351,5571813176189/0x6861da715300000⟩
private theorem aj:Checks x3D:=by
 constructor <;> decide +kernel
def x3E:Window:=⟨2807/1000,29/10,122513417,1016594795,3040868,154143315093/0x2e646115ec0000⟩
private theorem ak:Checks x3E:=by
 constructor <;> decide +kernel
end uhs
namespace uARO
def ul5:=uhs.ul5 uhs.x3z
def ukn:=uhs.ukn uhs.x3z
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.a8.price,uhs.a8.degree,uhs.a8.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(1138:ℚ)/500<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=2377/1000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Jas (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    Jsy (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.a8 f seed S lo hi geom
end uARO
namespace uARP
def ul5:=uhs.ul5 uhs.x3A
def ukn:=uhs.ukn uhs.x3A
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.a9.price,uhs.a9.degree,uhs.a9.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(2377:ℚ)/1000<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=62/25)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Jas (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    Jsy (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.a9 f seed S lo hi geom
end uARP
namespace uARQ
def ul5:=uhs.ul5 uhs.x3B
def ukn:=uhs.ukn uhs.x3B
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ab.price,uhs.ab.degree,uhs.ab.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(62:ℚ)/25<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=1293/500)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Jas (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    Jsy (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ab f seed S lo hi geom
end uARQ
namespace uARR
def ul5:=uhs.ul5 uhs.x3C
def ukn:=uhs.ukn uhs.x3C
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ai.price,uhs.ai.degree,uhs.ai.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(1293:ℚ)/500<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=337/125)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Jas (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    Jsy (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ai f seed S lo hi geom
end uARR
namespace uARS
def ul5:=uhs.ul5 uhs.x3D
def ukn:=uhs.ukn uhs.x3D
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.aj.price,uhs.aj.degree,uhs.aj.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(337:ℚ)/125<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=2807/1000)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Jas (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    Jsy (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.aj f seed S lo hi geom
end uARS
namespace uART
def ul5:=uhs.ul5 uhs.x3E
def ukn:=uhs.ukn uhs.x3E
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ak.price,uhs.ak.degree,uhs.ak.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(2807:ℚ)/1000<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=29/10)
  (geom:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:Jas (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    Jsy (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 →
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ak f seed S lo hi geom
end uART
theorem u4h {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (fits:Finset I) (lo:(1138:ℚ)/500<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=29/10)
  (geom:T2Profile f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 rcases le_total ((f.WF:ℚ)/wY) (2377/1000) with cut0|cut0
 ·exact uhs.u4h _ uhs.a8 f seed fits lo cut0 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (62/25) with cut1|cut1
 ·exact uhs.u4h _ uhs.a9 f seed fits cut0 cut1 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (1293/500) with cut2|cut2
 ·exact uhs.u4h _ uhs.ab f seed fits cut1 cut2 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (337/125) with cut3|cut3
 ·exact uhs.u4h _ uhs.ai f seed fits cut2 cut3 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (2807/1000) with cut4|cut4
 ·exact uhs.u4h _ uhs.aj f seed fits cut3 cut4 geom S P Az deg many matchP onF nonzero bad
 exact uhs.u4h _ uhs.ak f seed fits cut4 hi geom S P Az deg many matchP onF nonzero bad
