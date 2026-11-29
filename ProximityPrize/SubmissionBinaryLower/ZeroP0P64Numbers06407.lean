import ProximityPrize.SubmissionBinaryLower.GradedShearFastMoments6407
import ProximityPrize.SubmissionBinaryLower.GradedShearInterpolation6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

-- merged module GradedShearEndpoint6407
section Merged_GradedShearEndpoint6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402MixedDegree B6402RegularSystem B6402LocalMoments B6402PrimarySystem
open B6407HomogeneousShear hiding grade
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
set_option Elab.async false

def EndpointFee (N w W WF s q T H m b J t h : ℕ) : Prop :=
  N*(rankKerD m s*(T+1)+B6407TotalDegree.feeRows m s b J*(T+s*H+1))+
    shearCount w (W-WF) (s-1) (J-4) t*(T-H+1)+q*gradedMoment w W s J t 1 0+
    h*gradedMoment w W s J t 0 1+N*(q*localMoment (m-2) (s-1)) <
  shearCount w W s J t*(T+1)+N*(rankKerD (m-2) (s-1)*(T-H+1))+
    q*gradedMoment w (W-WF) (s-1) (J-4) t 1 0+
    h*gradedMoment w (W-WF) (s-1) (J-4) t 0 1+N*(q*localMoment m s)

private theorem count_weight (w W W' s q T J t h : ℕ) (le : W≤W') :
    gradedCount w W s q T J t h≤gradedCount w W' s q T J t h := by
  unfold gradedCount
  refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ =>
    Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ ?_)))
  unfold flatWidth
  split_ifs <;> omega

attribute [local irreducible] gradedCount gradedMoment shearCount

theorem surplus_of_endpoint {K : Type} [Field K] {I : Type*} [Fintype I]
    (a : (Polynomial K)[X]) (F : ContactPoly (Polynomial K))
    (w W WF s q T m b J t : ℕ)
    (hw : 1<w) (hW : WF≤W) (hs : 1≤s) (hm : 2*m≤J+s) (hb : b≤m) (hJ : 4≤J)
    (wf : WF≤wdeg w F) (td : a.natDegree≤t) (gap : t+5*w≤WF+1)
    (height : mixed q F≤T) (seedFloor : 5*q+seedDegree a≤mixed q F)
    (roomS : q*(J+s)+seedDegree a*s≤T+1)
    (roomC : q*(J-4+(s-1))+seedDegree a*(s-1)≤T-mixed q F+1)
    (roomP : q*(s+2*m)≤T+1) (roomA : q*(s-1+2*(m-2))≤T-mixed q F+1)
    (budget : EndpointFee (Fintype.card I) w W WF s q T (mixed q F) m b J t (seedDegree a)) :
    GradedSurplus I a F w W s q T (mixed q F) m b J := by
  let H := mixed q F
  let d := a.natDegree
  let z := seedDegree a
  let S := gradedCount w W s q T J t z
  let C := gradedCount w (W-WF) (s-1) q (T-H) (J-4) t z
  have hS := gradedCount_moment w W s q T J t z roomS
  have hC := gradedCount_moment w (W-WF) (s-1) q (T-H) (J-4) t z roomC
  change S+q*gradedMoment w W s J t 1 0+z*gradedMoment w W s J t 0 1=
    shearCount w W s J t*(T+1) at hS
  change C+q*gradedMoment w (W-WF) (s-1) (J-4) t 1 0+z*gradedMoment w (W-WF) (s-1) (J-4) t 0 1=
    shearCount w (W-WF) (s-1) (J-4) t*(T-H+1) at hC
  let n := Fintype.card I
  let P := Fintype.card (Seeds m s q T)
  let A := Fintype.card (Seeds (m-2) (s-1) q (T-H))
  let R := B6407TotalDegree.feeRows m s b J*(T+s*H+1)
  have hp := congrArg (n*·) (B6407TotalDegree.seeds_exact m s q T roomP)
  have ha := congrArg (n*·) (B6407TotalDegree.seeds_exact (m-2) (s-1) q (T-H) roomA)
  change n*(P+q*localMoment m s)=n*(rankKerD m s*(T+1)) at hp
  change n*(A+q*localMoment (m-2) (s-1))=n*(rankKerD (m-2) (s-1)*(T-H+1)) at ha
  rw [Nat.mul_add] at hp ha
  have funded : n*P+n*R+C<S+n*A := by
    change EndpointFee n w W WF s q T H m b J t z at budget
    unfold EndpointFee at budget
    rw [Nat.mul_add] at budget
    change n*(rankKerD m s*(T+1))+n*R+
      shearCount w (W-WF) (s-1) (J-4) t*(T-H+1)+q*gradedMoment w W s J t 1 0+
      z*gradedMoment w W s J t 0 1+n*(q*localMoment (m-2) (s-1)) <
      shearCount w W s J t*(T+1)+n*(rankKerD (m-2) (s-1)*(T-H+1))+
      q*gradedMoment w (W-WF) (s-1) (J-4) t 1 0+
      z*gradedMoment w (W-WF) (s-1) (J-4) t 0 1+n*(q*localMoment m s) at budget
    omega
  have pair := gradedCount_pair_anti w W WF s q T J d t z H td (by omega) hW hs hJ gap height seedFloor
  let U := gradedCount w W s q T J d z
  let V := gradedCount w (W-WF) (s-1) q (T-H) (J-4) d z
  change S+V≤U+C at pair
  let B := gradedCount w (W-wdeg w F) (s-1) q (T-H) (J-4) d z
  have leC : B≤V := count_weight w _ _ (s-1) q (T-H) (J-4) d z (Nat.sub_le_sub_left wf W)
  have extra : Fintype.card (Tests m s b J (T+s*H))=R := by
    rw [card_tests _ _ _ _ _ hm hb]
    rfl
  unfold GradedSurplus
  rw [extra,gradedCount_card w (W-wdeg w F) (s-1) q (T-H) (J-4) d z hw,
    gradedCount_card w W s q T J d z hw,Nat.mul_add]
  change n*P+n*R+B<U+n*A
  omega

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearEndpoint6407

-- merged module ZeroP0P64Numbers06407
section Merged_ZeroP0P64Numbers06407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroP0P64Numbers

open B6407GradedShear B6407HomogeneousShear B6401ContactKerD B6402LocalMoments
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
set_option Elab.async false

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

attribute [local irreducible] shearCount gradedMoment rankKerD

private theorem receipts (N w W WF s q T H m b J t h wc sc mc jc : ℕ)
    (wsub : W-WF=wc) (ssub : s-1=sc) (msub : m-2=mc) (jsub : J-4=jc)
    {sv cv sg cg sp cp rp ra pm am : ℕ}
    (hs : shearCount w W s J t=sv)
    (hg : gradedMoment w W s J t 1 0=sg)
    (hp : gradedMoment w W s J t 0 1=sp)
    (cs : shearCount w wc sc jc t=cv)
    (cg' : gradedMoment w wc sc jc t 1 0=cg)
    (cp' : gradedMoment w wc sc jc t 0 1=cp)
    (pM : localMoment m s=pm) (pR : rankKerD m s=rp)
    (aM : localMoment mc sc=am) (aR : rankKerD mc sc=ra)
    (budget :
      N*(rp*(T+1)+B6407TotalDegree.feeRows m s b J*(T+s*H+1))+
        cv*(T-H+1)+q*sg+h*sp+N*(q*am) <
      sv*(T+1)+N*(ra*(T-H+1))+q*cg+h*cp+N*(q*pm)) :
    EndpointFee N w W WF s q T H m b J t h := by
  unfold EndpointFee
  rw [wsub,ssub,msub,jsub,hs,hg,hp,cs,cg',cp',pM,pR,aM,aR]
  exact budget


private def sourceSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 29536871295 3312 24555 108662 k r
private theorem sourceSizeChunk0 : (∑ k∈Finset.range 48,sourceSizeSlice (0+k))=9805710885794936 := by decide +kernel
private theorem sourceSizePrefix0 : (∑ k∈Finset.range 48,sourceSizeSlice k)=9805710885794936 :=
  by simpa only [Nat.zero_add] using sourceSizeChunk0
private theorem sourceSizeChunk48 : (∑ k∈Finset.range 48,sourceSizeSlice (48+k))=9776042279039096 := by decide +kernel
private theorem sourceSizePrefix48 : (∑ k∈Finset.range 96,sourceSizeSlice k)=19581753164834032 :=
  join sourceSizeSlice 48 48 9805710885794936 9776042279039096 sourceSizePrefix0 sourceSizeChunk48
private theorem sourceSizeChunk96 : (∑ k∈Finset.range 48,sourceSizeSlice (96+k))=9746367663709304 := by decide +kernel
private theorem sourceSizePrefix96 : (∑ k∈Finset.range 144,sourceSizeSlice k)=29328120828543336 :=
  join sourceSizeSlice 96 48 19581753164834032 9746367663709304 sourceSizePrefix48 sourceSizeChunk96
private theorem sourceSizeChunk144 : (∑ k∈Finset.range 48,sourceSizeSlice (144+k))=9716687039805560 := by decide +kernel
private theorem sourceSizePrefix144 : (∑ k∈Finset.range 192,sourceSizeSlice k)=39044807868348896 :=
  join sourceSizeSlice 144 48 29328120828543336 9716687039805560 sourceSizePrefix96 sourceSizeChunk144
private theorem sourceSizeChunk192 : (∑ k∈Finset.range 48,sourceSizeSlice (192+k))=9687000407327864 := by decide +kernel
private theorem sourceSizePrefix192 : (∑ k∈Finset.range 240,sourceSizeSlice k)=48731808275676760 :=
  join sourceSizeSlice 192 48 39044807868348896 9687000407327864 sourceSizePrefix144 sourceSizeChunk192
private theorem sourceSizeChunk240 : (∑ k∈Finset.range 48,sourceSizeSlice (240+k))=9657307766276216 := by decide +kernel
private theorem sourceSizePrefix240 : (∑ k∈Finset.range 288,sourceSizeSlice k)=58389116041952976 :=
  join sourceSizeSlice 240 48 48731808275676760 9657307766276216 sourceSizePrefix192 sourceSizeChunk240
private theorem sourceSizeChunk288 : (∑ k∈Finset.range 48,sourceSizeSlice (288+k))=9627609116650616 := by decide +kernel
private theorem sourceSizePrefix288 : (∑ k∈Finset.range 336,sourceSizeSlice k)=68016725158603592 :=
  join sourceSizeSlice 288 48 58389116041952976 9627609116650616 sourceSizePrefix240 sourceSizeChunk288
private theorem sourceSizeChunk336 : (∑ k∈Finset.range 48,sourceSizeSlice (336+k))=9597904458451064 := by decide +kernel
private theorem sourceSizePrefix336 : (∑ k∈Finset.range 384,sourceSizeSlice k)=77614629617054656 :=
  join sourceSizeSlice 336 48 68016725158603592 9597904458451064 sourceSizePrefix288 sourceSizeChunk336
private theorem sourceSizeChunk384 : (∑ k∈Finset.range 48,sourceSizeSlice (384+k))=9568193791677560 := by decide +kernel
private theorem sourceSizePrefix384 : (∑ k∈Finset.range 432,sourceSizeSlice k)=87182823408732216 :=
  join sourceSizeSlice 384 48 77614629617054656 9568193791677560 sourceSizePrefix336 sourceSizeChunk384
private theorem sourceSizeChunk432 : (∑ k∈Finset.range 48,sourceSizeSlice (432+k))=9538477116330104 := by decide +kernel
private theorem sourceSizePrefix432 : (∑ k∈Finset.range 480,sourceSizeSlice k)=96721300525062320 :=
  join sourceSizeSlice 432 48 87182823408732216 9538477116330104 sourceSizePrefix384 sourceSizeChunk432
private theorem sourceSizeChunk480 : (∑ k∈Finset.range 48,sourceSizeSlice (480+k))=9508754432408696 := by decide +kernel
private theorem sourceSizePrefix480 : (∑ k∈Finset.range 528,sourceSizeSlice k)=106230054957471016 :=
  join sourceSizeSlice 480 48 96721300525062320 9508754432408696 sourceSizePrefix432 sourceSizeChunk480
private theorem sourceSizeChunk528 : (∑ k∈Finset.range 48,sourceSizeSlice (528+k))=9479025739913336 := by decide +kernel
private theorem sourceSizePrefix528 : (∑ k∈Finset.range 576,sourceSizeSlice k)=115709080697384352 :=
  join sourceSizeSlice 528 48 106230054957471016 9479025739913336 sourceSizePrefix480 sourceSizeChunk528
private theorem sourceSizeChunk576 : (∑ k∈Finset.range 48,sourceSizeSlice (576+k))=9449291038844024 := by decide +kernel
private theorem sourceSizePrefix576 : (∑ k∈Finset.range 624,sourceSizeSlice k)=125158371736228376 :=
  join sourceSizeSlice 576 48 115709080697384352 9449291038844024 sourceSizePrefix528 sourceSizeChunk576
private theorem sourceSizeChunk624 : (∑ k∈Finset.range 48,sourceSizeSlice (624+k))=9419550329200760 := by decide +kernel
private theorem sourceSizePrefix624 : (∑ k∈Finset.range 672,sourceSizeSlice k)=134577922065429136 :=
  join sourceSizeSlice 624 48 125158371736228376 9419550329200760 sourceSizePrefix576 sourceSizeChunk624
private theorem sourceSizeChunk672 : (∑ k∈Finset.range 48,sourceSizeSlice (672+k))=9389803610983544 := by decide +kernel
private theorem sourceSizePrefix672 : (∑ k∈Finset.range 720,sourceSizeSlice k)=143967725676412680 :=
  join sourceSizeSlice 672 48 134577922065429136 9389803610983544 sourceSizePrefix624 sourceSizeChunk672
private theorem sourceSizeChunk720 : (∑ k∈Finset.range 48,sourceSizeSlice (720+k))=9360050884192376 := by decide +kernel
private theorem sourceSizePrefix720 : (∑ k∈Finset.range 768,sourceSizeSlice k)=153327776560605056 :=
  join sourceSizeSlice 720 48 143967725676412680 9360050884192376 sourceSizePrefix672 sourceSizeChunk720
private theorem sourceSizeChunk768 : (∑ k∈Finset.range 48,sourceSizeSlice (768+k))=9330292148827256 := by decide +kernel
private theorem sourceSizePrefix768 : (∑ k∈Finset.range 816,sourceSizeSlice k)=162658068709432312 :=
  join sourceSizeSlice 768 48 153327776560605056 9330292148827256 sourceSizePrefix720 sourceSizeChunk768
private theorem sourceSizeChunk816 : (∑ k∈Finset.range 48,sourceSizeSlice (816+k))=9300527404888184 := by decide +kernel
private theorem sourceSizePrefix816 : (∑ k∈Finset.range 864,sourceSizeSlice k)=171958596114320496 :=
  join sourceSizeSlice 816 48 162658068709432312 9300527404888184 sourceSizePrefix768 sourceSizeChunk816
private theorem sourceSizeChunk864 : (∑ k∈Finset.range 48,sourceSizeSlice (864+k))=9270756652375160 := by decide +kernel
private theorem sourceSizePrefix864 : (∑ k∈Finset.range 912,sourceSizeSlice k)=181229352766695656 :=
  join sourceSizeSlice 864 48 171958596114320496 9270756652375160 sourceSizePrefix816 sourceSizeChunk864
private theorem sourceSizeChunk912 : (∑ k∈Finset.range 48,sourceSizeSlice (912+k))=9240979891288184 := by decide +kernel
private theorem sourceSizePrefix912 : (∑ k∈Finset.range 960,sourceSizeSlice k)=190470332657983840 :=
  join sourceSizeSlice 912 48 181229352766695656 9240979891288184 sourceSizePrefix864 sourceSizeChunk912
private theorem sourceSizeChunk960 : (∑ k∈Finset.range 48,sourceSizeSlice (960+k))=9211197121627256 := by decide +kernel
private theorem sourceSizePrefix960 : (∑ k∈Finset.range 1008,sourceSizeSlice k)=199681529779611096 :=
  join sourceSizeSlice 960 48 190470332657983840 9211197121627256 sourceSizePrefix912 sourceSizeChunk960
private theorem sourceSizeChunk1008 : (∑ k∈Finset.range 48,sourceSizeSlice (1008+k))=9181408343392376 := by decide +kernel
private theorem sourceSizePrefix1008 : (∑ k∈Finset.range 1056,sourceSizeSlice k)=208862938123003472 :=
  join sourceSizeSlice 1008 48 199681529779611096 9181408343392376 sourceSizePrefix960 sourceSizeChunk1008
private theorem sourceSizeChunk1056 : (∑ k∈Finset.range 48,sourceSizeSlice (1056+k))=9151613556583544 := by decide +kernel
private theorem sourceSizePrefix1056 : (∑ k∈Finset.range 1104,sourceSizeSlice k)=218014551679587016 :=
  join sourceSizeSlice 1056 48 208862938123003472 9151613556583544 sourceSizePrefix1008 sourceSizeChunk1056
private theorem sourceSizeChunk1104 : (∑ k∈Finset.range 48,sourceSizeSlice (1104+k))=9121812761200760 := by decide +kernel
private theorem sourceSizePrefix1104 : (∑ k∈Finset.range 1152,sourceSizeSlice k)=227136364440787776 :=
  join sourceSizeSlice 1104 48 218014551679587016 9121812761200760 sourceSizePrefix1056 sourceSizeChunk1104
private theorem sourceSizeChunk1152 : (∑ k∈Finset.range 48,sourceSizeSlice (1152+k))=9092005957244024 := by decide +kernel
private theorem sourceSizePrefix1152 : (∑ k∈Finset.range 1200,sourceSizeSlice k)=236228370398031800 :=
  join sourceSizeSlice 1152 48 227136364440787776 9092005957244024 sourceSizePrefix1104 sourceSizeChunk1152
private theorem sourceSizeChunk1200 : (∑ k∈Finset.range 48,sourceSizeSlice (1200+k))=9062193144713336 := by decide +kernel
private theorem sourceSizePrefix1200 : (∑ k∈Finset.range 1248,sourceSizeSlice k)=245290563542745136 :=
  join sourceSizeSlice 1200 48 236228370398031800 9062193144713336 sourceSizePrefix1152 sourceSizeChunk1200
private theorem sourceSizeChunk1248 : (∑ k∈Finset.range 48,sourceSizeSlice (1248+k))=9032374323608696 := by decide +kernel
private theorem sourceSizePrefix1248 : (∑ k∈Finset.range 1296,sourceSizeSlice k)=254322937866353832 :=
  join sourceSizeSlice 1248 48 245290563542745136 9032374323608696 sourceSizePrefix1200 sourceSizeChunk1248
private theorem sourceSizeChunk1296 : (∑ k∈Finset.range 48,sourceSizeSlice (1296+k))=9002549493930104 := by decide +kernel
private theorem sourceSizePrefix1296 : (∑ k∈Finset.range 1344,sourceSizeSlice k)=263325487360283936 :=
  join sourceSizeSlice 1296 48 254322937866353832 9002549493930104 sourceSizePrefix1248 sourceSizeChunk1296
private theorem sourceSizeChunk1344 : (∑ k∈Finset.range 48,sourceSizeSlice (1344+k))=8972718655677560 := by decide +kernel
private theorem sourceSizePrefix1344 : (∑ k∈Finset.range 1392,sourceSizeSlice k)=272298206015961496 :=
  join sourceSizeSlice 1344 48 263325487360283936 8972718655677560 sourceSizePrefix1296 sourceSizeChunk1344
private theorem sourceSizeChunk1392 : (∑ k∈Finset.range 48,sourceSizeSlice (1392+k))=8942881808851064 := by decide +kernel
private theorem sourceSizePrefix1392 : (∑ k∈Finset.range 1440,sourceSizeSlice k)=281241087824812560 :=
  join sourceSizeSlice 1392 48 272298206015961496 8942881808851064 sourceSizePrefix1344 sourceSizeChunk1392
private theorem sourceSizeChunk1440 : (∑ k∈Finset.range 48,sourceSizeSlice (1440+k))=8913038953450616 := by decide +kernel
private theorem sourceSizePrefix1440 : (∑ k∈Finset.range 1488,sourceSizeSlice k)=290154126778263176 :=
  join sourceSizeSlice 1440 48 281241087824812560 8913038953450616 sourceSizePrefix1392 sourceSizeChunk1440
private theorem sourceSizeChunk1488 : (∑ k∈Finset.range 48,sourceSizeSlice (1488+k))=8883190089476216 := by decide +kernel
private theorem sourceSizePrefix1488 : (∑ k∈Finset.range 1536,sourceSizeSlice k)=299037316867739392 :=
  join sourceSizeSlice 1488 48 290154126778263176 8883190089476216 sourceSizePrefix1440 sourceSizeChunk1488
private theorem sourceSizeChunk1536 : (∑ k∈Finset.range 48,sourceSizeSlice (1536+k))=8853335216927864 := by decide +kernel
private theorem sourceSizePrefix1536 : (∑ k∈Finset.range 1584,sourceSizeSlice k)=307890652084667256 :=
  join sourceSizeSlice 1536 48 299037316867739392 8853335216927864 sourceSizePrefix1488 sourceSizeChunk1536
private theorem sourceSizeChunk1584 : (∑ k∈Finset.range 48,sourceSizeSlice (1584+k))=8823474335805560 := by decide +kernel
private theorem sourceSizePrefix1584 : (∑ k∈Finset.range 1632,sourceSizeSlice k)=316714126420472816 :=
  join sourceSizeSlice 1584 48 307890652084667256 8823474335805560 sourceSizePrefix1536 sourceSizeChunk1584
private theorem sourceSizeChunk1632 : (∑ k∈Finset.range 48,sourceSizeSlice (1632+k))=8793607446109304 := by decide +kernel
private theorem sourceSizePrefix1632 : (∑ k∈Finset.range 1680,sourceSizeSlice k)=325507733866582120 :=
  join sourceSizeSlice 1632 48 316714126420472816 8793607446109304 sourceSizePrefix1584 sourceSizeChunk1632
private theorem sourceSizeChunk1680 : (∑ k∈Finset.range 48,sourceSizeSlice (1680+k))=8763734547839096 := by decide +kernel
private theorem sourceSizePrefix1680 : (∑ k∈Finset.range 1728,sourceSizeSlice k)=334271468414421216 :=
  join sourceSizeSlice 1680 48 325507733866582120 8763734547839096 sourceSizePrefix1632 sourceSizeChunk1680
private theorem sourceSizeChunk1728 : (∑ k∈Finset.range 48,sourceSizeSlice (1728+k))=8733855640994936 := by decide +kernel
private theorem sourceSizePrefix1728 : (∑ k∈Finset.range 1776,sourceSizeSlice k)=343005324055416152 :=
  join sourceSizeSlice 1728 48 334271468414421216 8733855640994936 sourceSizePrefix1680 sourceSizeChunk1728
private theorem sourceSizeChunk1776 : (∑ k∈Finset.range 48,sourceSizeSlice (1776+k))=8703970725576824 := by decide +kernel
private theorem sourceSizePrefix1776 : (∑ k∈Finset.range 1824,sourceSizeSlice k)=351709294780992976 :=
  join sourceSizeSlice 1776 48 343005324055416152 8703970725576824 sourceSizePrefix1728 sourceSizeChunk1776
private theorem sourceSizeChunk1824 : (∑ k∈Finset.range 48,sourceSizeSlice (1824+k))=8674079801584760 := by decide +kernel
private theorem sourceSizePrefix1824 : (∑ k∈Finset.range 1872,sourceSizeSlice k)=360383374582577736 :=
  join sourceSizeSlice 1824 48 351709294780992976 8674079801584760 sourceSizePrefix1776 sourceSizeChunk1824
private theorem sourceSizeChunk1872 : (∑ k∈Finset.range 48,sourceSizeSlice (1872+k))=8644182869018744 := by decide +kernel
private theorem sourceSizePrefix1872 : (∑ k∈Finset.range 1920,sourceSizeSlice k)=369027557451596480 :=
  join sourceSizeSlice 1872 48 360383374582577736 8644182869018744 sourceSizePrefix1824 sourceSizeChunk1872
private theorem sourceSizeChunk1920 : (∑ k∈Finset.range 48,sourceSizeSlice (1920+k))=8614279927878776 := by decide +kernel
private theorem sourceSizePrefix1920 : (∑ k∈Finset.range 1968,sourceSizeSlice k)=377641837379475256 :=
  join sourceSizeSlice 1920 48 369027557451596480 8614279927878776 sourceSizePrefix1872 sourceSizeChunk1920
private theorem sourceSizeChunk1968 : (∑ k∈Finset.range 48,sourceSizeSlice (1968+k))=8584370978164856 := by decide +kernel
private theorem sourceSizePrefix1968 : (∑ k∈Finset.range 2016,sourceSizeSlice k)=386226208357640112 :=
  join sourceSizeSlice 1968 48 377641837379475256 8584370978164856 sourceSizePrefix1920 sourceSizeChunk1968
private theorem sourceSizeChunk2016 : (∑ k∈Finset.range 48,sourceSizeSlice (2016+k))=8554456019876984 := by decide +kernel
private theorem sourceSizePrefix2016 : (∑ k∈Finset.range 2064,sourceSizeSlice k)=394780664377517096 :=
  join sourceSizeSlice 2016 48 386226208357640112 8554456019876984 sourceSizePrefix1968 sourceSizeChunk2016
private theorem sourceSizeChunk2064 : (∑ k∈Finset.range 48,sourceSizeSlice (2064+k))=8524535053015160 := by decide +kernel
private theorem sourceSizePrefix2064 : (∑ k∈Finset.range 2112,sourceSizeSlice k)=403305199430532256 :=
  join sourceSizeSlice 2064 48 394780664377517096 8524535053015160 sourceSizePrefix2016 sourceSizeChunk2064
private theorem sourceSizeChunk2112 : (∑ k∈Finset.range 48,sourceSizeSlice (2112+k))=8494608077579384 := by decide +kernel
private theorem sourceSizePrefix2112 : (∑ k∈Finset.range 2160,sourceSizeSlice k)=411799807508111640 :=
  join sourceSizeSlice 2112 48 403305199430532256 8494608077579384 sourceSizePrefix2064 sourceSizeChunk2112
private theorem sourceSizeChunk2160 : (∑ k∈Finset.range 48,sourceSizeSlice (2160+k))=8464675093569656 := by decide +kernel
private theorem sourceSizePrefix2160 : (∑ k∈Finset.range 2208,sourceSizeSlice k)=420264482601681296 :=
  join sourceSizeSlice 2160 48 411799807508111640 8464675093569656 sourceSizePrefix2112 sourceSizeChunk2160
private theorem sourceSizeChunk2208 : (∑ k∈Finset.range 48,sourceSizeSlice (2208+k))=8434736100985976 := by decide +kernel
private theorem sourceSizePrefix2208 : (∑ k∈Finset.range 2256,sourceSizeSlice k)=428699218702667272 :=
  join sourceSizeSlice 2208 48 420264482601681296 8434736100985976 sourceSizePrefix2160 sourceSizeChunk2208
private theorem sourceSizeChunk2256 : (∑ k∈Finset.range 48,sourceSizeSlice (2256+k))=8404791099828344 := by decide +kernel
private theorem sourceSizePrefix2256 : (∑ k∈Finset.range 2304,sourceSizeSlice k)=437104009802495616 :=
  join sourceSizeSlice 2256 48 428699218702667272 8404791099828344 sourceSizePrefix2208 sourceSizeChunk2256
private theorem sourceSizeChunk2304 : (∑ k∈Finset.range 48,sourceSizeSlice (2304+k))=8374840090096760 := by decide +kernel
private theorem sourceSizePrefix2304 : (∑ k∈Finset.range 2352,sourceSizeSlice k)=445478849892592376 :=
  join sourceSizeSlice 2304 48 437104009802495616 8374840090096760 sourceSizePrefix2256 sourceSizeChunk2304
private theorem sourceSizeChunk2352 : (∑ k∈Finset.range 48,sourceSizeSlice (2352+k))=8344883071791224 := by decide +kernel
private theorem sourceSizePrefix2352 : (∑ k∈Finset.range 2400,sourceSizeSlice k)=453823732964383600 :=
  join sourceSizeSlice 2352 48 445478849892592376 8344883071791224 sourceSizePrefix2304 sourceSizeChunk2352
private theorem sourceSizeChunk2400 : (∑ k∈Finset.range 48,sourceSizeSlice (2400+k))=8314920044911736 := by decide +kernel
private theorem sourceSizePrefix2400 : (∑ k∈Finset.range 2448,sourceSizeSlice k)=462138653009295336 :=
  join sourceSizeSlice 2400 48 453823732964383600 8314920044911736 sourceSizePrefix2352 sourceSizeChunk2400
private theorem sourceSizeChunk2448 : (∑ k∈Finset.range 48,sourceSizeSlice (2448+k))=8284951009458296 := by decide +kernel
private theorem sourceSizePrefix2448 : (∑ k∈Finset.range 2496,sourceSizeSlice k)=470423604018753632 :=
  join sourceSizeSlice 2448 48 462138653009295336 8284951009458296 sourceSizePrefix2400 sourceSizeChunk2448
private theorem sourceSizeChunk2496 : (∑ k∈Finset.range 48,sourceSizeSlice (2496+k))=8254975965430904 := by decide +kernel
private theorem sourceSizePrefix2496 : (∑ k∈Finset.range 2544,sourceSizeSlice k)=478678579984184536 :=
  join sourceSizeSlice 2496 48 470423604018753632 8254975965430904 sourceSizePrefix2448 sourceSizeChunk2496
private theorem sourceSizeChunk2544 : (∑ k∈Finset.range 48,sourceSizeSlice (2544+k))=8224994912829560 := by decide +kernel
private theorem sourceSizePrefix2544 : (∑ k∈Finset.range 2592,sourceSizeSlice k)=486903574897014096 :=
  join sourceSizeSlice 2544 48 478678579984184536 8224994912829560 sourceSizePrefix2496 sourceSizeChunk2544
private theorem sourceSizeChunk2592 : (∑ k∈Finset.range 48,sourceSizeSlice (2592+k))=8195007851654264 := by decide +kernel
private theorem sourceSizePrefix2592 : (∑ k∈Finset.range 2640,sourceSizeSlice k)=495098582748668360 :=
  join sourceSizeSlice 2592 48 486903574897014096 8195007851654264 sourceSizePrefix2544 sourceSizeChunk2592
private theorem sourceSizeChunk2640 : (∑ k∈Finset.range 48,sourceSizeSlice (2640+k))=8165014781905016 := by decide +kernel
private theorem sourceSizePrefix2640 : (∑ k∈Finset.range 2688,sourceSizeSlice k)=503263597530573376 :=
  join sourceSizeSlice 2640 48 495098582748668360 8165014781905016 sourceSizePrefix2592 sourceSizeChunk2640
private theorem sourceSizeChunk2688 : (∑ k∈Finset.range 48,sourceSizeSlice (2688+k))=8135015703581816 := by decide +kernel
private theorem sourceSizePrefix2688 : (∑ k∈Finset.range 2736,sourceSizeSlice k)=511398613234155192 :=
  join sourceSizeSlice 2688 48 503263597530573376 8135015703581816 sourceSizePrefix2640 sourceSizeChunk2688
private theorem sourceSizeChunk2736 : (∑ k∈Finset.range 48,sourceSizeSlice (2736+k))=8105010616684664 := by decide +kernel
private theorem sourceSizePrefix2736 : (∑ k∈Finset.range 2784,sourceSizeSlice k)=519503623850839856 :=
  join sourceSizeSlice 2736 48 511398613234155192 8105010616684664 sourceSizePrefix2688 sourceSizeChunk2736
private theorem sourceSizeChunk2784 : (∑ k∈Finset.range 48,sourceSizeSlice (2784+k))=8074999521213560 := by decide +kernel
private theorem sourceSizePrefix2784 : (∑ k∈Finset.range 2832,sourceSizeSlice k)=527578623372053416 :=
  join sourceSizeSlice 2784 48 519503623850839856 8074999521213560 sourceSizePrefix2736 sourceSizeChunk2784
private theorem sourceSizeChunk2832 : (∑ k∈Finset.range 48,sourceSizeSlice (2832+k))=8044982417168504 := by decide +kernel
private theorem sourceSizePrefix2832 : (∑ k∈Finset.range 2880,sourceSizeSlice k)=535623605789221920 :=
  join sourceSizeSlice 2832 48 527578623372053416 8044982417168504 sourceSizePrefix2784 sourceSizeChunk2832
private theorem sourceSizeChunk2880 : (∑ k∈Finset.range 48,sourceSizeSlice (2880+k))=8014959304549496 := by decide +kernel
private theorem sourceSizePrefix2880 : (∑ k∈Finset.range 2928,sourceSizeSlice k)=543638565093771416 :=
  join sourceSizeSlice 2880 48 535623605789221920 8014959304549496 sourceSizePrefix2832 sourceSizeChunk2880
private theorem sourceSizeChunk2928 : (∑ k∈Finset.range 48,sourceSizeSlice (2928+k))=7984930183356536 := by decide +kernel
private theorem sourceSizePrefix2928 : (∑ k∈Finset.range 2976,sourceSizeSlice k)=551623495277127952 :=
  join sourceSizeSlice 2928 48 543638565093771416 7984930183356536 sourceSizePrefix2880 sourceSizeChunk2928
private theorem sourceSizeChunk2976 : (∑ k∈Finset.range 48,sourceSizeSlice (2976+k))=7954895053589624 := by decide +kernel
private theorem sourceSizePrefix2976 : (∑ k∈Finset.range 3024,sourceSizeSlice k)=559578390330717576 :=
  join sourceSizeSlice 2976 48 551623495277127952 7954895053589624 sourceSizePrefix2928 sourceSizeChunk2976
private theorem sourceSizeChunk3024 : (∑ k∈Finset.range 48,sourceSizeSlice (3024+k))=7924853915248760 := by decide +kernel
private theorem sourceSizePrefix3024 : (∑ k∈Finset.range 3072,sourceSizeSlice k)=567503244245966336 :=
  join sourceSizeSlice 3024 48 559578390330717576 7924853915248760 sourceSizePrefix2976 sourceSizeChunk3024
private theorem sourceSizeChunk3072 : (∑ k∈Finset.range 48,sourceSizeSlice (3072+k))=7894806768333944 := by decide +kernel
private theorem sourceSizePrefix3072 : (∑ k∈Finset.range 3120,sourceSizeSlice k)=575398051014300280 :=
  join sourceSizeSlice 3072 48 567503244245966336 7894806768333944 sourceSizePrefix3024 sourceSizeChunk3072
private theorem sourceSizeChunk3120 : (∑ k∈Finset.range 48,sourceSizeSlice (3120+k))=7864753612845176 := by decide +kernel
private theorem sourceSizePrefix3120 : (∑ k∈Finset.range 3168,sourceSizeSlice k)=583262804627145456 :=
  join sourceSizeSlice 3120 48 575398051014300280 7864753612845176 sourceSizePrefix3072 sourceSizeChunk3120
private theorem sourceSizeChunk3168 : (∑ k∈Finset.range 48,sourceSizeSlice (3168+k))=7834694448782456 := by decide +kernel
private theorem sourceSizePrefix3168 : (∑ k∈Finset.range 3216,sourceSizeSlice k)=591097499075927912 :=
  join sourceSizeSlice 3168 48 583262804627145456 7834694448782456 sourceSizePrefix3120 sourceSizeChunk3168
private theorem sourceSizeChunk3216 : (∑ k∈Finset.range 48,sourceSizeSlice (3216+k))=7804629276145784 := by decide +kernel
private theorem sourceSizePrefix3216 : (∑ k∈Finset.range 3264,sourceSizeSlice k)=598902128352073696 :=
  join sourceSizeSlice 3216 48 591097499075927912 7804629276145784 sourceSizePrefix3168 sourceSizeChunk3216
private theorem sourceSizeChunk3264 : (∑ k∈Finset.range 48,sourceSizeSlice (3264+k))=7774563269910953 := by decide +kernel
private theorem sourceSizePrefix3264 : (∑ k∈Finset.range 3312,sourceSizeSlice k)=606676691621984649 :=
  join sourceSizeSlice 3264 48 598902128352073696 7774563269910953 sourceSizePrefix3216 sourceSizeChunk3264
private theorem sourceSizeChunk3312 : (∑ k∈Finset.range 1,sourceSizeSlice (3312+k))=80828544379072 := by decide +kernel
private theorem sourceSizePrefix3312 : (∑ k∈Finset.range 3313,sourceSizeSlice k)=606757520166363721 :=
  join sourceSizeSlice 3312 1 606676691621984649 80828544379072 sourceSizePrefix3264 sourceSizeChunk3312
private theorem sourceSize : shearCount 1048575 29536871295 3312 24555 108662=606757520166363721 :=
  (fastShearCount_eq 1048575 29536871295 3312 24555 108662 (by decide)).trans (show fastShearCount 1048575 29536871295 3312 24555 108662=606757520166363721 from sourceSizePrefix3312)

private def sourceGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 29536871295 3312 24555 108662 k r 1 0
private theorem sourceGradeChunk0 : (∑ k∈Finset.range 48,sourceGradeSlice (0+k))=89567004171528059176 := by decide +kernel
private theorem sourceGradePrefix0 : (∑ k∈Finset.range 48,sourceGradeSlice k)=89567004171528059176 :=
  by simpa only [Nat.zero_add] using sourceGradeChunk0
private theorem sourceGradeChunk48 : (∑ k∈Finset.range 48,sourceGradeSlice (48+k))=89671227040153140136 := by decide +kernel
private theorem sourceGradePrefix48 : (∑ k∈Finset.range 96,sourceGradeSlice k)=179238231211681199312 :=
  join sourceGradeSlice 48 48 89567004171528059176 89671227040153140136 sourceGradePrefix0 sourceGradeChunk48
private theorem sourceGradeChunk96 : (∑ k∈Finset.range 48,sourceGradeSlice (96+k))=89772453893584719400 := by decide +kernel
private theorem sourceGradePrefix96 : (∑ k∈Finset.range 144,sourceGradeSlice k)=269010685105265918712 :=
  join sourceGradeSlice 96 48 179238231211681199312 89772453893584719400 sourceGradePrefix48 sourceGradeChunk96
private theorem sourceGradeChunk144 : (∑ k∈Finset.range 48,sourceGradeSlice (144+k))=89870684154999697576 := by decide +kernel
private theorem sourceGradePrefix144 : (∑ k∈Finset.range 192,sourceGradeSlice k)=358881369260265616288 :=
  join sourceGradeSlice 144 48 269010685105265918712 89870684154999697576 sourceGradePrefix96 sourceGradeChunk144
private theorem sourceGradeChunk192 : (∑ k∈Finset.range 48,sourceGradeSlice (192+k))=89965917247574975272 := by decide +kernel
private theorem sourceGradePrefix192 : (∑ k∈Finset.range 240,sourceGradeSlice k)=448847286507840591560 :=
  join sourceGradeSlice 192 48 358881369260265616288 89965917247574975272 sourceGradePrefix144 sourceGradeChunk192
private theorem sourceGradeChunk240 : (∑ k∈Finset.range 48,sourceGradeSlice (240+k))=90058152594487453096 := by decide +kernel
private theorem sourceGradePrefix240 : (∑ k∈Finset.range 288,sourceGradeSlice k)=538905439102328044656 :=
  join sourceGradeSlice 240 48 448847286507840591560 90058152594487453096 sourceGradePrefix192 sourceGradeChunk240
private theorem sourceGradeChunk288 : (∑ k∈Finset.range 48,sourceGradeSlice (288+k))=90147389618914031656 := by decide +kernel
private theorem sourceGradePrefix288 : (∑ k∈Finset.range 336,sourceGradeSlice k)=629052828721242076312 :=
  join sourceGradeSlice 288 48 538905439102328044656 90147389618914031656 sourceGradePrefix240 sourceGradeChunk288
private theorem sourceGradeChunk336 : (∑ k∈Finset.range 48,sourceGradeSlice (336+k))=90233627744031611560 := by decide +kernel
private theorem sourceGradePrefix336 : (∑ k∈Finset.range 384,sourceGradeSlice k)=719286456465273687872 :=
  join sourceGradeSlice 336 48 629052828721242076312 90233627744031611560 sourceGradePrefix288 sourceGradeChunk336
private theorem sourceGradeChunk384 : (∑ k∈Finset.range 48,sourceGradeSlice (384+k))=90316866393017093416 := by decide +kernel
private theorem sourceGradePrefix384 : (∑ k∈Finset.range 432,sourceGradeSlice k)=809603322858290781288 :=
  join sourceGradeSlice 384 48 719286456465273687872 90316866393017093416 sourceGradePrefix336 sourceGradeChunk384
private theorem sourceGradeChunk432 : (∑ k∈Finset.range 48,sourceGradeSlice (432+k))=90397104989047377832 := by decide +kernel
private theorem sourceGradePrefix432 : (∑ k∈Finset.range 480,sourceGradeSlice k)=900000427847338159120 :=
  join sourceGradeSlice 432 48 809603322858290781288 90397104989047377832 sourceGradePrefix384 sourceGradeChunk432
private theorem sourceGradeChunk480 : (∑ k∈Finset.range 48,sourceGradeSlice (480+k))=90474342955299365416 := by decide +kernel
private theorem sourceGradePrefix480 : (∑ k∈Finset.range 528,sourceGradeSlice k)=990474770802637524536 :=
  join sourceGradeSlice 480 48 900000427847338159120 90474342955299365416 sourceGradePrefix432 sourceGradeChunk480
private theorem sourceGradeChunk528 : (∑ k∈Finset.range 48,sourceGradeSlice (528+k))=90548579714949956776 := by decide +kernel
private theorem sourceGradePrefix528 : (∑ k∈Finset.range 576,sourceGradeSlice k)=1081023350517587481312 :=
  join sourceGradeSlice 528 48 990474770802637524536 90548579714949956776 sourceGradePrefix480 sourceGradeChunk528
private theorem sourceGradeChunk576 : (∑ k∈Finset.range 48,sourceGradeSlice (576+k))=90619814691176052520 := by decide +kernel
private theorem sourceGradePrefix576 : (∑ k∈Finset.range 624,sourceGradeSlice k)=1171643165208763533832 :=
  join sourceGradeSlice 576 48 1081023350517587481312 90619814691176052520 sourceGradePrefix528 sourceGradeChunk576
private theorem sourceGradeChunk624 : (∑ k∈Finset.range 48,sourceGradeSlice (624+k))=90688047307154553256 := by decide +kernel
private theorem sourceGradePrefix624 : (∑ k∈Finset.range 672,sourceGradeSlice k)=1262331212515918087088 :=
  join sourceGradeSlice 624 48 1171643165208763533832 90688047307154553256 sourceGradePrefix576 sourceGradeChunk624
private theorem sourceGradeChunk672 : (∑ k∈Finset.range 48,sourceGradeSlice (672+k))=90753276986062359592 := by decide +kernel
private theorem sourceGradePrefix672 : (∑ k∈Finset.range 720,sourceGradeSlice k)=1353084489501980446680 :=
  join sourceGradeSlice 672 48 1262331212515918087088 90753276986062359592 sourceGradePrefix624 sourceGradeChunk672
private theorem sourceGradeChunk720 : (∑ k∈Finset.range 48,sourceGradeSlice (720+k))=90815503151076372136 := by decide +kernel
private theorem sourceGradePrefix720 : (∑ k∈Finset.range 768,sourceGradeSlice k)=1443899992653056818816 :=
  join sourceGradeSlice 720 48 1353084489501980446680 90815503151076372136 sourceGradePrefix672 sourceGradeChunk720
private theorem sourceGradeChunk768 : (∑ k∈Finset.range 48,sourceGradeSlice (768+k))=90874725225373491496 := by decide +kernel
private theorem sourceGradePrefix768 : (∑ k∈Finset.range 816,sourceGradeSlice k)=1534774717878430310312 :=
  join sourceGradeSlice 768 48 1443899992653056818816 90874725225373491496 sourceGradePrefix720 sourceGradeChunk768
private theorem sourceGradeChunk816 : (∑ k∈Finset.range 48,sourceGradeSlice (816+k))=90930942632130618280 := by decide +kernel
private theorem sourceGradePrefix816 : (∑ k∈Finset.range 864,sourceGradeSlice k)=1625705660510560928592 :=
  join sourceGradeSlice 816 48 1534774717878430310312 90930942632130618280 sourceGradePrefix768 sourceGradeChunk816
private theorem sourceGradeChunk864 : (∑ k∈Finset.range 48,sourceGradeSlice (864+k))=90984154794524653096 := by decide +kernel
private theorem sourceGradePrefix864 : (∑ k∈Finset.range 912,sourceGradeSlice k)=1716689815305085581688 :=
  join sourceGradeSlice 864 48 1625705660510560928592 90984154794524653096 sourceGradePrefix816 sourceGradeChunk864
private theorem sourceGradeChunk912 : (∑ k∈Finset.range 48,sourceGradeSlice (912+k))=91034361135732496552 := by decide +kernel
private theorem sourceGradePrefix912 : (∑ k∈Finset.range 960,sourceGradeSlice k)=1807724176440818078240 :=
  join sourceGradeSlice 912 48 1716689815305085581688 91034361135732496552 sourceGradePrefix864 sourceGradeChunk912
private theorem sourceGradeChunk960 : (∑ k∈Finset.range 48,sourceGradeSlice (960+k))=91081561078931049256 := by decide +kernel
private theorem sourceGradePrefix960 : (∑ k∈Finset.range 1008,sourceGradeSlice k)=1898805737519749127496 :=
  join sourceGradeSlice 960 48 1807724176440818078240 91081561078931049256 sourceGradePrefix912 sourceGradeChunk960
private theorem sourceGradeChunk1008 : (∑ k∈Finset.range 48,sourceGradeSlice (1008+k))=91125754047297211816 := by decide +kernel
private theorem sourceGradePrefix1008 : (∑ k∈Finset.range 1056,sourceGradeSlice k)=1989931491567046339312 :=
  join sourceGradeSlice 1008 48 1898805737519749127496 91125754047297211816 sourceGradePrefix960 sourceGradeChunk1008
private theorem sourceGradeChunk1056 : (∑ k∈Finset.range 48,sourceGradeSlice (1056+k))=91166939464007884840 := by decide +kernel
private theorem sourceGradePrefix1056 : (∑ k∈Finset.range 1104,sourceGradeSlice k)=2081098431031054224152 :=
  join sourceGradeSlice 1056 48 1989931491567046339312 91166939464007884840 sourceGradePrefix1008 sourceGradeChunk1056
private theorem sourceGradeChunk1104 : (∑ k∈Finset.range 48,sourceGradeSlice (1104+k))=91205116752239968936 := by decide +kernel
private theorem sourceGradePrefix1104 : (∑ k∈Finset.range 1152,sourceGradeSlice k)=2172303547783294193088 :=
  join sourceGradeSlice 1104 48 2081098431031054224152 91205116752239968936 sourceGradePrefix1056 sourceGradeChunk1104
private theorem sourceGradeChunk1152 : (∑ k∈Finset.range 48,sourceGradeSlice (1152+k))=91240285335170364712 := by decide +kernel
private theorem sourceGradePrefix1152 : (∑ k∈Finset.range 1200,sourceGradeSlice k)=2263543833118464557800 :=
  join sourceGradeSlice 1152 48 2172303547783294193088 91240285335170364712 sourceGradePrefix1104 sourceGradeChunk1152
private theorem sourceGradeChunk1200 : (∑ k∈Finset.range 48,sourceGradeSlice (1200+k))=91272444635975972776 := by decide +kernel
private theorem sourceGradePrefix1200 : (∑ k∈Finset.range 1248,sourceGradeSlice k)=2354816277754440530576 :=
  join sourceGradeSlice 1200 48 2263543833118464557800 91272444635975972776 sourceGradePrefix1152 sourceGradeChunk1200
private theorem sourceGradeChunk1248 : (∑ k∈Finset.range 48,sourceGradeSlice (1248+k))=91301594077833693736 := by decide +kernel
private theorem sourceGradePrefix1248 : (∑ k∈Finset.range 1296,sourceGradeSlice k)=2446117871832274224312 :=
  join sourceGradeSlice 1248 48 2354816277754440530576 91301594077833693736 sourceGradePrefix1200 sourceGradeChunk1248
private theorem sourceGradeChunk1296 : (∑ k∈Finset.range 48,sourceGradeSlice (1296+k))=91327733083920428200 := by decide +kernel
private theorem sourceGradePrefix1296 : (∑ k∈Finset.range 1344,sourceGradeSlice k)=2537445604916194652512 :=
  join sourceGradeSlice 1296 48 2446117871832274224312 91327733083920428200 sourceGradePrefix1248 sourceGradeChunk1296
private theorem sourceGradeChunk1344 : (∑ k∈Finset.range 48,sourceGradeSlice (1344+k))=91350861077413076776 := by decide +kernel
private theorem sourceGradePrefix1344 : (∑ k∈Finset.range 1392,sourceGradeSlice k)=2628796465993607729288 :=
  join sourceGradeSlice 1344 48 2537445604916194652512 91350861077413076776 sourceGradePrefix1296 sourceGradeChunk1344
private theorem sourceGradeChunk1392 : (∑ k∈Finset.range 48,sourceGradeSlice (1392+k))=91370977481488540072 := by decide +kernel
private theorem sourceGradePrefix1392 : (∑ k∈Finset.range 1440,sourceGradeSlice k)=2720167443475096269360 :=
  join sourceGradeSlice 1392 48 2628796465993607729288 91370977481488540072 sourceGradePrefix1344 sourceGradeChunk1392
private theorem sourceGradeChunk1440 : (∑ k∈Finset.range 48,sourceGradeSlice (1440+k))=91388081719323718696 := by decide +kernel
private theorem sourceGradePrefix1440 : (∑ k∈Finset.range 1488,sourceGradeSlice k)=2811555525194419988056 :=
  join sourceGradeSlice 1440 48 2720167443475096269360 91388081719323718696 sourceGradePrefix1392 sourceGradeChunk1440
private theorem sourceGradeChunk1488 : (∑ k∈Finset.range 48,sourceGradeSlice (1488+k))=91402173214095513256 := by decide +kernel
private theorem sourceGradePrefix1488 : (∑ k∈Finset.range 1536,sourceGradeSlice k)=2902957698408515501312 :=
  join sourceGradeSlice 1488 48 2811555525194419988056 91402173214095513256 sourceGradePrefix1440 sourceGradeChunk1488
private theorem sourceGradeChunk1536 : (∑ k∈Finset.range 48,sourceGradeSlice (1536+k))=91413251388980824360 := by decide +kernel
private theorem sourceGradePrefix1536 : (∑ k∈Finset.range 1584,sourceGradeSlice k)=2994370949797496325672 :=
  join sourceGradeSlice 1536 48 2902957698408515501312 91413251388980824360 sourceGradePrefix1488 sourceGradeChunk1536
private theorem sourceGradeChunk1584 : (∑ k∈Finset.range 48,sourceGradeSlice (1584+k))=91421315667156552616 := by decide +kernel
private theorem sourceGradePrefix1584 : (∑ k∈Finset.range 1632,sourceGradeSlice k)=3085792265464652878288 :=
  join sourceGradeSlice 1584 48 2994370949797496325672 91421315667156552616 sourceGradePrefix1536 sourceGradeChunk1584
private theorem sourceGradeChunk1632 : (∑ k∈Finset.range 48,sourceGradeSlice (1632+k))=91426365471799598632 := by decide +kernel
private theorem sourceGradePrefix1632 : (∑ k∈Finset.range 1680,sourceGradeSlice k)=3177218630936452476920 :=
  join sourceGradeSlice 1632 48 3085792265464652878288 91426365471799598632 sourceGradePrefix1584 sourceGradeChunk1632
private theorem sourceGradeChunk1680 : (∑ k∈Finset.range 48,sourceGradeSlice (1680+k))=91428400226086863016 := by decide +kernel
private theorem sourceGradePrefix1680 : (∑ k∈Finset.range 1728,sourceGradeSlice k)=3268647031162539339936 :=
  join sourceGradeSlice 1680 48 3177218630936452476920 91428400226086863016 sourceGradePrefix1632 sourceGradeChunk1680
private theorem sourceGradeChunk1728 : (∑ k∈Finset.range 48,sourceGradeSlice (1728+k))=91427419353195246376 := by decide +kernel
private theorem sourceGradePrefix1728 : (∑ k∈Finset.range 1776,sourceGradeSlice k)=3360074450515734586312 :=
  join sourceGradeSlice 1728 48 3268647031162539339936 91427419353195246376 sourceGradePrefix1680 sourceGradeChunk1728
private theorem sourceGradeChunk1776 : (∑ k∈Finset.range 48,sourceGradeSlice (1776+k))=91423422276301649320 := by decide +kernel
private theorem sourceGradePrefix1776 : (∑ k∈Finset.range 1824,sourceGradeSlice k)=3451497872792036235632 :=
  join sourceGradeSlice 1776 48 3360074450515734586312 91423422276301649320 sourceGradePrefix1728 sourceGradeChunk1776
private theorem sourceGradeChunk1824 : (∑ k∈Finset.range 48,sourceGradeSlice (1824+k))=91416408418582972456 := by decide +kernel
private theorem sourceGradePrefix1824 : (∑ k∈Finset.range 1872,sourceGradeSlice k)=3542914281210619208088 :=
  join sourceGradeSlice 1824 48 3451497872792036235632 91416408418582972456 sourceGradePrefix1776 sourceGradeChunk1824
private theorem sourceGradeChunk1872 : (∑ k∈Finset.range 48,sourceGradeSlice (1872+k))=91406377203216116392 := by decide +kernel
private theorem sourceGradePrefix1872 : (∑ k∈Finset.range 1920,sourceGradeSlice k)=3634320658413835324480 :=
  join sourceGradeSlice 1872 48 3542914281210619208088 91406377203216116392 sourceGradePrefix1824 sourceGradeChunk1872
private theorem sourceGradeChunk1920 : (∑ k∈Finset.range 48,sourceGradeSlice (1920+k))=91393328053377981736 := by decide +kernel
private theorem sourceGradePrefix1920 : (∑ k∈Finset.range 1968,sourceGradeSlice k)=3725713986467213306216 :=
  join sourceGradeSlice 1920 48 3634320658413835324480 91393328053377981736 sourceGradePrefix1872 sourceGradeChunk1920
private theorem sourceGradeChunk1968 : (∑ k∈Finset.range 48,sourceGradeSlice (1968+k))=91377260392245469096 := by decide +kernel
private theorem sourceGradePrefix1968 : (∑ k∈Finset.range 2016,sourceGradeSlice k)=3817091246859458775312 :=
  join sourceGradeSlice 1968 48 3725713986467213306216 91377260392245469096 sourceGradePrefix1920 sourceGradeChunk1968
private theorem sourceGradeChunk2016 : (∑ k∈Finset.range 48,sourceGradeSlice (2016+k))=91358173642995479080 := by decide +kernel
private theorem sourceGradePrefix2016 : (∑ k∈Finset.range 2064,sourceGradeSlice k)=3908449420502454254392 :=
  join sourceGradeSlice 2016 48 3817091246859458775312 91358173642995479080 sourceGradePrefix1968 sourceGradeChunk2016
private theorem sourceGradeChunk2064 : (∑ k∈Finset.range 48,sourceGradeSlice (2064+k))=91336067228804912296 := by decide +kernel
private theorem sourceGradePrefix2064 : (∑ k∈Finset.range 2112,sourceGradeSlice k)=3999785487731259166688 :=
  join sourceGradeSlice 2064 48 3908449420502454254392 91336067228804912296 sourceGradePrefix2016 sourceGradeChunk2064
private theorem sourceGradeChunk2112 : (∑ k∈Finset.range 48,sourceGradeSlice (2112+k))=91310940572850669352 := by decide +kernel
private theorem sourceGradePrefix2112 : (∑ k∈Finset.range 2160,sourceGradeSlice k)=4091096428304109836040 :=
  join sourceGradeSlice 2112 48 3999785487731259166688 91310940572850669352 sourceGradePrefix2064 sourceGradeChunk2112
private theorem sourceGradeChunk2160 : (∑ k∈Finset.range 48,sourceGradeSlice (2160+k))=91282793098309650856 := by decide +kernel
private theorem sourceGradePrefix2160 : (∑ k∈Finset.range 2208,sourceGradeSlice k)=4182379221402419486896 :=
  join sourceGradeSlice 2160 48 4091096428304109836040 91282793098309650856 sourceGradePrefix2112 sourceGradeChunk2160
private theorem sourceGradeChunk2208 : (∑ k∈Finset.range 48,sourceGradeSlice (2208+k))=91251624228358757416 := by decide +kernel
private theorem sourceGradePrefix2208 : (∑ k∈Finset.range 2256,sourceGradeSlice k)=4273630845630778244312 :=
  join sourceGradeSlice 2208 48 4182379221402419486896 91251624228358757416 sourceGradePrefix2160 sourceGradeChunk2208
private theorem sourceGradeChunk2256 : (∑ k∈Finset.range 48,sourceGradeSlice (2256+k))=91217433386174889640 := by decide +kernel
private theorem sourceGradePrefix2256 : (∑ k∈Finset.range 2304,sourceGradeSlice k)=4364848279016953133952 :=
  join sourceGradeSlice 2256 48 4273630845630778244312 91217433386174889640 sourceGradePrefix2208 sourceGradeChunk2256
private theorem sourceGradeChunk2304 : (∑ k∈Finset.range 48,sourceGradeSlice (2304+k))=91180219994934948136 := by decide +kernel
private theorem sourceGradePrefix2304 : (∑ k∈Finset.range 2352,sourceGradeSlice k)=4456028499011888082088 :=
  join sourceGradeSlice 2304 48 4364848279016953133952 91180219994934948136 sourceGradePrefix2256 sourceGradeChunk2304
private theorem sourceGradeChunk2352 : (∑ k∈Finset.range 48,sourceGradeSlice (2352+k))=91139983477815833512 := by decide +kernel
private theorem sourceGradePrefix2352 : (∑ k∈Finset.range 2400,sourceGradeSlice k)=4547168482489703915600 :=
  join sourceGradeSlice 2352 48 4456028499011888082088 91139983477815833512 sourceGradePrefix2304 sourceGradeChunk2352
private theorem sourceGradeChunk2400 : (∑ k∈Finset.range 48,sourceGradeSlice (2400+k))=91096723257994446376 := by decide +kernel
private theorem sourceGradePrefix2400 : (∑ k∈Finset.range 2448,sourceGradeSlice k)=4638265205747698361976 :=
  join sourceGradeSlice 2400 48 4547168482489703915600 91096723257994446376 sourceGradePrefix2352 sourceGradeChunk2400
private theorem sourceGradeChunk2448 : (∑ k∈Finset.range 48,sourceGradeSlice (2448+k))=91050438758647687336 := by decide +kernel
private theorem sourceGradePrefix2448 : (∑ k∈Finset.range 2496,sourceGradeSlice k)=4729315644506346049312 :=
  join sourceGradeSlice 2448 48 4638265205747698361976 91050438758647687336 sourceGradePrefix2400 sourceGradeChunk2448
private theorem sourceGradeChunk2496 : (∑ k∈Finset.range 48,sourceGradeSlice (2496+k))=91001129402952457000 := by decide +kernel
private theorem sourceGradePrefix2496 : (∑ k∈Finset.range 2544,sourceGradeSlice k)=4820316773909298506312 :=
  join sourceGradeSlice 2496 48 4729315644506346049312 91001129402952457000 sourceGradePrefix2448 sourceGradeChunk2496
private theorem sourceGradeChunk2544 : (∑ k∈Finset.range 48,sourceGradeSlice (2544+k))=90948794614085655976 := by decide +kernel
private theorem sourceGradePrefix2544 : (∑ k∈Finset.range 2592,sourceGradeSlice k)=4911265568523384162288 :=
  join sourceGradeSlice 2544 48 4820316773909298506312 90948794614085655976 sourceGradePrefix2496 sourceGradeChunk2544
private theorem sourceGradeChunk2592 : (∑ k∈Finset.range 48,sourceGradeSlice (2592+k))=90893433815224184872 := by decide +kernel
private theorem sourceGradePrefix2592 : (∑ k∈Finset.range 2640,sourceGradeSlice k)=5002159002338608347160 :=
  join sourceGradeSlice 2592 48 4911265568523384162288 90893433815224184872 sourceGradePrefix2544 sourceGradeChunk2592
private theorem sourceGradeChunk2640 : (∑ k∈Finset.range 48,sourceGradeSlice (2640+k))=90835046429544944296 := by decide +kernel
private theorem sourceGradePrefix2640 : (∑ k∈Finset.range 2688,sourceGradeSlice k)=5092994048768153291456 :=
  join sourceGradeSlice 2640 48 5002159002338608347160 90835046429544944296 sourceGradePrefix2592 sourceGradeChunk2640
private theorem sourceGradeChunk2688 : (∑ k∈Finset.range 48,sourceGradeSlice (2688+k))=90773631880224834856 := by decide +kernel
private theorem sourceGradePrefix2688 : (∑ k∈Finset.range 2736,sourceGradeSlice k)=5183767680648378126312 :=
  join sourceGradeSlice 2688 48 5092994048768153291456 90773631880224834856 sourceGradePrefix2640 sourceGradeChunk2688
private theorem sourceGradeChunk2736 : (∑ k∈Finset.range 48,sourceGradeSlice (2736+k))=90709189590440757160 := by decide +kernel
private theorem sourceGradePrefix2736 : (∑ k∈Finset.range 2784,sourceGradeSlice k)=5274476870238818883472 :=
  join sourceGradeSlice 2736 48 5183767680648378126312 90709189590440757160 sourceGradePrefix2688 sourceGradeChunk2736
private theorem sourceGradeChunk2784 : (∑ k∈Finset.range 48,sourceGradeSlice (2784+k))=90641718983369611816 := by decide +kernel
private theorem sourceGradePrefix2784 : (∑ k∈Finset.range 2832,sourceGradeSlice k)=5365118589222188495288 :=
  join sourceGradeSlice 2784 48 5274476870238818883472 90641718983369611816 sourceGradePrefix2736 sourceGradeChunk2784
private theorem sourceGradeChunk2832 : (∑ k∈Finset.range 48,sourceGradeSlice (2832+k))=90571219482188299432 := by decide +kernel
private theorem sourceGradePrefix2832 : (∑ k∈Finset.range 2880,sourceGradeSlice k)=5455689808704376794720 :=
  join sourceGradeSlice 2832 48 5365118589222188495288 90571219482188299432 sourceGradePrefix2784 sourceGradeChunk2832
private theorem sourceGradeChunk2880 : (∑ k∈Finset.range 48,sourceGradeSlice (2880+k))=90497690510073720616 := by decide +kernel
private theorem sourceGradePrefix2880 : (∑ k∈Finset.range 2928,sourceGradeSlice k)=5546187499214450515336 :=
  join sourceGradeSlice 2880 48 5455689808704376794720 90497690510073720616 sourceGradePrefix2832 sourceGradeChunk2880
private theorem sourceGradeChunk2928 : (∑ k∈Finset.range 48,sourceGradeSlice (2928+k))=90421131490202775976 := by decide +kernel
private theorem sourceGradePrefix2928 : (∑ k∈Finset.range 2976,sourceGradeSlice k)=5636608630704653291312 :=
  join sourceGradeSlice 2928 48 5546187499214450515336 90421131490202775976 sourceGradePrefix2880 sourceGradeChunk2928
private theorem sourceGradeChunk2976 : (∑ k∈Finset.range 48,sourceGradeSlice (2976+k))=90341541845752366120 := by decide +kernel
private theorem sourceGradePrefix2976 : (∑ k∈Finset.range 3024,sourceGradeSlice k)=5726950172550405657432 :=
  join sourceGradeSlice 2976 48 5636608630704653291312 90341541845752366120 sourceGradePrefix2928 sourceGradeChunk2976
private theorem sourceGradeChunk3024 : (∑ k∈Finset.range 48,sourceGradeSlice (3024+k))=90258920999899391656 := by decide +kernel
private theorem sourceGradePrefix3024 : (∑ k∈Finset.range 3072,sourceGradeSlice k)=5817209093550305049088 :=
  join sourceGradeSlice 3024 48 5726950172550405657432 90258920999899391656 sourceGradePrefix2976 sourceGradeChunk3024
private theorem sourceGradeChunk3072 : (∑ k∈Finset.range 48,sourceGradeSlice (3072+k))=90173268375820753192 := by decide +kernel
private theorem sourceGradePrefix3072 : (∑ k∈Finset.range 3120,sourceGradeSlice k)=5907382361926125802280 :=
  join sourceGradeSlice 3072 48 5817209093550305049088 90173268375820753192 sourceGradePrefix3024 sourceGradeChunk3072
private theorem sourceGradeChunk3120 : (∑ k∈Finset.range 48,sourceGradeSlice (3120+k))=90084583396693351336 := by decide +kernel
private theorem sourceGradePrefix3120 : (∑ k∈Finset.range 3168,sourceGradeSlice k)=5997466945322819153616 :=
  join sourceGradeSlice 3120 48 5907382361926125802280 90084583396693351336 sourceGradePrefix3072 sourceGradeChunk3120
private theorem sourceGradeChunk3168 : (∑ k∈Finset.range 48,sourceGradeSlice (3168+k))=89992865485694086696 := by decide +kernel
private theorem sourceGradePrefix3168 : (∑ k∈Finset.range 3216,sourceGradeSlice k)=6087459810808513240312 :=
  join sourceGradeSlice 3168 48 5997466945322819153616 89992865485694086696 sourceGradePrefix3120 sourceGradeChunk3168
private theorem sourceGradeChunk3216 : (∑ k∈Finset.range 48,sourceGradeSlice (3216+k))=89898114065999859880 := by decide +kernel
private theorem sourceGradePrefix3216 : (∑ k∈Finset.range 3264,sourceGradeSlice k)=6177357924874513100192 :=
  join sourceGradeSlice 3216 48 6087459810808513240312 89898114065999859880 sourceGradePrefix3168 sourceGradeChunk3216
private theorem sourceGradeChunk3264 : (∑ k∈Finset.range 48,sourceGradeSlice (3264+k))=89800472674191553294 := by decide +kernel
private theorem sourceGradePrefix3264 : (∑ k∈Finset.range 3312,sourceGradeSlice k)=6267158397548704653486 :=
  join sourceGradeSlice 3264 48 6177357924874513100192 89800472674191553294 sourceGradePrefix3216 sourceGradeChunk3264
private theorem sourceGradeChunk3312 : (∑ k∈Finset.range 1,sourceGradeSlice (3312+k))=934905987302374450 := by decide +kernel
private theorem sourceGradePrefix3312 : (∑ k∈Finset.range 3313,sourceGradeSlice k)=6268093303536007027936 :=
  join sourceGradeSlice 3312 1 6267158397548704653486 934905987302374450 sourceGradePrefix3264 sourceGradeChunk3312
private theorem sourceGrade : gradedMoment 1048575 29536871295 3312 24555 108662 1 0=6268093303536007027936 :=
  (fastGradedMoment_eq 1048575 29536871295 3312 24555 108662 1 0 (by decide)).trans (show fastGradedMoment 1048575 29536871295 3312 24555 108662 1 0=6268093303536007027936 from sourceGradePrefix3312)

private def sourcePowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 29536871295 3312 24555 108662 k r 0 1
private theorem sourcePowerChunk0 : (∑ k∈Finset.range 48,sourcePowerSlice (0+k))=34649450437172 := by decide +kernel
private theorem sourcePowerPrefix0 : (∑ k∈Finset.range 48,sourcePowerSlice k)=34649450437172 :=
  by simpa only [Nat.zero_add] using sourcePowerChunk0
private theorem sourcePowerChunk48 : (∑ k∈Finset.range 48,sourcePowerSlice (48+k))=240588951558644 := by decide +kernel
private theorem sourcePowerPrefix48 : (∑ k∈Finset.range 96,sourcePowerSlice k)=275238401995816 :=
  join sourcePowerSlice 48 48 34649450437172 240588951558644 sourcePowerPrefix0 sourcePowerChunk48
private theorem sourcePowerChunk96 : (∑ k∈Finset.range 48,sourcePowerSlice (96+k))=646836568121780 := by decide +kernel
private theorem sourcePowerPrefix96 : (∑ k∈Finset.range 144,sourcePowerSlice k)=922074970117596 :=
  join sourcePowerSlice 96 48 275238401995816 646836568121780 sourcePowerPrefix48 sourcePowerChunk96
private theorem sourcePowerChunk144 : (∑ k∈Finset.range 48,sourcePowerSlice (144+k))=1247249212682612 := by decide +kernel
private theorem sourcePowerPrefix144 : (∑ k∈Finset.range 192,sourcePowerSlice k)=2169324182800208 :=
  join sourcePowerSlice 144 48 922074970117596 1247249212682612 sourcePowerPrefix96 sourcePowerChunk144
private theorem sourcePowerChunk192 : (∑ k∈Finset.range 48,sourcePowerSlice (192+k))=2035683797797172 := by decide +kernel
private theorem sourcePowerPrefix192 : (∑ k∈Finset.range 240,sourcePowerSlice k)=4205007980597380 :=
  join sourcePowerSlice 192 48 2169324182800208 2035683797797172 sourcePowerPrefix144 sourcePowerChunk192
private theorem sourcePowerChunk240 : (∑ k∈Finset.range 48,sourcePowerSlice (240+k))=3005997236021492 := by decide +kernel
private theorem sourcePowerPrefix240 : (∑ k∈Finset.range 288,sourcePowerSlice k)=7211005216618872 :=
  join sourcePowerSlice 240 48 4205007980597380 3005997236021492 sourcePowerPrefix192 sourcePowerChunk240
private theorem sourcePowerChunk288 : (∑ k∈Finset.range 48,sourcePowerSlice (288+k))=4152046439911604 := by decide +kernel
private theorem sourcePowerPrefix288 : (∑ k∈Finset.range 336,sourcePowerSlice k)=11363051656530476 :=
  join sourcePowerSlice 288 48 7211005216618872 4152046439911604 sourcePowerPrefix240 sourcePowerChunk288
private theorem sourcePowerChunk336 : (∑ k∈Finset.range 48,sourcePowerSlice (336+k))=5467688322023540 := by decide +kernel
private theorem sourcePowerPrefix336 : (∑ k∈Finset.range 384,sourcePowerSlice k)=16830739978554016 :=
  join sourcePowerSlice 336 48 11363051656530476 5467688322023540 sourcePowerPrefix288 sourcePowerChunk336
private theorem sourcePowerChunk384 : (∑ k∈Finset.range 48,sourcePowerSlice (384+k))=6946779794913332 := by decide +kernel
private theorem sourcePowerPrefix384 : (∑ k∈Finset.range 432,sourcePowerSlice k)=23777519773467348 :=
  join sourcePowerSlice 384 48 16830739978554016 6946779794913332 sourcePowerPrefix336 sourcePowerChunk384
private theorem sourcePowerChunk432 : (∑ k∈Finset.range 48,sourcePowerSlice (432+k))=8583177771137012 := by decide +kernel
private theorem sourcePowerPrefix432 : (∑ k∈Finset.range 480,sourcePowerSlice k)=32360697544604360 :=
  join sourcePowerSlice 432 48 23777519773467348 8583177771137012 sourcePowerPrefix384 sourcePowerChunk432
private theorem sourcePowerChunk480 : (∑ k∈Finset.range 48,sourcePowerSlice (480+k))=10370739163250612 := by decide +kernel
private theorem sourcePowerPrefix480 : (∑ k∈Finset.range 528,sourcePowerSlice k)=42731436707854972 :=
  join sourcePowerSlice 480 48 32360697544604360 10370739163250612 sourcePowerPrefix432 sourcePowerChunk480
private theorem sourcePowerChunk528 : (∑ k∈Finset.range 48,sourcePowerSlice (528+k))=12303320883810164 := by decide +kernel
private theorem sourcePowerPrefix528 : (∑ k∈Finset.range 576,sourcePowerSlice k)=55034757591665136 :=
  join sourcePowerSlice 528 48 42731436707854972 12303320883810164 sourcePowerPrefix480 sourcePowerChunk528
private theorem sourcePowerChunk576 : (∑ k∈Finset.range 48,sourcePowerSlice (576+k))=14374779845371700 := by decide +kernel
private theorem sourcePowerPrefix576 : (∑ k∈Finset.range 624,sourcePowerSlice k)=69409537437036836 :=
  join sourcePowerSlice 576 48 55034757591665136 14374779845371700 sourcePowerPrefix528 sourcePowerChunk576
private theorem sourcePowerChunk624 : (∑ k∈Finset.range 48,sourcePowerSlice (624+k))=16578972960491252 := by decide +kernel
private theorem sourcePowerPrefix624 : (∑ k∈Finset.range 672,sourcePowerSlice k)=85988510397528088 :=
  join sourcePowerSlice 624 48 69409537437036836 16578972960491252 sourcePowerPrefix576 sourcePowerChunk624
private theorem sourcePowerChunk672 : (∑ k∈Finset.range 48,sourcePowerSlice (672+k))=18909757141724852 := by decide +kernel
private theorem sourcePowerPrefix672 : (∑ k∈Finset.range 720,sourcePowerSlice k)=104898267539252940 :=
  join sourcePowerSlice 672 48 85988510397528088 18909757141724852 sourcePowerPrefix624 sourcePowerChunk672
private theorem sourcePowerChunk720 : (∑ k∈Finset.range 48,sourcePowerSlice (720+k))=21360989301628532 := by decide +kernel
private theorem sourcePowerPrefix720 : (∑ k∈Finset.range 768,sourcePowerSlice k)=126259256840881472 :=
  join sourcePowerSlice 720 48 104898267539252940 21360989301628532 sourcePowerPrefix672 sourcePowerChunk720
private theorem sourcePowerChunk768 : (∑ k∈Finset.range 48,sourcePowerSlice (768+k))=23926526352758324 := by decide +kernel
private theorem sourcePowerPrefix768 : (∑ k∈Finset.range 816,sourcePowerSlice k)=150185783193639796 :=
  join sourcePowerSlice 768 48 126259256840881472 23926526352758324 sourcePowerPrefix720 sourcePowerChunk768
private theorem sourcePowerChunk816 : (∑ k∈Finset.range 48,sourcePowerSlice (816+k))=26600225207670260 := by decide +kernel
private theorem sourcePowerPrefix816 : (∑ k∈Finset.range 864,sourcePowerSlice k)=176786008401310056 :=
  join sourcePowerSlice 816 48 150185783193639796 26600225207670260 sourcePowerPrefix768 sourcePowerChunk816
private theorem sourcePowerChunk864 : (∑ k∈Finset.range 48,sourcePowerSlice (864+k))=29375942778920372 := by decide +kernel
private theorem sourcePowerPrefix864 : (∑ k∈Finset.range 912,sourcePowerSlice k)=206161951180230428 :=
  join sourcePowerSlice 864 48 176786008401310056 29375942778920372 sourcePowerPrefix816 sourcePowerChunk864
private theorem sourcePowerChunk912 : (∑ k∈Finset.range 48,sourcePowerSlice (912+k))=32247535979064692 := by decide +kernel
private theorem sourcePowerPrefix912 : (∑ k∈Finset.range 960,sourcePowerSlice k)=238409487159295120 :=
  join sourcePowerSlice 912 48 206161951180230428 32247535979064692 sourcePowerPrefix864 sourcePowerChunk912
private theorem sourcePowerChunk960 : (∑ k∈Finset.range 48,sourcePowerSlice (960+k))=35208861720659252 := by decide +kernel
private theorem sourcePowerPrefix960 : (∑ k∈Finset.range 1008,sourcePowerSlice k)=273618348879954372 :=
  join sourcePowerSlice 960 48 238409487159295120 35208861720659252 sourcePowerPrefix912 sourcePowerChunk960
private theorem sourcePowerChunk1008 : (∑ k∈Finset.range 48,sourcePowerSlice (1008+k))=38253776916260084 := by decide +kernel
private theorem sourcePowerPrefix1008 : (∑ k∈Finset.range 1056,sourcePowerSlice k)=311872125796214456 :=
  join sourcePowerSlice 1008 48 273618348879954372 38253776916260084 sourcePowerPrefix960 sourcePowerChunk1008
private theorem sourcePowerChunk1056 : (∑ k∈Finset.range 48,sourcePowerSlice (1056+k))=41376138478423220 := by decide +kernel
private theorem sourcePowerPrefix1056 : (∑ k∈Finset.range 1104,sourcePowerSlice k)=353248264274637676 :=
  join sourcePowerSlice 1056 48 311872125796214456 41376138478423220 sourcePowerPrefix1008 sourcePowerChunk1056
private theorem sourcePowerChunk1104 : (∑ k∈Finset.range 48,sourcePowerSlice (1104+k))=44569803319704692 := by decide +kernel
private theorem sourcePowerPrefix1104 : (∑ k∈Finset.range 1152,sourcePowerSlice k)=397818067594342368 :=
  join sourcePowerSlice 1104 48 353248264274637676 44569803319704692 sourcePowerPrefix1056 sourcePowerChunk1104
private theorem sourcePowerChunk1152 : (∑ k∈Finset.range 48,sourcePowerSlice (1152+k))=47828628352660532 := by decide +kernel
private theorem sourcePowerPrefix1152 : (∑ k∈Finset.range 1200,sourcePowerSlice k)=445646695947002900 :=
  join sourcePowerSlice 1152 48 397818067594342368 47828628352660532 sourcePowerPrefix1104 sourcePowerChunk1152
private theorem sourcePowerChunk1200 : (∑ k∈Finset.range 48,sourcePowerSlice (1200+k))=51146470489846772 := by decide +kernel
private theorem sourcePowerPrefix1200 : (∑ k∈Finset.range 1248,sourcePowerSlice k)=496793166436849672 :=
  join sourcePowerSlice 1200 48 445646695947002900 51146470489846772 sourcePowerPrefix1152 sourcePowerChunk1200
private theorem sourcePowerChunk1248 : (∑ k∈Finset.range 48,sourcePowerSlice (1248+k))=54517186643819444 := by decide +kernel
private theorem sourcePowerPrefix1248 : (∑ k∈Finset.range 1296,sourcePowerSlice k)=551310353080669116 :=
  join sourcePowerSlice 1248 48 496793166436849672 54517186643819444 sourcePowerPrefix1200 sourcePowerChunk1248
private theorem sourcePowerChunk1296 : (∑ k∈Finset.range 48,sourcePowerSlice (1296+k))=57934633727134580 := by decide +kernel
private theorem sourcePowerPrefix1296 : (∑ k∈Finset.range 1344,sourcePowerSlice k)=609244986807803696 :=
  join sourcePowerSlice 1296 48 551310353080669116 57934633727134580 sourcePowerPrefix1248 sourcePowerChunk1296
private theorem sourcePowerChunk1344 : (∑ k∈Finset.range 48,sourcePowerSlice (1344+k))=61392668652348212 := by decide +kernel
private theorem sourcePowerPrefix1344 : (∑ k∈Finset.range 1392,sourcePowerSlice k)=670637655460151908 :=
  join sourcePowerSlice 1344 48 609244986807803696 61392668652348212 sourcePowerPrefix1296 sourcePowerChunk1344
private theorem sourcePowerChunk1392 : (∑ k∈Finset.range 48,sourcePowerSlice (1392+k))=64885148332016372 := by decide +kernel
private theorem sourcePowerPrefix1392 : (∑ k∈Finset.range 1440,sourcePowerSlice k)=735522803792168280 :=
  join sourcePowerSlice 1392 48 670637655460151908 64885148332016372 sourcePowerPrefix1344 sourcePowerChunk1392
private theorem sourcePowerChunk1440 : (∑ k∈Finset.range 48,sourcePowerSlice (1440+k))=68405929678695092 := by decide +kernel
private theorem sourcePowerPrefix1440 : (∑ k∈Finset.range 1488,sourcePowerSlice k)=803928733470863372 :=
  join sourcePowerSlice 1440 48 735522803792168280 68405929678695092 sourcePowerPrefix1392 sourcePowerChunk1440
private theorem sourcePowerChunk1488 : (∑ k∈Finset.range 48,sourcePowerSlice (1488+k))=71948869604940404 := by decide +kernel
private theorem sourcePowerPrefix1488 : (∑ k∈Finset.range 1536,sourcePowerSlice k)=875877603075803776 :=
  join sourcePowerSlice 1488 48 803928733470863372 71948869604940404 sourcePowerPrefix1440 sourcePowerChunk1488
private theorem sourcePowerChunk1536 : (∑ k∈Finset.range 48,sourcePowerSlice (1536+k))=75507825023308340 := by decide +kernel
private theorem sourcePowerPrefix1536 : (∑ k∈Finset.range 1584,sourcePowerSlice k)=951385428099112116 :=
  join sourcePowerSlice 1536 48 875877603075803776 75507825023308340 sourcePowerPrefix1488 sourcePowerChunk1536
private theorem sourcePowerChunk1584 : (∑ k∈Finset.range 48,sourcePowerSlice (1584+k))=79076652846354932 := by decide +kernel
private theorem sourcePowerPrefix1584 : (∑ k∈Finset.range 1632,sourcePowerSlice k)=1030462080945467048 :=
  join sourcePowerSlice 1584 48 951385428099112116 79076652846354932 sourcePowerPrefix1536 sourcePowerChunk1584
private theorem sourcePowerChunk1632 : (∑ k∈Finset.range 48,sourcePowerSlice (1632+k))=82649209986636212 := by decide +kernel
private theorem sourcePowerPrefix1632 : (∑ k∈Finset.range 1680,sourcePowerSlice k)=1113111290932103260 :=
  join sourcePowerSlice 1632 48 1030462080945467048 82649209986636212 sourcePowerPrefix1584 sourcePowerChunk1632
private theorem sourcePowerChunk1680 : (∑ k∈Finset.range 48,sourcePowerSlice (1680+k))=86219353356708212 := by decide +kernel
private theorem sourcePowerPrefix1680 : (∑ k∈Finset.range 1728,sourcePowerSlice k)=1199330644288811472 :=
  join sourcePowerSlice 1680 48 1113111290932103260 86219353356708212 sourcePowerPrefix1632 sourcePowerChunk1680
private theorem sourcePowerChunk1728 : (∑ k∈Finset.range 48,sourcePowerSlice (1728+k))=89780939869126964 := by decide +kernel
private theorem sourcePowerPrefix1728 : (∑ k∈Finset.range 1776,sourcePowerSlice k)=1289111584157938436 :=
  join sourcePowerSlice 1728 48 1199330644288811472 89780939869126964 sourcePowerPrefix1680 sourcePowerChunk1728
private theorem sourcePowerChunk1776 : (∑ k∈Finset.range 48,sourcePowerSlice (1776+k))=93327826436448500 := by decide +kernel
private theorem sourcePowerPrefix1776 : (∑ k∈Finset.range 1824,sourcePowerSlice k)=1382439410594386936 :=
  join sourcePowerSlice 1776 48 1289111584157938436 93327826436448500 sourcePowerPrefix1728 sourcePowerChunk1776
private theorem sourcePowerChunk1824 : (∑ k∈Finset.range 48,sourcePowerSlice (1824+k))=96853869971228852 := by decide +kernel
private theorem sourcePowerPrefix1824 : (∑ k∈Finset.range 1872,sourcePowerSlice k)=1479293280565615788 :=
  join sourcePowerSlice 1824 48 1382439410594386936 96853869971228852 sourcePowerPrefix1776 sourcePowerChunk1824
private theorem sourcePowerChunk1872 : (∑ k∈Finset.range 48,sourcePowerSlice (1872+k))=100352927386024052 := by decide +kernel
private theorem sourcePowerPrefix1872 : (∑ k∈Finset.range 1920,sourcePowerSlice k)=1579646207951639840 :=
  join sourcePowerSlice 1872 48 1479293280565615788 100352927386024052 sourcePowerPrefix1824 sourcePowerChunk1872
private theorem sourcePowerChunk1920 : (∑ k∈Finset.range 48,sourcePowerSlice (1920+k))=103818855593390132 := by decide +kernel
private theorem sourcePowerPrefix1920 : (∑ k∈Finset.range 1968,sourcePowerSlice k)=1683465063545029972 :=
  join sourcePowerSlice 1920 48 1579646207951639840 103818855593390132 sourcePowerPrefix1872 sourcePowerChunk1920
private theorem sourcePowerChunk1968 : (∑ k∈Finset.range 48,sourcePowerSlice (1968+k))=107245511505883124 := by decide +kernel
private theorem sourcePowerPrefix1968 : (∑ k∈Finset.range 2016,sourcePowerSlice k)=1790710575050913096 :=
  join sourcePowerSlice 1968 48 1683465063545029972 107245511505883124 sourcePowerPrefix1920 sourcePowerChunk1968
private theorem sourcePowerChunk2016 : (∑ k∈Finset.range 48,sourcePowerSlice (2016+k))=110626752036059060 := by decide +kernel
private theorem sourcePowerPrefix2016 : (∑ k∈Finset.range 2064,sourcePowerSlice k)=1901337327086972156 :=
  join sourcePowerSlice 2016 48 1790710575050913096 110626752036059060 sourcePowerPrefix1968 sourcePowerChunk2016
private theorem sourcePowerChunk2064 : (∑ k∈Finset.range 48,sourcePowerSlice (2064+k))=113956434096473972 := by decide +kernel
private theorem sourcePowerPrefix2064 : (∑ k∈Finset.range 2112,sourcePowerSlice k)=2015293761183446128 :=
  join sourcePowerSlice 2064 48 1901337327086972156 113956434096473972 sourcePowerPrefix2016 sourcePowerChunk2064
private theorem sourcePowerChunk2112 : (∑ k∈Finset.range 48,sourcePowerSlice (2112+k))=117228414599683892 := by decide +kernel
private theorem sourcePowerPrefix2112 : (∑ k∈Finset.range 2160,sourcePowerSlice k)=2132522175783130020 :=
  join sourcePowerSlice 2112 48 2015293761183446128 117228414599683892 sourcePowerPrefix2064 sourcePowerChunk2112
private theorem sourcePowerChunk2160 : (∑ k∈Finset.range 48,sourcePowerSlice (2160+k))=120436550458244852 := by decide +kernel
private theorem sourcePowerPrefix2160 : (∑ k∈Finset.range 2208,sourcePowerSlice k)=2252958726241374872 :=
  join sourcePowerSlice 2160 48 2132522175783130020 120436550458244852 sourcePowerPrefix2112 sourcePowerChunk2160
private theorem sourcePowerChunk2208 : (∑ k∈Finset.range 48,sourcePowerSlice (2208+k))=123574698584712884 := by decide +kernel
private theorem sourcePowerPrefix2208 : (∑ k∈Finset.range 2256,sourcePowerSlice k)=2376533424826087756 :=
  join sourcePowerSlice 2208 48 2252958726241374872 123574698584712884 sourcePowerPrefix2160 sourcePowerChunk2208
private theorem sourcePowerChunk2256 : (∑ k∈Finset.range 48,sourcePowerSlice (2256+k))=126636715891644020 := by decide +kernel
private theorem sourcePowerPrefix2256 : (∑ k∈Finset.range 2304,sourcePowerSlice k)=2503170140717731776 :=
  join sourcePowerSlice 2256 48 2376533424826087756 126636715891644020 sourcePowerPrefix2208 sourcePowerChunk2256
private theorem sourcePowerChunk2304 : (∑ k∈Finset.range 48,sourcePowerSlice (2304+k))=129616459291594292 := by decide +kernel
private theorem sourcePowerPrefix2304 : (∑ k∈Finset.range 2352,sourcePowerSlice k)=2632786600009326068 :=
  join sourcePowerSlice 2304 48 2503170140717731776 129616459291594292 sourcePowerPrefix2256 sourcePowerChunk2304
private theorem sourcePowerChunk2352 : (∑ k∈Finset.range 48,sourcePowerSlice (2352+k))=132507785697119732 := by decide +kernel
private theorem sourcePowerPrefix2352 : (∑ k∈Finset.range 2400,sourcePowerSlice k)=2765294385706445800 :=
  join sourcePowerSlice 2352 48 2632786600009326068 132507785697119732 sourcePowerPrefix2304 sourcePowerChunk2352
private theorem sourcePowerChunk2400 : (∑ k∈Finset.range 48,sourcePowerSlice (2400+k))=135304552020776372 := by decide +kernel
private theorem sourcePowerPrefix2400 : (∑ k∈Finset.range 2448,sourcePowerSlice k)=2900598937727222172 :=
  join sourcePowerSlice 2400 48 2765294385706445800 135304552020776372 sourcePowerPrefix2352 sourcePowerChunk2400
private theorem sourcePowerChunk2448 : (∑ k∈Finset.range 48,sourcePowerSlice (2448+k))=138000615175120244 := by decide +kernel
private theorem sourcePowerPrefix2448 : (∑ k∈Finset.range 2496,sourcePowerSlice k)=3038599552902342416 :=
  join sourcePowerSlice 2448 48 2900598937727222172 138000615175120244 sourcePowerPrefix2400 sourcePowerChunk2448
private theorem sourcePowerChunk2496 : (∑ k∈Finset.range 48,sourcePowerSlice (2496+k))=140589832072707380 := by decide +kernel
private theorem sourcePowerPrefix2496 : (∑ k∈Finset.range 2544,sourcePowerSlice k)=3179189384975049796 :=
  join sourcePowerSlice 2496 48 3038599552902342416 140589832072707380 sourcePowerPrefix2448 sourcePowerChunk2496
private theorem sourcePowerChunk2544 : (∑ k∈Finset.range 48,sourcePowerSlice (2544+k))=143066059626093812 := by decide +kernel
private theorem sourcePowerPrefix2544 : (∑ k∈Finset.range 2592,sourcePowerSlice k)=3322255444601143608 :=
  join sourcePowerSlice 2544 48 3179189384975049796 143066059626093812 sourcePowerPrefix2496 sourcePowerChunk2544
private theorem sourcePowerChunk2592 : (∑ k∈Finset.range 48,sourcePowerSlice (2592+k))=145423154747835572 := by decide +kernel
private theorem sourcePowerPrefix2592 : (∑ k∈Finset.range 2640,sourcePowerSlice k)=3467678599348979180 :=
  join sourcePowerSlice 2592 48 3322255444601143608 145423154747835572 sourcePowerPrefix2544 sourcePowerChunk2592
private theorem sourcePowerChunk2640 : (∑ k∈Finset.range 48,sourcePowerSlice (2640+k))=147654974350488692 := by decide +kernel
private theorem sourcePowerPrefix2640 : (∑ k∈Finset.range 2688,sourcePowerSlice k)=3615333573699467872 :=
  join sourcePowerSlice 2640 48 3467678599348979180 147654974350488692 sourcePowerPrefix2592 sourcePowerChunk2640
private theorem sourcePowerChunk2688 : (∑ k∈Finset.range 48,sourcePowerSlice (2688+k))=149755375346609204 := by decide +kernel
private theorem sourcePowerPrefix2688 : (∑ k∈Finset.range 2736,sourcePowerSlice k)=3765088949046077076 :=
  join sourcePowerSlice 2688 48 3615333573699467872 149755375346609204 sourcePowerPrefix2640 sourcePowerChunk2688
private theorem sourcePowerChunk2736 : (∑ k∈Finset.range 48,sourcePowerSlice (2736+k))=151718214648753140 := by decide +kernel
private theorem sourcePowerPrefix2736 : (∑ k∈Finset.range 2784,sourcePowerSlice k)=3916807163694830216 :=
  join sourcePowerSlice 2736 48 3765088949046077076 151718214648753140 sourcePowerPrefix2688 sourcePowerChunk2736
private theorem sourcePowerChunk2784 : (∑ k∈Finset.range 48,sourcePowerSlice (2784+k))=153537349169476532 := by decide +kernel
private theorem sourcePowerPrefix2784 : (∑ k∈Finset.range 2832,sourcePowerSlice k)=4070344512864306748 :=
  join sourcePowerSlice 2784 48 3916807163694830216 153537349169476532 sourcePowerPrefix2736 sourcePowerChunk2784
private theorem sourcePowerChunk2832 : (∑ k∈Finset.range 48,sourcePowerSlice (2832+k))=155206635821335412 := by decide +kernel
private theorem sourcePowerPrefix2832 : (∑ k∈Finset.range 2880,sourcePowerSlice k)=4225551148685642160 :=
  join sourcePowerSlice 2832 48 4070344512864306748 155206635821335412 sourcePowerPrefix2784 sourcePowerChunk2832
private theorem sourcePowerChunk2880 : (∑ k∈Finset.range 48,sourcePowerSlice (2880+k))=156719931516885812 := by decide +kernel
private theorem sourcePowerPrefix2880 : (∑ k∈Finset.range 2928,sourcePowerSlice k)=4382271080202527972 :=
  join sourcePowerSlice 2880 48 4225551148685642160 156719931516885812 sourcePowerPrefix2832 sourcePowerChunk2880
private theorem sourcePowerChunk2928 : (∑ k∈Finset.range 48,sourcePowerSlice (2928+k))=158071093168683764 := by decide +kernel
private theorem sourcePowerPrefix2928 : (∑ k∈Finset.range 2976,sourcePowerSlice k)=4540342173371211736 :=
  join sourcePowerSlice 2928 48 4382271080202527972 158071093168683764 sourcePowerPrefix2880 sourcePowerChunk2928
private theorem sourcePowerChunk2976 : (∑ k∈Finset.range 48,sourcePowerSlice (2976+k))=159253977689285300 := by decide +kernel
private theorem sourcePowerPrefix2976 : (∑ k∈Finset.range 3024,sourcePowerSlice k)=4699596151060497036 :=
  join sourcePowerSlice 2976 48 4540342173371211736 159253977689285300 sourcePowerPrefix2928 sourcePowerChunk2976
private theorem sourcePowerChunk3024 : (∑ k∈Finset.range 48,sourcePowerSlice (3024+k))=160262441991246452 := by decide +kernel
private theorem sourcePowerPrefix3024 : (∑ k∈Finset.range 3072,sourcePowerSlice k)=4859858593051743488 :=
  join sourcePowerSlice 3024 48 4699596151060497036 160262441991246452 sourcePowerPrefix2976 sourcePowerChunk3024
private theorem sourcePowerChunk3072 : (∑ k∈Finset.range 48,sourcePowerSlice (3072+k))=161090342987123252 := by decide +kernel
private theorem sourcePowerPrefix3072 : (∑ k∈Finset.range 3120,sourcePowerSlice k)=5020948936038866740 :=
  join sourcePowerSlice 3072 48 4859858593051743488 161090342987123252 sourcePowerPrefix3024 sourcePowerChunk3072
private theorem sourcePowerChunk3120 : (∑ k∈Finset.range 48,sourcePowerSlice (3120+k))=161731537589471732 := by decide +kernel
private theorem sourcePowerPrefix3120 : (∑ k∈Finset.range 3168,sourcePowerSlice k)=5182680473628338472 :=
  join sourcePowerSlice 3120 48 5020948936038866740 161731537589471732 sourcePowerPrefix3072 sourcePowerChunk3120
private theorem sourcePowerChunk3168 : (∑ k∈Finset.range 48,sourcePowerSlice (3168+k))=162179882710847924 := by decide +kernel
private theorem sourcePowerPrefix3168 : (∑ k∈Finset.range 3216,sourcePowerSlice k)=5344860356339186396 :=
  join sourcePowerSlice 3168 48 5182680473628338472 162179882710847924 sourcePowerPrefix3120 sourcePowerChunk3168
private theorem sourcePowerChunk3216 : (∑ k∈Finset.range 48,sourcePowerSlice (3216+k))=162429235263807860 := by decide +kernel
private theorem sourcePowerPrefix3216 : (∑ k∈Finset.range 3264,sourcePowerSlice k)=5507289591602994256 :=
  join sourcePowerSlice 3216 48 5344860356339186396 162429235263807860 sourcePowerPrefix3168 sourcePowerChunk3216
private theorem sourcePowerChunk3264 : (∑ k∈Finset.range 48,sourcePowerSlice (3264+k))=162490494034292255 := by decide +kernel
private theorem sourcePowerPrefix3264 : (∑ k∈Finset.range 3312,sourcePowerSlice k)=5669780085637286511 :=
  join sourcePowerSlice 3264 48 5507289591602994256 162490494034292255 sourcePowerPrefix3216 sourcePowerChunk3264
private theorem sourcePowerChunk3312 : (∑ k∈Finset.range 1,sourcePowerSlice (3312+k))=1692613239301101 := by decide +kernel
private theorem sourcePowerPrefix3312 : (∑ k∈Finset.range 3313,sourcePowerSlice k)=5671472698876587612 :=
  join sourcePowerSlice 3312 1 5669780085637286511 1692613239301101 sourcePowerPrefix3264 sourcePowerChunk3312
private theorem sourcePower : gradedMoment 1048575 29536871295 3312 24555 108662 0 1=5671472698876587612 :=
  (fastGradedMoment_eq 1048575 29536871295 3312 24555 108662 0 1 (by decide)).trans (show fastGradedMoment 1048575 29536871295 3312 24555 108662 0 1=5671472698876587612 from sourcePowerPrefix3312)

private def cofactorSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 29531366302 3311 24551 108662 k r
private theorem cofactorSizeChunk0 : (∑ k∈Finset.range 48,cofactorSizeSlice (0+k))=9802105539499352 := by decide +kernel
private theorem cofactorSizePrefix0 : (∑ k∈Finset.range 48,cofactorSizeSlice k)=9802105539499352 :=
  by simpa only [Nat.zero_add] using cofactorSizeChunk0
private theorem cofactorSizeChunk48 : (∑ k∈Finset.range 48,cofactorSizeSlice (48+k))=9772441764572504 := by decide +kernel
private theorem cofactorSizePrefix48 : (∑ k∈Finset.range 96,cofactorSizeSlice k)=19574547304071856 :=
  join cofactorSizeSlice 48 48 9802105539499352 9772441764572504 cofactorSizePrefix0 cofactorSizeChunk48
private theorem cofactorSizeChunk96 : (∑ k∈Finset.range 48,cofactorSizeSlice (96+k))=9742771981071704 := by decide +kernel
private theorem cofactorSizePrefix96 : (∑ k∈Finset.range 144,cofactorSizeSlice k)=29317319285143560 :=
  join cofactorSizeSlice 96 48 19574547304071856 9742771981071704 cofactorSizePrefix48 cofactorSizeChunk96
private theorem cofactorSizeChunk144 : (∑ k∈Finset.range 48,cofactorSizeSlice (144+k))=9713096188996952 := by decide +kernel
private theorem cofactorSizePrefix144 : (∑ k∈Finset.range 192,cofactorSizeSlice k)=39030415474140512 :=
  join cofactorSizeSlice 144 48 29317319285143560 9713096188996952 cofactorSizePrefix96 cofactorSizeChunk144
private theorem cofactorSizeChunk192 : (∑ k∈Finset.range 48,cofactorSizeSlice (192+k))=9683414388348248 := by decide +kernel
private theorem cofactorSizePrefix192 : (∑ k∈Finset.range 240,cofactorSizeSlice k)=48713829862488760 :=
  join cofactorSizeSlice 192 48 39030415474140512 9683414388348248 cofactorSizePrefix144 cofactorSizeChunk192
private theorem cofactorSizeChunk240 : (∑ k∈Finset.range 48,cofactorSizeSlice (240+k))=9653726579125592 := by decide +kernel
private theorem cofactorSizePrefix240 : (∑ k∈Finset.range 288,cofactorSizeSlice k)=58367556441614352 :=
  join cofactorSizeSlice 240 48 48713829862488760 9653726579125592 cofactorSizePrefix192 cofactorSizeChunk240
private theorem cofactorSizeChunk288 : (∑ k∈Finset.range 48,cofactorSizeSlice (288+k))=9624032761328984 := by decide +kernel
private theorem cofactorSizePrefix288 : (∑ k∈Finset.range 336,cofactorSizeSlice k)=67991589202943336 :=
  join cofactorSizeSlice 288 48 58367556441614352 9624032761328984 cofactorSizePrefix240 cofactorSizeChunk288
private theorem cofactorSizeChunk336 : (∑ k∈Finset.range 48,cofactorSizeSlice (336+k))=9594332934958424 := by decide +kernel
private theorem cofactorSizePrefix336 : (∑ k∈Finset.range 384,cofactorSizeSlice k)=77585922137901760 :=
  join cofactorSizeSlice 336 48 67991589202943336 9594332934958424 cofactorSizePrefix288 cofactorSizeChunk336
private theorem cofactorSizeChunk384 : (∑ k∈Finset.range 48,cofactorSizeSlice (384+k))=9564627100013912 := by decide +kernel
private theorem cofactorSizePrefix384 : (∑ k∈Finset.range 432,cofactorSizeSlice k)=87150549237915672 :=
  join cofactorSizeSlice 384 48 77585922137901760 9564627100013912 cofactorSizePrefix336 cofactorSizeChunk384
private theorem cofactorSizeChunk432 : (∑ k∈Finset.range 48,cofactorSizeSlice (432+k))=9534915256495448 := by decide +kernel
private theorem cofactorSizePrefix432 : (∑ k∈Finset.range 480,cofactorSizeSlice k)=96685464494411120 :=
  join cofactorSizeSlice 432 48 87150549237915672 9534915256495448 cofactorSizePrefix384 cofactorSizeChunk432
private theorem cofactorSizeChunk480 : (∑ k∈Finset.range 48,cofactorSizeSlice (480+k))=9505197404403032 := by decide +kernel
private theorem cofactorSizePrefix480 : (∑ k∈Finset.range 528,cofactorSizeSlice k)=106190661898814152 :=
  join cofactorSizeSlice 480 48 96685464494411120 9505197404403032 cofactorSizePrefix432 cofactorSizeChunk480
private theorem cofactorSizeChunk528 : (∑ k∈Finset.range 48,cofactorSizeSlice (528+k))=9475473543736664 := by decide +kernel
private theorem cofactorSizePrefix528 : (∑ k∈Finset.range 576,cofactorSizeSlice k)=115666135442550816 :=
  join cofactorSizeSlice 528 48 106190661898814152 9475473543736664 cofactorSizePrefix480 cofactorSizeChunk528
private theorem cofactorSizeChunk576 : (∑ k∈Finset.range 48,cofactorSizeSlice (576+k))=9445743674496344 := by decide +kernel
private theorem cofactorSizePrefix576 : (∑ k∈Finset.range 624,cofactorSizeSlice k)=125111879117047160 :=
  join cofactorSizeSlice 576 48 115666135442550816 9445743674496344 cofactorSizePrefix528 cofactorSizeChunk576
private theorem cofactorSizeChunk624 : (∑ k∈Finset.range 48,cofactorSizeSlice (624+k))=9416007796682072 := by decide +kernel
private theorem cofactorSizePrefix624 : (∑ k∈Finset.range 672,cofactorSizeSlice k)=134527886913729232 :=
  join cofactorSizeSlice 624 48 125111879117047160 9416007796682072 cofactorSizePrefix576 cofactorSizeChunk624
private theorem cofactorSizeChunk672 : (∑ k∈Finset.range 48,cofactorSizeSlice (672+k))=9386265910293848 := by decide +kernel
private theorem cofactorSizePrefix672 : (∑ k∈Finset.range 720,cofactorSizeSlice k)=143914152824023080 :=
  join cofactorSizeSlice 672 48 134527886913729232 9386265910293848 cofactorSizePrefix624 cofactorSizeChunk672
private theorem cofactorSizeChunk720 : (∑ k∈Finset.range 48,cofactorSizeSlice (720+k))=9356518015331672 := by decide +kernel
private theorem cofactorSizePrefix720 : (∑ k∈Finset.range 768,cofactorSizeSlice k)=153270670839354752 :=
  join cofactorSizeSlice 720 48 143914152824023080 9356518015331672 cofactorSizePrefix672 cofactorSizeChunk720
private theorem cofactorSizeChunk768 : (∑ k∈Finset.range 48,cofactorSizeSlice (768+k))=9326764111795544 := by decide +kernel
private theorem cofactorSizePrefix768 : (∑ k∈Finset.range 816,cofactorSizeSlice k)=162597434951150296 :=
  join cofactorSizeSlice 768 48 153270670839354752 9326764111795544 cofactorSizePrefix720 cofactorSizeChunk768
private theorem cofactorSizeChunk816 : (∑ k∈Finset.range 48,cofactorSizeSlice (816+k))=9297004199685464 := by decide +kernel
private theorem cofactorSizePrefix816 : (∑ k∈Finset.range 864,cofactorSizeSlice k)=171894439150835760 :=
  join cofactorSizeSlice 816 48 162597434951150296 9297004199685464 cofactorSizePrefix768 cofactorSizeChunk816
private theorem cofactorSizeChunk864 : (∑ k∈Finset.range 48,cofactorSizeSlice (864+k))=9267238279001432 := by decide +kernel
private theorem cofactorSizePrefix864 : (∑ k∈Finset.range 912,cofactorSizeSlice k)=181161677429837192 :=
  join cofactorSizeSlice 864 48 171894439150835760 9267238279001432 cofactorSizePrefix816 cofactorSizeChunk864
private theorem cofactorSizeChunk912 : (∑ k∈Finset.range 48,cofactorSizeSlice (912+k))=9237466349743448 := by decide +kernel
private theorem cofactorSizePrefix912 : (∑ k∈Finset.range 960,cofactorSizeSlice k)=190399143779580640 :=
  join cofactorSizeSlice 912 48 181161677429837192 9237466349743448 cofactorSizePrefix864 cofactorSizeChunk912
private theorem cofactorSizeChunk960 : (∑ k∈Finset.range 48,cofactorSizeSlice (960+k))=9207688411911512 := by decide +kernel
private theorem cofactorSizePrefix960 : (∑ k∈Finset.range 1008,cofactorSizeSlice k)=199606832191492152 :=
  join cofactorSizeSlice 960 48 190399143779580640 9207688411911512 cofactorSizePrefix912 cofactorSizeChunk960
private theorem cofactorSizeChunk1008 : (∑ k∈Finset.range 48,cofactorSizeSlice (1008+k))=9177904465505624 := by decide +kernel
private theorem cofactorSizePrefix1008 : (∑ k∈Finset.range 1056,cofactorSizeSlice k)=208784736656997776 :=
  join cofactorSizeSlice 1008 48 199606832191492152 9177904465505624 cofactorSizePrefix960 cofactorSizeChunk1008
private theorem cofactorSizeChunk1056 : (∑ k∈Finset.range 48,cofactorSizeSlice (1056+k))=9148114510525784 := by decide +kernel
private theorem cofactorSizePrefix1056 : (∑ k∈Finset.range 1104,cofactorSizeSlice k)=217932851167523560 :=
  join cofactorSizeSlice 1056 48 208784736656997776 9148114510525784 cofactorSizePrefix1008 cofactorSizeChunk1056
private theorem cofactorSizeChunk1104 : (∑ k∈Finset.range 48,cofactorSizeSlice (1104+k))=9118318546971992 := by decide +kernel
private theorem cofactorSizePrefix1104 : (∑ k∈Finset.range 1152,cofactorSizeSlice k)=227051169714495552 :=
  join cofactorSizeSlice 1104 48 217932851167523560 9118318546971992 cofactorSizePrefix1056 cofactorSizeChunk1104
private theorem cofactorSizeChunk1152 : (∑ k∈Finset.range 48,cofactorSizeSlice (1152+k))=9088516574844248 := by decide +kernel
private theorem cofactorSizePrefix1152 : (∑ k∈Finset.range 1200,cofactorSizeSlice k)=236139686289339800 :=
  join cofactorSizeSlice 1152 48 227051169714495552 9088516574844248 cofactorSizePrefix1104 cofactorSizeChunk1152
private theorem cofactorSizeChunk1200 : (∑ k∈Finset.range 48,cofactorSizeSlice (1200+k))=9058708594142552 := by decide +kernel
private theorem cofactorSizePrefix1200 : (∑ k∈Finset.range 1248,cofactorSizeSlice k)=245198394883482352 :=
  join cofactorSizeSlice 1200 48 236139686289339800 9058708594142552 cofactorSizePrefix1152 cofactorSizeChunk1200
private theorem cofactorSizeChunk1248 : (∑ k∈Finset.range 48,cofactorSizeSlice (1248+k))=9028894604866904 := by decide +kernel
private theorem cofactorSizePrefix1248 : (∑ k∈Finset.range 1296,cofactorSizeSlice k)=254227289488349256 :=
  join cofactorSizeSlice 1248 48 245198394883482352 9028894604866904 cofactorSizePrefix1200 cofactorSizeChunk1248
private theorem cofactorSizeChunk1296 : (∑ k∈Finset.range 48,cofactorSizeSlice (1296+k))=8999074607017304 := by decide +kernel
private theorem cofactorSizePrefix1296 : (∑ k∈Finset.range 1344,cofactorSizeSlice k)=263226364095366560 :=
  join cofactorSizeSlice 1296 48 254227289488349256 8999074607017304 cofactorSizePrefix1248 cofactorSizeChunk1296
private theorem cofactorSizeChunk1344 : (∑ k∈Finset.range 48,cofactorSizeSlice (1344+k))=8969248600593752 := by decide +kernel
private theorem cofactorSizePrefix1344 : (∑ k∈Finset.range 1392,cofactorSizeSlice k)=272195612695960312 :=
  join cofactorSizeSlice 1344 48 263226364095366560 8969248600593752 cofactorSizePrefix1296 cofactorSizeChunk1344
private theorem cofactorSizeChunk1392 : (∑ k∈Finset.range 48,cofactorSizeSlice (1392+k))=8939416585596248 := by decide +kernel
private theorem cofactorSizePrefix1392 : (∑ k∈Finset.range 1440,cofactorSizeSlice k)=281135029281556560 :=
  join cofactorSizeSlice 1392 48 272195612695960312 8939416585596248 cofactorSizePrefix1344 cofactorSizeChunk1392
private theorem cofactorSizeChunk1440 : (∑ k∈Finset.range 48,cofactorSizeSlice (1440+k))=8909578562024792 := by decide +kernel
private theorem cofactorSizePrefix1440 : (∑ k∈Finset.range 1488,cofactorSizeSlice k)=290044607843581352 :=
  join cofactorSizeSlice 1440 48 281135029281556560 8909578562024792 cofactorSizePrefix1392 cofactorSizeChunk1440
private theorem cofactorSizeChunk1488 : (∑ k∈Finset.range 48,cofactorSizeSlice (1488+k))=8879734529879384 := by decide +kernel
private theorem cofactorSizePrefix1488 : (∑ k∈Finset.range 1536,cofactorSizeSlice k)=298924342373460736 :=
  join cofactorSizeSlice 1488 48 290044607843581352 8879734529879384 cofactorSizePrefix1440 cofactorSizeChunk1488
private theorem cofactorSizeChunk1536 : (∑ k∈Finset.range 48,cofactorSizeSlice (1536+k))=8849884489160024 := by decide +kernel
private theorem cofactorSizePrefix1536 : (∑ k∈Finset.range 1584,cofactorSizeSlice k)=307774226862620760 :=
  join cofactorSizeSlice 1536 48 298924342373460736 8849884489160024 cofactorSizePrefix1488 cofactorSizeChunk1536
private theorem cofactorSizeChunk1584 : (∑ k∈Finset.range 48,cofactorSizeSlice (1584+k))=8820028439866712 := by decide +kernel
private theorem cofactorSizePrefix1584 : (∑ k∈Finset.range 1632,cofactorSizeSlice k)=316594255302487472 :=
  join cofactorSizeSlice 1584 48 307774226862620760 8820028439866712 cofactorSizePrefix1536 cofactorSizeChunk1584
private theorem cofactorSizeChunk1632 : (∑ k∈Finset.range 48,cofactorSizeSlice (1632+k))=8790166381999448 := by decide +kernel
private theorem cofactorSizePrefix1632 : (∑ k∈Finset.range 1680,cofactorSizeSlice k)=325384421684486920 :=
  join cofactorSizeSlice 1632 48 316594255302487472 8790166381999448 cofactorSizePrefix1584 cofactorSizeChunk1632
private theorem cofactorSizeChunk1680 : (∑ k∈Finset.range 48,cofactorSizeSlice (1680+k))=8760298315558232 := by decide +kernel
private theorem cofactorSizePrefix1680 : (∑ k∈Finset.range 1728,cofactorSizeSlice k)=334144720000045152 :=
  join cofactorSizeSlice 1680 48 325384421684486920 8760298315558232 cofactorSizePrefix1632 cofactorSizeChunk1680
private theorem cofactorSizeChunk1728 : (∑ k∈Finset.range 48,cofactorSizeSlice (1728+k))=8730424240543064 := by decide +kernel
private theorem cofactorSizePrefix1728 : (∑ k∈Finset.range 1776,cofactorSizeSlice k)=342875144240588216 :=
  join cofactorSizeSlice 1728 48 334144720000045152 8730424240543064 cofactorSizePrefix1680 cofactorSizeChunk1728
private theorem cofactorSizeChunk1776 : (∑ k∈Finset.range 48,cofactorSizeSlice (1776+k))=8700544156953944 := by decide +kernel
private theorem cofactorSizePrefix1776 : (∑ k∈Finset.range 1824,cofactorSizeSlice k)=351575688397542160 :=
  join cofactorSizeSlice 1776 48 342875144240588216 8700544156953944 cofactorSizePrefix1728 cofactorSizeChunk1776
private theorem cofactorSizeChunk1824 : (∑ k∈Finset.range 48,cofactorSizeSlice (1824+k))=8670658064790872 := by decide +kernel
private theorem cofactorSizePrefix1824 : (∑ k∈Finset.range 1872,cofactorSizeSlice k)=360246346462333032 :=
  join cofactorSizeSlice 1824 48 351575688397542160 8670658064790872 cofactorSizePrefix1776 cofactorSizeChunk1824
private theorem cofactorSizeChunk1872 : (∑ k∈Finset.range 48,cofactorSizeSlice (1872+k))=8640765964053848 := by decide +kernel
private theorem cofactorSizePrefix1872 : (∑ k∈Finset.range 1920,cofactorSizeSlice k)=368887112426386880 :=
  join cofactorSizeSlice 1872 48 360246346462333032 8640765964053848 cofactorSizePrefix1824 cofactorSizeChunk1872
private theorem cofactorSizeChunk1920 : (∑ k∈Finset.range 48,cofactorSizeSlice (1920+k))=8610867854742872 := by decide +kernel
private theorem cofactorSizePrefix1920 : (∑ k∈Finset.range 1968,cofactorSizeSlice k)=377497980281129752 :=
  join cofactorSizeSlice 1920 48 368887112426386880 8610867854742872 cofactorSizePrefix1872 cofactorSizeChunk1920
private theorem cofactorSizeChunk1968 : (∑ k∈Finset.range 48,cofactorSizeSlice (1968+k))=8580963736857944 := by decide +kernel
private theorem cofactorSizePrefix1968 : (∑ k∈Finset.range 2016,cofactorSizeSlice k)=386078944017987696 :=
  join cofactorSizeSlice 1968 48 377497980281129752 8580963736857944 cofactorSizePrefix1920 cofactorSizeChunk1968
private theorem cofactorSizeChunk2016 : (∑ k∈Finset.range 48,cofactorSizeSlice (2016+k))=8551053610399064 := by decide +kernel
private theorem cofactorSizePrefix2016 : (∑ k∈Finset.range 2064,cofactorSizeSlice k)=394629997628386760 :=
  join cofactorSizeSlice 2016 48 386078944017987696 8551053610399064 cofactorSizePrefix1968 cofactorSizeChunk2016
private theorem cofactorSizeChunk2064 : (∑ k∈Finset.range 48,cofactorSizeSlice (2064+k))=8521137475366232 := by decide +kernel
private theorem cofactorSizePrefix2064 : (∑ k∈Finset.range 2112,cofactorSizeSlice k)=403151135103752992 :=
  join cofactorSizeSlice 2064 48 394629997628386760 8521137475366232 cofactorSizePrefix2016 cofactorSizeChunk2064
private theorem cofactorSizeChunk2112 : (∑ k∈Finset.range 48,cofactorSizeSlice (2112+k))=8491215331759448 := by decide +kernel
private theorem cofactorSizePrefix2112 : (∑ k∈Finset.range 2160,cofactorSizeSlice k)=411642350435512440 :=
  join cofactorSizeSlice 2112 48 403151135103752992 8491215331759448 cofactorSizePrefix2064 cofactorSizeChunk2112
private theorem cofactorSizeChunk2160 : (∑ k∈Finset.range 48,cofactorSizeSlice (2160+k))=8461287179578712 := by decide +kernel
private theorem cofactorSizePrefix2160 : (∑ k∈Finset.range 2208,cofactorSizeSlice k)=420103637615091152 :=
  join cofactorSizeSlice 2160 48 411642350435512440 8461287179578712 cofactorSizePrefix2112 cofactorSizeChunk2160
private theorem cofactorSizeChunk2208 : (∑ k∈Finset.range 48,cofactorSizeSlice (2208+k))=8431353018824024 := by decide +kernel
private theorem cofactorSizePrefix2208 : (∑ k∈Finset.range 2256,cofactorSizeSlice k)=428534990633915176 :=
  join cofactorSizeSlice 2208 48 420103637615091152 8431353018824024 cofactorSizePrefix2160 cofactorSizeChunk2208
private theorem cofactorSizeChunk2256 : (∑ k∈Finset.range 48,cofactorSizeSlice (2256+k))=8401412849495384 := by decide +kernel
private theorem cofactorSizePrefix2256 : (∑ k∈Finset.range 2304,cofactorSizeSlice k)=436936403483410560 :=
  join cofactorSizeSlice 2256 48 428534990633915176 8401412849495384 cofactorSizePrefix2208 cofactorSizeChunk2256
private theorem cofactorSizeChunk2304 : (∑ k∈Finset.range 48,cofactorSizeSlice (2304+k))=8371466671592792 := by decide +kernel
private theorem cofactorSizePrefix2304 : (∑ k∈Finset.range 2352,cofactorSizeSlice k)=445307870155003352 :=
  join cofactorSizeSlice 2304 48 436936403483410560 8371466671592792 cofactorSizePrefix2256 cofactorSizeChunk2304
private theorem cofactorSizeChunk2352 : (∑ k∈Finset.range 48,cofactorSizeSlice (2352+k))=8341514485116248 := by decide +kernel
private theorem cofactorSizePrefix2352 : (∑ k∈Finset.range 2400,cofactorSizeSlice k)=453649384640119600 :=
  join cofactorSizeSlice 2352 48 445307870155003352 8341514485116248 cofactorSizePrefix2304 cofactorSizeChunk2352
private theorem cofactorSizeChunk2400 : (∑ k∈Finset.range 48,cofactorSizeSlice (2400+k))=8311556290065752 := by decide +kernel
private theorem cofactorSizePrefix2400 : (∑ k∈Finset.range 2448,cofactorSizeSlice k)=461960940930185352 :=
  join cofactorSizeSlice 2400 48 453649384640119600 8311556290065752 cofactorSizePrefix2352 cofactorSizeChunk2400
private theorem cofactorSizeChunk2448 : (∑ k∈Finset.range 48,cofactorSizeSlice (2448+k))=8281592086441304 := by decide +kernel
private theorem cofactorSizePrefix2448 : (∑ k∈Finset.range 2496,cofactorSizeSlice k)=470242533016626656 :=
  join cofactorSizeSlice 2448 48 461960940930185352 8281592086441304 cofactorSizePrefix2400 cofactorSizeChunk2448
private theorem cofactorSizeChunk2496 : (∑ k∈Finset.range 48,cofactorSizeSlice (2496+k))=8251621874242904 := by decide +kernel
private theorem cofactorSizePrefix2496 : (∑ k∈Finset.range 2544,cofactorSizeSlice k)=478494154890869560 :=
  join cofactorSizeSlice 2496 48 470242533016626656 8251621874242904 cofactorSizePrefix2448 cofactorSizeChunk2496
private theorem cofactorSizeChunk2544 : (∑ k∈Finset.range 48,cofactorSizeSlice (2544+k))=8221645653470552 := by decide +kernel
private theorem cofactorSizePrefix2544 : (∑ k∈Finset.range 2592,cofactorSizeSlice k)=486715800544340112 :=
  join cofactorSizeSlice 2544 48 478494154890869560 8221645653470552 cofactorSizePrefix2496 cofactorSizeChunk2544
private theorem cofactorSizeChunk2592 : (∑ k∈Finset.range 48,cofactorSizeSlice (2592+k))=8191663424124248 := by decide +kernel
private theorem cofactorSizePrefix2592 : (∑ k∈Finset.range 2640,cofactorSizeSlice k)=494907463968464360 :=
  join cofactorSizeSlice 2592 48 486715800544340112 8191663424124248 cofactorSizePrefix2544 cofactorSizeChunk2592
private theorem cofactorSizeChunk2640 : (∑ k∈Finset.range 48,cofactorSizeSlice (2640+k))=8161675186203992 := by decide +kernel
private theorem cofactorSizePrefix2640 : (∑ k∈Finset.range 2688,cofactorSizeSlice k)=503069139154668352 :=
  join cofactorSizeSlice 2640 48 494907463968464360 8161675186203992 cofactorSizePrefix2592 cofactorSizeChunk2640
private theorem cofactorSizeChunk2688 : (∑ k∈Finset.range 48,cofactorSizeSlice (2688+k))=8131680939709784 := by decide +kernel
private theorem cofactorSizePrefix2688 : (∑ k∈Finset.range 2736,cofactorSizeSlice k)=511200820094378136 :=
  join cofactorSizeSlice 2688 48 503069139154668352 8131680939709784 cofactorSizePrefix2640 cofactorSizeChunk2688
private theorem cofactorSizeChunk2736 : (∑ k∈Finset.range 48,cofactorSizeSlice (2736+k))=8101680684641624 := by decide +kernel
private theorem cofactorSizePrefix2736 : (∑ k∈Finset.range 2784,cofactorSizeSlice k)=519302500779019760 :=
  join cofactorSizeSlice 2736 48 511200820094378136 8101680684641624 cofactorSizePrefix2688 cofactorSizeChunk2736
private theorem cofactorSizeChunk2784 : (∑ k∈Finset.range 48,cofactorSizeSlice (2784+k))=8071674420999512 := by decide +kernel
private theorem cofactorSizePrefix2784 : (∑ k∈Finset.range 2832,cofactorSizeSlice k)=527374175200019272 :=
  join cofactorSizeSlice 2784 48 519302500779019760 8071674420999512 cofactorSizePrefix2736 cofactorSizeChunk2784
private theorem cofactorSizeChunk2832 : (∑ k∈Finset.range 48,cofactorSizeSlice (2832+k))=8041662148783448 := by decide +kernel
private theorem cofactorSizePrefix2832 : (∑ k∈Finset.range 2880,cofactorSizeSlice k)=535415837348802720 :=
  join cofactorSizeSlice 2832 48 527374175200019272 8041662148783448 cofactorSizePrefix2784 cofactorSizeChunk2832
private theorem cofactorSizeChunk2880 : (∑ k∈Finset.range 48,cofactorSizeSlice (2880+k))=8011643867993432 := by decide +kernel
private theorem cofactorSizePrefix2880 : (∑ k∈Finset.range 2928,cofactorSizeSlice k)=543427481216796152 :=
  join cofactorSizeSlice 2880 48 535415837348802720 8011643867993432 cofactorSizePrefix2832 cofactorSizeChunk2880
private theorem cofactorSizeChunk2928 : (∑ k∈Finset.range 48,cofactorSizeSlice (2928+k))=7981619578629464 := by decide +kernel
private theorem cofactorSizePrefix2928 : (∑ k∈Finset.range 2976,cofactorSizeSlice k)=551409100795425616 :=
  join cofactorSizeSlice 2928 48 543427481216796152 7981619578629464 cofactorSizePrefix2880 cofactorSizeChunk2928
private theorem cofactorSizeChunk2976 : (∑ k∈Finset.range 48,cofactorSizeSlice (2976+k))=7951589280691544 := by decide +kernel
private theorem cofactorSizePrefix2976 : (∑ k∈Finset.range 3024,cofactorSizeSlice k)=559360690076117160 :=
  join cofactorSizeSlice 2976 48 551409100795425616 7951589280691544 cofactorSizePrefix2928 cofactorSizeChunk2976
private theorem cofactorSizeChunk3024 : (∑ k∈Finset.range 48,cofactorSizeSlice (3024+k))=7921552974179672 := by decide +kernel
private theorem cofactorSizePrefix3024 : (∑ k∈Finset.range 3072,cofactorSizeSlice k)=567282243050296832 :=
  join cofactorSizeSlice 3024 48 559360690076117160 7921552974179672 cofactorSizePrefix2976 cofactorSizeChunk3024
private theorem cofactorSizeChunk3072 : (∑ k∈Finset.range 48,cofactorSizeSlice (3072+k))=7891510659093848 := by decide +kernel
private theorem cofactorSizePrefix3072 : (∑ k∈Finset.range 3120,cofactorSizeSlice k)=575173753709390680 :=
  join cofactorSizeSlice 3072 48 567282243050296832 7891510659093848 cofactorSizePrefix3024 cofactorSizeChunk3072
private theorem cofactorSizeChunk3120 : (∑ k∈Finset.range 48,cofactorSizeSlice (3120+k))=7861462335434072 := by decide +kernel
private theorem cofactorSizePrefix3120 : (∑ k∈Finset.range 3168,cofactorSizeSlice k)=583035216044824752 :=
  join cofactorSizeSlice 3120 48 575173753709390680 7861462335434072 cofactorSizePrefix3072 cofactorSizeChunk3120
private theorem cofactorSizeChunk3168 : (∑ k∈Finset.range 48,cofactorSizeSlice (3168+k))=7831408003200344 := by decide +kernel
private theorem cofactorSizePrefix3168 : (∑ k∈Finset.range 3216,cofactorSizeSlice k)=590866624048025096 :=
  join cofactorSizeSlice 3168 48 583035216044824752 7831408003200344 cofactorSizePrefix3120 cofactorSizeChunk3168
private theorem cofactorSizeChunk3216 : (∑ k∈Finset.range 48,cofactorSizeSlice (3216+k))=7801347662392664 := by decide +kernel
private theorem cofactorSizePrefix3216 : (∑ k∈Finset.range 3264,cofactorSizeSlice k)=598667971710417760 :=
  join cofactorSizeSlice 3216 48 590866624048025096 7801347662392664 cofactorSizePrefix3168 cofactorSizeChunk3216
private theorem cofactorSizeChunk3264 : (∑ k∈Finset.range 48,cofactorSizeSlice (3264+k))=7690492518644337 := by decide +kernel
private theorem cofactorSizePrefix3264 : (∑ k∈Finset.range 3312,cofactorSizeSlice k)=606358464229062097 :=
  join cofactorSizeSlice 3264 48 598667971710417760 7690492518644337 cofactorSizePrefix3216 cofactorSizeChunk3264
private theorem cofactorSize : shearCount 1048575 29531366302 3311 24551 108662=606358464229062097 :=
  (fastShearCount_eq 1048575 29531366302 3311 24551 108662 (by decide)).trans (show fastShearCount 1048575 29531366302 3311 24551 108662=606358464229062097 from cofactorSizePrefix3264)

private def cofactorGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 29531366302 3311 24551 108662 k r 1 0
private theorem cofactorGradeChunk0 : (∑ k∈Finset.range 48,cofactorGradeSlice (0+k))=89518223050553141704 := by decide +kernel
private theorem cofactorGradePrefix0 : (∑ k∈Finset.range 48,cofactorGradeSlice k)=89518223050553141704 :=
  by simpa only [Nat.zero_add] using cofactorGradeChunk0
private theorem cofactorGradeChunk48 : (∑ k∈Finset.range 48,cofactorGradeSlice (48+k))=89622391870379258440 := by decide +kernel
private theorem cofactorGradePrefix48 : (∑ k∈Finset.range 96,cofactorGradeSlice k)=179140614920932400144 :=
  join cofactorGradeSlice 48 48 89518223050553141704 89622391870379258440 cofactorGradePrefix0 cofactorGradeChunk48
private theorem cofactorGradeChunk96 : (∑ k∈Finset.range 48,cofactorGradeSlice (96+k))=89723565162901752520 := by decide +kernel
private theorem cofactorGradePrefix96 : (∑ k∈Finset.range 144,cofactorGradeSlice k)=268864180083834152664 :=
  join cofactorGradeSlice 96 48 179140614920932400144 89723565162901752520 cofactorGradePrefix48 cofactorGradeChunk96
private theorem cofactorGradeChunk144 : (∑ k∈Finset.range 48,cofactorGradeSlice (144+k))=89821742351297524552 := by decide +kernel
private theorem cofactorGradePrefix144 : (∑ k∈Finset.range 192,cofactorGradeSlice k)=358685922435131677216 :=
  join cofactorGradeSlice 144 48 268864180083834152664 89821742351297524552 cofactorGradePrefix96 cofactorGradeChunk144
private theorem cofactorGradeChunk192 : (∑ k∈Finset.range 48,cofactorGradeSlice (192+k))=89916922858743475144 := by decide +kernel
private theorem cofactorGradePrefix192 : (∑ k∈Finset.range 240,cofactorGradeSlice k)=448602845293875152360 :=
  join cofactorGradeSlice 192 48 358685922435131677216 89916922858743475144 cofactorGradePrefix144 cofactorGradeChunk192
private theorem cofactorGradeChunk240 : (∑ k∈Finset.range 48,cofactorGradeSlice (240+k))=90009106108416504904 := by decide +kernel
private theorem cofactorGradePrefix240 : (∑ k∈Finset.range 288,cofactorGradeSlice k)=538611951402291657264 :=
  join cofactorGradeSlice 240 48 448602845293875152360 90009106108416504904 cofactorGradePrefix192 cofactorGradeChunk240
private theorem cofactorGradeChunk288 : (∑ k∈Finset.range 48,cofactorGradeSlice (288+k))=90098291523493514440 := by decide +kernel
private theorem cofactorGradePrefix288 : (∑ k∈Finset.range 336,cofactorGradeSlice k)=628710242925785171704 :=
  join cofactorGradeSlice 288 48 538611951402291657264 90098291523493514440 cofactorGradePrefix240 cofactorGradeChunk288
private theorem cofactorGradeChunk336 : (∑ k∈Finset.range 48,cofactorGradeSlice (336+k))=90184478527151404360 := by decide +kernel
private theorem cofactorGradePrefix336 : (∑ k∈Finset.range 384,cofactorGradeSlice k)=718894721452936576064 :=
  join cofactorGradeSlice 336 48 628710242925785171704 90184478527151404360 cofactorGradePrefix288 cofactorGradeChunk336
private theorem cofactorGradeChunk384 : (∑ k∈Finset.range 48,cofactorGradeSlice (384+k))=90267666542567075272 := by decide +kernel
private theorem cofactorGradePrefix384 : (∑ k∈Finset.range 432,cofactorGradeSlice k)=809162387995503651336 :=
  join cofactorGradeSlice 384 48 718894721452936576064 90267666542567075272 cofactorGradePrefix336 cofactorGradeChunk384
private theorem cofactorGradeChunk432 : (∑ k∈Finset.range 48,cofactorGradeSlice (432+k))=90347854992917427784 := by decide +kernel
private theorem cofactorGradePrefix432 : (∑ k∈Finset.range 480,cofactorGradeSlice k)=899510242988421079120 :=
  join cofactorGradeSlice 432 48 809162387995503651336 90347854992917427784 cofactorGradePrefix384 cofactorGradeChunk432
private theorem cofactorGradeChunk480 : (∑ k∈Finset.range 48,cofactorGradeSlice (480+k))=90425043301379362504 := by decide +kernel
private theorem cofactorGradePrefix480 : (∑ k∈Finset.range 528,cofactorGradeSlice k)=989935286289800441624 :=
  join cofactorGradeSlice 480 48 899510242988421079120 90425043301379362504 cofactorGradePrefix432 cofactorGradeChunk480
private theorem cofactorGradeChunk528 : (∑ k∈Finset.range 48,cofactorGradeSlice (528+k))=90499230891129780040 := by decide +kernel
private theorem cofactorGradePrefix528 : (∑ k∈Finset.range 576,cofactorGradeSlice k)=1080434517180930221664 :=
  join cofactorGradeSlice 528 48 989935286289800441624 90499230891129780040 cofactorGradePrefix480 cofactorGradeChunk528
private theorem cofactorGradeChunk576 : (∑ k∈Finset.range 48,cofactorGradeSlice (576+k))=90570417185345581000 := by decide +kernel
private theorem cofactorGradePrefix576 : (∑ k∈Finset.range 624,cofactorGradeSlice k)=1171004934366275802664 :=
  join cofactorGradeSlice 576 48 1080434517180930221664 90570417185345581000 cofactorGradePrefix528 cofactorGradeChunk576
private theorem cofactorGradeChunk624 : (∑ k∈Finset.range 48,cofactorGradeSlice (624+k))=90638601607203665992 := by decide +kernel
private theorem cofactorGradePrefix624 : (∑ k∈Finset.range 672,cofactorGradeSlice k)=1261643535973479468656 :=
  join cofactorGradeSlice 624 48 1171004934366275802664 90638601607203665992 cofactorGradePrefix576 cofactorGradeChunk624
private theorem cofactorGradeChunk672 : (∑ k∈Finset.range 48,cofactorGradeSlice (672+k))=90703783579880935624 := by decide +kernel
private theorem cofactorGradePrefix672 : (∑ k∈Finset.range 720,cofactorGradeSlice k)=1352347319553360404280 :=
  join cofactorGradeSlice 672 48 1261643535973479468656 90703783579880935624 cofactorGradePrefix624 cofactorGradeChunk672
private theorem cofactorGradeChunk720 : (∑ k∈Finset.range 48,cofactorGradeSlice (720+k))=90765962526554290504 := by decide +kernel
private theorem cofactorGradePrefix720 : (∑ k∈Finset.range 768,cofactorGradeSlice k)=1443113282079914694784 :=
  join cofactorGradeSlice 720 48 1352347319553360404280 90765962526554290504 cofactorGradePrefix672 cofactorGradeChunk720
private theorem cofactorGradeChunk768 : (∑ k∈Finset.range 48,cofactorGradeSlice (768+k))=90825137870400631240 := by decide +kernel
private theorem cofactorGradePrefix768 : (∑ k∈Finset.range 816,cofactorGradeSlice k)=1533938419950315326024 :=
  join cofactorGradeSlice 768 48 1443113282079914694784 90825137870400631240 cofactorGradePrefix720 cofactorGradeChunk768
private theorem cofactorGradeChunk816 : (∑ k∈Finset.range 48,cofactorGradeSlice (816+k))=90881309034596858440 := by decide +kernel
private theorem cofactorGradePrefix816 : (∑ k∈Finset.range 864,cofactorGradeSlice k)=1624819728984912184464 :=
  join cofactorGradeSlice 816 48 1533938419950315326024 90881309034596858440 cofactorGradePrefix768 cofactorGradeChunk816
private theorem cofactorGradeChunk864 : (∑ k∈Finset.range 48,cofactorGradeSlice (864+k))=90934475442319872712 := by decide +kernel
private theorem cofactorGradePrefix864 : (∑ k∈Finset.range 912,cofactorGradeSlice k)=1715754204427232057176 :=
  join cofactorGradeSlice 864 48 1624819728984912184464 90934475442319872712 cofactorGradePrefix816 cofactorGradeChunk864
private theorem cofactorGradeChunk912 : (∑ k∈Finset.range 48,cofactorGradeSlice (912+k))=90984636516746574664 := by decide +kernel
private theorem cofactorGradePrefix912 : (∑ k∈Finset.range 960,cofactorGradeSlice k)=1806738840943978631840 :=
  join cofactorGradeSlice 912 48 1715754204427232057176 90984636516746574664 cofactorGradePrefix864 cofactorGradeChunk912
private theorem cofactorGradeChunk960 : (∑ k∈Finset.range 48,cofactorGradeSlice (960+k))=91031791681053864904 := by decide +kernel
private theorem cofactorGradePrefix960 : (∑ k∈Finset.range 1008,cofactorGradeSlice k)=1897770632625032496744 :=
  join cofactorGradeSlice 960 48 1806738840943978631840 91031791681053864904 cofactorGradePrefix912 cofactorGradeChunk960
private theorem cofactorGradeChunk1008 : (∑ k∈Finset.range 48,cofactorGradeSlice (1008+k))=91075940358418644040 := by decide +kernel
private theorem cofactorGradePrefix1008 : (∑ k∈Finset.range 1056,cofactorGradeSlice k)=1988846572983451140784 :=
  join cofactorGradeSlice 1008 48 1897770632625032496744 91075940358418644040 cofactorGradePrefix960 cofactorGradeChunk1008
private theorem cofactorGradeChunk1056 : (∑ k∈Finset.range 48,cofactorGradeSlice (1056+k))=91117081972017812680 := by decide +kernel
private theorem cofactorGradePrefix1056 : (∑ k∈Finset.range 1104,cofactorGradeSlice k)=2079963654955468953464 :=
  join cofactorGradeSlice 1056 48 1988846572983451140784 91117081972017812680 cofactorGradePrefix1008 cofactorGradeChunk1056
private theorem cofactorGradeChunk1104 : (∑ k∈Finset.range 48,cofactorGradeSlice (1104+k))=91155215945028271432 := by decide +kernel
private theorem cofactorGradePrefix1104 : (∑ k∈Finset.range 1152,cofactorGradeSlice k)=2171118870900497224896 :=
  join cofactorGradeSlice 1104 48 2079963654955468953464 91155215945028271432 cofactorGradePrefix1056 cofactorGradeChunk1104
private theorem cofactorGradeChunk1152 : (∑ k∈Finset.range 48,cofactorGradeSlice (1152+k))=91190341700626920904 := by decide +kernel
private theorem cofactorGradePrefix1152 : (∑ k∈Finset.range 1200,cofactorGradeSlice k)=2262309212601124145800 :=
  join cofactorGradeSlice 1152 48 2171118870900497224896 91190341700626920904 cofactorGradePrefix1104 cofactorGradeChunk1152
private theorem cofactorGradeChunk1200 : (∑ k∈Finset.range 48,cofactorGradeSlice (1200+k))=91222458661990661704 := by decide +kernel
private theorem cofactorGradePrefix1200 : (∑ k∈Finset.range 1248,cofactorGradeSlice k)=2353531671263114807504 :=
  join cofactorGradeSlice 1200 48 2262309212601124145800 91222458661990661704 cofactorGradePrefix1152 cofactorGradeChunk1200
private theorem cofactorGradeChunk1248 : (∑ k∈Finset.range 48,cofactorGradeSlice (1248+k))=91251566252296394440 := by decide +kernel
private theorem cofactorGradePrefix1248 : (∑ k∈Finset.range 1296,cofactorGradeSlice k)=2444783237515411201944 :=
  join cofactorGradeSlice 1248 48 2353531671263114807504 91251566252296394440 cofactorGradePrefix1200 cofactorGradeChunk1248
private theorem cofactorGradeChunk1296 : (∑ k∈Finset.range 48,cofactorGradeSlice (1296+k))=91277663894721019720 := by decide +kernel
private theorem cofactorGradePrefix1296 : (∑ k∈Finset.range 1344,cofactorGradeSlice k)=2536060901410132221664 :=
  join cofactorGradeSlice 1296 48 2444783237515411201944 91277663894721019720 cofactorGradePrefix1248 cofactorGradeChunk1296
private theorem cofactorGradeChunk1344 : (∑ k∈Finset.range 48,cofactorGradeSlice (1344+k))=91300751012441438152 := by decide +kernel
private theorem cofactorGradePrefix1344 : (∑ k∈Finset.range 1392,cofactorGradeSlice k)=2627361652422573659816 :=
  join cofactorGradeSlice 1344 48 2536060901410132221664 91300751012441438152 cofactorGradePrefix1296 cofactorGradeChunk1344
private theorem cofactorGradeChunk1392 : (∑ k∈Finset.range 48,cofactorGradeSlice (1392+k))=91320827028634550344 := by decide +kernel
private theorem cofactorGradePrefix1392 : (∑ k∈Finset.range 1440,cofactorGradeSlice k)=2718682479451208210160 :=
  join cofactorGradeSlice 1392 48 2627361652422573659816 91320827028634550344 cofactorGradePrefix1344 cofactorGradeChunk1392
private theorem cofactorGradeChunk1440 : (∑ k∈Finset.range 48,cofactorGradeSlice (1440+k))=91337891366477256904 := by decide +kernel
private theorem cofactorGradePrefix1440 : (∑ k∈Finset.range 1488,cofactorGradeSlice k)=2810020370817685467064 :=
  join cofactorGradeSlice 1440 48 2718682479451208210160 91337891366477256904 cofactorGradePrefix1392 cofactorGradeChunk1440
private theorem cofactorGradeChunk1488 : (∑ k∈Finset.range 48,cofactorGradeSlice (1488+k))=91351943449146458440 := by decide +kernel
private theorem cofactorGradePrefix1488 : (∑ k∈Finset.range 1536,cofactorGradeSlice k)=2901372314266831925504 :=
  join cofactorGradeSlice 1488 48 2810020370817685467064 91351943449146458440 cofactorGradePrefix1440 cofactorGradeChunk1488
private theorem cofactorGradeChunk1536 : (∑ k∈Finset.range 48,cofactorGradeSlice (1536+k))=91362982699819055560 := by decide +kernel
private theorem cofactorGradePrefix1536 : (∑ k∈Finset.range 1584,cofactorGradeSlice k)=2992735296966650981064 :=
  join cofactorGradeSlice 1536 48 2901372314266831925504 91362982699819055560 cofactorGradePrefix1488 cofactorGradeChunk1536
private theorem cofactorGradeChunk1584 : (∑ k∈Finset.range 48,cofactorGradeSlice (1584+k))=91371008541671948872 := by decide +kernel
private theorem cofactorGradePrefix1584 : (∑ k∈Finset.range 1632,cofactorGradeSlice k)=3084106305508322929936 :=
  join cofactorGradeSlice 1584 48 2992735296966650981064 91371008541671948872 cofactorGradePrefix1536 cofactorGradeChunk1584
private theorem cofactorGradeChunk1632 : (∑ k∈Finset.range 48,cofactorGradeSlice (1632+k))=91376020397882038984 := by decide +kernel
private theorem cofactorGradePrefix1632 : (∑ k∈Finset.range 1680,cofactorGradeSlice k)=3175482325906204968920 :=
  join cofactorGradeSlice 1632 48 3084106305508322929936 91376020397882038984 cofactorGradePrefix1584 cofactorGradeChunk1632
private theorem cofactorGradeChunk1680 : (∑ k∈Finset.range 48,cofactorGradeSlice (1680+k))=91378017691626226504 := by decide +kernel
private theorem cofactorGradePrefix1680 : (∑ k∈Finset.range 1728,cofactorGradeSlice k)=3266860343597831195424 :=
  join cofactorGradeSlice 1680 48 3175482325906204968920 91378017691626226504 cofactorGradePrefix1632 cofactorGradeChunk1680
private theorem cofactorGradeChunk1728 : (∑ k∈Finset.range 48,cofactorGradeSlice (1728+k))=91376999846081412040 := by decide +kernel
private theorem cofactorGradePrefix1728 : (∑ k∈Finset.range 1776,cofactorGradeSlice k)=3358237343443912607464 :=
  join cofactorGradeSlice 1728 48 3266860343597831195424 91376999846081412040 cofactorGradePrefix1680 cofactorGradeChunk1728
private theorem cofactorGradeChunk1776 : (∑ k∈Finset.range 48,cofactorGradeSlice (1776+k))=91372966284424496200 := by decide +kernel
private theorem cofactorGradePrefix1776 : (∑ k∈Finset.range 1824,cofactorGradeSlice k)=3449610309728337103664 :=
  join cofactorGradeSlice 1776 48 3358237343443912607464 91372966284424496200 cofactorGradePrefix1728 cofactorGradeChunk1776
private theorem cofactorGradeChunk1824 : (∑ k∈Finset.range 48,cofactorGradeSlice (1824+k))=91365916429832379592 := by decide +kernel
private theorem cofactorGradePrefix1824 : (∑ k∈Finset.range 1872,cofactorGradeSlice k)=3540976226158169483256 :=
  join cofactorGradeSlice 1824 48 3449610309728337103664 91365916429832379592 cofactorGradePrefix1776 cofactorGradeChunk1824
private theorem cofactorGradeChunk1872 : (∑ k∈Finset.range 48,cofactorGradeSlice (1872+k))=91355849705481962824 := by decide +kernel
private theorem cofactorGradePrefix1872 : (∑ k∈Finset.range 1920,cofactorGradeSlice k)=3632332075863651446080 :=
  join cofactorGradeSlice 1872 48 3540976226158169483256 91355849705481962824 cofactorGradePrefix1824 cofactorGradeChunk1872
private theorem cofactorGradeChunk1920 : (∑ k∈Finset.range 48,cofactorGradeSlice (1920+k))=91342765534550146504 := by decide +kernel
private theorem cofactorGradePrefix1920 : (∑ k∈Finset.range 1968,cofactorGradeSlice k)=3723674841398201592584 :=
  join cofactorGradeSlice 1920 48 3632332075863651446080 91342765534550146504 cofactorGradePrefix1872 cofactorGradeChunk1920
private theorem cofactorGradeChunk1968 : (∑ k∈Finset.range 48,cofactorGradeSlice (1968+k))=91326663340213831240 := by decide +kernel
private theorem cofactorGradePrefix1968 : (∑ k∈Finset.range 2016,cofactorGradeSlice k)=3815001504738415423824 :=
  join cofactorGradeSlice 1968 48 3723674841398201592584 91326663340213831240 cofactorGradePrefix1920 cofactorGradeChunk1968
private theorem cofactorGradeChunk2016 : (∑ k∈Finset.range 48,cofactorGradeSlice (2016+k))=91307542545649917640 := by decide +kernel
private theorem cofactorGradePrefix2016 : (∑ k∈Finset.range 2064,cofactorGradeSlice k)=3906309047284065341464 :=
  join cofactorGradeSlice 2016 48 3815001504738415423824 91307542545649917640 cofactorGradePrefix1968 cofactorGradeChunk2016
private theorem cofactorGradeChunk2064 : (∑ k∈Finset.range 48,cofactorGradeSlice (2064+k))=91285402574035306312 := by decide +kernel
private theorem cofactorGradePrefix2064 : (∑ k∈Finset.range 2112,cofactorGradeSlice k)=3997594449858100647776 :=
  join cofactorGradeSlice 2064 48 3906309047284065341464 91285402574035306312 cofactorGradePrefix2016 cofactorGradeChunk2064
private theorem cofactorGradeChunk2112 : (∑ k∈Finset.range 48,cofactorGradeSlice (2112+k))=91260242848546897864 := by decide +kernel
private theorem cofactorGradePrefix2112 : (∑ k∈Finset.range 2160,cofactorGradeSlice k)=4088854692706647545640 :=
  join cofactorGradeSlice 2112 48 3997594449858100647776 91260242848546897864 cofactorGradePrefix2064 cofactorGradeChunk2112
private theorem cofactorGradeChunk2160 : (∑ k∈Finset.range 48,cofactorGradeSlice (2160+k))=91232062792361592904 := by decide +kernel
private theorem cofactorGradePrefix2160 : (∑ k∈Finset.range 2208,cofactorGradeSlice k)=4180086755499009138544 :=
  join cofactorGradeSlice 2160 48 4088854692706647545640 91232062792361592904 cofactorGradePrefix2112 cofactorGradeChunk2160
private theorem cofactorGradeChunk2208 : (∑ k∈Finset.range 48,cofactorGradeSlice (2208+k))=91200861828656292040 := by decide +kernel
private theorem cofactorGradePrefix2208 : (∑ k∈Finset.range 2256,cofactorGradeSlice k)=4271287617327665430584 :=
  join cofactorGradeSlice 2208 48 4180086755499009138544 91200861828656292040 cofactorGradePrefix2160 cofactorGradeChunk2208
private theorem cofactorGradeChunk2256 : (∑ k∈Finset.range 48,cofactorGradeSlice (2256+k))=91166639380607895880 := by decide +kernel
private theorem cofactorGradePrefix2256 : (∑ k∈Finset.range 2304,cofactorGradeSlice k)=4362454256708273326464 :=
  join cofactorGradeSlice 2256 48 4271287617327665430584 91166639380607895880 cofactorGradePrefix2208 cofactorGradeChunk2256
private theorem cofactorGradeChunk2304 : (∑ k∈Finset.range 48,cofactorGradeSlice (2304+k))=91129394871393305032 := by decide +kernel
private theorem cofactorGradePrefix2304 : (∑ k∈Finset.range 2352,cofactorGradeSlice k)=4453583651579666631496 :=
  join cofactorGradeSlice 2304 48 4362454256708273326464 91129394871393305032 cofactorGradePrefix2256 cofactorGradeChunk2304
private theorem cofactorGradeChunk2352 : (∑ k∈Finset.range 48,cofactorGradeSlice (2352+k))=91089127724189420104 := by decide +kernel
private theorem cofactorGradePrefix2352 : (∑ k∈Finset.range 2400,cofactorGradeSlice k)=4544672779303856051600 :=
  join cofactorGradeSlice 2352 48 4453583651579666631496 91089127724189420104 cofactorGradePrefix2304 cofactorGradeChunk2352
private theorem cofactorGradeChunk2400 : (∑ k∈Finset.range 48,cofactorGradeSlice (2400+k))=91045837362173141704 := by decide +kernel
private theorem cofactorGradePrefix2400 : (∑ k∈Finset.range 2448,cofactorGradeSlice k)=4635718616666029193304 :=
  join cofactorGradeSlice 2400 48 4544672779303856051600 91045837362173141704 cofactorGradePrefix2352 cofactorGradeChunk2400
private theorem cofactorGradeChunk2448 : (∑ k∈Finset.range 48,cofactorGradeSlice (2448+k))=90999523208521370440 := by decide +kernel
private theorem cofactorGradePrefix2448 : (∑ k∈Finset.range 2496,cofactorGradeSlice k)=4726718139874550563744 :=
  join cofactorGradeSlice 2448 48 4635718616666029193304 90999523208521370440 cofactorGradePrefix2400 cofactorGradeChunk2448
private theorem cofactorGradeChunk2496 : (∑ k∈Finset.range 48,cofactorGradeSlice (2496+k))=90950184686411006920 := by decide +kernel
private theorem cofactorGradePrefix2496 : (∑ k∈Finset.range 2544,cofactorGradeSlice k)=4817668324560961570664 :=
  join cofactorGradeSlice 2496 48 4726718139874550563744 90950184686411006920 cofactorGradePrefix2448 cofactorGradeChunk2496
private theorem cofactorGradeChunk2544 : (∑ k∈Finset.range 48,cofactorGradeSlice (2544+k))=90897821219018951752 := by decide +kernel
private theorem cofactorGradePrefix2544 : (∑ k∈Finset.range 2592,cofactorGradeSlice k)=4908566145779980522416 :=
  join cofactorGradeSlice 2544 48 4817668324560961570664 90897821219018951752 cofactorGradePrefix2496 cofactorGradeChunk2544
private theorem cofactorGradeChunk2592 : (∑ k∈Finset.range 48,cofactorGradeSlice (2592+k))=90842432229522105544 := by decide +kernel
private theorem cofactorGradePrefix2592 : (∑ k∈Finset.range 2640,cofactorGradeSlice k)=4999408578009502627960 :=
  join cofactorGradeSlice 2592 48 4908566145779980522416 90842432229522105544 cofactorGradePrefix2544 cofactorGradeChunk2592
private theorem cofactorGradeChunk2640 : (∑ k∈Finset.range 48,cofactorGradeSlice (2640+k))=90784017141097368904 := by decide +kernel
private theorem cofactorGradePrefix2640 : (∑ k∈Finset.range 2688,cofactorGradeSlice k)=5090192595150599996864 :=
  join cofactorGradeSlice 2640 48 4999408578009502627960 90784017141097368904 cofactorGradePrefix2592 cofactorGradeChunk2640
private theorem cofactorGradeChunk2688 : (∑ k∈Finset.range 48,cofactorGradeSlice (2688+k))=90722575376921642440 := by decide +kernel
private theorem cofactorGradePrefix2688 : (∑ k∈Finset.range 2736,cofactorGradeSlice k)=5180915170527521639304 :=
  join cofactorGradeSlice 2688 48 5090192595150599996864 90722575376921642440 cofactorGradePrefix2640 cofactorGradeChunk2688
private theorem cofactorGradeChunk2736 : (∑ k∈Finset.range 48,cofactorGradeSlice (2736+k))=90658106360171826760 := by decide +kernel
private theorem cofactorGradePrefix2736 : (∑ k∈Finset.range 2784,cofactorGradeSlice k)=5271573276887693466064 :=
  join cofactorGradeSlice 2736 48 5180915170527521639304 90658106360171826760 cofactorGradePrefix2688 cofactorGradeChunk2736
private theorem cofactorGradeChunk2784 : (∑ k∈Finset.range 48,cofactorGradeSlice (2784+k))=90590609514024822472 := by decide +kernel
private theorem cofactorGradePrefix2784 : (∑ k∈Finset.range 2832,cofactorGradeSlice k)=5362163886401718288536 :=
  join cofactorGradeSlice 2784 48 5271573276887693466064 90590609514024822472 cofactorGradePrefix2736 cofactorGradeChunk2784
private theorem cofactorGradeChunk2832 : (∑ k∈Finset.range 48,cofactorGradeSlice (2832+k))=90520084261657530184 := by decide +kernel
private theorem cofactorGradePrefix2832 : (∑ k∈Finset.range 2880,cofactorGradeSlice k)=5452683970663375818720 :=
  join cofactorGradeSlice 2832 48 5362163886401718288536 90520084261657530184 cofactorGradePrefix2784 cofactorGradeChunk2832
private theorem cofactorGradeChunk2880 : (∑ k∈Finset.range 48,cofactorGradeSlice (2880+k))=90446530026246850504 := by decide +kernel
private theorem cofactorGradePrefix2880 : (∑ k∈Finset.range 2928,cofactorGradeSlice k)=5543130500689622669224 :=
  join cofactorGradeSlice 2880 48 5452683970663375818720 90446530026246850504 cofactorGradePrefix2832 cofactorGradeChunk2880
private theorem cofactorGradeChunk2928 : (∑ k∈Finset.range 48,cofactorGradeSlice (2928+k))=90369946230969684040 := by decide +kernel
private theorem cofactorGradePrefix2928 : (∑ k∈Finset.range 2976,cofactorGradeSlice k)=5633500446920592353264 :=
  join cofactorGradeSlice 2928 48 5543130500689622669224 90369946230969684040 cofactorGradePrefix2880 cofactorGradeChunk2928
private theorem cofactorGradeChunk2976 : (∑ k∈Finset.range 48,cofactorGradeSlice (2976+k))=90290332299002931400 := by decide +kernel
private theorem cofactorGradePrefix2976 : (∑ k∈Finset.range 3024,cofactorGradeSlice k)=5723790779219595284664 :=
  join cofactorGradeSlice 2976 48 5633500446920592353264 90290332299002931400 cofactorGradePrefix2928 cofactorGradeChunk2976
private theorem cofactorGradeChunk3024 : (∑ k∈Finset.range 48,cofactorGradeSlice (3024+k))=90207687653523493192 := by decide +kernel
private theorem cofactorGradePrefix3024 : (∑ k∈Finset.range 3072,cofactorGradeSlice k)=5813998466873118777856 :=
  join cofactorGradeSlice 3024 48 5723790779219595284664 90207687653523493192 cofactorGradePrefix2976 cofactorGradeChunk3024
private theorem cofactorGradeChunk3072 : (∑ k∈Finset.range 48,cofactorGradeSlice (3072+k))=90122011717708270024 := by decide +kernel
private theorem cofactorGradePrefix3072 : (∑ k∈Finset.range 3120,cofactorGradeSlice k)=5904120478590827047880 :=
  join cofactorGradeSlice 3072 48 5813998466873118777856 90122011717708270024 cofactorGradePrefix3024 cofactorGradeChunk3072
private theorem cofactorGradeChunk3120 : (∑ k∈Finset.range 48,cofactorGradeSlice (3120+k))=90033303914734162504 := by decide +kernel
private theorem cofactorGradePrefix3120 : (∑ k∈Finset.range 3168,cofactorGradeSlice k)=5994153782505561210384 :=
  join cofactorGradeSlice 3120 48 5904120478590827047880 90033303914734162504 cofactorGradePrefix3072 cofactorGradeChunk3120
private theorem cofactorGradeChunk3168 : (∑ k∈Finset.range 48,cofactorGradeSlice (3168+k))=89941563667778071240 := by decide +kernel
private theorem cofactorGradePrefix3168 : (∑ k∈Finset.range 3216,cofactorGradeSlice k)=6084095346173339281624 :=
  join cofactorGradeSlice 3168 48 5994153782505561210384 89941563667778071240 cofactorGradePrefix3120 cofactorGradeChunk3168
private theorem cofactorGradeChunk3216 : (∑ k∈Finset.range 48,cofactorGradeSlice (3216+k))=89846790400016896840 := by decide +kernel
private theorem cofactorGradePrefix3216 : (∑ k∈Finset.range 3264,cofactorGradeSlice k)=6173942136573356178464 :=
  join cofactorGradeSlice 3216 48 6084095346173339281624 89846790400016896840 cofactorGradePrefix3168 cofactorGradeChunk3216
private theorem cofactorGradeChunk3264 : (∑ k∈Finset.range 48,cofactorGradeSlice (3264+k))=88814769595979424814 := by decide +kernel
private theorem cofactorGradePrefix3264 : (∑ k∈Finset.range 3312,cofactorGradeSlice k)=6262756906169335603278 :=
  join cofactorGradeSlice 3264 48 6173942136573356178464 88814769595979424814 cofactorGradePrefix3216 cofactorGradeChunk3264
private theorem cofactorGrade : gradedMoment 1048575 29531366302 3311 24551 108662 1 0=6262756906169335603278 :=
  (fastGradedMoment_eq 1048575 29531366302 3311 24551 108662 1 0 (by decide)).trans (show fastGradedMoment 1048575 29531366302 3311 24551 108662 1 0=6262756906169335603278 from cofactorGradePrefix3264)

private def cofactorPowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 29531366302 3311 24551 108662 k r 0 1
private theorem cofactorPowerChunk0 : (∑ k∈Finset.range 48,cofactorPowerSlice (0+k))=34637376332968 := by decide +kernel
private theorem cofactorPowerPrefix0 : (∑ k∈Finset.range 48,cofactorPowerSlice k)=34637376332968 :=
  by simpa only [Nat.zero_add] using cofactorPowerChunk0
private theorem cofactorPowerChunk48 : (∑ k∈Finset.range 48,cofactorPowerSlice (48+k))=240504401373736 := by decide +kernel
private theorem cofactorPowerPrefix48 : (∑ k∈Finset.range 96,cofactorPowerSlice k)=275141777706704 :=
  join cofactorPowerSlice 48 48 34637376332968 240504401373736 cofactorPowerPrefix0 cofactorPowerChunk48
private theorem cofactorPowerChunk96 : (∑ k∈Finset.range 48,cofactorPowerSlice (96+k))=646607065776040 := by decide +kernel
private theorem cofactorPowerPrefix96 : (∑ k∈Finset.range 144,cofactorPowerSlice k)=921748843482744 :=
  join cofactorPowerSlice 96 48 275141777706704 646607065776040 cofactorPowerPrefix48 cofactorPowerChunk96
private theorem cofactorPowerChunk144 : (∑ k∈Finset.range 48,cofactorPowerSlice (144+k))=1246802282095912 := by decide +kernel
private theorem cofactorPowerPrefix144 : (∑ k∈Finset.range 192,cofactorPowerSlice k)=2168551125578656 :=
  join cofactorPowerSlice 144 48 921748843482744 1246802282095912 cofactorPowerPrefix96 cofactorPowerChunk144
private theorem cofactorPowerChunk192 : (∑ k∈Finset.range 48,cofactorPowerSlice (192+k))=2034946962889384 := by decide +kernel
private theorem cofactorPowerPrefix192 : (∑ k∈Finset.range 240,cofactorPowerSlice k)=4203498088468040 :=
  join cofactorPowerSlice 192 48 2168551125578656 2034946962889384 cofactorPowerPrefix144 cofactorPowerChunk192
private theorem cofactorPowerChunk240 : (∑ k∈Finset.range 48,cofactorPowerSlice (240+k))=3004898020712488 := by decide +kernel
private theorem cofactorPowerPrefix240 : (∑ k∈Finset.range 288,cofactorPowerSlice k)=7208396109180528 :=
  join cofactorPowerSlice 240 48 4203498088468040 3004898020712488 cofactorPowerPrefix192 cofactorPowerChunk240
private theorem cofactorPowerChunk288 : (∑ k∈Finset.range 48,cofactorPowerSlice (288+k))=4150512368121256 := by decide +kernel
private theorem cofactorPowerPrefix288 : (∑ k∈Finset.range 336,cofactorPowerSlice k)=11358908477301784 :=
  join cofactorPowerSlice 288 48 7208396109180528 4150512368121256 cofactorPowerPrefix240 cofactorPowerChunk288
private theorem cofactorPowerChunk336 : (∑ k∈Finset.range 48,cofactorPowerSlice (336+k))=5465646917671720 := by decide +kernel
private theorem cofactorPowerPrefix336 : (∑ k∈Finset.range 384,cofactorPowerSlice k)=16824555394973504 :=
  join cofactorPowerSlice 336 48 11358908477301784 5465646917671720 cofactorPowerPrefix288 cofactorPowerChunk336
private theorem cofactorPowerChunk384 : (∑ k∈Finset.range 48,cofactorPowerSlice (384+k))=6944158581919912 := by decide +kernel
private theorem cofactorPowerPrefix384 : (∑ k∈Finset.range 432,cofactorPowerSlice k)=23768713976893416 :=
  join cofactorPowerSlice 384 48 16824555394973504 6944158581919912 cofactorPowerPrefix336 cofactorPowerChunk384
private theorem cofactorPowerChunk432 : (∑ k∈Finset.range 48,cofactorPowerSlice (432+k))=8579904273421864 := by decide +kernel
private theorem cofactorPowerPrefix432 : (∑ k∈Finset.range 480,cofactorPowerSlice k)=32348618250315280 :=
  join cofactorPowerSlice 432 48 23768713976893416 8579904273421864 cofactorPowerPrefix384 cofactorPowerChunk432
private theorem cofactorPowerChunk480 : (∑ k∈Finset.range 48,cofactorPowerSlice (480+k))=10366740904733608 := by decide +kernel
private theorem cofactorPowerPrefix480 : (∑ k∈Finset.range 528,cofactorPowerSlice k)=42715359155048888 :=
  join cofactorPowerSlice 480 48 32348618250315280 10366740904733608 cofactorPowerPrefix432 cofactorPowerChunk480
private theorem cofactorPowerChunk528 : (∑ k∈Finset.range 48,cofactorPowerSlice (528+k))=12298525388411176 := by decide +kernel
private theorem cofactorPowerPrefix528 : (∑ k∈Finset.range 576,cofactorPowerSlice k)=55013884543460064 :=
  join cofactorPowerSlice 528 48 42715359155048888 12298525388411176 cofactorPowerPrefix480 cofactorPowerChunk528
private theorem cofactorPowerChunk576 : (∑ k∈Finset.range 48,cofactorPowerSlice (576+k))=14369114637010600 := by decide +kernel
private theorem cofactorPowerPrefix576 : (∑ k∈Finset.range 624,cofactorPowerSlice k)=69382999180470664 :=
  join cofactorPowerSlice 576 48 55013884543460064 14369114637010600 cofactorPowerPrefix528 cofactorPowerChunk576
private theorem cofactorPowerChunk624 : (∑ k∈Finset.range 48,cofactorPowerSlice (624+k))=16572365563087912 := by decide +kernel
private theorem cofactorPowerPrefix624 : (∑ k∈Finset.range 672,cofactorPowerSlice k)=85955364743558576 :=
  join cofactorPowerSlice 624 48 69382999180470664 16572365563087912 cofactorPowerPrefix576 cofactorPowerChunk624
private theorem cofactorPowerChunk672 : (∑ k∈Finset.range 48,cofactorPowerSlice (672+k))=18902135079199144 := by decide +kernel
private theorem cofactorPowerPrefix672 : (∑ k∈Finset.range 720,cofactorPowerSlice k)=104857499822757720 :=
  join cofactorPowerSlice 672 48 85955364743558576 18902135079199144 cofactorPowerPrefix624 cofactorPowerChunk672
private theorem cofactorPowerChunk720 : (∑ k∈Finset.range 48,cofactorPowerSlice (720+k))=21352280097900328 := by decide +kernel
private theorem cofactorPowerPrefix720 : (∑ k∈Finset.range 768,cofactorPowerSlice k)=126209779920658048 :=
  join cofactorPowerSlice 720 48 104857499822757720 21352280097900328 cofactorPowerPrefix672 cofactorPowerChunk720
private theorem cofactorPowerChunk768 : (∑ k∈Finset.range 48,cofactorPowerSlice (768+k))=23916657531747496 := by decide +kernel
private theorem cofactorPowerPrefix768 : (∑ k∈Finset.range 816,cofactorPowerSlice k)=150126437452405544 :=
  join cofactorPowerSlice 768 48 126209779920658048 23916657531747496 cofactorPowerPrefix720 cofactorPowerChunk768
private theorem cofactorPowerChunk816 : (∑ k∈Finset.range 48,cofactorPowerSlice (816+k))=26589124293296680 := by decide +kernel
private theorem cofactorPowerPrefix816 : (∑ k∈Finset.range 864,cofactorPowerSlice k)=176715561745702224 :=
  join cofactorPowerSlice 816 48 150126437452405544 26589124293296680 cofactorPowerPrefix768 cofactorPowerChunk816
private theorem cofactorPowerChunk864 : (∑ k∈Finset.range 48,cofactorPowerSlice (864+k))=29363537295103912 := by decide +kernel
private theorem cofactorPowerPrefix864 : (∑ k∈Finset.range 912,cofactorPowerSlice k)=206079099040806136 :=
  join cofactorPowerSlice 864 48 176715561745702224 29363537295103912 cofactorPowerPrefix816 cofactorPowerChunk864
private theorem cofactorPowerChunk912 : (∑ k∈Finset.range 48,cofactorPowerSlice (912+k))=32233753449725224 := by decide +kernel
private theorem cofactorPowerPrefix912 : (∑ k∈Finset.range 960,cofactorPowerSlice k)=238312852490531360 :=
  join cofactorPowerSlice 912 48 206079099040806136 32233753449725224 cofactorPowerPrefix864 cofactorPowerChunk912
private theorem cofactorPowerChunk960 : (∑ k∈Finset.range 48,cofactorPowerSlice (960+k))=35193629669716648 := by decide +kernel
private theorem cofactorPowerPrefix960 : (∑ k∈Finset.range 1008,cofactorPowerSlice k)=273506482160248008 :=
  join cofactorPowerSlice 960 48 238312852490531360 35193629669716648 cofactorPowerPrefix912 cofactorPowerChunk960
private theorem cofactorPowerChunk1008 : (∑ k∈Finset.range 48,cofactorPowerSlice (1008+k))=38237022867634216 := by decide +kernel
private theorem cofactorPowerPrefix1008 : (∑ k∈Finset.range 1056,cofactorPowerSlice k)=311743505027882224 :=
  join cofactorPowerSlice 1008 48 273506482160248008 38237022867634216 cofactorPowerPrefix960 cofactorPowerChunk1008
private theorem cofactorPowerChunk1056 : (∑ k∈Finset.range 48,cofactorPowerSlice (1056+k))=41357789956033960 := by decide +kernel
private theorem cofactorPowerPrefix1056 : (∑ k∈Finset.range 1104,cofactorPowerSlice k)=353101294983916184 :=
  join cofactorPowerSlice 1056 48 311743505027882224 41357789956033960 cofactorPowerPrefix1008 cofactorPowerChunk1056
private theorem cofactorPowerChunk1104 : (∑ k∈Finset.range 48,cofactorPowerSlice (1104+k))=44549787847471912 := by decide +kernel
private theorem cofactorPowerPrefix1104 : (∑ k∈Finset.range 1152,cofactorPowerSlice k)=397651082831388096 :=
  join cofactorPowerSlice 1104 48 353101294983916184 44549787847471912 cofactorPowerPrefix1056 cofactorPowerChunk1104
private theorem cofactorPowerChunk1152 : (∑ k∈Finset.range 48,cofactorPowerSlice (1152+k))=47806873454504104 := by decide +kernel
private theorem cofactorPowerPrefix1152 : (∑ k∈Finset.range 1200,cofactorPowerSlice k)=445457956285892200 :=
  join cofactorPowerSlice 1152 48 397651082831388096 47806873454504104 cofactorPowerPrefix1104 cofactorPowerChunk1152
private theorem cofactorPowerChunk1200 : (∑ k∈Finset.range 48,cofactorPowerSlice (1200+k))=51122903689686568 := by decide +kernel
private theorem cofactorPowerPrefix1200 : (∑ k∈Finset.range 1248,cofactorPowerSlice k)=496580859975578768 :=
  join cofactorPowerSlice 1200 48 445457956285892200 51122903689686568 cofactorPowerPrefix1152 cofactorPowerChunk1200
private theorem cofactorPowerChunk1248 : (∑ k∈Finset.range 48,cofactorPowerSlice (1248+k))=54491735465575336 := by decide +kernel
private theorem cofactorPowerPrefix1248 : (∑ k∈Finset.range 1296,cofactorPowerSlice k)=551072595441154104 :=
  join cofactorPowerSlice 1248 48 496580859975578768 54491735465575336 cofactorPowerPrefix1200 cofactorPowerChunk1248
private theorem cofactorPowerChunk1296 : (∑ k∈Finset.range 48,cofactorPowerSlice (1296+k))=57907225694726440 := by decide +kernel
private theorem cofactorPowerPrefix1296 : (∑ k∈Finset.range 1344,cofactorPowerSlice k)=608979821135880544 :=
  join cofactorPowerSlice 1296 48 551072595441154104 57907225694726440 cofactorPowerPrefix1248 cofactorPowerChunk1296
private theorem cofactorPowerChunk1344 : (∑ k∈Finset.range 48,cofactorPowerSlice (1344+k))=61363231289695912 := by decide +kernel
private theorem cofactorPowerPrefix1344 : (∑ k∈Finset.range 1392,cofactorPowerSlice k)=670343052425576456 :=
  join cofactorPowerSlice 1344 48 608979821135880544 61363231289695912 cofactorPowerPrefix1296 cofactorPowerChunk1344
private theorem cofactorPowerChunk1392 : (∑ k∈Finset.range 48,cofactorPowerSlice (1392+k))=64853609163039784 := by decide +kernel
private theorem cofactorPowerPrefix1392 : (∑ k∈Finset.range 1440,cofactorPowerSlice k)=735196661588616240 :=
  join cofactorPowerSlice 1392 48 670343052425576456 64853609163039784 cofactorPowerPrefix1344 cofactorPowerChunk1392
private theorem cofactorPowerChunk1440 : (∑ k∈Finset.range 48,cofactorPowerSlice (1440+k))=68372216227314088 := by decide +kernel
private theorem cofactorPowerPrefix1440 : (∑ k∈Finset.range 1488,cofactorPowerSlice k)=803568877815930328 :=
  join cofactorPowerSlice 1440 48 735196661588616240 68372216227314088 cofactorPowerPrefix1392 cofactorPowerChunk1440
private theorem cofactorPowerChunk1488 : (∑ k∈Finset.range 48,cofactorPowerSlice (1488+k))=71912909395074856 := by decide +kernel
private theorem cofactorPowerPrefix1488 : (∑ k∈Finset.range 1536,cofactorPowerSlice k)=875481787211005184 :=
  join cofactorPowerSlice 1488 48 803568877815930328 71912909395074856 cofactorPowerPrefix1440 cofactorPowerChunk1488
private theorem cofactorPowerChunk1536 : (∑ k∈Finset.range 48,cofactorPowerSlice (1536+k))=75469545578878120 := by decide +kernel
private theorem cofactorPowerPrefix1536 : (∑ k∈Finset.range 1584,cofactorPowerSlice k)=950951332789883304 :=
  join cofactorPowerSlice 1536 48 875481787211005184 75469545578878120 cofactorPowerPrefix1488 cofactorPowerChunk1536
private theorem cofactorPowerChunk1584 : (∑ k∈Finset.range 48,cofactorPowerSlice (1584+k))=79035981691279912 := by decide +kernel
private theorem cofactorPowerPrefix1584 : (∑ k∈Finset.range 1632,cofactorPowerSlice k)=1029987314481163216 :=
  join cofactorPowerSlice 1584 48 950951332789883304 79035981691279912 cofactorPowerPrefix1536 cofactorPowerChunk1584
private theorem cofactorPowerChunk1632 : (∑ k∈Finset.range 48,cofactorPowerSlice (1632+k))=82606074644836264 := by decide +kernel
private theorem cofactorPowerPrefix1632 : (∑ k∈Finset.range 1680,cofactorPowerSlice k)=1112593389125999480 :=
  join cofactorPowerSlice 1632 48 1029987314481163216 82606074644836264 cofactorPowerPrefix1584 cofactorPowerChunk1632
private theorem cofactorPowerChunk1680 : (∑ k∈Finset.range 48,cofactorPowerSlice (1680+k))=86173681352103208 := by decide +kernel
private theorem cofactorPowerPrefix1680 : (∑ k∈Finset.range 1728,cofactorPowerSlice k)=1198767070478102688 :=
  join cofactorPowerSlice 1680 48 1112593389125999480 86173681352103208 cofactorPowerPrefix1632 cofactorPowerChunk1680
private theorem cofactorPowerChunk1728 : (∑ k∈Finset.range 48,cofactorPowerSlice (1728+k))=89732658725636776 := by decide +kernel
private theorem cofactorPowerPrefix1728 : (∑ k∈Finset.range 1776,cofactorPowerSlice k)=1288499729203739464 :=
  join cofactorPowerSlice 1728 48 1198767070478102688 89732658725636776 cofactorPowerPrefix1680 cofactorPowerChunk1728
private theorem cofactorPowerChunk1776 : (∑ k∈Finset.range 48,cofactorPowerSlice (1776+k))=93276863677993000 := by decide +kernel
private theorem cofactorPowerPrefix1776 : (∑ k∈Finset.range 1824,cofactorPowerSlice k)=1381776592881732464 :=
  join cofactorPowerSlice 1776 48 1288499729203739464 93276863677993000 cofactorPowerPrefix1728 cofactorPowerChunk1776
private theorem cofactorPowerChunk1824 : (∑ k∈Finset.range 48,cofactorPowerSlice (1824+k))=96800153121727912 := by decide +kernel
private theorem cofactorPowerPrefix1824 : (∑ k∈Finset.range 1872,cofactorPowerSlice k)=1478576746003460376 :=
  join cofactorPowerSlice 1824 48 1381776592881732464 96800153121727912 cofactorPowerPrefix1776 cofactorPowerChunk1824
private theorem cofactorPowerChunk1872 : (∑ k∈Finset.range 48,cofactorPowerSlice (1872+k))=100296383969397544 := by decide +kernel
private theorem cofactorPowerPrefix1872 : (∑ k∈Finset.range 1920,cofactorPowerSlice k)=1578873129972857920 :=
  join cofactorPowerSlice 1872 48 1478576746003460376 100296383969397544 cofactorPowerPrefix1824 cofactorPowerChunk1872
private theorem cofactorPowerChunk1920 : (∑ k∈Finset.range 48,cofactorPowerSlice (1920+k))=103759413133557928 := by decide +kernel
private theorem cofactorPowerPrefix1920 : (∑ k∈Finset.range 1968,cofactorPowerSlice k)=1682632543106415848 :=
  join cofactorPowerSlice 1920 48 1578873129972857920 103759413133557928 cofactorPowerPrefix1872 cofactorPowerChunk1920
private theorem cofactorPowerChunk1968 : (∑ k∈Finset.range 48,cofactorPowerSlice (1968+k))=107183097526765096 := by decide +kernel
private theorem cofactorPowerPrefix1968 : (∑ k∈Finset.range 2016,cofactorPowerSlice k)=1789815640633180944 :=
  join cofactorPowerSlice 1968 48 1682632543106415848 107183097526765096 cofactorPowerPrefix1920 cofactorPowerChunk1968
private theorem cofactorPowerChunk2016 : (∑ k∈Finset.range 48,cofactorPowerSlice (2016+k))=110561294061575080 := by decide +kernel
private theorem cofactorPowerPrefix2016 : (∑ k∈Finset.range 2064,cofactorPowerSlice k)=1900376934694756024 :=
  join cofactorPowerSlice 2016 48 1789815640633180944 110561294061575080 cofactorPowerPrefix1968 cofactorPowerChunk2016
private theorem cofactorPowerChunk2064 : (∑ k∈Finset.range 48,cofactorPowerSlice (2064+k))=113887859650543912 := by decide +kernel
private theorem cofactorPowerPrefix2064 : (∑ k∈Finset.range 2112,cofactorPowerSlice k)=2014264794345299936 :=
  join cofactorPowerSlice 2064 48 1900376934694756024 113887859650543912 cofactorPowerPrefix2016 cofactorPowerChunk2064
private theorem cofactorPowerChunk2112 : (∑ k∈Finset.range 48,cofactorPowerSlice (2112+k))=117156651206227624 := by decide +kernel
private theorem cofactorPowerPrefix2112 : (∑ k∈Finset.range 2160,cofactorPowerSlice k)=2131421445551527560 :=
  join cofactorPowerSlice 2112 48 2014264794345299936 117156651206227624 cofactorPowerPrefix2064 cofactorPowerChunk2112
private theorem cofactorPowerChunk2160 : (∑ k∈Finset.range 48,cofactorPowerSlice (2160+k))=120361525641182248 := by decide +kernel
private theorem cofactorPowerPrefix2160 : (∑ k∈Finset.range 2208,cofactorPowerSlice k)=2251782971192709808 :=
  join cofactorPowerSlice 2160 48 2131421445551527560 120361525641182248 cofactorPowerPrefix2112 cofactorPowerChunk2160
private theorem cofactorPowerChunk2208 : (∑ k∈Finset.range 48,cofactorPowerSlice (2208+k))=123496339867963816 := by decide +kernel
private theorem cofactorPowerPrefix2208 : (∑ k∈Finset.range 2256,cofactorPowerSlice k)=2375279311060673624 :=
  join cofactorPowerSlice 2208 48 2251782971192709808 123496339867963816 cofactorPowerPrefix2160 cofactorPowerChunk2208
private theorem cofactorPowerChunk2256 : (∑ k∈Finset.range 48,cofactorPowerSlice (2256+k))=126554950799128360 := by decide +kernel
private theorem cofactorPowerPrefix2256 : (∑ k∈Finset.range 2304,cofactorPowerSlice k)=2501834261859801984 :=
  join cofactorPowerSlice 2256 48 2375279311060673624 126554950799128360 cofactorPowerPrefix2208 cofactorPowerChunk2256
private theorem cofactorPowerChunk2304 : (∑ k∈Finset.range 48,cofactorPowerSlice (2304+k))=129531215347231912 := by decide +kernel
private theorem cofactorPowerPrefix2304 : (∑ k∈Finset.range 2352,cofactorPowerSlice k)=2631365477207033896 :=
  join cofactorPowerSlice 2304 48 2501834261859801984 129531215347231912 cofactorPowerPrefix2256 cofactorPowerChunk2304
private theorem cofactorPowerChunk2352 : (∑ k∈Finset.range 48,cofactorPowerSlice (2352+k))=132418990424830504 := by decide +kernel
private theorem cofactorPowerPrefix2352 : (∑ k∈Finset.range 2400,cofactorPowerSlice k)=2763784467631864400 :=
  join cofactorPowerSlice 2352 48 2631365477207033896 132418990424830504 cofactorPowerPrefix2304 cofactorPowerChunk2352
private theorem cofactorPowerChunk2400 : (∑ k∈Finset.range 48,cofactorPowerSlice (2400+k))=135212132944480168 := by decide +kernel
private theorem cofactorPowerPrefix2400 : (∑ k∈Finset.range 2448,cofactorPowerSlice k)=2898996600576344568 :=
  join cofactorPowerSlice 2400 48 2763784467631864400 135212132944480168 cofactorPowerPrefix2352 cofactorPowerChunk2400
private theorem cofactorPowerChunk2448 : (∑ k∈Finset.range 48,cofactorPowerSlice (2448+k))=137904499818736936 := by decide +kernel
private theorem cofactorPowerPrefix2448 : (∑ k∈Finset.range 2496,cofactorPowerSlice k)=3036901100395081504 :=
  join cofactorPowerSlice 2448 48 2898996600576344568 137904499818736936 cofactorPowerPrefix2400 cofactorPowerChunk2448
private theorem cofactorPowerChunk2496 : (∑ k∈Finset.range 48,cofactorPowerSlice (2496+k))=140489947960156840 := by decide +kernel
private theorem cofactorPowerPrefix2496 : (∑ k∈Finset.range 2544,cofactorPowerSlice k)=3177391048355238344 :=
  join cofactorPowerSlice 2496 48 3036901100395081504 140489947960156840 cofactorPowerPrefix2448 cofactorPowerChunk2496
private theorem cofactorPowerChunk2544 : (∑ k∈Finset.range 48,cofactorPowerSlice (2544+k))=142962334281295912 := by decide +kernel
private theorem cofactorPowerPrefix2544 : (∑ k∈Finset.range 2592,cofactorPowerSlice k)=3320353382636534256 :=
  join cofactorPowerSlice 2544 48 3177391048355238344 142962334281295912 cofactorPowerPrefix2496 cofactorPowerChunk2544
private theorem cofactorPowerChunk2592 : (∑ k∈Finset.range 48,cofactorPowerSlice (2592+k))=145315515694710184 := by decide +kernel
private theorem cofactorPowerPrefix2592 : (∑ k∈Finset.range 2640,cofactorPowerSlice k)=3465668898331244440 :=
  join cofactorPowerSlice 2592 48 3320353382636534256 145315515694710184 cofactorPowerPrefix2544 cofactorPowerChunk2592
private theorem cofactorPowerChunk2640 : (∑ k∈Finset.range 48,cofactorPowerSlice (2640+k))=147543349112955688 := by decide +kernel
private theorem cofactorPowerPrefix2640 : (∑ k∈Finset.range 2688,cofactorPowerSlice k)=3613212247444200128 :=
  join cofactorPowerSlice 2640 48 3465668898331244440 147543349112955688 cofactorPowerPrefix2592 cofactorPowerChunk2640
private theorem cofactorPowerChunk2688 : (∑ k∈Finset.range 48,cofactorPowerSlice (2688+k))=149639691448588456 := by decide +kernel
private theorem cofactorPowerPrefix2688 : (∑ k∈Finset.range 2736,cofactorPowerSlice k)=3762851938892788584 :=
  join cofactorPowerSlice 2688 48 3613212247444200128 149639691448588456 cofactorPowerPrefix2640 cofactorPowerChunk2688
private theorem cofactorPowerChunk2736 : (∑ k∈Finset.range 48,cofactorPowerSlice (2736+k))=151598399614164520 := by decide +kernel
private theorem cofactorPowerPrefix2736 : (∑ k∈Finset.range 2784,cofactorPowerSlice k)=3914450338506953104 :=
  join cofactorPowerSlice 2736 48 3762851938892788584 151598399614164520 cofactorPowerPrefix2688 cofactorPowerChunk2736
private theorem cofactorPowerChunk2784 : (∑ k∈Finset.range 48,cofactorPowerSlice (2784+k))=153413330522239912 := by decide +kernel
private theorem cofactorPowerPrefix2784 : (∑ k∈Finset.range 2832,cofactorPowerSlice k)=4067863669029193016 :=
  join cofactorPowerSlice 2784 48 3914450338506953104 153413330522239912 cofactorPowerPrefix2736 cofactorPowerChunk2784
private theorem cofactorPowerChunk2832 : (∑ k∈Finset.range 48,cofactorPowerSlice (2832+k))=155078341085370664 := by decide +kernel
private theorem cofactorPowerPrefix2832 : (∑ k∈Finset.range 2880,cofactorPowerSlice k)=4222942010114563680 :=
  join cofactorPowerSlice 2832 48 4067863669029193016 155078341085370664 cofactorPowerPrefix2784 cofactorPowerChunk2832
private theorem cofactorPowerChunk2880 : (∑ k∈Finset.range 48,cofactorPowerSlice (2880+k))=156587288216112808 := by decide +kernel
private theorem cofactorPowerPrefix2880 : (∑ k∈Finset.range 2928,cofactorPowerSlice k)=4379529298330676488 :=
  join cofactorPowerSlice 2880 48 4222942010114563680 156587288216112808 cofactorPowerPrefix2832 cofactorPowerChunk2880
private theorem cofactorPowerChunk2928 : (∑ k∈Finset.range 48,cofactorPowerSlice (2928+k))=157934028827022376 := by decide +kernel
private theorem cofactorPowerPrefix2928 : (∑ k∈Finset.range 2976,cofactorPowerSlice k)=4537463327157698864 :=
  join cofactorPowerSlice 2928 48 4379529298330676488 157934028827022376 cofactorPowerPrefix2880 cofactorPowerChunk2928
private theorem cofactorPowerChunk2976 : (∑ k∈Finset.range 48,cofactorPowerSlice (2976+k))=159112419830655400 := by decide +kernel
private theorem cofactorPowerPrefix2976 : (∑ k∈Finset.range 3024,cofactorPowerSlice k)=4696575746988354264 :=
  join cofactorPowerSlice 2976 48 4537463327157698864 159112419830655400 cofactorPowerPrefix2928 cofactorPowerChunk2976
private theorem cofactorPowerChunk3024 : (∑ k∈Finset.range 48,cofactorPowerSlice (3024+k))=160116318139567912 := by decide +kernel
private theorem cofactorPowerPrefix3024 : (∑ k∈Finset.range 3072,cofactorPowerSlice k)=4856692065127922176 :=
  join cofactorPowerSlice 3024 48 4696575746988354264 160116318139567912 cofactorPowerPrefix2976 cofactorPowerChunk3024
private theorem cofactorPowerChunk3072 : (∑ k∈Finset.range 48,cofactorPowerSlice (3072+k))=160939580666315944 := by decide +kernel
private theorem cofactorPowerPrefix3072 : (∑ k∈Finset.range 3120,cofactorPowerSlice k)=5017631645794238120 :=
  join cofactorPowerSlice 3072 48 4856692065127922176 160939580666315944 cofactorPowerPrefix3024 cofactorPowerChunk3072
private theorem cofactorPowerChunk3120 : (∑ k∈Finset.range 48,cofactorPowerSlice (3120+k))=161576064323455528 := by decide +kernel
private theorem cofactorPowerPrefix3120 : (∑ k∈Finset.range 3168,cofactorPowerSlice k)=5179207710117693648 :=
  join cofactorPowerSlice 3120 48 5017631645794238120 161576064323455528 cofactorPowerPrefix3072 cofactorPowerChunk3120
private theorem cofactorPowerChunk3168 : (∑ k∈Finset.range 48,cofactorPowerSlice (3168+k))=162019626023542696 := by decide +kernel
private theorem cofactorPowerPrefix3168 : (∑ k∈Finset.range 3216,cofactorPowerSlice k)=5341227336141236344 :=
  join cofactorPowerSlice 3168 48 5179207710117693648 162019626023542696 cofactorPowerPrefix3120 cofactorPowerChunk3168
private theorem cofactorPowerChunk3216 : (∑ k∈Finset.range 48,cofactorPowerSlice (3216+k))=162264122679133480 := by decide +kernel
private theorem cofactorPowerPrefix3216 : (∑ k∈Finset.range 3264,cofactorPowerSlice k)=5503491458820369824 :=
  join cofactorPowerSlice 3216 48 5341227336141236344 162264122679133480 cofactorPowerPrefix3168 cofactorPowerChunk3216
private theorem cofactorPowerChunk3264 : (∑ k∈Finset.range 48,cofactorPowerSlice (3264+k))=160631171896729709 := by decide +kernel
private theorem cofactorPowerPrefix3264 : (∑ k∈Finset.range 3312,cofactorPowerSlice k)=5664122630717099533 :=
  join cofactorPowerSlice 3264 48 5503491458820369824 160631171896729709 cofactorPowerPrefix3216 cofactorPowerChunk3264
private theorem cofactorPower : gradedMoment 1048575 29531366302 3311 24551 108662 0 1=5664122630717099533 :=
  (fastGradedMoment_eq 1048575 29531366302 3311 24551 108662 0 1 (by decide)).trans (show fastGradedMoment 1048575 29531366302 3311 24551 108662 0 1=5664122630717099533 from cofactorPowerPrefix3264)

private def primaryMomentSlice (k : ℕ) : ℕ := let n := 9500-k; basic k n+(if k+1≤3312 then basic (k+1) n else 0)+(if k+2≤3312 then high k n (3312-k+1-2) else 0)
private theorem primaryMomentChunk0 : (∑ k∈Finset.range 48,primaryMomentSlice (0+k))=44001544734996 := by decide +kernel
private theorem primaryMomentPrefix0 : (∑ k∈Finset.range 48,primaryMomentSlice k)=44001544734996 :=
  by simpa only [Nat.zero_add] using primaryMomentChunk0
private theorem primaryMomentChunk48 : (∑ k∈Finset.range 48,primaryMomentSlice (48+k))=43431927296724 := by decide +kernel
private theorem primaryMomentPrefix48 : (∑ k∈Finset.range 96,primaryMomentSlice k)=87433472031720 :=
  join primaryMomentSlice 48 48 44001544734996 43431927296724 primaryMomentPrefix0 primaryMomentChunk48
private theorem primaryMomentChunk96 : (∑ k∈Finset.range 48,primaryMomentSlice (96+k))=42866186163348 := by decide +kernel
private theorem primaryMomentPrefix96 : (∑ k∈Finset.range 144,primaryMomentSlice k)=130299658195068 :=
  join primaryMomentSlice 96 48 87433472031720 42866186163348 primaryMomentPrefix48 primaryMomentChunk96
private theorem primaryMomentChunk144 : (∑ k∈Finset.range 48,primaryMomentSlice (144+k))=42304316026452 := by decide +kernel
private theorem primaryMomentPrefix144 : (∑ k∈Finset.range 192,primaryMomentSlice k)=172603974221520 :=
  join primaryMomentSlice 144 48 130299658195068 42304316026452 primaryMomentPrefix96 primaryMomentChunk144
private theorem primaryMomentChunk192 : (∑ k∈Finset.range 48,primaryMomentSlice (192+k))=41746311577620 := by decide +kernel
private theorem primaryMomentPrefix192 : (∑ k∈Finset.range 240,primaryMomentSlice k)=214350285799140 :=
  join primaryMomentSlice 192 48 172603974221520 41746311577620 primaryMomentPrefix144 primaryMomentChunk192
private theorem primaryMomentChunk240 : (∑ k∈Finset.range 48,primaryMomentSlice (240+k))=41192167508436 := by decide +kernel
private theorem primaryMomentPrefix240 : (∑ k∈Finset.range 288,primaryMomentSlice k)=255542453307576 :=
  join primaryMomentSlice 240 48 214350285799140 41192167508436 primaryMomentPrefix192 primaryMomentChunk240
private theorem primaryMomentChunk288 : (∑ k∈Finset.range 48,primaryMomentSlice (288+k))=40641878510484 := by decide +kernel
private theorem primaryMomentPrefix288 : (∑ k∈Finset.range 336,primaryMomentSlice k)=296184331818060 :=
  join primaryMomentSlice 288 48 255542453307576 40641878510484 primaryMomentPrefix240 primaryMomentChunk288
private theorem primaryMomentChunk336 : (∑ k∈Finset.range 48,primaryMomentSlice (336+k))=40095439275348 := by decide +kernel
private theorem primaryMomentPrefix336 : (∑ k∈Finset.range 384,primaryMomentSlice k)=336279771093408 :=
  join primaryMomentSlice 336 48 296184331818060 40095439275348 primaryMomentPrefix288 primaryMomentChunk336
private theorem primaryMomentChunk384 : (∑ k∈Finset.range 48,primaryMomentSlice (384+k))=39552844494612 := by decide +kernel
private theorem primaryMomentPrefix384 : (∑ k∈Finset.range 432,primaryMomentSlice k)=375832615588020 :=
  join primaryMomentSlice 384 48 336279771093408 39552844494612 primaryMomentPrefix336 primaryMomentChunk384
private theorem primaryMomentChunk432 : (∑ k∈Finset.range 48,primaryMomentSlice (432+k))=39014088859860 := by decide +kernel
private theorem primaryMomentPrefix432 : (∑ k∈Finset.range 480,primaryMomentSlice k)=414846704447880 :=
  join primaryMomentSlice 432 48 375832615588020 39014088859860 primaryMomentPrefix384 primaryMomentChunk432
private theorem primaryMomentChunk480 : (∑ k∈Finset.range 48,primaryMomentSlice (480+k))=38479167062676 := by decide +kernel
private theorem primaryMomentPrefix480 : (∑ k∈Finset.range 528,primaryMomentSlice k)=453325871510556 :=
  join primaryMomentSlice 480 48 414846704447880 38479167062676 primaryMomentPrefix432 primaryMomentChunk480
private theorem primaryMomentChunk528 : (∑ k∈Finset.range 48,primaryMomentSlice (528+k))=37948073794644 := by decide +kernel
private theorem primaryMomentPrefix528 : (∑ k∈Finset.range 576,primaryMomentSlice k)=491273945305200 :=
  join primaryMomentSlice 528 48 453325871510556 37948073794644 primaryMomentPrefix480 primaryMomentChunk528
private theorem primaryMomentChunk576 : (∑ k∈Finset.range 48,primaryMomentSlice (576+k))=37420803747348 := by decide +kernel
private theorem primaryMomentPrefix576 : (∑ k∈Finset.range 624,primaryMomentSlice k)=528694749052548 :=
  join primaryMomentSlice 576 48 491273945305200 37420803747348 primaryMomentPrefix528 primaryMomentChunk576
private theorem primaryMomentChunk624 : (∑ k∈Finset.range 48,primaryMomentSlice (624+k))=36897351612372 := by decide +kernel
private theorem primaryMomentPrefix624 : (∑ k∈Finset.range 672,primaryMomentSlice k)=565592100664920 :=
  join primaryMomentSlice 624 48 528694749052548 36897351612372 primaryMomentPrefix576 primaryMomentChunk624
private theorem primaryMomentChunk672 : (∑ k∈Finset.range 48,primaryMomentSlice (672+k))=36377712081300 := by decide +kernel
private theorem primaryMomentPrefix672 : (∑ k∈Finset.range 720,primaryMomentSlice k)=601969812746220 :=
  join primaryMomentSlice 672 48 565592100664920 36377712081300 primaryMomentPrefix624 primaryMomentChunk672
private theorem primaryMomentChunk720 : (∑ k∈Finset.range 48,primaryMomentSlice (720+k))=35861879845716 := by decide +kernel
private theorem primaryMomentPrefix720 : (∑ k∈Finset.range 768,primaryMomentSlice k)=637831692591936 :=
  join primaryMomentSlice 720 48 601969812746220 35861879845716 primaryMomentPrefix672 primaryMomentChunk720
private theorem primaryMomentChunk768 : (∑ k∈Finset.range 48,primaryMomentSlice (768+k))=35349849597204 := by decide +kernel
private theorem primaryMomentPrefix768 : (∑ k∈Finset.range 816,primaryMomentSlice k)=673181542189140 :=
  join primaryMomentSlice 768 48 637831692591936 35349849597204 primaryMomentPrefix720 primaryMomentChunk768
private theorem primaryMomentChunk816 : (∑ k∈Finset.range 48,primaryMomentSlice (816+k))=34841616027348 := by decide +kernel
private theorem primaryMomentPrefix816 : (∑ k∈Finset.range 864,primaryMomentSlice k)=708023158216488 :=
  join primaryMomentSlice 816 48 673181542189140 34841616027348 primaryMomentPrefix768 primaryMomentChunk816
private theorem primaryMomentChunk864 : (∑ k∈Finset.range 48,primaryMomentSlice (864+k))=34337173827732 := by decide +kernel
private theorem primaryMomentPrefix864 : (∑ k∈Finset.range 912,primaryMomentSlice k)=742360332044220 :=
  join primaryMomentSlice 864 48 708023158216488 34337173827732 primaryMomentPrefix816 primaryMomentChunk864
private theorem primaryMomentChunk912 : (∑ k∈Finset.range 48,primaryMomentSlice (912+k))=33836517689940 := by decide +kernel
private theorem primaryMomentPrefix912 : (∑ k∈Finset.range 960,primaryMomentSlice k)=776196849734160 :=
  join primaryMomentSlice 912 48 742360332044220 33836517689940 primaryMomentPrefix864 primaryMomentChunk912
private theorem primaryMomentChunk960 : (∑ k∈Finset.range 48,primaryMomentSlice (960+k))=33339642305556 := by decide +kernel
private theorem primaryMomentPrefix960 : (∑ k∈Finset.range 1008,primaryMomentSlice k)=809536492039716 :=
  join primaryMomentSlice 960 48 776196849734160 33339642305556 primaryMomentPrefix912 primaryMomentChunk960
private theorem primaryMomentChunk1008 : (∑ k∈Finset.range 48,primaryMomentSlice (1008+k))=32846542366164 := by decide +kernel
private theorem primaryMomentPrefix1008 : (∑ k∈Finset.range 1056,primaryMomentSlice k)=842383034405880 :=
  join primaryMomentSlice 1008 48 809536492039716 32846542366164 primaryMomentPrefix960 primaryMomentChunk1008
private theorem primaryMomentChunk1056 : (∑ k∈Finset.range 48,primaryMomentSlice (1056+k))=32357212563348 := by decide +kernel
private theorem primaryMomentPrefix1056 : (∑ k∈Finset.range 1104,primaryMomentSlice k)=874740246969228 :=
  join primaryMomentSlice 1056 48 842383034405880 32357212563348 primaryMomentPrefix1008 primaryMomentChunk1056
private theorem primaryMomentChunk1104 : (∑ k∈Finset.range 48,primaryMomentSlice (1104+k))=31871647588692 := by decide +kernel
private theorem primaryMomentPrefix1104 : (∑ k∈Finset.range 1152,primaryMomentSlice k)=906611894557920 :=
  join primaryMomentSlice 1104 48 874740246969228 31871647588692 primaryMomentPrefix1056 primaryMomentChunk1104
private theorem primaryMomentChunk1152 : (∑ k∈Finset.range 48,primaryMomentSlice (1152+k))=31389842133780 := by decide +kernel
private theorem primaryMomentPrefix1152 : (∑ k∈Finset.range 1200,primaryMomentSlice k)=938001736691700 :=
  join primaryMomentSlice 1152 48 906611894557920 31389842133780 primaryMomentPrefix1104 primaryMomentChunk1152
private theorem primaryMomentChunk1200 : (∑ k∈Finset.range 48,primaryMomentSlice (1200+k))=30911790890196 := by decide +kernel
private theorem primaryMomentPrefix1200 : (∑ k∈Finset.range 1248,primaryMomentSlice k)=968913527581896 :=
  join primaryMomentSlice 1200 48 938001736691700 30911790890196 primaryMomentPrefix1152 primaryMomentChunk1200
private theorem primaryMomentChunk1248 : (∑ k∈Finset.range 48,primaryMomentSlice (1248+k))=30437488549524 := by decide +kernel
private theorem primaryMomentPrefix1248 : (∑ k∈Finset.range 1296,primaryMomentSlice k)=999351016131420 :=
  join primaryMomentSlice 1248 48 968913527581896 30437488549524 primaryMomentPrefix1200 primaryMomentChunk1248
private theorem primaryMomentChunk1296 : (∑ k∈Finset.range 48,primaryMomentSlice (1296+k))=29966929803348 := by decide +kernel
private theorem primaryMomentPrefix1296 : (∑ k∈Finset.range 1344,primaryMomentSlice k)=1029317945934768 :=
  join primaryMomentSlice 1296 48 999351016131420 29966929803348 primaryMomentPrefix1248 primaryMomentChunk1296
private theorem primaryMomentChunk1344 : (∑ k∈Finset.range 48,primaryMomentSlice (1344+k))=29500109343252 := by decide +kernel
private theorem primaryMomentPrefix1344 : (∑ k∈Finset.range 1392,primaryMomentSlice k)=1058818055278020 :=
  join primaryMomentSlice 1344 48 1029317945934768 29500109343252 primaryMomentPrefix1296 primaryMomentChunk1344
private theorem primaryMomentChunk1392 : (∑ k∈Finset.range 48,primaryMomentSlice (1392+k))=29037021860820 := by decide +kernel
private theorem primaryMomentPrefix1392 : (∑ k∈Finset.range 1440,primaryMomentSlice k)=1087855077138840 :=
  join primaryMomentSlice 1392 48 1058818055278020 29037021860820 primaryMomentPrefix1344 primaryMomentChunk1392
private theorem primaryMomentChunk1440 : (∑ k∈Finset.range 48,primaryMomentSlice (1440+k))=28577662047636 := by decide +kernel
private theorem primaryMomentPrefix1440 : (∑ k∈Finset.range 1488,primaryMomentSlice k)=1116432739186476 :=
  join primaryMomentSlice 1440 48 1087855077138840 28577662047636 primaryMomentPrefix1392 primaryMomentChunk1440
private theorem primaryMomentChunk1488 : (∑ k∈Finset.range 48,primaryMomentSlice (1488+k))=28122024595284 := by decide +kernel
private theorem primaryMomentPrefix1488 : (∑ k∈Finset.range 1536,primaryMomentSlice k)=1144554763781760 :=
  join primaryMomentSlice 1488 48 1116432739186476 28122024595284 primaryMomentPrefix1440 primaryMomentChunk1488
private theorem primaryMomentChunk1536 : (∑ k∈Finset.range 48,primaryMomentSlice (1536+k))=27670104195348 := by decide +kernel
private theorem primaryMomentPrefix1536 : (∑ k∈Finset.range 1584,primaryMomentSlice k)=1172224867977108 :=
  join primaryMomentSlice 1536 48 1144554763781760 27670104195348 primaryMomentPrefix1488 primaryMomentChunk1536
private theorem primaryMomentChunk1584 : (∑ k∈Finset.range 48,primaryMomentSlice (1584+k))=27221895539412 := by decide +kernel
private theorem primaryMomentPrefix1584 : (∑ k∈Finset.range 1632,primaryMomentSlice k)=1199446763516520 :=
  join primaryMomentSlice 1584 48 1172224867977108 27221895539412 primaryMomentPrefix1536 primaryMomentChunk1584
private theorem primaryMomentChunk1632 : (∑ k∈Finset.range 48,primaryMomentSlice (1632+k))=26777393319060 := by decide +kernel
private theorem primaryMomentPrefix1632 : (∑ k∈Finset.range 1680,primaryMomentSlice k)=1226224156835580 :=
  join primaryMomentSlice 1632 48 1199446763516520 26777393319060 primaryMomentPrefix1584 primaryMomentChunk1632
private theorem primaryMomentChunk1680 : (∑ k∈Finset.range 48,primaryMomentSlice (1680+k))=26336592225876 := by decide +kernel
private theorem primaryMomentPrefix1680 : (∑ k∈Finset.range 1728,primaryMomentSlice k)=1252560749061456 :=
  join primaryMomentSlice 1680 48 1226224156835580 26336592225876 primaryMomentPrefix1632 primaryMomentChunk1680
private theorem primaryMomentChunk1728 : (∑ k∈Finset.range 48,primaryMomentSlice (1728+k))=25899486951444 := by decide +kernel
private theorem primaryMomentPrefix1728 : (∑ k∈Finset.range 1776,primaryMomentSlice k)=1278460236012900 :=
  join primaryMomentSlice 1728 48 1252560749061456 25899486951444 primaryMomentPrefix1680 primaryMomentChunk1728
private theorem primaryMomentChunk1776 : (∑ k∈Finset.range 48,primaryMomentSlice (1776+k))=25466072187348 := by decide +kernel
private theorem primaryMomentPrefix1776 : (∑ k∈Finset.range 1824,primaryMomentSlice k)=1303926308200248 :=
  join primaryMomentSlice 1776 48 1278460236012900 25466072187348 primaryMomentPrefix1728 primaryMomentChunk1776
private theorem primaryMomentChunk1824 : (∑ k∈Finset.range 48,primaryMomentSlice (1824+k))=25036342625172 := by decide +kernel
private theorem primaryMomentPrefix1824 : (∑ k∈Finset.range 1872,primaryMomentSlice k)=1328962650825420 :=
  join primaryMomentSlice 1824 48 1303926308200248 25036342625172 primaryMomentPrefix1776 primaryMomentChunk1824
private theorem primaryMomentChunk1872 : (∑ k∈Finset.range 48,primaryMomentSlice (1872+k))=24610292956500 := by decide +kernel
private theorem primaryMomentPrefix1872 : (∑ k∈Finset.range 1920,primaryMomentSlice k)=1353572943781920 :=
  join primaryMomentSlice 1872 48 1328962650825420 24610292956500 primaryMomentPrefix1824 primaryMomentChunk1872
private theorem primaryMomentChunk1920 : (∑ k∈Finset.range 48,primaryMomentSlice (1920+k))=24187917872916 := by decide +kernel
private theorem primaryMomentPrefix1920 : (∑ k∈Finset.range 1968,primaryMomentSlice k)=1377760861654836 :=
  join primaryMomentSlice 1920 48 1353572943781920 24187917872916 primaryMomentPrefix1872 primaryMomentChunk1920
private theorem primaryMomentChunk1968 : (∑ k∈Finset.range 48,primaryMomentSlice (1968+k))=23769212066004 := by decide +kernel
private theorem primaryMomentPrefix1968 : (∑ k∈Finset.range 2016,primaryMomentSlice k)=1401530073720840 :=
  join primaryMomentSlice 1968 48 1377760861654836 23769212066004 primaryMomentPrefix1920 primaryMomentChunk1968
private theorem primaryMomentChunk2016 : (∑ k∈Finset.range 48,primaryMomentSlice (2016+k))=23354170227348 := by decide +kernel
private theorem primaryMomentPrefix2016 : (∑ k∈Finset.range 2064,primaryMomentSlice k)=1424884243948188 :=
  join primaryMomentSlice 2016 48 1401530073720840 23354170227348 primaryMomentPrefix1968 primaryMomentChunk2016
private theorem primaryMomentChunk2064 : (∑ k∈Finset.range 48,primaryMomentSlice (2064+k))=22942787048532 := by decide +kernel
private theorem primaryMomentPrefix2064 : (∑ k∈Finset.range 2112,primaryMomentSlice k)=1447827030996720 :=
  join primaryMomentSlice 2064 48 1424884243948188 22942787048532 primaryMomentPrefix2016 primaryMomentChunk2064
private theorem primaryMomentChunk2112 : (∑ k∈Finset.range 48,primaryMomentSlice (2112+k))=22535057221140 := by decide +kernel
private theorem primaryMomentPrefix2112 : (∑ k∈Finset.range 2160,primaryMomentSlice k)=1470362088217860 :=
  join primaryMomentSlice 2112 48 1447827030996720 22535057221140 primaryMomentPrefix2064 primaryMomentChunk2112
private theorem primaryMomentChunk2160 : (∑ k∈Finset.range 48,primaryMomentSlice (2160+k))=22130975436756 := by decide +kernel
private theorem primaryMomentPrefix2160 : (∑ k∈Finset.range 2208,primaryMomentSlice k)=1492493063654616 :=
  join primaryMomentSlice 2160 48 1470362088217860 22130975436756 primaryMomentPrefix2112 primaryMomentChunk2160
private theorem primaryMomentChunk2208 : (∑ k∈Finset.range 48,primaryMomentSlice (2208+k))=21730536386964 := by decide +kernel
private theorem primaryMomentPrefix2208 : (∑ k∈Finset.range 2256,primaryMomentSlice k)=1514223600041580 :=
  join primaryMomentSlice 2208 48 1492493063654616 21730536386964 primaryMomentPrefix2160 primaryMomentChunk2208
private theorem primaryMomentChunk2256 : (∑ k∈Finset.range 48,primaryMomentSlice (2256+k))=21333734763348 := by decide +kernel
private theorem primaryMomentPrefix2256 : (∑ k∈Finset.range 2304,primaryMomentSlice k)=1535557334804928 :=
  join primaryMomentSlice 2256 48 1514223600041580 21333734763348 primaryMomentPrefix2208 primaryMomentChunk2256
private theorem primaryMomentChunk2304 : (∑ k∈Finset.range 48,primaryMomentSlice (2304+k))=20940565257492 := by decide +kernel
private theorem primaryMomentPrefix2304 : (∑ k∈Finset.range 2352,primaryMomentSlice k)=1556497900062420 :=
  join primaryMomentSlice 2304 48 1535557334804928 20940565257492 primaryMomentPrefix2256 primaryMomentChunk2304
private theorem primaryMomentChunk2352 : (∑ k∈Finset.range 48,primaryMomentSlice (2352+k))=20551022560980 := by decide +kernel
private theorem primaryMomentPrefix2352 : (∑ k∈Finset.range 2400,primaryMomentSlice k)=1577048922623400 :=
  join primaryMomentSlice 2352 48 1556497900062420 20551022560980 primaryMomentPrefix2304 primaryMomentChunk2352
private theorem primaryMomentChunk2400 : (∑ k∈Finset.range 48,primaryMomentSlice (2400+k))=20165101365396 := by decide +kernel
private theorem primaryMomentPrefix2400 : (∑ k∈Finset.range 2448,primaryMomentSlice k)=1597214023988796 :=
  join primaryMomentSlice 2400 48 1577048922623400 20165101365396 primaryMomentPrefix2352 primaryMomentChunk2400
private theorem primaryMomentChunk2448 : (∑ k∈Finset.range 48,primaryMomentSlice (2448+k))=19782796362324 := by decide +kernel
private theorem primaryMomentPrefix2448 : (∑ k∈Finset.range 2496,primaryMomentSlice k)=1616996820351120 :=
  join primaryMomentSlice 2448 48 1597214023988796 19782796362324 primaryMomentPrefix2400 primaryMomentChunk2448
private theorem primaryMomentChunk2496 : (∑ k∈Finset.range 48,primaryMomentSlice (2496+k))=19404102243348 := by decide +kernel
private theorem primaryMomentPrefix2496 : (∑ k∈Finset.range 2544,primaryMomentSlice k)=1636400922594468 :=
  join primaryMomentSlice 2496 48 1616996820351120 19404102243348 primaryMomentPrefix2448 primaryMomentChunk2496
private theorem primaryMomentChunk2544 : (∑ k∈Finset.range 48,primaryMomentSlice (2544+k))=19029013700052 := by decide +kernel
private theorem primaryMomentPrefix2544 : (∑ k∈Finset.range 2592,primaryMomentSlice k)=1655429936294520 :=
  join primaryMomentSlice 2544 48 1636400922594468 19029013700052 primaryMomentPrefix2496 primaryMomentChunk2544
private theorem primaryMomentChunk2592 : (∑ k∈Finset.range 48,primaryMomentSlice (2592+k))=18657525424020 := by decide +kernel
private theorem primaryMomentPrefix2592 : (∑ k∈Finset.range 2640,primaryMomentSlice k)=1674087461718540 :=
  join primaryMomentSlice 2592 48 1655429936294520 18657525424020 primaryMomentPrefix2544 primaryMomentChunk2592
private theorem primaryMomentChunk2640 : (∑ k∈Finset.range 48,primaryMomentSlice (2640+k))=18289632106836 := by decide +kernel
private theorem primaryMomentPrefix2640 : (∑ k∈Finset.range 2688,primaryMomentSlice k)=1692377093825376 :=
  join primaryMomentSlice 2640 48 1674087461718540 18289632106836 primaryMomentPrefix2592 primaryMomentChunk2640
private theorem primaryMomentChunk2688 : (∑ k∈Finset.range 48,primaryMomentSlice (2688+k))=17925328440084 := by decide +kernel
private theorem primaryMomentPrefix2688 : (∑ k∈Finset.range 2736,primaryMomentSlice k)=1710302422265460 :=
  join primaryMomentSlice 2688 48 1692377093825376 17925328440084 primaryMomentPrefix2640 primaryMomentChunk2688
private theorem primaryMomentChunk2736 : (∑ k∈Finset.range 48,primaryMomentSlice (2736+k))=17564609115348 := by decide +kernel
private theorem primaryMomentPrefix2736 : (∑ k∈Finset.range 2784,primaryMomentSlice k)=1727867031380808 :=
  join primaryMomentSlice 2736 48 1710302422265460 17564609115348 primaryMomentPrefix2688 primaryMomentChunk2736
private theorem primaryMomentChunk2784 : (∑ k∈Finset.range 48,primaryMomentSlice (2784+k))=17207468824212 := by decide +kernel
private theorem primaryMomentPrefix2784 : (∑ k∈Finset.range 2832,primaryMomentSlice k)=1745074500205020 :=
  join primaryMomentSlice 2784 48 1727867031380808 17207468824212 primaryMomentPrefix2736 primaryMomentChunk2784
private theorem primaryMomentChunk2832 : (∑ k∈Finset.range 48,primaryMomentSlice (2832+k))=16853902258260 := by decide +kernel
private theorem primaryMomentPrefix2832 : (∑ k∈Finset.range 2880,primaryMomentSlice k)=1761928402463280 :=
  join primaryMomentSlice 2832 48 1745074500205020 16853902258260 primaryMomentPrefix2784 primaryMomentChunk2832
private theorem primaryMomentChunk2880 : (∑ k∈Finset.range 48,primaryMomentSlice (2880+k))=16503904109076 := by decide +kernel
private theorem primaryMomentPrefix2880 : (∑ k∈Finset.range 2928,primaryMomentSlice k)=1778432306572356 :=
  join primaryMomentSlice 2880 48 1761928402463280 16503904109076 primaryMomentPrefix2832 primaryMomentChunk2880
private theorem primaryMomentChunk2928 : (∑ k∈Finset.range 48,primaryMomentSlice (2928+k))=16157469068244 := by decide +kernel
private theorem primaryMomentPrefix2928 : (∑ k∈Finset.range 2976,primaryMomentSlice k)=1794589775640600 :=
  join primaryMomentSlice 2928 48 1778432306572356 16157469068244 primaryMomentPrefix2880 primaryMomentChunk2928
private theorem primaryMomentChunk2976 : (∑ k∈Finset.range 48,primaryMomentSlice (2976+k))=15814591827348 := by decide +kernel
private theorem primaryMomentPrefix2976 : (∑ k∈Finset.range 3024,primaryMomentSlice k)=1810404367467948 :=
  join primaryMomentSlice 2976 48 1794589775640600 15814591827348 primaryMomentPrefix2928 primaryMomentChunk2976
private theorem primaryMomentChunk3024 : (∑ k∈Finset.range 48,primaryMomentSlice (3024+k))=15475267077972 := by decide +kernel
private theorem primaryMomentPrefix3024 : (∑ k∈Finset.range 3072,primaryMomentSlice k)=1825879634545920 :=
  join primaryMomentSlice 3024 48 1810404367467948 15475267077972 primaryMomentPrefix2976 primaryMomentChunk3024
private theorem primaryMomentChunk3072 : (∑ k∈Finset.range 48,primaryMomentSlice (3072+k))=15139489511700 := by decide +kernel
private theorem primaryMomentPrefix3072 : (∑ k∈Finset.range 3120,primaryMomentSlice k)=1841019124057620 :=
  join primaryMomentSlice 3072 48 1825879634545920 15139489511700 primaryMomentPrefix3024 primaryMomentChunk3072
private theorem primaryMomentChunk3120 : (∑ k∈Finset.range 48,primaryMomentSlice (3120+k))=14807253820116 := by decide +kernel
private theorem primaryMomentPrefix3120 : (∑ k∈Finset.range 3168,primaryMomentSlice k)=1855826377877736 :=
  join primaryMomentSlice 3120 48 1841019124057620 14807253820116 primaryMomentPrefix3072 primaryMomentChunk3120
private theorem primaryMomentChunk3168 : (∑ k∈Finset.range 48,primaryMomentSlice (3168+k))=14478554694804 := by decide +kernel
private theorem primaryMomentPrefix3168 : (∑ k∈Finset.range 3216,primaryMomentSlice k)=1870304932572540 :=
  join primaryMomentSlice 3168 48 1855826377877736 14478554694804 primaryMomentPrefix3120 primaryMomentChunk3168
private theorem primaryMomentChunk3216 : (∑ k∈Finset.range 48,primaryMomentSlice (3216+k))=14153386827348 := by decide +kernel
private theorem primaryMomentPrefix3216 : (∑ k∈Finset.range 3264,primaryMomentSlice k)=1884458319399888 :=
  join primaryMomentSlice 3216 48 1870304932572540 14153386827348 primaryMomentPrefix3168 primaryMomentChunk3216
private theorem primaryMomentChunk3264 : (∑ k∈Finset.range 48,primaryMomentSlice (3264+k))=13831744909332 := by decide +kernel
private theorem primaryMomentPrefix3264 : (∑ k∈Finset.range 3312,primaryMomentSlice k)=1898290064309220 :=
  join primaryMomentSlice 3264 48 1884458319399888 13831744909332 primaryMomentPrefix3216 primaryMomentChunk3264
private theorem primaryMomentChunk3312 : (∑ k∈Finset.range 1,primaryMomentSlice (3312+k))=142402989820 := by decide +kernel
private theorem primaryMomentPrefix3312 : (∑ k∈Finset.range 3313,primaryMomentSlice k)=1898432467299040 :=
  join primaryMomentSlice 3312 1 1898290064309220 142402989820 primaryMomentPrefix3264 primaryMomentChunk3312
private theorem primaryMoment : localMoment 9500 3312=1898432467299040 := primaryMomentPrefix3312
private theorem primaryRank : rankKerD 9500 3312=252919555086 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private def auxiliaryMomentSlice (k : ℕ) : ℕ := let n := 9498-k; basic k n+(if k+1≤3311 then basic (k+1) n else 0)+(if k+2≤3311 then high k n (3311-k+1-2) else 0)
private theorem auxiliaryMomentChunk0 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (0+k))=43971940477444 := by decide +kernel
private theorem auxiliaryMomentPrefix0 : (∑ k∈Finset.range 48,auxiliaryMomentSlice k)=43971940477444 :=
  by simpa only [Nat.zero_add] using auxiliaryMomentChunk0
private theorem auxiliaryMomentChunk48 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (48+k))=43402579161028 := by decide +kernel
private theorem auxiliaryMomentPrefix48 : (∑ k∈Finset.range 96,auxiliaryMomentSlice k)=87374519638472 :=
  join auxiliaryMomentSlice 48 48 43971940477444 43402579161028 auxiliaryMomentPrefix0 auxiliaryMomentChunk48
private theorem auxiliaryMomentChunk96 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (96+k))=42837093264772 := by decide +kernel
private theorem auxiliaryMomentPrefix96 : (∑ k∈Finset.range 144,auxiliaryMomentSlice k)=130211612903244 :=
  join auxiliaryMomentSlice 96 48 87374519638472 42837093264772 auxiliaryMomentPrefix48 auxiliaryMomentChunk96
private theorem auxiliaryMomentChunk144 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (144+k))=42275477480260 := by decide +kernel
private theorem auxiliaryMomentPrefix144 : (∑ k∈Finset.range 192,auxiliaryMomentSlice k)=172487090383504 :=
  join auxiliaryMomentSlice 144 48 130211612903244 42275477480260 auxiliaryMomentPrefix96 auxiliaryMomentChunk144
private theorem auxiliaryMomentChunk192 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (192+k))=41717726499076 := by decide +kernel
private theorem auxiliaryMomentPrefix192 : (∑ k∈Finset.range 240,auxiliaryMomentSlice k)=214204816882580 :=
  join auxiliaryMomentSlice 192 48 172487090383504 41717726499076 auxiliaryMomentPrefix144 auxiliaryMomentChunk192
private theorem auxiliaryMomentChunk240 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (240+k))=41163835012804 := by decide +kernel
private theorem auxiliaryMomentPrefix240 : (∑ k∈Finset.range 288,auxiliaryMomentSlice k)=255368651895384 :=
  join auxiliaryMomentSlice 240 48 214204816882580 41163835012804 auxiliaryMomentPrefix192 auxiliaryMomentChunk240
private theorem auxiliaryMomentChunk288 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (288+k))=40613797713028 := by decide +kernel
private theorem auxiliaryMomentPrefix288 : (∑ k∈Finset.range 336,auxiliaryMomentSlice k)=295982449608412 :=
  join auxiliaryMomentSlice 288 48 255368651895384 40613797713028 auxiliaryMomentPrefix240 auxiliaryMomentChunk288
private theorem auxiliaryMomentChunk336 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (336+k))=40067609291332 := by decide +kernel
private theorem auxiliaryMomentPrefix336 : (∑ k∈Finset.range 384,auxiliaryMomentSlice k)=336050058899744 :=
  join auxiliaryMomentSlice 336 48 295982449608412 40067609291332 auxiliaryMomentPrefix288 auxiliaryMomentChunk336
private theorem auxiliaryMomentChunk384 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (384+k))=39525264439300 := by decide +kernel
private theorem auxiliaryMomentPrefix384 : (∑ k∈Finset.range 432,auxiliaryMomentSlice k)=375575323339044 :=
  join auxiliaryMomentSlice 384 48 336050058899744 39525264439300 auxiliaryMomentPrefix336 auxiliaryMomentChunk384
private theorem auxiliaryMomentChunk432 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (432+k))=38986757848516 := by decide +kernel
private theorem auxiliaryMomentPrefix432 : (∑ k∈Finset.range 480,auxiliaryMomentSlice k)=414562081187560 :=
  join auxiliaryMomentSlice 432 48 375575323339044 38986757848516 auxiliaryMomentPrefix384 auxiliaryMomentChunk432
private theorem auxiliaryMomentChunk480 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (480+k))=38452084210564 := by decide +kernel
private theorem auxiliaryMomentPrefix480 : (∑ k∈Finset.range 528,auxiliaryMomentSlice k)=453014165398124 :=
  join auxiliaryMomentSlice 480 48 414562081187560 38452084210564 auxiliaryMomentPrefix432 auxiliaryMomentChunk480
private theorem auxiliaryMomentChunk528 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (528+k))=37921238217028 := by decide +kernel
private theorem auxiliaryMomentPrefix528 : (∑ k∈Finset.range 576,auxiliaryMomentSlice k)=490935403615152 :=
  join auxiliaryMomentSlice 528 48 453014165398124 37921238217028 auxiliaryMomentPrefix480 auxiliaryMomentChunk528
private theorem auxiliaryMomentChunk576 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (576+k))=37394214559492 := by decide +kernel
private theorem auxiliaryMomentPrefix576 : (∑ k∈Finset.range 624,auxiliaryMomentSlice k)=528329618174644 :=
  join auxiliaryMomentSlice 576 48 490935403615152 37394214559492 auxiliaryMomentPrefix528 auxiliaryMomentChunk576
private theorem auxiliaryMomentChunk624 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (624+k))=36871007929540 := by decide +kernel
private theorem auxiliaryMomentPrefix624 : (∑ k∈Finset.range 672,auxiliaryMomentSlice k)=565200626104184 :=
  join auxiliaryMomentSlice 624 48 528329618174644 36871007929540 auxiliaryMomentPrefix576 auxiliaryMomentChunk624
private theorem auxiliaryMomentChunk672 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (672+k))=36351613018756 := by decide +kernel
private theorem auxiliaryMomentPrefix672 : (∑ k∈Finset.range 720,auxiliaryMomentSlice k)=601552239122940 :=
  join auxiliaryMomentSlice 672 48 565200626104184 36351613018756 auxiliaryMomentPrefix624 auxiliaryMomentChunk672
private theorem auxiliaryMomentChunk720 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (720+k))=35836024518724 := by decide +kernel
private theorem auxiliaryMomentPrefix720 : (∑ k∈Finset.range 768,auxiliaryMomentSlice k)=637388263641664 :=
  join auxiliaryMomentSlice 720 48 601552239122940 35836024518724 auxiliaryMomentPrefix672 auxiliaryMomentChunk720
private theorem auxiliaryMomentChunk768 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (768+k))=35324237121028 := by decide +kernel
private theorem auxiliaryMomentPrefix768 : (∑ k∈Finset.range 816,auxiliaryMomentSlice k)=672712500762692 :=
  join auxiliaryMomentSlice 768 48 637388263641664 35324237121028 auxiliaryMomentPrefix720 auxiliaryMomentChunk768
private theorem auxiliaryMomentChunk816 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (816+k))=34816245517252 := by decide +kernel
private theorem auxiliaryMomentPrefix816 : (∑ k∈Finset.range 864,auxiliaryMomentSlice k)=707528746279944 :=
  join auxiliaryMomentSlice 816 48 672712500762692 34816245517252 auxiliaryMomentPrefix768 auxiliaryMomentChunk816
private theorem auxiliaryMomentChunk864 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (864+k))=34312044398980 := by decide +kernel
private theorem auxiliaryMomentPrefix864 : (∑ k∈Finset.range 912,auxiliaryMomentSlice k)=741840790678924 :=
  join auxiliaryMomentSlice 864 48 707528746279944 34312044398980 auxiliaryMomentPrefix816 auxiliaryMomentChunk864
private theorem auxiliaryMomentChunk912 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (912+k))=33811628457796 := by decide +kernel
private theorem auxiliaryMomentPrefix912 : (∑ k∈Finset.range 960,auxiliaryMomentSlice k)=775652419136720 :=
  join auxiliaryMomentSlice 912 48 741840790678924 33811628457796 auxiliaryMomentPrefix864 auxiliaryMomentChunk912
private theorem auxiliaryMomentChunk960 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (960+k))=33314992385284 := by decide +kernel
private theorem auxiliaryMomentPrefix960 : (∑ k∈Finset.range 1008,auxiliaryMomentSlice k)=808967411522004 :=
  join auxiliaryMomentSlice 960 48 775652419136720 33314992385284 auxiliaryMomentPrefix912 auxiliaryMomentChunk960
private theorem auxiliaryMomentChunk1008 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1008+k))=32822130873028 := by decide +kernel
private theorem auxiliaryMomentPrefix1008 : (∑ k∈Finset.range 1056,auxiliaryMomentSlice k)=841789542395032 :=
  join auxiliaryMomentSlice 1008 48 808967411522004 32822130873028 auxiliaryMomentPrefix960 auxiliaryMomentChunk1008
private theorem auxiliaryMomentChunk1056 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1056+k))=32333038612612 := by decide +kernel
private theorem auxiliaryMomentPrefix1056 : (∑ k∈Finset.range 1104,auxiliaryMomentSlice k)=874122581007644 :=
  join auxiliaryMomentSlice 1056 48 841789542395032 32333038612612 auxiliaryMomentPrefix1008 auxiliaryMomentChunk1056
private theorem auxiliaryMomentChunk1104 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1104+k))=31847710295620 := by decide +kernel
private theorem auxiliaryMomentPrefix1104 : (∑ k∈Finset.range 1152,auxiliaryMomentSlice k)=905970291303264 :=
  join auxiliaryMomentSlice 1104 48 874122581007644 31847710295620 auxiliaryMomentPrefix1056 auxiliaryMomentChunk1104
private theorem auxiliaryMomentChunk1152 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1152+k))=31366140613636 := by decide +kernel
private theorem auxiliaryMomentPrefix1152 : (∑ k∈Finset.range 1200,auxiliaryMomentSlice k)=937336431916900 :=
  join auxiliaryMomentSlice 1152 48 905970291303264 31366140613636 auxiliaryMomentPrefix1104 auxiliaryMomentChunk1152
private theorem auxiliaryMomentChunk1200 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1200+k))=30888324258244 := by decide +kernel
private theorem auxiliaryMomentPrefix1200 : (∑ k∈Finset.range 1248,auxiliaryMomentSlice k)=968224756175144 :=
  join auxiliaryMomentSlice 1200 48 937336431916900 30888324258244 auxiliaryMomentPrefix1152 auxiliaryMomentChunk1200
private theorem auxiliaryMomentChunk1248 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1248+k))=30414255921028 := by decide +kernel
private theorem auxiliaryMomentPrefix1248 : (∑ k∈Finset.range 1296,auxiliaryMomentSlice k)=998639012096172 :=
  join auxiliaryMomentSlice 1248 48 968224756175144 30414255921028 auxiliaryMomentPrefix1200 auxiliaryMomentChunk1248
private theorem auxiliaryMomentChunk1296 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1296+k))=29943930293572 := by decide +kernel
private theorem auxiliaryMomentPrefix1296 : (∑ k∈Finset.range 1344,auxiliaryMomentSlice k)=1028582942389744 :=
  join auxiliaryMomentSlice 1296 48 998639012096172 29943930293572 auxiliaryMomentPrefix1248 auxiliaryMomentChunk1296
private theorem auxiliaryMomentChunk1344 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1344+k))=29477342067460 := by decide +kernel
private theorem auxiliaryMomentPrefix1344 : (∑ k∈Finset.range 1392,auxiliaryMomentSlice k)=1058060284457204 :=
  join auxiliaryMomentSlice 1344 48 1028582942389744 29477342067460 auxiliaryMomentPrefix1296 auxiliaryMomentChunk1344
private theorem auxiliaryMomentChunk1392 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1392+k))=29014485934276 := by decide +kernel
private theorem auxiliaryMomentPrefix1392 : (∑ k∈Finset.range 1440,auxiliaryMomentSlice k)=1087074770391480 :=
  join auxiliaryMomentSlice 1392 48 1058060284457204 29014485934276 auxiliaryMomentPrefix1344 auxiliaryMomentChunk1392
private theorem auxiliaryMomentChunk1440 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1440+k))=28555356585604 := by decide +kernel
private theorem auxiliaryMomentPrefix1440 : (∑ k∈Finset.range 1488,auxiliaryMomentSlice k)=1115630126977084 :=
  join auxiliaryMomentSlice 1440 48 1087074770391480 28555356585604 auxiliaryMomentPrefix1392 auxiliaryMomentChunk1440
private theorem auxiliaryMomentChunk1488 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1488+k))=28099948713028 := by decide +kernel
private theorem auxiliaryMomentPrefix1488 : (∑ k∈Finset.range 1536,auxiliaryMomentSlice k)=1143730075690112 :=
  join auxiliaryMomentSlice 1488 48 1115630126977084 28099948713028 auxiliaryMomentPrefix1440 auxiliaryMomentChunk1488
private theorem auxiliaryMomentChunk1536 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1536+k))=27648257008132 := by decide +kernel
private theorem auxiliaryMomentPrefix1536 : (∑ k∈Finset.range 1584,auxiliaryMomentSlice k)=1171378332698244 :=
  join auxiliaryMomentSlice 1536 48 1143730075690112 27648257008132 auxiliaryMomentPrefix1488 auxiliaryMomentChunk1536
private theorem auxiliaryMomentChunk1584 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1584+k))=27200276162500 := by decide +kernel
private theorem auxiliaryMomentPrefix1584 : (∑ k∈Finset.range 1632,auxiliaryMomentSlice k)=1198578608860744 :=
  join auxiliaryMomentSlice 1584 48 1171378332698244 27200276162500 auxiliaryMomentPrefix1536 auxiliaryMomentChunk1584
private theorem auxiliaryMomentChunk1632 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1632+k))=26756000867716 := by decide +kernel
private theorem auxiliaryMomentPrefix1632 : (∑ k∈Finset.range 1680,auxiliaryMomentSlice k)=1225334609728460 :=
  join auxiliaryMomentSlice 1632 48 1198578608860744 26756000867716 auxiliaryMomentPrefix1584 auxiliaryMomentChunk1632
private theorem auxiliaryMomentChunk1680 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1680+k))=26315425815364 := by decide +kernel
private theorem auxiliaryMomentPrefix1680 : (∑ k∈Finset.range 1728,auxiliaryMomentSlice k)=1251650035543824 :=
  join auxiliaryMomentSlice 1680 48 1225334609728460 26315425815364 auxiliaryMomentPrefix1632 auxiliaryMomentChunk1680
private theorem auxiliaryMomentChunk1728 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1728+k))=25878545697028 := by decide +kernel
private theorem auxiliaryMomentPrefix1728 : (∑ k∈Finset.range 1776,auxiliaryMomentSlice k)=1277528581240852 :=
  join auxiliaryMomentSlice 1728 48 1251650035543824 25878545697028 auxiliaryMomentPrefix1680 auxiliaryMomentChunk1728
private theorem auxiliaryMomentChunk1776 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1776+k))=25445355204292 := by decide +kernel
private theorem auxiliaryMomentPrefix1776 : (∑ k∈Finset.range 1824,auxiliaryMomentSlice k)=1302973936445144 :=
  join auxiliaryMomentSlice 1776 48 1277528581240852 25445355204292 auxiliaryMomentPrefix1728 auxiliaryMomentChunk1776
private theorem auxiliaryMomentChunk1824 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1824+k))=25015849028740 := by decide +kernel
private theorem auxiliaryMomentPrefix1824 : (∑ k∈Finset.range 1872,auxiliaryMomentSlice k)=1327989785473884 :=
  join auxiliaryMomentSlice 1824 48 1302973936445144 25015849028740 auxiliaryMomentPrefix1776 auxiliaryMomentChunk1824
private theorem auxiliaryMomentChunk1872 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1872+k))=24590021861956 := by decide +kernel
private theorem auxiliaryMomentPrefix1872 : (∑ k∈Finset.range 1920,auxiliaryMomentSlice k)=1352579807335840 :=
  join auxiliaryMomentSlice 1872 48 1327989785473884 24590021861956 auxiliaryMomentPrefix1824 auxiliaryMomentChunk1872
private theorem auxiliaryMomentChunk1920 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1920+k))=24167868395524 := by decide +kernel
private theorem auxiliaryMomentPrefix1920 : (∑ k∈Finset.range 1968,auxiliaryMomentSlice k)=1376747675731364 :=
  join auxiliaryMomentSlice 1920 48 1352579807335840 24167868395524 auxiliaryMomentPrefix1872 auxiliaryMomentChunk1920
private theorem auxiliaryMomentChunk1968 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1968+k))=23749383321028 := by decide +kernel
private theorem auxiliaryMomentPrefix1968 : (∑ k∈Finset.range 2016,auxiliaryMomentSlice k)=1400497059052392 :=
  join auxiliaryMomentSlice 1968 48 1376747675731364 23749383321028 auxiliaryMomentPrefix1920 auxiliaryMomentChunk1968
private theorem auxiliaryMomentChunk2016 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2016+k))=23334561330052 := by decide +kernel
private theorem auxiliaryMomentPrefix2016 : (∑ k∈Finset.range 2064,auxiliaryMomentSlice k)=1423831620382444 :=
  join auxiliaryMomentSlice 2016 48 1400497059052392 23334561330052 auxiliaryMomentPrefix1968 auxiliaryMomentChunk2016
private theorem auxiliaryMomentChunk2064 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2064+k))=22923397114180 := by decide +kernel
private theorem auxiliaryMomentPrefix2064 : (∑ k∈Finset.range 2112,auxiliaryMomentSlice k)=1446755017496624 :=
  join auxiliaryMomentSlice 2064 48 1423831620382444 22923397114180 auxiliaryMomentPrefix2016 auxiliaryMomentChunk2064
private theorem auxiliaryMomentChunk2112 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2112+k))=22515885364996 := by decide +kernel
private theorem auxiliaryMomentPrefix2112 : (∑ k∈Finset.range 2160,auxiliaryMomentSlice k)=1469270902861620 :=
  join auxiliaryMomentSlice 2112 48 1446755017496624 22515885364996 auxiliaryMomentPrefix2064 auxiliaryMomentChunk2112
private theorem auxiliaryMomentChunk2160 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2160+k))=22112020774084 := by decide +kernel
private theorem auxiliaryMomentPrefix2160 : (∑ k∈Finset.range 2208,auxiliaryMomentSlice k)=1491382923635704 :=
  join auxiliaryMomentSlice 2160 48 1469270902861620 22112020774084 auxiliaryMomentPrefix2112 auxiliaryMomentChunk2160
private theorem auxiliaryMomentChunk2208 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2208+k))=21711798033028 := by decide +kernel
private theorem auxiliaryMomentPrefix2208 : (∑ k∈Finset.range 2256,auxiliaryMomentSlice k)=1513094721668732 :=
  join auxiliaryMomentSlice 2208 48 1491382923635704 21711798033028 auxiliaryMomentPrefix2160 auxiliaryMomentChunk2208
private theorem auxiliaryMomentChunk2256 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2256+k))=21315211833412 := by decide +kernel
private theorem auxiliaryMomentPrefix2256 : (∑ k∈Finset.range 2304,auxiliaryMomentSlice k)=1534409933502144 :=
  join auxiliaryMomentSlice 2256 48 1513094721668732 21315211833412 auxiliaryMomentPrefix2208 auxiliaryMomentChunk2256
private theorem auxiliaryMomentChunk2304 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2304+k))=20922256866820 := by decide +kernel
private theorem auxiliaryMomentPrefix2304 : (∑ k∈Finset.range 2352,auxiliaryMomentSlice k)=1555332190368964 :=
  join auxiliaryMomentSlice 2304 48 1534409933502144 20922256866820 auxiliaryMomentPrefix2256 auxiliaryMomentChunk2304
private theorem auxiliaryMomentChunk2352 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2352+k))=20532927824836 := by decide +kernel
private theorem auxiliaryMomentPrefix2352 : (∑ k∈Finset.range 2400,auxiliaryMomentSlice k)=1575865118193800 :=
  join auxiliaryMomentSlice 2352 48 1555332190368964 20532927824836 auxiliaryMomentPrefix2304 auxiliaryMomentChunk2352
private theorem auxiliaryMomentChunk2400 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2400+k))=20147219399044 := by decide +kernel
private theorem auxiliaryMomentPrefix2400 : (∑ k∈Finset.range 2448,auxiliaryMomentSlice k)=1596012337592844 :=
  join auxiliaryMomentSlice 2400 48 1575865118193800 20147219399044 auxiliaryMomentPrefix2352 auxiliaryMomentChunk2400
private theorem auxiliaryMomentChunk2448 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2448+k))=19765126281028 := by decide +kernel
private theorem auxiliaryMomentPrefix2448 : (∑ k∈Finset.range 2496,auxiliaryMomentSlice k)=1615777463873872 :=
  join auxiliaryMomentSlice 2448 48 1596012337592844 19765126281028 auxiliaryMomentPrefix2400 auxiliaryMomentChunk2448
private theorem auxiliaryMomentChunk2496 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2496+k))=19386643162372 := by decide +kernel
private theorem auxiliaryMomentPrefix2496 : (∑ k∈Finset.range 2544,auxiliaryMomentSlice k)=1635164107036244 :=
  join auxiliaryMomentSlice 2496 48 1615777463873872 19386643162372 auxiliaryMomentPrefix2448 auxiliaryMomentChunk2496
private theorem auxiliaryMomentChunk2544 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2544+k))=19011764734660 := by decide +kernel
private theorem auxiliaryMomentPrefix2544 : (∑ k∈Finset.range 2592,auxiliaryMomentSlice k)=1654175871770904 :=
  join auxiliaryMomentSlice 2544 48 1635164107036244 19011764734660 auxiliaryMomentPrefix2496 auxiliaryMomentChunk2544
private theorem auxiliaryMomentChunk2592 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2592+k))=18640485689476 := by decide +kernel
private theorem auxiliaryMomentPrefix2592 : (∑ k∈Finset.range 2640,auxiliaryMomentSlice k)=1672816357460380 :=
  join auxiliaryMomentSlice 2592 48 1654175871770904 18640485689476 auxiliaryMomentPrefix2544 auxiliaryMomentChunk2592
private theorem auxiliaryMomentChunk2640 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2640+k))=18272800718404 := by decide +kernel
private theorem auxiliaryMomentPrefix2640 : (∑ k∈Finset.range 2688,auxiliaryMomentSlice k)=1691089158178784 :=
  join auxiliaryMomentSlice 2640 48 1672816357460380 18272800718404 auxiliaryMomentPrefix2592 auxiliaryMomentChunk2640
private theorem auxiliaryMomentChunk2688 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2688+k))=17908704513028 := by decide +kernel
private theorem auxiliaryMomentPrefix2688 : (∑ k∈Finset.range 2736,auxiliaryMomentSlice k)=1708997862691812 :=
  join auxiliaryMomentSlice 2688 48 1691089158178784 17908704513028 auxiliaryMomentPrefix2640 auxiliaryMomentChunk2688
private theorem auxiliaryMomentChunk2736 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2736+k))=17548191764932 := by decide +kernel
private theorem auxiliaryMomentPrefix2736 : (∑ k∈Finset.range 2784,auxiliaryMomentSlice k)=1726546054456744 :=
  join auxiliaryMomentSlice 2736 48 1708997862691812 17548191764932 auxiliaryMomentPrefix2688 auxiliaryMomentChunk2736
private theorem auxiliaryMomentChunk2784 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2784+k))=17191257165700 := by decide +kernel
private theorem auxiliaryMomentPrefix2784 : (∑ k∈Finset.range 2832,auxiliaryMomentSlice k)=1743737311622444 :=
  join auxiliaryMomentSlice 2784 48 1726546054456744 17191257165700 auxiliaryMomentPrefix2736 auxiliaryMomentChunk2784
private theorem auxiliaryMomentChunk2832 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2832+k))=16837895406916 := by decide +kernel
private theorem auxiliaryMomentPrefix2832 : (∑ k∈Finset.range 2880,auxiliaryMomentSlice k)=1760575207029360 :=
  join auxiliaryMomentSlice 2832 48 1743737311622444 16837895406916 auxiliaryMomentPrefix2784 auxiliaryMomentChunk2832
private theorem auxiliaryMomentChunk2880 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2880+k))=16488101180164 := by decide +kernel
private theorem auxiliaryMomentPrefix2880 : (∑ k∈Finset.range 2928,auxiliaryMomentSlice k)=1777063308209524 :=
  join auxiliaryMomentSlice 2880 48 1760575207029360 16488101180164 auxiliaryMomentPrefix2832 auxiliaryMomentChunk2880
private theorem auxiliaryMomentChunk2928 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2928+k))=16141869177028 := by decide +kernel
private theorem auxiliaryMomentPrefix2928 : (∑ k∈Finset.range 2976,auxiliaryMomentSlice k)=1793205177386552 :=
  join auxiliaryMomentSlice 2928 48 1777063308209524 16141869177028 auxiliaryMomentPrefix2880 auxiliaryMomentChunk2928
private theorem auxiliaryMomentChunk2976 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2976+k))=15799194089092 := by decide +kernel
private theorem auxiliaryMomentPrefix2976 : (∑ k∈Finset.range 3024,auxiliaryMomentSlice k)=1809004371475644 :=
  join auxiliaryMomentSlice 2976 48 1793205177386552 15799194089092 auxiliaryMomentPrefix2928 auxiliaryMomentChunk2976
private theorem auxiliaryMomentChunk3024 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3024+k))=15460070607940 := by decide +kernel
private theorem auxiliaryMomentPrefix3024 : (∑ k∈Finset.range 3072,auxiliaryMomentSlice k)=1824464442083584 :=
  join auxiliaryMomentSlice 3024 48 1809004371475644 15460070607940 auxiliaryMomentPrefix2976 auxiliaryMomentChunk3024
private theorem auxiliaryMomentChunk3072 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3072+k))=15124493425156 := by decide +kernel
private theorem auxiliaryMomentPrefix3072 : (∑ k∈Finset.range 3120,auxiliaryMomentSlice k)=1839588935508740 :=
  join auxiliaryMomentSlice 3072 48 1824464442083584 15124493425156 auxiliaryMomentPrefix3024 auxiliaryMomentChunk3072
private theorem auxiliaryMomentChunk3120 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3120+k))=14792457232324 := by decide +kernel
private theorem auxiliaryMomentPrefix3120 : (∑ k∈Finset.range 3168,auxiliaryMomentSlice k)=1854381392741064 :=
  join auxiliaryMomentSlice 3120 48 1839588935508740 14792457232324 auxiliaryMomentPrefix3072 auxiliaryMomentChunk3120
private theorem auxiliaryMomentChunk3168 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3168+k))=14463956721028 := by decide +kernel
private theorem auxiliaryMomentPrefix3168 : (∑ k∈Finset.range 3216,auxiliaryMomentSlice k)=1868845349462092 :=
  join auxiliaryMomentSlice 3168 48 1854381392741064 14463956721028 auxiliaryMomentPrefix3120 auxiliaryMomentChunk3168
private theorem auxiliaryMomentChunk3216 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3216+k))=14138986582852 := by decide +kernel
private theorem auxiliaryMomentPrefix3216 : (∑ k∈Finset.range 3264,auxiliaryMomentSlice k)=1882984336044944 :=
  join auxiliaryMomentSlice 3216 48 1868845349462092 14138986582852 auxiliaryMomentPrefix3168 auxiliaryMomentChunk3216
private theorem auxiliaryMomentChunk3264 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3264+k))=13675256063498 := by decide +kernel
private theorem auxiliaryMomentPrefix3264 : (∑ k∈Finset.range 3312,auxiliaryMomentSlice k)=1896659592108442 :=
  join auxiliaryMomentSlice 3264 48 1882984336044944 13675256063498 auxiliaryMomentPrefix3216 auxiliaryMomentChunk3264
private theorem auxiliaryMoment : localMoment 9498 3311=1896659592108442 := auxiliaryMomentPrefix3264
private theorem auxiliaryRank : rankKerD 9498 3311=252740412225 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem literal (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    2097152*(252919555086*((1500000000*q)+1)+11141028*((1500000000*q)+3312*H+1))+
      606358464229062097*((1500000000*q)-H+1)+q*6268093303536007027936+h*5671472698876587612+2097152*(q*1896659592108442) <
    606757520166363721*((1500000000*q)+1)+2097152*(252740412225*((1500000000*q)-H+1))+
      q*6262756906169335603278+h*5664122630717099533+2097152*(q*1898432467299040) := by
  have hT : H≤(1500000000*q) := by omega
  have zt : (H:ℤ)≤106*(q:ℤ) := by exact_mod_cast ht
  have zh : 5*(q:ℤ)+h≤H := by exact_mod_cast hh
  have zq : (1:ℤ)≤q := by omega
  apply Int.ofNat_lt.mp
  push_cast [Nat.cast_sub hT]
  linarith only [zt,zh,zq]

theorem endpoint0 (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    EndpointFee 2097152 1048575 29536871295 5504993 3312 q (1500000000*q) H 9500 1116 24555 108662 h :=
  receipts 2097152 1048575 29536871295 5504993 3312 q (1500000000*q) H 9500 1116 24555 108662 h
    29531366302 3311 9498 24551 (by decide) (by decide) (by decide) (by decide)
    (sv:=606757520166363721) (cv:=606358464229062097) (sg:=6268093303536007027936) (cg:=6262756906169335603278) (sp:=5671472698876587612) (cp:=5664122630717099533) (rp:=252919555086) (ra:=252740412225) (pm:=1898432467299040) (am:=1896659592108442)
    sourceSize sourceGrade sourcePower cofactorSize cofactorGrade cofactorPower
    primaryMoment primaryRank auxiliaryMoment auxiliaryRank (literal q H h hq ht hh)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroP0P64Numbers

end Merged_ZeroP0P64Numbers06407
