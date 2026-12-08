import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.ProfileBudget
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformUpperBudget

open B6401ContactKerD B6401QuotInterp B6401Params
open B6402DimensionBudget B6402InterpolationPrice
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

abbrev M : ℕ := 6400
abbrev Slope : ℕ := 1152
abbrev B : ℕ := 64
abbrev W : ℕ := 19051748223
abbrev J : ℕ := 18170

private def entry (W s k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,
    if k+r≤s then
      let cost := k*(1048575-1)+r*1048575
      if cost≤W then
        let rem0 := W-cost
        let bmax := rem0/(2*1048575)
        let c0 := rem0/2+1
        (bmax+1)*c0-1048575*bmax*(bmax+1)/2
      else 0
    else 0

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private theorem src0 : (∑ i∈Finset.range 96,entry 19051748223 1152 (0+i))=8264805771974488 := by decide +kernel
private theorem src1 : (∑ i∈Finset.range 96,entry 19051748223 1152 (96+i))=8177474423195224 := by decide +kernel
private theorem src2 : (∑ i∈Finset.range 96,entry 19051748223 1152 (192+i))=8090606929556824 := by decide +kernel
private theorem src3 : (∑ i∈Finset.range 96,entry 19051748223 1152 (288+i))=8004203291059288 := by decide +kernel
private theorem src4 : (∑ i∈Finset.range 96,entry 19051748223 1152 (384+i))=7918263507702616 := by decide +kernel
private theorem src5 : (∑ i∈Finset.range 96,entry 19051748223 1152 (480+i))=7832787579486808 := by decide +kernel
private theorem src6 : (∑ i∈Finset.range 96,entry 19051748223 1152 (576+i))=7747775506411864 := by decide +kernel
private theorem src7 : (∑ i∈Finset.range 96,entry 19051748223 1152 (672+i))=7663227288477784 := by decide +kernel
private theorem src8 : (∑ i∈Finset.range 96,entry 19051748223 1152 (768+i))=7579142925684568 := by decide +kernel
private theorem src9 : (∑ i∈Finset.range 96,entry 19051748223 1152 (864+i))=7495522418032216 := by decide +kernel
private theorem src10 : (∑ i∈Finset.range 96,entry 19051748223 1152 (960+i))=7412365765520728 := by decide +kernel
private theorem src11 : (∑ i∈Finset.range 96,entry 19051748223 1152 (1056+i))=7329672968150104 := by decide +kernel
private theorem src12 : (∑ i∈Finset.range 1,entry 19051748223 1152 (1152+i))=37960839539942 := by decide +kernel

private theorem src_dimension : varsKerDExact 1048575 19051748223 1152=93553809214792454 := by
  change (∑ i∈Finset.range 1153,entry 19051748223 1152 i)=93553809214792454
  have prefix0 : (∑ i∈Finset.range 96,entry 19051748223 1152 i)=8264805771974488 := by simpa only [zero_add] using src0
  have prefix1 : (∑ i∈Finset.range 192,entry 19051748223 1152 i)=16442280195169712 := join (entry 19051748223 1152) 96 96 8264805771974488 8177474423195224 prefix0 src1
  have prefix2 : (∑ i∈Finset.range 288,entry 19051748223 1152 i)=24532887124726536 := join (entry 19051748223 1152) 192 96 16442280195169712 8090606929556824 prefix1 src2
  have prefix3 : (∑ i∈Finset.range 384,entry 19051748223 1152 i)=32537090415785824 := join (entry 19051748223 1152) 288 96 24532887124726536 8004203291059288 prefix2 src3
  have prefix4 : (∑ i∈Finset.range 480,entry 19051748223 1152 i)=40455353923488440 := join (entry 19051748223 1152) 384 96 32537090415785824 7918263507702616 prefix3 src4
  have prefix5 : (∑ i∈Finset.range 576,entry 19051748223 1152 i)=48288141502975248 := join (entry 19051748223 1152) 480 96 40455353923488440 7832787579486808 prefix4 src5
  have prefix6 : (∑ i∈Finset.range 672,entry 19051748223 1152 i)=56035917009387112 := join (entry 19051748223 1152) 576 96 48288141502975248 7747775506411864 prefix5 src6
  have prefix7 : (∑ i∈Finset.range 768,entry 19051748223 1152 i)=63699144297864896 := join (entry 19051748223 1152) 672 96 56035917009387112 7663227288477784 prefix6 src7
  have prefix8 : (∑ i∈Finset.range 864,entry 19051748223 1152 i)=71278287223549464 := join (entry 19051748223 1152) 768 96 63699144297864896 7579142925684568 prefix7 src8
  have prefix9 : (∑ i∈Finset.range 960,entry 19051748223 1152 i)=78773809641581680 := join (entry 19051748223 1152) 864 96 71278287223549464 7495522418032216 prefix8 src9
  have prefix10 : (∑ i∈Finset.range 1056,entry 19051748223 1152 i)=86186175407102408 := join (entry 19051748223 1152) 960 96 78773809641581680 7412365765520728 prefix9 src10
  have prefix11 : (∑ i∈Finset.range 1152,entry 19051748223 1152 i)=93515848375252512 := join (entry 19051748223 1152) 1056 96 86186175407102408 7329672968150104 prefix10 src11
  have prefix12 : (∑ i∈Finset.range 1153,entry 19051748223 1152 i)=93553809214792454 := join (entry 19051748223 1152) 1152 1 93515848375252512 37960839539942 prefix11 src12
  exact prefix12

private theorem cof0 : (∑ i∈Finset.range 96,entry 19046235123 1151 (0+i))=8260010814885352 := by decide +kernel
private theorem cof1 : (∑ i∈Finset.range 96,entry 19046235123 1151 (96+i))=8172704870443240 := by decide +kernel
private theorem cof2 : (∑ i∈Finset.range 96,entry 19046235123 1151 (192+i))=8085862781141992 := by decide +kernel
private theorem cof3 : (∑ i∈Finset.range 96,entry 19046235123 1151 (288+i))=7999484546981608 := by decide +kernel
private theorem cof4 : (∑ i∈Finset.range 96,entry 19046235123 1151 (384+i))=7913570167962088 := by decide +kernel
private theorem cof5 : (∑ i∈Finset.range 96,entry 19046235123 1151 (480+i))=7828119644083432 := by decide +kernel
private theorem cof6 : (∑ i∈Finset.range 96,entry 19046235123 1151 (576+i))=7743132975345640 := by decide +kernel
private theorem cof7 : (∑ i∈Finset.range 96,entry 19046235123 1151 (672+i))=7658610161748712 := by decide +kernel
private theorem cof8 : (∑ i∈Finset.range 96,entry 19046235123 1151 (768+i))=7574551203292648 := by decide +kernel
private theorem cof9 : (∑ i∈Finset.range 96,entry 19046235123 1151 (864+i))=7490956099977448 := by decide +kernel
private theorem cof10 : (∑ i∈Finset.range 96,entry 19046235123 1151 (960+i))=7407824851803112 := by decide +kernel
private theorem cof11 : (∑ i∈Finset.range 96,entry 19046235123 1151 (1056+i))=7287220071447887 := by decide +kernel

private theorem cof_dimension : varsKerDExact 1048575 19046235123 1151=93422048189113159 := by
  change (∑ i∈Finset.range 1152,entry 19046235123 1151 i)=93422048189113159
  have prefix0 : (∑ i∈Finset.range 96,entry 19046235123 1151 i)=8260010814885352 := by simpa only [zero_add] using cof0
  have prefix1 : (∑ i∈Finset.range 192,entry 19046235123 1151 i)=16432715685328592 := join (entry 19046235123 1151) 96 96 8260010814885352 8172704870443240 prefix0 cof1
  have prefix2 : (∑ i∈Finset.range 288,entry 19046235123 1151 i)=24518578466470584 := join (entry 19046235123 1151) 192 96 16432715685328592 8085862781141992 prefix1 cof2
  have prefix3 : (∑ i∈Finset.range 384,entry 19046235123 1151 i)=32518063013452192 := join (entry 19046235123 1151) 288 96 24518578466470584 7999484546981608 prefix2 cof3
  have prefix4 : (∑ i∈Finset.range 480,entry 19046235123 1151 i)=40431633181414280 := join (entry 19046235123 1151) 384 96 32518063013452192 7913570167962088 prefix3 cof4
  have prefix5 : (∑ i∈Finset.range 576,entry 19046235123 1151 i)=48259752825497712 := join (entry 19046235123 1151) 480 96 40431633181414280 7828119644083432 prefix4 cof5
  have prefix6 : (∑ i∈Finset.range 672,entry 19046235123 1151 i)=56002885800843352 := join (entry 19046235123 1151) 576 96 48259752825497712 7743132975345640 prefix5 cof6
  have prefix7 : (∑ i∈Finset.range 768,entry 19046235123 1151 i)=63661495962592064 := join (entry 19046235123 1151) 672 96 56002885800843352 7658610161748712 prefix6 cof7
  have prefix8 : (∑ i∈Finset.range 864,entry 19046235123 1151 i)=71236047165884712 := join (entry 19046235123 1151) 768 96 63661495962592064 7574551203292648 prefix7 cof8
  have prefix9 : (∑ i∈Finset.range 960,entry 19046235123 1151 i)=78727003265862160 := join (entry 19046235123 1151) 864 96 71236047165884712 7490956099977448 prefix8 cof9
  have prefix10 : (∑ i∈Finset.range 1056,entry 19046235123 1151 i)=86134828117665272 := join (entry 19046235123 1151) 960 96 78727003265862160 7407824851803112 prefix9 cof10
  have prefix11 : (∑ i∈Finset.range 1152,entry 19046235123 1151 i)=93422048189113159 := join (entry 19046235123 1151) 1056 96 86134828117665272 7287220071447887 prefix10 cof11
  exact prefix11

private theorem rank1 : rankKerD M Slope=43218160576 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem rank2 : rankKerD (M-2) (Slope-1)=43155753855 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem budget (WF n e : ℕ) (lo : 5513100≤WF) (sum : n+e=2097152) :
    (2097152:ℤ)*(localSize M Slope 0 0-localSize (M-2) (Slope-1) 0 0)+
      (n:ℤ)*(regularCost J Slope M B:ℕ)+(e:ℤ)*(exceptionalCost Slope B:ℕ) <
    sourceSize 1048575 W Slope 0 0-sourceSize 1048575 (W-WF) (Slope-1) 0 0 := by
  have mm := B6402ProfileBudget.vars_mono 1048575 (W-WF) (W-5513100) (Slope-1)
    (by decide) (Nat.sub_le_sub_left lo _)
  change _≤varsKerDExact 1048575 19046235123 1151 at mm
  rw [cof_dimension] at mm
  have hi : (varsKerDExact 1048575 (W-WF) (Slope-1):ℤ)≤93422048189113159 := by exact_mod_cast mm
  have sn : (n:ℤ)+(e:ℤ)=2097152 := by exact_mod_cast sum
  have r : regularCost J Slope M B=421504 := by decide +kernel
  have x : exceptionalCost Slope B=159680 := by decide +kernel
  unfold sourceSize localSize
  rw [src_dimension,rank1,rank2,r,x]
  push_cast
  omega

end ProximityPrize.SubmissionBinaryLower.B6407UniformUpperBudget
