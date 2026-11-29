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
abbrev W : ℕ := 19052761983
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

private theorem src0 : (∑ i∈Finset.range 96,entry 19052761983 1152 (0+i))=8265687628928824 := by decide +kernel
private theorem src1 : (∑ i∈Finset.range 96,entry 19052761983 1152 (96+i))=8178351608748088 := by decide +kernel
private theorem src2 : (∑ i∈Finset.range 96,entry 19052761983 1152 (192+i))=8091479443708216 := by decide +kernel
private theorem src3 : (∑ i∈Finset.range 96,entry 19052761983 1152 (288+i))=8005071133809208 := by decide +kernel
private theorem src4 : (∑ i∈Finset.range 96,entry 19052761983 1152 (384+i))=7919126679051064 := by decide +kernel
private theorem src5 : (∑ i∈Finset.range 96,entry 19052761983 1152 (480+i))=7833646079433784 := by decide +kernel
private theorem src6 : (∑ i∈Finset.range 96,entry 19052761983 1152 (576+i))=7748629334957368 := by decide +kernel
private theorem src7 : (∑ i∈Finset.range 96,entry 19052761983 1152 (672+i))=7664076445621816 := by decide +kernel
private theorem src8 : (∑ i∈Finset.range 96,entry 19052761983 1152 (768+i))=7579987411427128 := by decide +kernel
private theorem src9 : (∑ i∈Finset.range 96,entry 19052761983 1152 (864+i))=7496362232373304 := by decide +kernel
private theorem src10 : (∑ i∈Finset.range 96,entry 19052761983 1152 (960+i))=7413200908460344 := by decide +kernel
private theorem src11 : (∑ i∈Finset.range 96,entry 19052761983 1152 (1056+i))=7330503439688248 := by decide +kernel
private theorem src12 : (∑ i∈Finset.range 1,entry 19052761983 1152 (1152+i))=37965152659555 := by decide +kernel

private theorem src_dimension : varsKerDExact 1048575 19052761983 1152=93564087498866947 := by
  change (∑ i∈Finset.range 1153,entry 19052761983 1152 i)=93564087498866947
  have prefix0 : (∑ i∈Finset.range 96,entry 19052761983 1152 i)=8265687628928824 := by simpa only [zero_add] using src0
  have prefix1 : (∑ i∈Finset.range 192,entry 19052761983 1152 i)=16444039237676912 := join (entry 19052761983 1152) 96 96 8265687628928824 8178351608748088 prefix0 src1
  have prefix2 : (∑ i∈Finset.range 288,entry 19052761983 1152 i)=24535518681385128 := join (entry 19052761983 1152) 192 96 16444039237676912 8091479443708216 prefix1 src2
  have prefix3 : (∑ i∈Finset.range 384,entry 19052761983 1152 i)=32540589815194336 := join (entry 19052761983 1152) 288 96 24535518681385128 8005071133809208 prefix2 src3
  have prefix4 : (∑ i∈Finset.range 480,entry 19052761983 1152 i)=40459716494245400 := join (entry 19052761983 1152) 384 96 32540589815194336 7919126679051064 prefix3 src4
  have prefix5 : (∑ i∈Finset.range 576,entry 19052761983 1152 i)=48293362573679184 := join (entry 19052761983 1152) 480 96 40459716494245400 7833646079433784 prefix4 src5
  have prefix6 : (∑ i∈Finset.range 672,entry 19052761983 1152 i)=56041991908636552 := join (entry 19052761983 1152) 576 96 48293362573679184 7748629334957368 prefix5 src6
  have prefix7 : (∑ i∈Finset.range 768,entry 19052761983 1152 i)=63706068354258368 := join (entry 19052761983 1152) 672 96 56041991908636552 7664076445621816 prefix6 src7
  have prefix8 : (∑ i∈Finset.range 864,entry 19052761983 1152 i)=71286055765685496 := join (entry 19052761983 1152) 768 96 63706068354258368 7579987411427128 prefix7 src8
  have prefix9 : (∑ i∈Finset.range 960,entry 19052761983 1152 i)=78782417998058800 := join (entry 19052761983 1152) 864 96 71286055765685496 7496362232373304 prefix8 src9
  have prefix10 : (∑ i∈Finset.range 1056,entry 19052761983 1152 i)=86195618906519144 := join (entry 19052761983 1152) 960 96 78782417998058800 7413200908460344 prefix9 src10
  have prefix11 : (∑ i∈Finset.range 1152,entry 19052761983 1152 i)=93526122346207392 := join (entry 19052761983 1152) 1056 96 86195618906519144 7330503439688248 prefix10 src11
  have prefix12 : (∑ i∈Finset.range 1153,entry 19052761983 1152 i)=93564087498866947 := join (entry 19052761983 1152) 1152 1 93526122346207392 37965152659555 prefix11 src12
  exact prefix12

private theorem cof0 : (∑ i∈Finset.range 96,entry 19047250104 1151 (0+i))=8260893479068072 := by decide +kernel
private theorem cof1 : (∑ i∈Finset.range 96,entry 19047250104 1151 (96+i))=8173582857598120 := by decide +kernel
private theorem cof2 : (∑ i∈Finset.range 96,entry 19047250104 1151 (192+i))=8086736091269032 := by decide +kernel
private theorem cof3 : (∑ i∈Finset.range 96,entry 19047250104 1151 (288+i))=8000353180080808 := by decide +kernel
private theorem cof4 : (∑ i∈Finset.range 96,entry 19047250104 1151 (384+i))=7914434124033448 := by decide +kernel
private theorem cof5 : (∑ i∈Finset.range 96,entry 19047250104 1151 (480+i))=7828978923126952 := by decide +kernel
private theorem cof6 : (∑ i∈Finset.range 96,entry 19047250104 1151 (576+i))=7743987577361320 := by decide +kernel
private theorem cof7 : (∑ i∈Finset.range 96,entry 19047250104 1151 (672+i))=7659460086736552 := by decide +kernel
private theorem cof8 : (∑ i∈Finset.range 96,entry 19047250104 1151 (768+i))=7575396451252648 := by decide +kernel
private theorem cof9 : (∑ i∈Finset.range 96,entry 19047250104 1151 (864+i))=7491796670909608 := by decide +kernel
private theorem cof10 : (∑ i∈Finset.range 96,entry 19047250104 1151 (960+i))=7408660745707432 := by decide +kernel
private theorem cof11 : (∑ i∈Finset.range 96,entry 19047250104 1151 (1056+i))=7288046971146949 := by decide +kernel

private theorem cof_dimension : varsKerDExact 1048575 19047250104 1151=93432327158290941 := by
  change (∑ i∈Finset.range 1152,entry 19047250104 1151 i)=93432327158290941
  have prefix0 : (∑ i∈Finset.range 96,entry 19047250104 1151 i)=8260893479068072 := by simpa only [zero_add] using cof0
  have prefix1 : (∑ i∈Finset.range 192,entry 19047250104 1151 i)=16434476336666192 := join (entry 19047250104 1151) 96 96 8260893479068072 8173582857598120 prefix0 cof1
  have prefix2 : (∑ i∈Finset.range 288,entry 19047250104 1151 i)=24521212427935224 := join (entry 19047250104 1151) 192 96 16434476336666192 8086736091269032 prefix1 cof2
  have prefix3 : (∑ i∈Finset.range 384,entry 19047250104 1151 i)=32521565608016032 := join (entry 19047250104 1151) 288 96 24521212427935224 8000353180080808 prefix2 cof3
  have prefix4 : (∑ i∈Finset.range 480,entry 19047250104 1151 i)=40435999732049480 := join (entry 19047250104 1151) 384 96 32521565608016032 7914434124033448 prefix3 cof4
  have prefix5 : (∑ i∈Finset.range 576,entry 19047250104 1151 i)=48264978655176432 := join (entry 19047250104 1151) 480 96 40435999732049480 7828978923126952 prefix4 cof5
  have prefix6 : (∑ i∈Finset.range 672,entry 19047250104 1151 i)=56008966232537752 := join (entry 19047250104 1151) 576 96 48264978655176432 7743987577361320 prefix5 cof6
  have prefix7 : (∑ i∈Finset.range 768,entry 19047250104 1151 i)=63668426319274304 := join (entry 19047250104 1151) 672 96 56008966232537752 7659460086736552 prefix6 cof7
  have prefix8 : (∑ i∈Finset.range 864,entry 19047250104 1151 i)=71243822770526952 := join (entry 19047250104 1151) 768 96 63668426319274304 7575396451252648 prefix7 cof8
  have prefix9 : (∑ i∈Finset.range 960,entry 19047250104 1151 i)=78735619441436560 := join (entry 19047250104 1151) 864 96 71243822770526952 7491796670909608 prefix8 cof9
  have prefix10 : (∑ i∈Finset.range 1056,entry 19047250104 1151 i)=86144280187143992 := join (entry 19047250104 1151) 960 96 78735619441436560 7408660745707432 prefix9 cof10
  have prefix11 : (∑ i∈Finset.range 1152,entry 19047250104 1151 i)=93432327158290941 := join (entry 19047250104 1151) 1056 96 86144280187143992 7288046971146949 prefix10 cof11
  exact prefix11


private theorem rank1 : rankKerD M Slope=43218160576 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem rank2 : rankKerD (M-2) (Slope-1)=43155753855 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem budget (WF n e : ℕ) (lo : 5511879≤WF) (sum : n+e=2097152) :
    (2097152:ℤ)*(localSize M Slope 0 0-localSize (M-2) (Slope-1) 0 0)+
      (n:ℤ)*(regularCost J Slope M B:ℕ)+(e:ℤ)*(exceptionalCost Slope B:ℕ) <
    sourceSize 1048575 W Slope 0 0-sourceSize 1048575 (W-WF) (Slope-1) 0 0 := by
  have mm := B6402ProfileBudget.vars_mono 1048575 (W-WF) (W-5511879) (Slope-1)
    (by decide) (Nat.sub_le_sub_left lo _)
  change _≤varsKerDExact 1048575 19047250104 1151 at mm
  rw [cof_dimension] at mm
  have hi : (varsKerDExact 1048575 (W-WF) (Slope-1):ℤ)≤93432327158290941 := by exact_mod_cast mm
  have sn : (n:ℤ)+(e:ℤ)=2097152 := by exact_mod_cast sum
  have r : regularCost J Slope M B=421504 := by decide +kernel
  have x : exceptionalCost Slope B=159680 := by decide +kernel
  have sr : varsKerDExact 1048575 W Slope=93564087498866947 := src_dimension
  simp only [localSize,sourceSize,rank1,rank2,sr,Int.reduceAdd,r,x,Nat.cast_ofNat,
    Int.reduceMul,Int.reduceSub,zero_mul,sub_zero,mul_one]
  omega

end ProximityPrize.SubmissionBinaryLower.B6407UniformUpperBudget
