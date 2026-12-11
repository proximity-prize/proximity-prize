import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.LocalMoments
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open B6407GradedShear B6402LocalMoments B6401ContactKerD
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private def localSlice (m s q : ℕ) :=
  let n:=m-q
  basic q n + (if q+1≤s then basic (q+1) n else 0) +
      (if q+2≤s then high q n (s-q+1-2) else 0)

private theorem sum_add (f : ℕ→ℕ) (a b av bv : ℕ)
    (left : (∑ j∈Finset.range a,f j)=av)
    (right : (∑ j∈Finset.range b,f (a+j))=bv) :
    (∑ j∈Finset.range (a+b),f j)=av+bv := by
  rw [Finset.sum_range_add,left,right]

open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
private theorem sourcePrefix3951 : affineMoments 1048575 3950 17930 3951 = ![7807176,20558896800,0,21557534932611600,63869586621595017900,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix17931 : affineMoments 1048575 3950 17930 17931 = ![63035166,624780724890,0,655129329260608350,7938635866275956412150,0,0,0] := by
  apply extendPairReceipt 1048575 3950 17930 3951 6990 0 3950 0 3951 0 0 (by decide) _ _ sourcePrefix3951
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix21881 : affineMoments 1048575 3950 17930 21881 = ![70836416,774932685165,10275547775,812574900462674150,10976107679553340123425,214472721624343917275,204537350274775,20296778669025] := by
  apply extendPairReceipt 1048575 3950 17930 17931 1975 1 3949 2 3949 2 (-2) (by decide) _ _ sourcePrefix17931
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem source6412 : affineMoments 1048575 3950 17930 21881 = ![70836416,774932685165,10275547775,812574900462674150,10976107679553340123425,214472721624343917275,204537350274775,20296778669025] := sourcePrefix21881
#print axioms source6412
private theorem cofactorPrefix3950 : affineMoments 1048575 3949 17926 3950 = ![7803225,20543290350,0,21541170407106075,63804946745848194150,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix17926 : affineMoments 1048575 3949 17926 17926 = ![63001437,624273737594,0,654597715150911587,7929987065711612105094,0,0,0] := by
  apply extendPairReceipt 1048575 3949 17926 3950 6988 0 3949 0 3950 0 0 (by decide) _ _ cofactorPrefix3950
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix17927 : affineMoments 1048575 3949 17926 17927 = ![63005386,624344527368,0,654671943530388311,7931317683642111859518,0,0,0] := by
  rw [show 17927=17926+1 by decide, momentsNext, cofactorPrefix17926]
  decide +kernel
private theorem cofactorPrefix21875 : affineMoments 1048575 3949 17926 21875 = ![70802686,774386669744,10267742576,812002362444610711,10965884126069829519519,214261352971366917601,204335773197500,20276219780124] := by
  apply extendPairReceipt 1048575 3949 17926 17927 1974 1 3949 2 3947 2 (-2) (by decide) _ _ cofactorPrefix17927
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix21876 : affineMoments 1048575 3949 17926 21876 = ![70802687,774386691619,10267746525,812002385382184887,10965884627829264619519,214261443551847338625,204335859581875,20276235374725] := by
  rw [show 21876=21875+1 by decide, momentsNext, cofactorPrefix21875]
  decide +kernel
theorem cofactor6412 : affineMoments 1048575 3949 17926 21876 = ![70802687,774386691619,10267746525,812002385382184887,10965884627829264619519,214261443551847338625,204335859581875,20276235374725] := cofactorPrefix21876
#print axioms cofactor6412
private theorem rank_5998_3949 : rankKerD 5998 3949 = 105594711349 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem chunk_5998_3949_0 : (∑ d∈Finset.range 256,localSlice 5998 3949 (0+d)) = 81084802462272 := by decide +kernel
private theorem prefix_5998_3949_256 : (∑ d∈Finset.range 256,localSlice 5998 3949 d) = 81084802462272 := by
  simpa only [Nat.zero_add] using chunk_5998_3949_0
private theorem chunk_5998_3949_256 : (∑ d∈Finset.range 256,localSlice 5998 3949 (256+d)) = 73185502802496 := by decide +kernel
private theorem prefix_5998_3949_512 : (∑ d∈Finset.range 512,localSlice 5998 3949 d) = 154270305264768 := by
  exact sum_add (localSlice 5998 3949) 256 256 _ _ prefix_5998_3949_256 chunk_5998_3949_256
private theorem chunk_5998_3949_512 : (∑ d∈Finset.range 256,localSlice 5998 3949 (512+d)) = 65714131202624 := by decide +kernel
private theorem prefix_5998_3949_768 : (∑ d∈Finset.range 768,localSlice 5998 3949 d) = 219984436467392 := by
  exact sum_add (localSlice 5998 3949) 512 256 _ _ prefix_5998_3949_512 chunk_5998_3949_512
private theorem chunk_5998_3949_768 : (∑ d∈Finset.range 256,localSlice 5998 3949 (768+d)) = 58666392695360 := by decide +kernel
private theorem prefix_5998_3949_1024 : (∑ d∈Finset.range 1024,localSlice 5998 3949 d) = 278650829162752 := by
  exact sum_add (localSlice 5998 3949) 768 256 _ _ prefix_5998_3949_768 chunk_5998_3949_768
private theorem chunk_5998_3949_1024 : (∑ d∈Finset.range 256,localSlice 5998 3949 (1024+d)) = 52037992313408 := by decide +kernel
private theorem prefix_5998_3949_1280 : (∑ d∈Finset.range 1280,localSlice 5998 3949 d) = 330688821476160 := by
  exact sum_add (localSlice 5998 3949) 1024 256 _ _ prefix_5998_3949_1024 chunk_5998_3949_1024
private theorem chunk_5998_3949_1280 : (∑ d∈Finset.range 256,localSlice 5998 3949 (1280+d)) = 45824635089472 := by decide +kernel
private theorem prefix_5998_3949_1536 : (∑ d∈Finset.range 1536,localSlice 5998 3949 d) = 376513456565632 := by
  exact sum_add (localSlice 5998 3949) 1280 256 _ _ prefix_5998_3949_1280 chunk_5998_3949_1280
private theorem chunk_5998_3949_1536 : (∑ d∈Finset.range 256,localSlice 5998 3949 (1536+d)) = 40022026056256 := by decide +kernel
private theorem prefix_5998_3949_1792 : (∑ d∈Finset.range 1792,localSlice 5998 3949 d) = 416535482621888 := by
  exact sum_add (localSlice 5998 3949) 1536 256 _ _ prefix_5998_3949_1536 chunk_5998_3949_1536
private theorem chunk_5998_3949_1792 : (∑ d∈Finset.range 256,localSlice 5998 3949 (1792+d)) = 34625870246464 := by decide +kernel
private theorem prefix_5998_3949_2048 : (∑ d∈Finset.range 2048,localSlice 5998 3949 d) = 451161352868352 := by
  exact sum_add (localSlice 5998 3949) 1792 256 _ _ prefix_5998_3949_1792 chunk_5998_3949_1792
private theorem chunk_5998_3949_2048 : (∑ d∈Finset.range 256,localSlice 5998 3949 (2048+d)) = 29631872692800 := by decide +kernel
private theorem prefix_5998_3949_2304 : (∑ d∈Finset.range 2304,localSlice 5998 3949 d) = 480793225561152 := by
  exact sum_add (localSlice 5998 3949) 2048 256 _ _ prefix_5998_3949_2048 chunk_5998_3949_2048
private theorem chunk_5998_3949_2304 : (∑ d∈Finset.range 256,localSlice 5998 3949 (2304+d)) = 25035738427968 := by decide +kernel
private theorem prefix_5998_3949_2560 : (∑ d∈Finset.range 2560,localSlice 5998 3949 d) = 505828963989120 := by
  exact sum_add (localSlice 5998 3949) 2304 256 _ _ prefix_5998_3949_2304 chunk_5998_3949_2304
private theorem chunk_5998_3949_2560 : (∑ d∈Finset.range 256,localSlice 5998 3949 (2560+d)) = 20833172484672 := by decide +kernel
private theorem prefix_5998_3949_2816 : (∑ d∈Finset.range 2816,localSlice 5998 3949 d) = 526662136473792 := by
  exact sum_add (localSlice 5998 3949) 2560 256 _ _ prefix_5998_3949_2560 chunk_5998_3949_2560
private theorem chunk_5998_3949_2816 : (∑ d∈Finset.range 256,localSlice 5998 3949 (2816+d)) = 17019879895616 := by decide +kernel
private theorem prefix_5998_3949_3072 : (∑ d∈Finset.range 3072,localSlice 5998 3949 d) = 543682016369408 := by
  exact sum_add (localSlice 5998 3949) 2816 256 _ _ prefix_5998_3949_2816 chunk_5998_3949_2816
private theorem chunk_5998_3949_3072 : (∑ d∈Finset.range 256,localSlice 5998 3949 (3072+d)) = 13591565693504 := by decide +kernel
private theorem prefix_5998_3949_3328 : (∑ d∈Finset.range 3328,localSlice 5998 3949 d) = 557273582062912 := by
  exact sum_add (localSlice 5998 3949) 3072 256 _ _ prefix_5998_3949_3072 chunk_5998_3949_3072
private theorem chunk_5998_3949_3328 : (∑ d∈Finset.range 256,localSlice 5998 3949 (3328+d)) = 10543934911040 := by decide +kernel
private theorem prefix_5998_3949_3584 : (∑ d∈Finset.range 3584,localSlice 5998 3949 d) = 567817516973952 := by
  exact sum_add (localSlice 5998 3949) 3328 256 _ _ prefix_5998_3949_3328 chunk_5998_3949_3328
private theorem chunk_5998_3949_3584 : (∑ d∈Finset.range 256,localSlice 5998 3949 (3584+d)) = 7872692580928 := by decide +kernel
private theorem prefix_5998_3949_3840 : (∑ d∈Finset.range 3840,localSlice 5998 3949 d) = 575690209554880 := by
  exact sum_add (localSlice 5998 3949) 3584 256 _ _ prefix_5998_3949_3584 chunk_5998_3949_3584
private theorem chunk_5998_3949_3840 : (∑ d∈Finset.range 110,localSlice 5998 3949 (3840+d)) = 2643866200597 := by decide +kernel
private theorem prefix_5998_3949_3950 : (∑ d∈Finset.range 3950,localSlice 5998 3949 d) = 578334075755477 := by
  exact sum_add (localSlice 5998 3949) 3840 110 _ _ prefix_5998_3949_3840 chunk_5998_3949_3840
theorem local_5998_3949 : rankKerD 5998 3949 = 105594711349 ∧ localMoment 5998 3949 = 578334075755477 := ⟨rank_5998_3949,prefix_5998_3949_3950⟩
private theorem rank_5999_3949 : rankKerD 5999 3949 = 105634298175 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem chunk_5999_3949_0 : (∑ d∈Finset.range 256,localSlice 5999 3949 (0+d)) = 81116315044032 := by decide +kernel
private theorem prefix_5999_3949_256 : (∑ d∈Finset.range 256,localSlice 5999 3949 d) = 81116315044032 := by
  simpa only [Nat.zero_add] using chunk_5999_3949_0
private theorem chunk_5999_3949_256 : (∑ d∈Finset.range 256,localSlice 5999 3949 (256+d)) = 73214975641792 := by decide +kernel
private theorem prefix_5999_3949_512 : (∑ d∈Finset.range 512,localSlice 5999 3949 d) = 154331290685824 := by
  exact sum_add (localSlice 5999 3949) 256 256 _ _ prefix_5999_3949_256 chunk_5999_3949_256
private theorem chunk_5999_3949_512 : (∑ d∈Finset.range 256,localSlice 5999 3949 (512+d)) = 65741614631104 := by decide +kernel
private theorem prefix_5999_3949_768 : (∑ d∈Finset.range 768,localSlice 5999 3949 d) = 220072905316928 := by
  exact sum_add (localSlice 5999 3949) 512 256 _ _ prefix_5999_3949_512 chunk_5999_3949_512
private theorem chunk_5999_3949_768 : (∑ d∈Finset.range 256,localSlice 5999 3949 (768+d)) = 58691937044672 := by decide +kernel
private theorem prefix_5999_3949_1024 : (∑ d∈Finset.range 1024,localSlice 5999 3949 d) = 278764842361600 := by
  exact sum_add (localSlice 5999 3949) 768 256 _ _ prefix_5999_3949_768 chunk_5999_3949_768
private theorem chunk_5999_3949_1024 : (∑ d∈Finset.range 256,localSlice 5999 3949 (1024+d)) = 52061647915200 := by decide +kernel
private theorem prefix_5999_3949_1280 : (∑ d∈Finset.range 1280,localSlice 5999 3949 d) = 330826490276800 := by
  exact sum_add (localSlice 5999 3949) 1024 256 _ _ prefix_5999_3949_1024 chunk_5999_3949_1024
private theorem chunk_5999_3949_1280 : (∑ d∈Finset.range 256,localSlice 5999 3949 (1280+d)) = 45846452275392 := by decide +kernel
private theorem prefix_5999_3949_1536 : (∑ d∈Finset.range 1536,localSlice 5999 3949 d) = 376672942552192 := by
  exact sum_add (localSlice 5999 3949) 1280 256 _ _ prefix_5999_3949_1280 chunk_5999_3949_1280
private theorem chunk_5999_3949_1536 : (∑ d∈Finset.range 256,localSlice 5999 3949 (1536+d)) = 40042055157952 := by decide +kernel
private theorem prefix_5999_3949_1792 : (∑ d∈Finset.range 1792,localSlice 5999 3949 d) = 416714997710144 := by
  exact sum_add (localSlice 5999 3949) 1536 256 _ _ prefix_5999_3949_1536 chunk_5999_3949_1536
private theorem chunk_5999_3949_1792 : (∑ d∈Finset.range 256,localSlice 5999 3949 (1792+d)) = 34644161595584 := by decide +kernel
private theorem prefix_5999_3949_2048 : (∑ d∈Finset.range 2048,localSlice 5999 3949 d) = 451359159305728 := by
  exact sum_add (localSlice 5999 3949) 1792 256 _ _ prefix_5999_3949_1792 chunk_5999_3949_1792
private theorem chunk_5999_3949_2048 : (∑ d∈Finset.range 256,localSlice 5999 3949 (2048+d)) = 29648476620992 := by decide +kernel
private theorem prefix_5999_3949_2304 : (∑ d∈Finset.range 2304,localSlice 5999 3949 d) = 481007635926720 := by
  exact sum_add (localSlice 5999 3949) 2048 256 _ _ prefix_5999_3949_2048 chunk_5999_3949_2048
private theorem chunk_5999_3949_2304 : (∑ d∈Finset.range 256,localSlice 5999 3949 (2304+d)) = 25050705266880 := by decide +kernel
private theorem prefix_5999_3949_2560 : (∑ d∈Finset.range 2560,localSlice 5999 3949 d) = 506058341193600 := by
  exact sum_add (localSlice 5999 3949) 2304 256 _ _ prefix_5999_3949_2304 chunk_5999_3949_2304
private theorem chunk_5999_3949_2560 : (∑ d∈Finset.range 256,localSlice 5999 3949 (2560+d)) = 20846552565952 := by decide +kernel
private theorem prefix_5999_3949_2816 : (∑ d∈Finset.range 2816,localSlice 5999 3949 d) = 526904893759552 := by
  exact sum_add (localSlice 5999 3949) 2560 256 _ _ prefix_5999_3949_2560 chunk_5999_3949_2560
private theorem chunk_5999_3949_2816 : (∑ d∈Finset.range 256,localSlice 5999 3949 (2816+d)) = 17031723550912 := by decide +kernel
private theorem prefix_5999_3949_3072 : (∑ d∈Finset.range 3072,localSlice 5999 3949 d) = 543936617310464 := by
  exact sum_add (localSlice 5999 3949) 2816 256 _ _ prefix_5999_3949_2816 chunk_5999_3949_2816
private theorem chunk_5999_3949_3072 : (∑ d∈Finset.range 256,localSlice 5999 3949 (3072+d)) = 13601923254464 := by decide +kernel
private theorem prefix_5999_3949_3328 : (∑ d∈Finset.range 3328,localSlice 5999 3949 d) = 557538540564928 := by
  exact sum_add (localSlice 5999 3949) 3072 256 _ _ prefix_5999_3949_3072 chunk_5999_3949_3072
private theorem chunk_5999_3949_3328 : (∑ d∈Finset.range 256,localSlice 5999 3949 (3328+d)) = 10552856709312 := by decide +kernel
private theorem prefix_5999_3949_3584 : (∑ d∈Finset.range 3584,localSlice 5999 3949 d) = 568091397274240 := by
  exact sum_add (localSlice 5999 3949) 3328 256 _ _ prefix_5999_3949_3328 chunk_5999_3949_3328
private theorem chunk_5999_3949_3584 : (∑ d∈Finset.range 256,localSlice 5999 3949 (3584+d)) = 7880228948160 := by decide +kernel
private theorem prefix_5999_3949_3840 : (∑ d∈Finset.range 3840,localSlice 5999 3949 d) = 575971626222400 := by
  exact sum_add (localSlice 5999 3949) 3584 256 _ _ prefix_5999_3949_3584 chunk_5999_3949_3584
private theorem chunk_5999_3949_3840 : (∑ d∈Finset.range 110,localSlice 5999 3949 (3840+d)) = 2646679166150 := by decide +kernel
private theorem prefix_5999_3949_3950 : (∑ d∈Finset.range 3950,localSlice 5999 3949 d) = 578618305388550 := by
  exact sum_add (localSlice 5999 3949) 3840 110 _ _ prefix_5999_3949_3840 chunk_5999_3949_3840
theorem local_5999_3949 : rankKerD 5999 3949 = 105634298175 ∧ localMoment 5999 3949 = 578618305388550 := ⟨rank_5999_3949,prefix_5999_3949_3950⟩
private theorem rank_6000_3949 : rankKerD 6000 3949 = 105673892900 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem chunk_6000_3949_0 : (∑ d∈Finset.range 256,localSlice 6000 3949 (0+d)) = 81147835659840 := by decide +kernel
private theorem prefix_6000_3949_256 : (∑ d∈Finset.range 256,localSlice 6000 3949 d) = 81147835659840 := by
  simpa only [Nat.zero_add] using chunk_6000_3949_0
private theorem chunk_6000_3949_256 : (∑ d∈Finset.range 256,localSlice 6000 3949 (256+d)) = 73244456252992 := by decide +kernel
private theorem prefix_6000_3949_512 : (∑ d∈Finset.range 512,localSlice 6000 3949 d) = 154392291912832 := by
  exact sum_add (localSlice 6000 3949) 256 256 _ _ prefix_6000_3949_256 chunk_6000_3949_256
private theorem chunk_6000_3949_512 : (∑ d∈Finset.range 256,localSlice 6000 3949 (512+d)) = 65769105569344 := by decide +kernel
private theorem prefix_6000_3949_768 : (∑ d∈Finset.range 768,localSlice 6000 3949 d) = 220161397482176 := by
  exact sum_add (localSlice 6000 3949) 512 256 _ _ prefix_6000_3949_512 chunk_6000_3949_512
private theorem chunk_6000_3949_768 : (∑ d∈Finset.range 256,localSlice 6000 3949 (768+d)) = 58717488641600 := by decide +kernel
private theorem prefix_6000_3949_1024 : (∑ d∈Finset.range 1024,localSlice 6000 3949 d) = 278878886123776 := by
  exact sum_add (localSlice 6000 3949) 768 256 _ _ prefix_6000_3949_768 chunk_6000_3949_768
private theorem chunk_6000_3949_1024 : (∑ d∈Finset.range 256,localSlice 6000 3949 (1024+d)) = 52085310502464 := by decide +kernel
private theorem prefix_6000_3949_1280 : (∑ d∈Finset.range 1280,localSlice 6000 3949 d) = 330964196626240 := by
  exact sum_add (localSlice 6000 3949) 1024 256 _ _ prefix_6000_3949_1024 chunk_6000_3949_1024
private theorem chunk_6000_3949_1280 : (∑ d∈Finset.range 256,localSlice 6000 3949 (1280+d)) = 45868276184640 := by decide +kernel
private theorem prefix_6000_3949_1536 : (∑ d∈Finset.range 1536,localSlice 6000 3949 d) = 376832472810880 := by
  exact sum_add (localSlice 6000 3949) 1280 256 _ _ prefix_6000_3949_1280 chunk_6000_3949_1280
private theorem chunk_6000_3949_1536 : (∑ d∈Finset.range 256,localSlice 6000 3949 (1536+d)) = 40062090720832 := by decide +kernel
private theorem prefix_6000_3949_1792 : (∑ d∈Finset.range 1792,localSlice 6000 3949 d) = 416894563531712 := by
  exact sum_add (localSlice 6000 3949) 1536 256 _ _ prefix_6000_3949_1536 chunk_6000_3949_1536
private theorem chunk_6000_3949_1792 : (∑ d∈Finset.range 256,localSlice 6000 3949 (1792+d)) = 34662459143744 := by decide +kernel
private theorem prefix_6000_3949_2048 : (∑ d∈Finset.range 2048,localSlice 6000 3949 d) = 451557022675456 := by
  exact sum_add (localSlice 6000 3949) 1792 256 _ _ prefix_6000_3949_1792 chunk_6000_3949_1792
private theorem chunk_6000_3949_2048 : (∑ d∈Finset.range 256,localSlice 6000 3949 (2048+d)) = 29665086486080 := by decide +kernel
private theorem prefix_6000_3949_2304 : (∑ d∈Finset.range 2304,localSlice 6000 3949 d) = 481222109161536 := by
  exact sum_add (localSlice 6000 3949) 2048 256 _ _ prefix_6000_3949_2048 chunk_6000_3949_2048
private theorem chunk_6000_3949_2304 : (∑ d∈Finset.range 256,localSlice 6000 3949 (2304+d)) = 25065677780544 := by decide +kernel
private theorem prefix_6000_3949_2560 : (∑ d∈Finset.range 2560,localSlice 6000 3949 d) = 506287786942080 := by
  exact sum_add (localSlice 6000 3949) 2304 256 _ _ prefix_6000_3949_2304 chunk_6000_3949_2304
private theorem chunk_6000_3949_2560 : (∑ d∈Finset.range 256,localSlice 6000 3949 (2560+d)) = 20859938059840 := by decide +kernel
private theorem prefix_6000_3949_2816 : (∑ d∈Finset.range 2816,localSlice 6000 3949 d) = 527147725001920 := by
  exact sum_add (localSlice 6000 3949) 2560 256 _ _ prefix_6000_3949_2560 chunk_6000_3949_2560
private theorem chunk_6000_3949_2816 : (∑ d∈Finset.range 256,localSlice 6000 3949 (2816+d)) = 17043572356672 := by decide +kernel
private theorem prefix_6000_3949_3072 : (∑ d∈Finset.range 3072,localSlice 6000 3949 d) = 544191297358592 := by
  exact sum_add (localSlice 6000 3949) 2816 256 _ _ prefix_6000_3949_2816 chunk_6000_3949_2816
private theorem chunk_6000_3949_3072 : (∑ d∈Finset.range 256,localSlice 6000 3949 (3072+d)) = 13612285703744 := by decide +kernel
private theorem prefix_6000_3949_3328 : (∑ d∈Finset.range 3328,localSlice 6000 3949 d) = 557803583062336 := by
  exact sum_add (localSlice 6000 3949) 3072 256 _ _ prefix_6000_3949_3072 chunk_6000_3949_3072
private theorem chunk_6000_3949_3328 : (∑ d∈Finset.range 256,localSlice 6000 3949 (3328+d)) = 10561783133760 := by decide +kernel
private theorem prefix_6000_3949_3584 : (∑ d∈Finset.range 3584,localSlice 6000 3949 d) = 568365366196096 := by
  exact sum_add (localSlice 6000 3949) 3328 256 _ _ prefix_6000_3949_3328 chunk_6000_3949_3328
private theorem chunk_6000_3949_3584 : (∑ d∈Finset.range 256,localSlice 6000 3949 (3584+d)) = 7887769679424 := by decide +kernel
private theorem prefix_6000_3949_3840 : (∑ d∈Finset.range 3840,localSlice 6000 3949 d) = 576253135875520 := by
  exact sum_add (localSlice 6000 3949) 3584 256 _ _ prefix_6000_3949_3584 chunk_6000_3949_3584
private theorem chunk_6000_3949_3840 : (∑ d∈Finset.range 110,localSlice 6000 3949 (3840+d)) = 2649493918305 := by decide +kernel
private theorem prefix_6000_3949_3950 : (∑ d∈Finset.range 3950,localSlice 6000 3949 d) = 578902629793825 := by
  exact sum_add (localSlice 6000 3949) 3840 110 _ _ prefix_6000_3949_3840 chunk_6000_3949_3840
theorem local_6000_3949 : rankKerD 6000 3949 = 105673892900 ∧ localMoment 6000 3949 = 578902629793825 := ⟨rank_6000_3949,prefix_6000_3949_3950⟩
private theorem rank_6000_3950 : rankKerD 6000 3950 = 105693998175 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem chunk_6000_3950_0 : (∑ d∈Finset.range 256,localSlice 6000 3950 (0+d)) = 81162602308160 := by decide +kernel
private theorem prefix_6000_3950_256 : (∑ d∈Finset.range 256,localSlice 6000 3950 d) = 81162602308160 := by
  simpa only [Nat.zero_add] using chunk_6000_3950_0
private theorem chunk_6000_3950_256 : (∑ d∈Finset.range 256,localSlice 6000 3950 (256+d)) = 73258211156544 := by decide +kernel
private theorem prefix_6000_3950_512 : (∑ d∈Finset.range 512,localSlice 6000 3950 d) = 154420813464704 := by
  exact sum_add (localSlice 6000 3950) 256 256 _ _ prefix_6000_3950_256 chunk_6000_3950_256
private theorem chunk_6000_3950_512 : (∑ d∈Finset.range 256,localSlice 6000 3950 (512+d)) = 65781882282560 := by decide +kernel
private theorem prefix_6000_3950_768 : (∑ d∈Finset.range 768,localSlice 6000 3950 d) = 220202695747264 := by
  exact sum_add (localSlice 6000 3950) 512 256 _ _ prefix_6000_3950_512 chunk_6000_3950_512
private theorem chunk_6000_3950_768 : (∑ d∈Finset.range 256,localSlice 6000 3950 (768+d)) = 58729320718912 := by decide +kernel
private theorem prefix_6000_3950_1024 : (∑ d∈Finset.range 1024,localSlice 6000 3950 d) = 278932016466176 := by
  exact sum_add (localSlice 6000 3950) 768 256 _ _ prefix_6000_3950_768 chunk_6000_3950_768
private theorem chunk_6000_3950_1024 : (∑ d∈Finset.range 256,localSlice 6000 3950 (1024+d)) = 52096231498304 := by decide +kernel
private theorem prefix_6000_3950_1280 : (∑ d∈Finset.range 1280,localSlice 6000 3950 d) = 331028247964480 := by
  exact sum_add (localSlice 6000 3950) 1024 256 _ _ prefix_6000_3950_1024 chunk_6000_3950_1024
private theorem chunk_6000_3950_1280 : (∑ d∈Finset.range 256,localSlice 6000 3950 (1280+d)) = 45878319653440 := by decide +kernel
private theorem prefix_6000_3950_1536 : (∑ d∈Finset.range 1536,localSlice 6000 3950 d) = 376906567617920 := by
  exact sum_add (localSlice 6000 3950) 1280 256 _ _ prefix_6000_3950_1280 chunk_6000_3950_1280
private theorem chunk_6000_3950_1536 : (∑ d∈Finset.range 256,localSlice 6000 3950 (1536+d)) = 40071290217024 := by decide +kernel
private theorem prefix_6000_3950_1792 : (∑ d∈Finset.range 1792,localSlice 6000 3950 d) = 416977857834944 := by
  exact sum_add (localSlice 6000 3950) 1536 256 _ _ prefix_6000_3950_1536 chunk_6000_3950_1536
private theorem chunk_6000_3950_1792 : (∑ d∈Finset.range 256,localSlice 6000 3950 (1792+d)) = 34670848221760 := by decide +kernel
private theorem prefix_6000_3950_2048 : (∑ d∈Finset.range 2048,localSlice 6000 3950 d) = 451648706056704 := by
  exact sum_add (localSlice 6000 3950) 1792 256 _ _ prefix_6000_3950_1792 chunk_6000_3950_1792
private theorem chunk_6000_3950_2048 : (∑ d∈Finset.range 256,localSlice 6000 3950 (2048+d)) = 29672698700352 := by decide +kernel
private theorem prefix_6000_3950_2304 : (∑ d∈Finset.range 2304,localSlice 6000 3950 d) = 481321404757056 := by
  exact sum_add (localSlice 6000 3950) 2048 256 _ _ prefix_6000_3950_2048 chunk_6000_3950_2048
private theorem chunk_6000_3950_2304 : (∑ d∈Finset.range 256,localSlice 6000 3950 (2304+d)) = 25072546685504 := by decide +kernel
private theorem prefix_6000_3950_2560 : (∑ d∈Finset.range 2560,localSlice 6000 3950 d) = 506393951442560 := by
  exact sum_add (localSlice 6000 3950) 2304 256 _ _ prefix_6000_3950_2304 chunk_6000_3950_2304
private theorem chunk_6000_3950_2560 : (∑ d∈Finset.range 256,localSlice 6000 3950 (2560+d)) = 20866097209920 := by decide +kernel
private theorem prefix_6000_3950_2816 : (∑ d∈Finset.range 2816,localSlice 6000 3950 d) = 527260048652480 := by
  exact sum_add (localSlice 6000 3950) 2560 256 _ _ prefix_6000_3950_2560 chunk_6000_3950_2560
private theorem chunk_6000_3950_2816 : (∑ d∈Finset.range 256,localSlice 6000 3950 (2816+d)) = 17049055306304 := by decide +kernel
private theorem prefix_6000_3950_3072 : (∑ d∈Finset.range 3072,localSlice 6000 3950 d) = 544309103958784 := by
  exact sum_add (localSlice 6000 3950) 2816 256 _ _ prefix_6000_3950_2816 chunk_6000_3950_2816
private theorem chunk_6000_3950_3072 : (∑ d∈Finset.range 256,localSlice 6000 3950 (3072+d)) = 13617126007360 := by decide +kernel
private theorem prefix_6000_3950_3328 : (∑ d∈Finset.range 3328,localSlice 6000 3950 d) = 557926229966144 := by
  exact sum_add (localSlice 6000 3950) 3072 256 _ _ prefix_6000_3950_3072 chunk_6000_3950_3072
private theorem chunk_6000_3950_3328 : (∑ d∈Finset.range 256,localSlice 6000 3950 (3328+d)) = 10566014345792 := by decide +kernel
private theorem prefix_6000_3950_3584 : (∑ d∈Finset.range 3584,localSlice 6000 3950 d) = 568492244311936 := by
  exact sum_add (localSlice 6000 3950) 3328 256 _ _ prefix_6000_3950_3328 chunk_6000_3950_3328
private theorem chunk_6000_3950_3584 : (∑ d∈Finset.range 256,localSlice 6000 3950 (3584+d)) = 7891425354304 := by decide +kernel
private theorem prefix_6000_3950_3840 : (∑ d∈Finset.range 3840,localSlice 6000 3950 d) = 576383669666240 := by
  exact sum_add (localSlice 6000 3950) 3584 256 _ _ prefix_6000_3950_3584 chunk_6000_3950_3584
private theorem chunk_6000_3950_3840 : (∑ d∈Finset.range 111,localSlice 6000 3950 (3840+d)) = 2673247669485 := by decide +kernel
private theorem prefix_6000_3950_3951 : (∑ d∈Finset.range 3951,localSlice 6000 3950 d) = 579056917335725 := by
  exact sum_add (localSlice 6000 3950) 3840 111 _ _ prefix_6000_3950_3840 chunk_6000_3950_3840
theorem local_6000_3950 : rankKerD 6000 3950 = 105693998175 ∧ localMoment 6000 3950 = 579056917335725 := ⟨rank_6000_3950,prefix_6000_3950_3951⟩
private theorem rank_7467_3949 : rankKerD 7467 3949 = 172264823897 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem chunk_7467_3949_0 : (∑ d∈Finset.range 256,localSlice 7467 3949 (0+d)) = 136579381776576 := by decide +kernel
private theorem prefix_7467_3949_256 : (∑ d∈Finset.range 256,localSlice 7467 3949 d) = 136579381776576 := by
  simpa only [Nat.zero_add] using chunk_7467_3949_0
private theorem chunk_7467_3949_256 : (∑ d∈Finset.range 256,localSlice 7467 3949 (256+d)) = 125401044717760 := by decide +kernel
private theorem prefix_7467_3949_512 : (∑ d∈Finset.range 512,localSlice 7467 3949 d) = 261980426494336 := by
  exact sum_add (localSlice 7467 3949) 256 256 _ _ prefix_7467_3949_256 chunk_7467_3949_256
private theorem chunk_7467_3949_512 : (∑ d∈Finset.range 256,localSlice 7467 3949 (512+d)) = 114724572909760 := by decide +kernel
private theorem prefix_7467_3949_768 : (∑ d∈Finset.range 768,localSlice 7467 3949 d) = 376704999404096 := by
  exact sum_add (localSlice 7467 3949) 512 256 _ _ prefix_7467_3949_512 chunk_7467_3949_512
private theorem chunk_7467_3949_768 : (∑ d∈Finset.range 256,localSlice 7467 3949 (768+d)) = 104545671385280 := by decide +kernel
private theorem prefix_7467_3949_1024 : (∑ d∈Finset.range 1024,localSlice 7467 3949 d) = 481250670789376 := by
  exact sum_add (localSlice 7467 3949) 768 256 _ _ prefix_7467_3949_768 chunk_7467_3949_768
private theorem chunk_7467_3949_1024 : (∑ d∈Finset.range 256,localSlice 7467 3949 (1024+d)) = 94860045177024 := by decide +kernel
private theorem prefix_7467_3949_1280 : (∑ d∈Finset.range 1280,localSlice 7467 3949 d) = 576110715966400 := by
  exact sum_add (localSlice 7467 3949) 1024 256 _ _ prefix_7467_3949_1024 chunk_7467_3949_1024
private theorem chunk_7467_3949_1280 : (∑ d∈Finset.range 256,localSlice 7467 3949 (1280+d)) = 85663399317696 := by decide +kernel
private theorem prefix_7467_3949_1536 : (∑ d∈Finset.range 1536,localSlice 7467 3949 d) = 661774115284096 := by
  exact sum_add (localSlice 7467 3949) 1280 256 _ _ prefix_7467_3949_1280 chunk_7467_3949_1280
private theorem chunk_7467_3949_1536 : (∑ d∈Finset.range 256,localSlice 7467 3949 (1536+d)) = 76951438840000 := by decide +kernel
private theorem prefix_7467_3949_1792 : (∑ d∈Finset.range 1792,localSlice 7467 3949 d) = 738725554124096 := by
  exact sum_add (localSlice 7467 3949) 1536 256 _ _ prefix_7467_3949_1536 chunk_7467_3949_1536
private theorem chunk_7467_3949_1792 : (∑ d∈Finset.range 256,localSlice 7467 3949 (1792+d)) = 68719868776640 := by decide +kernel
private theorem prefix_7467_3949_2048 : (∑ d∈Finset.range 2048,localSlice 7467 3949 d) = 807445422900736 := by
  exact sum_add (localSlice 7467 3949) 1792 256 _ _ prefix_7467_3949_1792 chunk_7467_3949_1792
private theorem chunk_7467_3949_2048 : (∑ d∈Finset.range 256,localSlice 7467 3949 (2048+d)) = 60964394160320 := by decide +kernel
private theorem prefix_7467_3949_2304 : (∑ d∈Finset.range 2304,localSlice 7467 3949 d) = 868409817061056 := by
  exact sum_add (localSlice 7467 3949) 2048 256 _ _ prefix_7467_3949_2048 chunk_7467_3949_2048
private theorem chunk_7467_3949_2304 : (∑ d∈Finset.range 256,localSlice 7467 3949 (2304+d)) = 53680720023744 := by decide +kernel
private theorem prefix_7467_3949_2560 : (∑ d∈Finset.range 2560,localSlice 7467 3949 d) = 922090537084800 := by
  exact sum_add (localSlice 7467 3949) 2304 256 _ _ prefix_7467_3949_2304 chunk_7467_3949_2304
private theorem chunk_7467_3949_2560 : (∑ d∈Finset.range 256,localSlice 7467 3949 (2560+d)) = 46864551399616 := by decide +kernel
private theorem prefix_7467_3949_2816 : (∑ d∈Finset.range 2816,localSlice 7467 3949 d) = 968955088484416 := by
  exact sum_add (localSlice 7467 3949) 2560 256 _ _ prefix_7467_3949_2560 chunk_7467_3949_2560
private theorem chunk_7467_3949_2816 : (∑ d∈Finset.range 256,localSlice 7467 3949 (2816+d)) = 40511593320640 := by decide +kernel
private theorem prefix_7467_3949_3072 : (∑ d∈Finset.range 3072,localSlice 7467 3949 d) = 1009466681805056 := by
  exact sum_add (localSlice 7467 3949) 2816 256 _ _ prefix_7467_3949_2816 chunk_7467_3949_2816
private theorem chunk_7467_3949_3072 : (∑ d∈Finset.range 256,localSlice 7467 3949 (3072+d)) = 34617550819520 := by decide +kernel
private theorem prefix_7467_3949_3328 : (∑ d∈Finset.range 3328,localSlice 7467 3949 d) = 1044084232624576 := by
  exact sum_add (localSlice 7467 3949) 3072 256 _ _ prefix_7467_3949_3072 chunk_7467_3949_3072
private theorem chunk_7467_3949_3328 : (∑ d∈Finset.range 256,localSlice 7467 3949 (3328+d)) = 29178128928960 := by decide +kernel
private theorem prefix_7467_3949_3584 : (∑ d∈Finset.range 3584,localSlice 7467 3949 d) = 1073262361553536 := by
  exact sum_add (localSlice 7467 3949) 3328 256 _ _ prefix_7467_3949_3328 chunk_7467_3949_3328
private theorem chunk_7467_3949_3584 : (∑ d∈Finset.range 256,localSlice 7467 3949 (3584+d)) = 24189032681664 := by decide +kernel
private theorem prefix_7467_3949_3840 : (∑ d∈Finset.range 3840,localSlice 7467 3949 d) = 1097451394235200 := by
  exact sum_add (localSlice 7467 3949) 3584 256 _ _ prefix_7467_3949_3584 chunk_7467_3949_3584
private theorem chunk_7467_3949_3840 : (∑ d∈Finset.range 110,localSlice 7467 3949 (3840+d)) = 8933449942818 := by decide +kernel
private theorem prefix_7467_3949_3950 : (∑ d∈Finset.range 3950,localSlice 7467 3949 d) = 1106384844178018 := by
  exact sum_add (localSlice 7467 3949) 3840 110 _ _ prefix_7467_3949_3840 chunk_7467_3949_3840
theorem local_7467_3949 : rankKerD 7467 3949 = 172264823897 ∧ localMoment 7467 3949 = 1106384844178018 := ⟨rank_7467_3949,prefix_7467_3949_3950⟩
private theorem rank_7468_3949 : rankKerD 7468 3949 = 172316014354 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem chunk_7468_3949_0 : (∑ d∈Finset.range 256,localSlice 7468 3949 (0+d)) = 136623800498752 := by decide +kernel
private theorem prefix_7468_3949_256 : (∑ d∈Finset.range 256,localSlice 7468 3949 d) = 136623800498752 := by
  simpa only [Nat.zero_add] using chunk_7468_3949_0
private theorem chunk_7468_3949_256 : (∑ d∈Finset.range 256,localSlice 7468 3949 (256+d)) = 125443038607936 := by decide +kernel
private theorem prefix_7468_3949_512 : (∑ d∈Finset.range 512,localSlice 7468 3949 d) = 262066839106688 := by
  exact sum_add (localSlice 7468 3949) 256 256 _ _ prefix_7468_3949_256 chunk_7468_3949_256
private theorem chunk_7468_3949_512 : (∑ d∈Finset.range 256,localSlice 7468 3949 (512+d)) = 114764192299584 := by decide +kernel
private theorem prefix_7468_3949_768 : (∑ d∈Finset.range 768,localSlice 7468 3949 d) = 376831031406272 := by
  exact sum_add (localSlice 7468 3949) 512 256 _ _ prefix_7468_3949_512 chunk_7468_3949_512
private theorem chunk_7468_3949_768 : (∑ d∈Finset.range 256,localSlice 7468 3949 (768+d)) = 104582966606400 := by decide +kernel
private theorem prefix_7468_3949_1024 : (∑ d∈Finset.range 1024,localSlice 7468 3949 d) = 481413998012672 := by
  exact sum_add (localSlice 7468 3949) 768 256 _ _ prefix_7468_3949_768 chunk_7468_3949_768
private theorem chunk_7468_3949_1024 : (∑ d∈Finset.range 256,localSlice 7468 3949 (1024+d)) = 94895066561088 := by decide +kernel
private theorem prefix_7468_3949_1280 : (∑ d∈Finset.range 1280,localSlice 7468 3949 d) = 576309064573760 := by
  exact sum_add (localSlice 7468 3949) 1024 256 _ _ prefix_7468_3949_1024 chunk_7468_3949_1024
private theorem chunk_7468_3949_1280 : (∑ d∈Finset.range 256,localSlice 7468 3949 (1280+d)) = 85696197196352 := by decide +kernel
private theorem prefix_7468_3949_1536 : (∑ d∈Finset.range 1536,localSlice 7468 3949 d) = 662005261770112 := by
  exact sum_add (localSlice 7468 3949) 1280 256 _ _ prefix_7468_3949_1280 chunk_7468_3949_1280
private theorem chunk_7468_3949_1536 : (∑ d∈Finset.range 256,localSlice 7468 3949 (1536+d)) = 76982063544896 := by decide +kernel
private theorem prefix_7468_3949_1792 : (∑ d∈Finset.range 1792,localSlice 7468 3949 d) = 738987325315008 := by
  exact sum_add (localSlice 7468 3949) 1536 256 _ _ prefix_7468_3949_1536 chunk_7468_3949_1536
private theorem chunk_7468_3949_1792 : (∑ d∈Finset.range 256,localSlice 7468 3949 (1792+d)) = 68748370639424 := by decide +kernel
private theorem prefix_7468_3949_2048 : (∑ d∈Finset.range 2048,localSlice 7468 3949 d) = 807735695954432 := by
  exact sum_add (localSlice 7468 3949) 1792 256 _ _ prefix_7468_3949_1792 chunk_7468_3949_1792
private theorem chunk_7468_3949_2048 : (∑ d∈Finset.range 256,localSlice 7468 3949 (2048+d)) = 60990823512640 := by decide +kernel
private theorem prefix_7468_3949_2304 : (∑ d∈Finset.range 2304,localSlice 7468 3949 d) = 868726519467072 := by
  exact sum_add (localSlice 7468 3949) 2048 256 _ _ prefix_7468_3949_2048 chunk_7468_3949_2048
private theorem chunk_7468_3949_2304 : (∑ d∈Finset.range 256,localSlice 7468 3949 (2304+d)) = 53705127197248 := by decide +kernel
private theorem prefix_7468_3949_2560 : (∑ d∈Finset.range 2560,localSlice 7468 3949 d) = 922431646664320 := by
  exact sum_add (localSlice 7468 3949) 2304 256 _ _ prefix_7468_3949_2304 chunk_7468_3949_2304
private theorem chunk_7468_3949_2560 : (∑ d∈Finset.range 256,localSlice 7468 3949 (2560+d)) = 46886986725952 := by decide +kernel
private theorem prefix_7468_3949_2816 : (∑ d∈Finset.range 2816,localSlice 7468 3949 d) = 969318633390272 := by
  exact sum_add (localSlice 7468 3949) 2560 256 _ _ prefix_7468_3949_2560 chunk_7468_3949_2560
private theorem chunk_7468_3949_2816 : (∑ d∈Finset.range 256,localSlice 7468 3949 (2816+d)) = 40532107131456 := by decide +kernel
private theorem prefix_7468_3949_3072 : (∑ d∈Finset.range 3072,localSlice 7468 3949 d) = 1009850740521728 := by
  exact sum_add (localSlice 7468 3949) 2816 256 _ _ prefix_7468_3949_2816 chunk_7468_3949_2816
private theorem chunk_7468_3949_3072 : (∑ d∈Finset.range 256,localSlice 7468 3949 (3072+d)) = 34636193446464 := by decide +kernel
private theorem prefix_7468_3949_3328 : (∑ d∈Finset.range 3328,localSlice 7468 3949 d) = 1044486933968192 := by
  exact sum_add (localSlice 7468 3949) 3072 256 _ _ prefix_7468_3949_3072 chunk_7468_3949_3072
private theorem chunk_7468_3949_3328 : (∑ d∈Finset.range 256,localSlice 7468 3949 (3328+d)) = 29194950703680 := by decide +kernel
private theorem prefix_7468_3949_3584 : (∑ d∈Finset.range 3584,localSlice 7468 3949 d) = 1073681884671872 := by
  exact sum_add (localSlice 7468 3949) 3328 256 _ _ prefix_7468_3949_3328 chunk_7468_3949_3328
private theorem chunk_7468_3949_3584 : (∑ d∈Finset.range 256,localSlice 7468 3949 (3584+d)) = 24204083935808 := by decide +kernel
private theorem prefix_7468_3949_3840 : (∑ d∈Finset.range 3840,localSlice 7468 3949 d) = 1097885968607680 := by
  exact sum_add (localSlice 7468 3949) 3584 256 _ _ prefix_7468_3949_3584 chunk_7468_3949_3584
private theorem chunk_7468_3949_3840 : (∑ d∈Finset.range 110,localSlice 7468 3949 (3840+d)) = 8939359698457 := by decide +kernel
private theorem prefix_7468_3949_3950 : (∑ d∈Finset.range 3950,localSlice 7468 3949 d) = 1106825328306137 := by
  exact sum_add (localSlice 7468 3949) 3840 110 _ _ prefix_7468_3949_3840 chunk_7468_3949_3840
theorem local_7468_3949 : rankKerD 7468 3949 = 172316014354 ∧ localMoment 7468 3949 = 1106825328306137 := ⟨rank_7468_3949,prefix_7468_3949_3950⟩
private theorem rank_7470_3950 : rankKerD 7470 3950 = 172452520110 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem chunk_7470_3950_0 : (∑ d∈Finset.range 256,localSlice 7470 3950 (0+d)) = 136733892363840 := by decide +kernel
private theorem prefix_7470_3950_256 : (∑ d∈Finset.range 256,localSlice 7470 3950 d) = 136733892363840 := by
  simpa only [Nat.zero_add] using chunk_7470_3950_0
private theorem chunk_7470_3950_256 : (∑ d∈Finset.range 256,localSlice 7470 3950 (256+d)) = 125547075601984 := by decide +kernel
private theorem prefix_7470_3950_512 : (∑ d∈Finset.range 512,localSlice 7470 3950 d) = 262280967965824 := by
  exact sum_add (localSlice 7470 3950) 256 256 _ _ prefix_7470_3950_256 chunk_7470_3950_256
private theorem chunk_7470_3950_512 : (∑ d∈Finset.range 256,localSlice 7470 3950 (512+d)) = 114862308640320 := by decide +kernel
private theorem prefix_7470_3950_768 : (∑ d∈Finset.range 768,localSlice 7470 3950 d) = 377143276606144 := by
  exact sum_add (localSlice 7470 3950) 512 256 _ _ prefix_7470_3950_512 chunk_7470_3950_512
private theorem chunk_7470_3950_768 : (∑ d∈Finset.range 256,localSlice 7470 3950 (768+d)) = 104675296511552 := by decide +kernel
private theorem prefix_7470_3950_1024 : (∑ d∈Finset.range 1024,localSlice 7470 3950 d) = 481818573117696 := by
  exact sum_add (localSlice 7470 3950) 768 256 _ _ prefix_7470_3950_768 chunk_7470_3950_768
private theorem chunk_7470_3950_1024 : (∑ d∈Finset.range 256,localSlice 7470 3950 (1024+d)) = 94981744248384 := by decide +kernel
private theorem prefix_7470_3950_1280 : (∑ d∈Finset.range 1280,localSlice 7470 3950 d) = 576800317366080 := by
  exact sum_add (localSlice 7470 3950) 1024 256 _ _ prefix_7470_3950_1024 chunk_7470_3950_1024
private theorem chunk_7470_3950_1280 : (∑ d∈Finset.range 256,localSlice 7470 3950 (1280+d)) = 85777356883520 := by decide +kernel
private theorem prefix_7470_3950_1536 : (∑ d∈Finset.range 1536,localSlice 7470 3950 d) = 662577674249600 := by
  exact sum_add (localSlice 7470 3950) 1280 256 _ _ prefix_7470_3950_1280 chunk_7470_3950_1280
private theorem chunk_7470_3950_1536 : (∑ d∈Finset.range 256,localSlice 7470 3950 (1536+d)) = 77057839449664 := by decide +kernel
private theorem prefix_7470_3950_1792 : (∑ d∈Finset.range 1792,localSlice 7470 3950 d) = 739635513699264 := by
  exact sum_add (localSlice 7470 3950) 1536 256 _ _ prefix_7470_3950_1536 chunk_7470_3950_1536
private theorem chunk_7470_3950_1792 : (∑ d∈Finset.range 256,localSlice 7470 3950 (1792+d)) = 68818896979520 := by decide +kernel
private theorem prefix_7470_3950_2048 : (∑ d∈Finset.range 2048,localSlice 7470 3950 d) = 808454410678784 := by
  exact sum_add (localSlice 7470 3950) 1792 256 _ _ prefix_7470_3950_1792 chunk_7470_3950_1792
private theorem chunk_7470_3950_2048 : (∑ d∈Finset.range 256,localSlice 7470 3950 (2048+d)) = 61056234505792 := by decide +kernel
private theorem prefix_7470_3950_2304 : (∑ d∈Finset.range 2304,localSlice 7470 3950 d) = 869510645184576 := by
  exact sum_add (localSlice 7470 3950) 2048 256 _ _ prefix_7470_3950_2048 chunk_7470_3950_2048
private theorem chunk_7470_3950_2304 : (∑ d∈Finset.range 256,localSlice 7470 3950 (2304+d)) = 53765557061184 := by decide +kernel
private theorem prefix_7470_3950_2560 : (∑ d∈Finset.range 2560,localSlice 7470 3950 d) = 923276202245760 := by
  exact sum_add (localSlice 7470 3950) 2304 256 _ _ prefix_7470_3950_2304 chunk_7470_3950_2304
private theorem chunk_7470_3950_2560 : (∑ d∈Finset.range 256,localSlice 7470 3950 (2560+d)) = 46942569678400 := by decide +kernel
private theorem prefix_7470_3950_2816 : (∑ d∈Finset.range 2816,localSlice 7470 3950 d) = 970218771924160 := by
  exact sum_add (localSlice 7470 3950) 2560 256 _ _ prefix_7470_3950_2560 chunk_7470_3950_2560
private theorem chunk_7470_3950_2816 : (∑ d∈Finset.range 256,localSlice 7470 3950 (2816+d)) = 40582977390144 := by decide +kernel
private theorem prefix_7470_3950_3072 : (∑ d∈Finset.range 3072,localSlice 7470 3950 d) = 1010801749314304 := by
  exact sum_add (localSlice 7470 3950) 2816 256 _ _ prefix_7470_3950_2816 chunk_7470_3950_2816
private theorem chunk_7470_3950_3072 : (∑ d∈Finset.range 256,localSlice 7470 3950 (3072+d)) = 34682485229120 := by decide +kernel
private theorem prefix_7470_3950_3328 : (∑ d∈Finset.range 3328,localSlice 7470 3950 d) = 1045484234543424 := by
  exact sum_add (localSlice 7470 3950) 3072 256 _ _ prefix_7470_3950_3072 chunk_7470_3950_3072
private theorem chunk_7470_3950_3328 : (∑ d∈Finset.range 256,localSlice 7470 3950 (3328+d)) = 29236798228032 := by decide +kernel
private theorem prefix_7470_3950_3584 : (∑ d∈Finset.range 3584,localSlice 7470 3950 d) = 1074721032771456 := by
  exact sum_add (localSlice 7470 3950) 3328 256 _ _ prefix_7470_3950_3328 chunk_7470_3950_3328
private theorem chunk_7470_3950_3584 : (∑ d∈Finset.range 256,localSlice 7470 3950 (3584+d)) = 24241621419584 := by decide +kernel
private theorem prefix_7470_3950_3840 : (∑ d∈Finset.range 3840,localSlice 7470 3950 d) = 1098962654191040 := by
  exact sum_add (localSlice 7470 3950) 3584 256 _ _ prefix_7470_3950_3584 chunk_7470_3950_3584
private theorem chunk_7470_3950_3840 : (∑ d∈Finset.range 111,localSlice 7470 3950 (3840+d)) = 9032178154945 := by decide +kernel
private theorem prefix_7470_3950_3951 : (∑ d∈Finset.range 3951,localSlice 7470 3950 d) = 1107994832345985 := by
  exact sum_add (localSlice 7470 3950) 3840 111 _ _ prefix_7470_3950_3840 chunk_7470_3950_3840
theorem local_7470_3950 : rankKerD 7470 3950 = 172452520110 ∧ localMoment 7470 3950 = 1107994832345985 := ⟨rank_7470_3950,prefix_7470_3950_3951⟩
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
