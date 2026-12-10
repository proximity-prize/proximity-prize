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
private theorem source_13Prefix4401 : affineMoments 1048575 4400 24564 4401 = ![9686601,28414029600,0,29794226880805200,98328397263377361300,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem source_13Prefix24565 : affineMoments 1048575 4400 24564 24565 = ![98418283,1313470619206,0,1377272245139396650,22765644381825504900400,0,0,0] := by
  apply extendPairReceipt 1048575 4400 24564 4401 10082 0 4400 0 4401 0 0 (by decide) _ _ source_13Prefix4401
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem source_13Prefix28965 : affineMoments 1048575 4400 24564 28965 = ![108098283,1565452314006,14202174800,1641493922369639250,29654560045443135683100,398574384133951556300,380110560522000,31248338734800] := by
  apply extendPairReceipt 1048575 4400 24564 24565 2200 1 4399 2 4399 2 (-2) (by decide) _ _ source_13Prefix24565
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_13 : affineMoments 1048575 4400 24564 28965 = ![108098283,1565452314006,14202174800,1641493922369639250,29654560045443135683100,398574384133951556300,380110560522000,31248338734800] := source_13Prefix28965

private theorem cofactor_13Prefix4400 : affineMoments 1048575 4399 24560 4400 = ![9682200,28394665200,0,29773921864757400,98239055192767041300,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactor_13Prefix24560 : affineMoments 1048575 4399 24560 24560 = ![98376120,1312638284880,0,1376399480310607320,22746577728852848620980,0,0,0] := by
  apply extendPairReceipt 1048575 4399 24560 4400 10080 0 4399 0 4400 0 0 (by decide) _ _ cofactor_13Prefix4400
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_13Prefix24561 : affineMoments 1048575 4399 24560 24561 = ![98380519,1312746324320,0,1376512767756731919,22749360068529668772420,0,0,0] := by
  rw [show 24561=24560+1 by decide, momentsNext, cofactor_13Prefix24560]
  decide +kernel

private theorem cofactor_13Prefix28959 : affineMoments 1048575 4399 24560 28959 = ![108056119,1564571550721,14192490401,1640570376154850894,29632850550203588021546,398235619416117223126,379787488962559,31219924713999] := by
  apply extendPairReceipt 1048575 4399 24560 24561 2199 1 4399 2 4397 2 (-2) (by decide) _ _ cofactor_13Prefix24561
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_13Prefix28960 : affineMoments 1048575 4399 24560 28960 = ![108056120,1564571579680,14192494800,1640570406520529920,29632851429563286935480,398235752994739258500,379787616353200,31219944065200] := by
  rw [show 28960=28959+1 by decide, momentsNext, cofactor_13Prefix28959]
  decide +kernel

theorem cofactor_13 : affineMoments 1048575 4399 24560 28960 = ![108056120,1564571579680,14192494800,1640570406520529920,29632851429563286935480,398235752994739258500,379787616353200,31219944065200] := cofactor_13Prefix28960

private theorem source_16Prefix3081 : affineMoments 1048575 3080 17195 3081 = ![4747821,9748859120,0,10222405077324440,23616311329888787510,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem source_16Prefix17195 : affineMoments 1048575 3080 17195 17195 = ![48225998,450508881986,0,472392279108515590,5465678572553230536230,0,0,0] := by
  apply extendPairReceipt 1048575 3080 17195 3081 7057 0 3080 0 3081 0 0 (by decide) _ _ source_16Prefix3081
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem source_16Prefix17196 : affineMoments 1048575 3080 17195 17196 = ![48229078,450561842586,0,472447812264918930,5466633465177585967530,0,0,0] := by
  rw [show 17196=17195+1 by decide, momentsNext, source_16Prefix17195]
  decide +kernel

private theorem source_16Prefix20276 : affineMoments 1048575 3080 17195 20276 = ![52972278,536993223006,4872056420,563077587249449250,7120725516102648634140,95713070066063814210,91279194449520,7504184307620] := by
  apply extendPairReceipt 1048575 3080 17195 17196 1540 1 3080 2 3078 2 (-2) (by decide) _ _ source_16Prefix17196
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_16 : affineMoments 1048575 3080 17195 20276 = ![52972278,536993223006,4872056420,563077587249449250,7120725516102648634140,95713070066063814210,91279194449520,7504184307620] := source_16Prefix20276

private theorem cofactor_16Prefix3080 : affineMoments 1048575 3079 17191 3080 = ![4744740,9739369640,0,10212454650578180,23585664015510306710,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactor_16Prefix17192 : affineMoments 1048575 3079 17191 17192 = ![48202644,450206959160,0,472075690438931684,5461048394725028398790,0,0,0] := by
  apply extendPairReceipt 1048575 3079 17191 3080 7056 0 3079 0 3080 0 0 (by decide) _ _ cofactor_16Prefix3080
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_16Prefix20270 : affineMoments 1048575 3079 17191 20270 = ![52942764,536561675300,4867313220,562625077185545864,7113279823867221056780,95596921581148289610,91168426503000,7494444937980] := by
  apply extendPairReceipt 1048575 3079 17191 17192 1539 1 3078 2 3078 2 (-2) (by decide) _ _ cofactor_16Prefix17192
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_16Prefix20271 : affineMoments 1048575 3079 17191 20271 = ![52942764,536561675300,4867313220,562625077185545864,7113279823867221056780,95596921581148289610,91168426503000,7494444937980] := by
  rw [show 20271=20270+1 by decide, momentsNext, cofactor_16Prefix20270]
  decide +kernel

theorem cofactor_16 : affineMoments 1048575 3079 17191 20271 = ![52942764,536561675300,4867313220,562625077185545864,7113279823867221056780,95596921581148289610,91168426503000,7494444937980] := cofactor_16Prefix20271


private theorem rank_8298_4399 : rankKerD 8298 4399=236853286649 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_8298_4399_0 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (0+d)) = 188497667399872 := by decide +kernel
private theorem lchunk_8298_4399_256 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (256+d)) = 174616443183296 := by decide +kernel
private theorem lchunk_8298_4399_512 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (512+d)) = 161294009311424 := by decide +kernel
private theorem lchunk_8298_4399_768 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (768+d)) = 148526070816960 := by decide +kernel
private theorem lchunk_8298_4399_1024 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (1024+d)) = 136308332732608 := by decide +kernel
private theorem lchunk_8298_4399_1280 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (1280+d)) = 124636500091072 := by decide +kernel
private theorem lchunk_8298_4399_1536 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (1536+d)) = 113506277925056 := by decide +kernel
private theorem lchunk_8298_4399_1792 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (1792+d)) = 102913371267264 := by decide +kernel
private theorem lchunk_8298_4399_2048 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (2048+d)) = 92853485150400 := by decide +kernel
private theorem lchunk_8298_4399_2304 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (2304+d)) = 83322324607168 := by decide +kernel
private theorem lchunk_8298_4399_2560 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (2560+d)) = 74315594670272 := by decide +kernel
private theorem lchunk_8298_4399_2816 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (2816+d)) = 65829000372416 := by decide +kernel
private theorem lchunk_8298_4399_3072 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (3072+d)) = 57858246746304 := by decide +kernel
private theorem lchunk_8298_4399_3328 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (3328+d)) = 50399038824640 := by decide +kernel
private theorem lchunk_8298_4399_3584 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (3584+d)) = 43447081640128 := by decide +kernel
private theorem lchunk_8298_4399_3840 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (3840+d)) = 36998080225472 := by decide +kernel
private theorem lchunk_8298_4399_4096 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 (4096+d)) = 31047739613376 := by decide +kernel
private theorem lchunk_8298_4399_4352 :
    (∑ d∈Finset.range 48,localSlice 8298 4399 (4352+d)) = 5146033890874 := by decide +kernel
private theorem lprefix_8298_4399_256 :
    (∑ d∈Finset.range 256,localSlice 8298 4399 d) = 188497667399872 := by
  simpa only [Nat.zero_add] using lchunk_8298_4399_0
private theorem lprefix_8298_4399_512 :
    (∑ d∈Finset.range 512,localSlice 8298 4399 d) = 363114110583168 := by
  exact sum_add (localSlice 8298 4399) 256 256 _ _ lprefix_8298_4399_256 lchunk_8298_4399_256
private theorem lprefix_8298_4399_768 :
    (∑ d∈Finset.range 768,localSlice 8298 4399 d) = 524408119894592 := by
  exact sum_add (localSlice 8298 4399) 512 256 _ _ lprefix_8298_4399_512 lchunk_8298_4399_512
private theorem lprefix_8298_4399_1024 :
    (∑ d∈Finset.range 1024,localSlice 8298 4399 d) = 672934190711552 := by
  exact sum_add (localSlice 8298 4399) 768 256 _ _ lprefix_8298_4399_768 lchunk_8298_4399_768
private theorem lprefix_8298_4399_1280 :
    (∑ d∈Finset.range 1280,localSlice 8298 4399 d) = 809242523444160 := by
  exact sum_add (localSlice 8298 4399) 1024 256 _ _ lprefix_8298_4399_1024 lchunk_8298_4399_1024
private theorem lprefix_8298_4399_1536 :
    (∑ d∈Finset.range 1536,localSlice 8298 4399 d) = 933879023535232 := by
  exact sum_add (localSlice 8298 4399) 1280 256 _ _ lprefix_8298_4399_1280 lchunk_8298_4399_1280
private theorem lprefix_8298_4399_1792 :
    (∑ d∈Finset.range 1792,localSlice 8298 4399 d) = 1047385301460288 := by
  exact sum_add (localSlice 8298 4399) 1536 256 _ _ lprefix_8298_4399_1536 lchunk_8298_4399_1536
private theorem lprefix_8298_4399_2048 :
    (∑ d∈Finset.range 2048,localSlice 8298 4399 d) = 1150298672727552 := by
  exact sum_add (localSlice 8298 4399) 1792 256 _ _ lprefix_8298_4399_1792 lchunk_8298_4399_1792
private theorem lprefix_8298_4399_2304 :
    (∑ d∈Finset.range 2304,localSlice 8298 4399 d) = 1243152157877952 := by
  exact sum_add (localSlice 8298 4399) 2048 256 _ _ lprefix_8298_4399_2048 lchunk_8298_4399_2048
private theorem lprefix_8298_4399_2560 :
    (∑ d∈Finset.range 2560,localSlice 8298 4399 d) = 1326474482485120 := by
  exact sum_add (localSlice 8298 4399) 2304 256 _ _ lprefix_8298_4399_2304 lchunk_8298_4399_2304
private theorem lprefix_8298_4399_2816 :
    (∑ d∈Finset.range 2816,localSlice 8298 4399 d) = 1400790077155392 := by
  exact sum_add (localSlice 8298 4399) 2560 256 _ _ lprefix_8298_4399_2560 lchunk_8298_4399_2560
private theorem lprefix_8298_4399_3072 :
    (∑ d∈Finset.range 3072,localSlice 8298 4399 d) = 1466619077527808 := by
  exact sum_add (localSlice 8298 4399) 2816 256 _ _ lprefix_8298_4399_2816 lchunk_8298_4399_2816
private theorem lprefix_8298_4399_3328 :
    (∑ d∈Finset.range 3328,localSlice 8298 4399 d) = 1524477324274112 := by
  exact sum_add (localSlice 8298 4399) 3072 256 _ _ lprefix_8298_4399_3072 lchunk_8298_4399_3072
private theorem lprefix_8298_4399_3584 :
    (∑ d∈Finset.range 3584,localSlice 8298 4399 d) = 1574876363098752 := by
  exact sum_add (localSlice 8298 4399) 3328 256 _ _ lprefix_8298_4399_3328 lchunk_8298_4399_3328
private theorem lprefix_8298_4399_3840 :
    (∑ d∈Finset.range 3840,localSlice 8298 4399 d) = 1618323444738880 := by
  exact sum_add (localSlice 8298 4399) 3584 256 _ _ lprefix_8298_4399_3584 lchunk_8298_4399_3584
private theorem lprefix_8298_4399_4096 :
    (∑ d∈Finset.range 4096,localSlice 8298 4399 d) = 1655321524964352 := by
  exact sum_add (localSlice 8298 4399) 3840 256 _ _ lprefix_8298_4399_3840 lchunk_8298_4399_3840
private theorem lprefix_8298_4399_4352 :
    (∑ d∈Finset.range 4352,localSlice 8298 4399 d) = 1686369264577728 := by
  exact sum_add (localSlice 8298 4399) 4096 256 _ _ lprefix_8298_4399_4096 lchunk_8298_4399_4096
private theorem lprefix_8298_4399_4400 :
    (∑ d∈Finset.range 4400,localSlice 8298 4399 d) = 1691515298468602 := by
  exact sum_add (localSlice 8298 4399) 4352 48 _ _ lprefix_8298_4399_4352 lchunk_8298_4399_4352
theorem local_8298_4399 : rankKerD 8298 4399=236853286649 ∧ localMoment 8298 4399=1691515298468602 :=
  ⟨rank_8298_4399, lprefix_8298_4399_4400⟩

private theorem rank_8299_4399 : rankKerD 8299 4399=236916631750 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_8299_4399_0 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (0+d)) = 188552728980032 := by decide +kernel
private theorem lchunk_8299_4399_256 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (256+d)) = 174668803107392 := by decide +kernel
private theorem lchunk_8299_4399_512 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (512+d)) = 161343717911104 := by decide +kernel
private theorem lchunk_8299_4399_768 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (768+d)) = 148573178423872 := by decide +kernel
private theorem lchunk_8299_4399_1024 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (1024+d)) = 136352889678400 := by decide +kernel
private theorem lchunk_8299_4399_1280 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (1280+d)) = 124678556707392 := by decide +kernel
private theorem lchunk_8299_4399_1536 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (1536+d)) = 113545884543552 := by decide +kernel
private theorem lchunk_8299_4399_1792 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (1792+d)) = 102950578219584 := by decide +kernel
private theorem lchunk_8299_4399_2048 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (2048+d)) = 92888342768192 := by decide +kernel
private theorem lchunk_8299_4399_2304 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (2304+d)) = 83354883222080 := by decide +kernel
private theorem lchunk_8299_4399_2560 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (2560+d)) = 74345904613952 := by decide +kernel
private theorem lchunk_8299_4399_2816 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (2816+d)) = 65857111976512 := by decide +kernel
private theorem lchunk_8299_4399_3072 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (3072+d)) = 57884210342464 := by decide +kernel
private theorem lchunk_8299_4399_3328 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (3328+d)) = 50422904744512 := by decide +kernel
private theorem lchunk_8299_4399_3584 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (3584+d)) = 43468900215360 := by decide +kernel
private theorem lchunk_8299_4399_3840 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (3840+d)) = 37017901787712 := by decide +kernel
private theorem lchunk_8299_4399_4096 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 (4096+d)) = 31065614494272 := by decide +kernel
private theorem lchunk_8299_4399_4352 :
    (∑ d∈Finset.range 48,localSlice 8299 4399 (4352+d)) = 5149140442516 := by decide +kernel
private theorem lprefix_8299_4399_256 :
    (∑ d∈Finset.range 256,localSlice 8299 4399 d) = 188552728980032 := by
  simpa only [Nat.zero_add] using lchunk_8299_4399_0
private theorem lprefix_8299_4399_512 :
    (∑ d∈Finset.range 512,localSlice 8299 4399 d) = 363221532087424 := by
  exact sum_add (localSlice 8299 4399) 256 256 _ _ lprefix_8299_4399_256 lchunk_8299_4399_256
private theorem lprefix_8299_4399_768 :
    (∑ d∈Finset.range 768,localSlice 8299 4399 d) = 524565249998528 := by
  exact sum_add (localSlice 8299 4399) 512 256 _ _ lprefix_8299_4399_512 lchunk_8299_4399_512
private theorem lprefix_8299_4399_1024 :
    (∑ d∈Finset.range 1024,localSlice 8299 4399 d) = 673138428422400 := by
  exact sum_add (localSlice 8299 4399) 768 256 _ _ lprefix_8299_4399_768 lchunk_8299_4399_768
private theorem lprefix_8299_4399_1280 :
    (∑ d∈Finset.range 1280,localSlice 8299 4399 d) = 809491318100800 := by
  exact sum_add (localSlice 8299 4399) 1024 256 _ _ lprefix_8299_4399_1024 lchunk_8299_4399_1024
private theorem lprefix_8299_4399_1536 :
    (∑ d∈Finset.range 1536,localSlice 8299 4399 d) = 934169874808192 := by
  exact sum_add (localSlice 8299 4399) 1280 256 _ _ lprefix_8299_4399_1280 lchunk_8299_4399_1280
private theorem lprefix_8299_4399_1792 :
    (∑ d∈Finset.range 1792,localSlice 8299 4399 d) = 1047715759351744 := by
  exact sum_add (localSlice 8299 4399) 1536 256 _ _ lprefix_8299_4399_1536 lchunk_8299_4399_1536
private theorem lprefix_8299_4399_2048 :
    (∑ d∈Finset.range 2048,localSlice 8299 4399 d) = 1150666337571328 := by
  exact sum_add (localSlice 8299 4399) 1792 256 _ _ lprefix_8299_4399_1792 lchunk_8299_4399_1792
private theorem lprefix_8299_4399_2304 :
    (∑ d∈Finset.range 2304,localSlice 8299 4399 d) = 1243554680339520 := by
  exact sum_add (localSlice 8299 4399) 2048 256 _ _ lprefix_8299_4399_2048 lchunk_8299_4399_2048
private theorem lprefix_8299_4399_2560 :
    (∑ d∈Finset.range 2560,localSlice 8299 4399 d) = 1326909563561600 := by
  exact sum_add (localSlice 8299 4399) 2304 256 _ _ lprefix_8299_4399_2304 lchunk_8299_4399_2304
private theorem lprefix_8299_4399_2816 :
    (∑ d∈Finset.range 2816,localSlice 8299 4399 d) = 1401255468175552 := by
  exact sum_add (localSlice 8299 4399) 2560 256 _ _ lprefix_8299_4399_2560 lchunk_8299_4399_2560
private theorem lprefix_8299_4399_3072 :
    (∑ d∈Finset.range 3072,localSlice 8299 4399 d) = 1467112580152064 := by
  exact sum_add (localSlice 8299 4399) 2816 256 _ _ lprefix_8299_4399_2816 lchunk_8299_4399_2816
private theorem lprefix_8299_4399_3328 :
    (∑ d∈Finset.range 3328,localSlice 8299 4399 d) = 1524996790494528 := by
  exact sum_add (localSlice 8299 4399) 3072 256 _ _ lprefix_8299_4399_3072 lchunk_8299_4399_3072
private theorem lprefix_8299_4399_3584 :
    (∑ d∈Finset.range 3584,localSlice 8299 4399 d) = 1575419695239040 := by
  exact sum_add (localSlice 8299 4399) 3328 256 _ _ lprefix_8299_4399_3328 lchunk_8299_4399_3328
private theorem lprefix_8299_4399_3840 :
    (∑ d∈Finset.range 3840,localSlice 8299 4399 d) = 1618888595454400 := by
  exact sum_add (localSlice 8299 4399) 3584 256 _ _ lprefix_8299_4399_3584 lchunk_8299_4399_3584
private theorem lprefix_8299_4399_4096 :
    (∑ d∈Finset.range 4096,localSlice 8299 4399 d) = 1655906497242112 := by
  exact sum_add (localSlice 8299 4399) 3840 256 _ _ lprefix_8299_4399_3840 lchunk_8299_4399_3840
private theorem lprefix_8299_4399_4352 :
    (∑ d∈Finset.range 4352,localSlice 8299 4399 d) = 1686972111736384 := by
  exact sum_add (localSlice 8299 4399) 4096 256 _ _ lprefix_8299_4399_4096 lchunk_8299_4399_4096
private theorem lprefix_8299_4399_4400 :
    (∑ d∈Finset.range 4400,localSlice 8299 4399 d) = 1692121252178900 := by
  exact sum_add (localSlice 8299 4399) 4352 48 _ _ lprefix_8299_4399_4352 lchunk_8299_4399_4352
theorem local_8299_4399 : rankKerD 8299 4399=236916631750 ∧ localMoment 8299 4399=1692121252178900 :=
  ⟨rank_8299_4399, lprefix_8299_4399_4400⟩

private theorem rank_8300_4399 : rankKerD 8300 4399=236979985650 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_8300_4399_0 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (0+d)) = 188607801179840 := by decide +kernel
private theorem lchunk_8300_4399_256 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (256+d)) = 174721173388992 := by decide +kernel
private theorem lchunk_8300_4399_512 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (512+d)) = 161393436606144 := by decide +kernel
private theorem lchunk_8300_4399_768 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (768+d)) = 148620295864000 := by decide +kernel
private theorem lchunk_8300_4399_1024 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (1024+d)) = 136397456195264 := by decide +kernel
private theorem lchunk_8300_4399_1280 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (1280+d)) = 124720622632640 := by decide +kernel
private theorem lchunk_8300_4399_1536 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (1536+d)) = 113585500208832 := by decide +kernel
private theorem lchunk_8300_4399_1792 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (1792+d)) = 102987793956544 := by decide +kernel
private theorem lchunk_8300_4399_2048 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (2048+d)) = 92923208908480 := by decide +kernel
private theorem lchunk_8300_4399_2304 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (2304+d)) = 83387450097344 := by decide +kernel
private theorem lchunk_8300_4399_2560 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (2560+d)) = 74376222555840 := by decide +kernel
private theorem lchunk_8300_4399_2816 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (2816+d)) = 65885231316672 := by decide +kernel
private theorem lchunk_8300_4399_3072 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (3072+d)) = 57910181412544 := by decide +kernel
private theorem lchunk_8300_4399_3328 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (3328+d)) = 50446777876160 := by decide +kernel
private theorem lchunk_8300_4399_3584 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (3584+d)) = 43490725740224 := by decide +kernel
private theorem lchunk_8300_4399_3840 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (3840+d)) = 37037730037440 := by decide +kernel
private theorem lchunk_8300_4399_4096 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 (4096+d)) = 31083495800512 := by decide +kernel
private theorem lchunk_8300_4399_4352 :
    (∑ d∈Finset.range 48,localSlice 8300 4399 (4352+d)) = 5152248157528 := by decide +kernel
private theorem lprefix_8300_4399_256 :
    (∑ d∈Finset.range 256,localSlice 8300 4399 d) = 188607801179840 := by
  simpa only [Nat.zero_add] using lchunk_8300_4399_0
private theorem lprefix_8300_4399_512 :
    (∑ d∈Finset.range 512,localSlice 8300 4399 d) = 363328974568832 := by
  exact sum_add (localSlice 8300 4399) 256 256 _ _ lprefix_8300_4399_256 lchunk_8300_4399_256
private theorem lprefix_8300_4399_768 :
    (∑ d∈Finset.range 768,localSlice 8300 4399 d) = 524722411174976 := by
  exact sum_add (localSlice 8300 4399) 512 256 _ _ lprefix_8300_4399_512 lchunk_8300_4399_512
private theorem lprefix_8300_4399_1024 :
    (∑ d∈Finset.range 1024,localSlice 8300 4399 d) = 673342707038976 := by
  exact sum_add (localSlice 8300 4399) 768 256 _ _ lprefix_8300_4399_768 lchunk_8300_4399_768
private theorem lprefix_8300_4399_1280 :
    (∑ d∈Finset.range 1280,localSlice 8300 4399 d) = 809740163234240 := by
  exact sum_add (localSlice 8300 4399) 1024 256 _ _ lprefix_8300_4399_1024 lchunk_8300_4399_1024
private theorem lprefix_8300_4399_1536 :
    (∑ d∈Finset.range 1536,localSlice 8300 4399 d) = 934460785866880 := by
  exact sum_add (localSlice 8300 4399) 1280 256 _ _ lprefix_8300_4399_1280 lchunk_8300_4399_1280
private theorem lprefix_8300_4399_1792 :
    (∑ d∈Finset.range 1792,localSlice 8300 4399 d) = 1048046286075712 := by
  exact sum_add (localSlice 8300 4399) 1536 256 _ _ lprefix_8300_4399_1536 lchunk_8300_4399_1536
private theorem lprefix_8300_4399_2048 :
    (∑ d∈Finset.range 2048,localSlice 8300 4399 d) = 1151034080032256 := by
  exact sum_add (localSlice 8300 4399) 1792 256 _ _ lprefix_8300_4399_1792 lchunk_8300_4399_1792
private theorem lprefix_8300_4399_2304 :
    (∑ d∈Finset.range 2304,localSlice 8300 4399 d) = 1243957288940736 := by
  exact sum_add (localSlice 8300 4399) 2048 256 _ _ lprefix_8300_4399_2048 lchunk_8300_4399_2048
private theorem lprefix_8300_4399_2560 :
    (∑ d∈Finset.range 2560,localSlice 8300 4399 d) = 1327344739038080 := by
  exact sum_add (localSlice 8300 4399) 2304 256 _ _ lprefix_8300_4399_2304 lchunk_8300_4399_2304
private theorem lprefix_8300_4399_2816 :
    (∑ d∈Finset.range 2816,localSlice 8300 4399 d) = 1401720961593920 := by
  exact sum_add (localSlice 8300 4399) 2560 256 _ _ lprefix_8300_4399_2560 lchunk_8300_4399_2560
private theorem lprefix_8300_4399_3072 :
    (∑ d∈Finset.range 3072,localSlice 8300 4399 d) = 1467606192910592 := by
  exact sum_add (localSlice 8300 4399) 2816 256 _ _ lprefix_8300_4399_2816 lchunk_8300_4399_2816
private theorem lprefix_8300_4399_3328 :
    (∑ d∈Finset.range 3328,localSlice 8300 4399 d) = 1525516374323136 := by
  exact sum_add (localSlice 8300 4399) 3072 256 _ _ lprefix_8300_4399_3072 lchunk_8300_4399_3072
private theorem lprefix_8300_4399_3584 :
    (∑ d∈Finset.range 3584,localSlice 8300 4399 d) = 1575963152199296 := by
  exact sum_add (localSlice 8300 4399) 3328 256 _ _ lprefix_8300_4399_3328 lchunk_8300_4399_3328
private theorem lprefix_8300_4399_3840 :
    (∑ d∈Finset.range 3840,localSlice 8300 4399 d) = 1619453877939520 := by
  exact sum_add (localSlice 8300 4399) 3584 256 _ _ lprefix_8300_4399_3584 lchunk_8300_4399_3584
private theorem lprefix_8300_4399_4096 :
    (∑ d∈Finset.range 4096,localSlice 8300 4399 d) = 1656491607976960 := by
  exact sum_add (localSlice 8300 4399) 3840 256 _ _ lprefix_8300_4399_3840 lchunk_8300_4399_3840
private theorem lprefix_8300_4399_4352 :
    (∑ d∈Finset.range 4352,localSlice 8300 4399 d) = 1687575103777472 := by
  exact sum_add (localSlice 8300 4399) 4096 256 _ _ lprefix_8300_4399_4096 lchunk_8300_4399_4096
private theorem lprefix_8300_4399_4400 :
    (∑ d∈Finset.range 4400,localSlice 8300 4399 d) = 1692727351935000 := by
  exact sum_add (localSlice 8300 4399) 4352 48 _ _ lprefix_8300_4399_4352 lchunk_8300_4399_4352
theorem local_8300_4399 : rankKerD 8300 4399=236979985650 ∧ localMoment 8300 4399=1692727351935000 :=
  ⟨rank_8300_4399, lprefix_8300_4399_4400⟩

private theorem rank_8300_4400 : rankKerD 8300 4400=237022041750 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_8300_4400_0 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (0+d)) = 188634104167360 := by decide +kernel
private theorem lchunk_8300_4400_256 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (256+d)) = 174746133674944 := by decide +kernel
private theorem lchunk_8300_4400_512 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (512+d)) = 161417087744960 := by decide +kernel
private theorem lchunk_8300_4400_768 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (768+d)) = 148642671410112 := by decide +kernel
private theorem lchunk_8300_4400_1024 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (1024+d)) = 136418589703104 := by decide +kernel
private theorem lchunk_8300_4400_1280 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (1280+d)) = 124740547656640 := by decide +kernel
private theorem lchunk_8300_4400_1536 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (1536+d)) = 113604250303424 := by decide +kernel
private theorem lchunk_8300_4400_1792 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (1792+d)) = 103005402676160 := by decide +kernel
private theorem lchunk_8300_4400_2048 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (2048+d)) = 92939709807552 := by decide +kernel
private theorem lchunk_8300_4400_2304 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (2304+d)) = 83402876730304 := by decide +kernel
private theorem lchunk_8300_4400_2560 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (2560+d)) = 74390608477120 := by decide +kernel
private theorem lchunk_8300_4400_2816 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (2816+d)) = 65898610080704 := by decide +kernel
private theorem lchunk_8300_4400_3072 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (3072+d)) = 57922586573760 := by decide +kernel
private theorem lchunk_8300_4400_3328 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (3328+d)) = 50458242988992 := by decide +kernel
private theorem lchunk_8300_4400_3584 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (3584+d)) = 43501284359104 := by decide +kernel
private theorem lchunk_8300_4400_3840 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (3840+d)) = 37047415716800 := by decide +kernel
private theorem lchunk_8300_4400_4096 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 (4096+d)) = 31092342094784 := by decide +kernel
private theorem lchunk_8300_4400_4352 :
    (∑ d∈Finset.range 49,localSlice 8300 4400 (4352+d)) = 5260303271776 := by decide +kernel
private theorem lprefix_8300_4400_256 :
    (∑ d∈Finset.range 256,localSlice 8300 4400 d) = 188634104167360 := by
  simpa only [Nat.zero_add] using lchunk_8300_4400_0
private theorem lprefix_8300_4400_512 :
    (∑ d∈Finset.range 512,localSlice 8300 4400 d) = 363380237842304 := by
  exact sum_add (localSlice 8300 4400) 256 256 _ _ lprefix_8300_4400_256 lchunk_8300_4400_256
private theorem lprefix_8300_4400_768 :
    (∑ d∈Finset.range 768,localSlice 8300 4400 d) = 524797325587264 := by
  exact sum_add (localSlice 8300 4400) 512 256 _ _ lprefix_8300_4400_512 lchunk_8300_4400_512
private theorem lprefix_8300_4400_1024 :
    (∑ d∈Finset.range 1024,localSlice 8300 4400 d) = 673439996997376 := by
  exact sum_add (localSlice 8300 4400) 768 256 _ _ lprefix_8300_4400_768 lchunk_8300_4400_768
private theorem lprefix_8300_4400_1280 :
    (∑ d∈Finset.range 1280,localSlice 8300 4400 d) = 809858586700480 := by
  exact sum_add (localSlice 8300 4400) 1024 256 _ _ lprefix_8300_4400_1024 lchunk_8300_4400_1024
private theorem lprefix_8300_4400_1536 :
    (∑ d∈Finset.range 1536,localSlice 8300 4400 d) = 934599134357120 := by
  exact sum_add (localSlice 8300 4400) 1280 256 _ _ lprefix_8300_4400_1280 lchunk_8300_4400_1280
private theorem lprefix_8300_4400_1792 :
    (∑ d∈Finset.range 1792,localSlice 8300 4400 d) = 1048203384660544 := by
  exact sum_add (localSlice 8300 4400) 1536 256 _ _ lprefix_8300_4400_1536 lchunk_8300_4400_1536
private theorem lprefix_8300_4400_2048 :
    (∑ d∈Finset.range 2048,localSlice 8300 4400 d) = 1151208787336704 := by
  exact sum_add (localSlice 8300 4400) 1792 256 _ _ lprefix_8300_4400_1792 lchunk_8300_4400_1792
private theorem lprefix_8300_4400_2304 :
    (∑ d∈Finset.range 2304,localSlice 8300 4400 d) = 1244148497144256 := by
  exact sum_add (localSlice 8300 4400) 2048 256 _ _ lprefix_8300_4400_2048 lchunk_8300_4400_2048
private theorem lprefix_8300_4400_2560 :
    (∑ d∈Finset.range 2560,localSlice 8300 4400 d) = 1327551373874560 := by
  exact sum_add (localSlice 8300 4400) 2304 256 _ _ lprefix_8300_4400_2304 lchunk_8300_4400_2304
private theorem lprefix_8300_4400_2816 :
    (∑ d∈Finset.range 2816,localSlice 8300 4400 d) = 1401941982351680 := by
  exact sum_add (localSlice 8300 4400) 2560 256 _ _ lprefix_8300_4400_2560 lchunk_8300_4400_2560
private theorem lprefix_8300_4400_3072 :
    (∑ d∈Finset.range 3072,localSlice 8300 4400 d) = 1467840592432384 := by
  exact sum_add (localSlice 8300 4400) 2816 256 _ _ lprefix_8300_4400_2816 lchunk_8300_4400_2816
private theorem lprefix_8300_4400_3328 :
    (∑ d∈Finset.range 3328,localSlice 8300 4400 d) = 1525763179006144 := by
  exact sum_add (localSlice 8300 4400) 3072 256 _ _ lprefix_8300_4400_3072 lchunk_8300_4400_3072
private theorem lprefix_8300_4400_3584 :
    (∑ d∈Finset.range 3584,localSlice 8300 4400 d) = 1576221421995136 := by
  exact sum_add (localSlice 8300 4400) 3328 256 _ _ lprefix_8300_4400_3328 lchunk_8300_4400_3328
private theorem lprefix_8300_4400_3840 :
    (∑ d∈Finset.range 3840,localSlice 8300 4400 d) = 1619722706354240 := by
  exact sum_add (localSlice 8300 4400) 3584 256 _ _ lprefix_8300_4400_3584 lchunk_8300_4400_3584
private theorem lprefix_8300_4400_4096 :
    (∑ d∈Finset.range 4096,localSlice 8300 4400 d) = 1656770122071040 := by
  exact sum_add (localSlice 8300 4400) 3840 256 _ _ lprefix_8300_4400_3840 lchunk_8300_4400_3840
private theorem lprefix_8300_4400_4352 :
    (∑ d∈Finset.range 4352,localSlice 8300 4400 d) = 1687862464165824 := by
  exact sum_add (localSlice 8300 4400) 4096 256 _ _ lprefix_8300_4400_4096 lchunk_8300_4400_4096
private theorem lprefix_8300_4400_4401 :
    (∑ d∈Finset.range 4401,localSlice 8300 4400 d) = 1693122767437600 := by
  exact sum_add (localSlice 8300 4400) 4352 49 _ _ lprefix_8300_4400_4352 lchunk_8300_4400_4352
theorem local_8300_4400 : rankKerD 8300 4400=237022041750 ∧ localMoment 8300 4400=1693122767437600 :=
  ⟨rank_8300_4400, lprefix_8300_4400_4401⟩

private theorem rank_9997_4399 : rankKerD 9997 4399=357168739597 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_9997_4399_0 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (0+d)) = 298201143132736 := by decide +kernel
private theorem lchunk_9997_4399_256 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (256+d)) = 279351675388480 := by decide +kernel
private theorem lchunk_9997_4399_512 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (512+d)) = 261146511458880 := by decide +kernel
private theorem lchunk_9997_4399_768 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (768+d)) = 243581356376640 := by decide +kernel
private theorem lchunk_9997_4399_1024 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (1024+d)) = 226651915174464 := by decide +kernel
private theorem lchunk_9997_4399_1280 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (1280+d)) = 210353892885056 := by decide +kernel
private theorem lchunk_9997_4399_1536 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (1536+d)) = 194682994541120 := by decide +kernel
private theorem lchunk_9997_4399_1792 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (1792+d)) = 179634925175360 := by decide +kernel
private theorem lchunk_9997_4399_2048 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (2048+d)) = 165205389820480 := by decide +kernel
private theorem lchunk_9997_4399_2304 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (2304+d)) = 151390093509184 := by decide +kernel
private theorem lchunk_9997_4399_2560 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (2560+d)) = 138184741274176 := by decide +kernel
private theorem lchunk_9997_4399_2816 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (2816+d)) = 125585038148160 := by decide +kernel
private theorem lchunk_9997_4399_3072 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (3072+d)) = 113586689163840 := by decide +kernel
private theorem lchunk_9997_4399_3328 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (3328+d)) = 102185399353920 := by decide +kernel
private theorem lchunk_9997_4399_3584 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (3584+d)) = 91376873751104 := by decide +kernel
private theorem lchunk_9997_4399_3840 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (3840+d)) = 81156817388096 := by decide +kernel
private theorem lchunk_9997_4399_4096 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 (4096+d)) = 71520935297600 := by decide +kernel
private theorem lchunk_9997_4399_4352 :
    (∑ d∈Finset.range 48,localSlice 9997 4399 (4352+d)) = 12257199175812 := by decide +kernel
private theorem lprefix_9997_4399_256 :
    (∑ d∈Finset.range 256,localSlice 9997 4399 d) = 298201143132736 := by
  simpa only [Nat.zero_add] using lchunk_9997_4399_0
private theorem lprefix_9997_4399_512 :
    (∑ d∈Finset.range 512,localSlice 9997 4399 d) = 577552818521216 := by
  exact sum_add (localSlice 9997 4399) 256 256 _ _ lprefix_9997_4399_256 lchunk_9997_4399_256
private theorem lprefix_9997_4399_768 :
    (∑ d∈Finset.range 768,localSlice 9997 4399 d) = 838699329980096 := by
  exact sum_add (localSlice 9997 4399) 512 256 _ _ lprefix_9997_4399_512 lchunk_9997_4399_512
private theorem lprefix_9997_4399_1024 :
    (∑ d∈Finset.range 1024,localSlice 9997 4399 d) = 1082280686356736 := by
  exact sum_add (localSlice 9997 4399) 768 256 _ _ lprefix_9997_4399_768 lchunk_9997_4399_768
private theorem lprefix_9997_4399_1280 :
    (∑ d∈Finset.range 1280,localSlice 9997 4399 d) = 1308932601531200 := by
  exact sum_add (localSlice 9997 4399) 1024 256 _ _ lprefix_9997_4399_1024 lchunk_9997_4399_1024
private theorem lprefix_9997_4399_1536 :
    (∑ d∈Finset.range 1536,localSlice 9997 4399 d) = 1519286494416256 := by
  exact sum_add (localSlice 9997 4399) 1280 256 _ _ lprefix_9997_4399_1280 lchunk_9997_4399_1280
private theorem lprefix_9997_4399_1792 :
    (∑ d∈Finset.range 1792,localSlice 9997 4399 d) = 1713969488957376 := by
  exact sum_add (localSlice 9997 4399) 1536 256 _ _ lprefix_9997_4399_1536 lchunk_9997_4399_1536
private theorem lprefix_9997_4399_2048 :
    (∑ d∈Finset.range 2048,localSlice 9997 4399 d) = 1893604414132736 := by
  exact sum_add (localSlice 9997 4399) 1792 256 _ _ lprefix_9997_4399_1792 lchunk_9997_4399_1792
private theorem lprefix_9997_4399_2304 :
    (∑ d∈Finset.range 2304,localSlice 9997 4399 d) = 2058809803953216 := by
  exact sum_add (localSlice 9997 4399) 2048 256 _ _ lprefix_9997_4399_2048 lchunk_9997_4399_2048
private theorem lprefix_9997_4399_2560 :
    (∑ d∈Finset.range 2560,localSlice 9997 4399 d) = 2210199897462400 := by
  exact sum_add (localSlice 9997 4399) 2304 256 _ _ lprefix_9997_4399_2304 lchunk_9997_4399_2304
private theorem lprefix_9997_4399_2816 :
    (∑ d∈Finset.range 2816,localSlice 9997 4399 d) = 2348384638736576 := by
  exact sum_add (localSlice 9997 4399) 2560 256 _ _ lprefix_9997_4399_2560 lchunk_9997_4399_2560
private theorem lprefix_9997_4399_3072 :
    (∑ d∈Finset.range 3072,localSlice 9997 4399 d) = 2473969676884736 := by
  exact sum_add (localSlice 9997 4399) 2816 256 _ _ lprefix_9997_4399_2816 lchunk_9997_4399_2816
private theorem lprefix_9997_4399_3328 :
    (∑ d∈Finset.range 3328,localSlice 9997 4399 d) = 2587556366048576 := by
  exact sum_add (localSlice 9997 4399) 3072 256 _ _ lprefix_9997_4399_3072 lchunk_9997_4399_3072
private theorem lprefix_9997_4399_3584 :
    (∑ d∈Finset.range 3584,localSlice 9997 4399 d) = 2689741765402496 := by
  exact sum_add (localSlice 9997 4399) 3328 256 _ _ lprefix_9997_4399_3328 lchunk_9997_4399_3328
private theorem lprefix_9997_4399_3840 :
    (∑ d∈Finset.range 3840,localSlice 9997 4399 d) = 2781118639153600 := by
  exact sum_add (localSlice 9997 4399) 3584 256 _ _ lprefix_9997_4399_3584 lchunk_9997_4399_3584
private theorem lprefix_9997_4399_4096 :
    (∑ d∈Finset.range 4096,localSlice 9997 4399 d) = 2862275456541696 := by
  exact sum_add (localSlice 9997 4399) 3840 256 _ _ lprefix_9997_4399_3840 lchunk_9997_4399_3840
private theorem lprefix_9997_4399_4352 :
    (∑ d∈Finset.range 4352,localSlice 9997 4399 d) = 2933796391839296 := by
  exact sum_add (localSlice 9997 4399) 4096 256 _ _ lprefix_9997_4399_4096 lchunk_9997_4399_4096
private theorem lprefix_9997_4399_4400 :
    (∑ d∈Finset.range 4400,localSlice 9997 4399 d) = 2946053591015108 := by
  exact sum_add (localSlice 9997 4399) 4352 48 _ _ lprefix_9997_4399_4352 lchunk_9997_4399_4352
theorem local_9997_4399 : rankKerD 9997 4399=357168739597 ∧ localMoment 9997 4399=2946053591015108 :=
  ⟨rank_9997_4399, lprefix_9997_4399_4400⟩

private theorem rank_9998_4399 : rankKerD 9998 4399=357247034199 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_9998_4399_0 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (0+d)) = 298275724564672 := by decide +kernel
private theorem lchunk_9998_4399_256 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (256+d)) = 279423109781696 := by decide +kernel
private theorem lchunk_9998_4399_512 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (512+d)) = 261214849145024 := by decide +kernel
private theorem lchunk_9998_4399_768 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (768+d)) = 243646647687360 := by decide +kernel
private theorem lchunk_9998_4399_1024 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (1024+d)) = 226714210441408 := by decide +kernel
private theorem lchunk_9998_4399_1280 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (1280+d)) = 210413242439872 := by decide +kernel
private theorem lchunk_9998_4399_1536 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (1536+d)) = 194739448715456 := by decide +kernel
private theorem lchunk_9998_4399_1792 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (1792+d)) = 179688534300864 := by decide +kernel
private theorem lchunk_9998_4399_2048 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (2048+d)) = 165256204228800 := by decide +kernel
private theorem lchunk_9998_4399_2304 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (2304+d)) = 151438163531968 := by decide +kernel
private theorem lchunk_9998_4399_2560 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (2560+d)) = 138230117243072 := by decide +kernel
private theorem lchunk_9998_4399_2816 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (2816+d)) = 125627770394816 := by decide +kernel
private theorem lchunk_9998_4399_3072 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (3072+d)) = 113626828019904 := by decide +kernel
private theorem lchunk_9998_4399_3328 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (3328+d)) = 102222995151040 := by decide +kernel
private theorem lchunk_9998_4399_3584 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (3584+d)) = 91411976820928 := by decide +kernel
private theorem lchunk_9998_4399_3840 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (3840+d)) = 81189478062272 := by decide +kernel
private theorem lchunk_9998_4399_4096 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 (4096+d)) = 71551203907776 := by decide +kernel
private theorem lchunk_9998_4399_4352 :
    (∑ d∈Finset.range 48,localSlice 9998 4399 (4352+d)) = 12262556358774 := by decide +kernel
private theorem lprefix_9998_4399_256 :
    (∑ d∈Finset.range 256,localSlice 9998 4399 d) = 298275724564672 := by
  simpa only [Nat.zero_add] using lchunk_9998_4399_0
private theorem lprefix_9998_4399_512 :
    (∑ d∈Finset.range 512,localSlice 9998 4399 d) = 577698834346368 := by
  exact sum_add (localSlice 9998 4399) 256 256 _ _ lprefix_9998_4399_256 lchunk_9998_4399_256
private theorem lprefix_9998_4399_768 :
    (∑ d∈Finset.range 768,localSlice 9998 4399 d) = 838913683491392 := by
  exact sum_add (localSlice 9998 4399) 512 256 _ _ lprefix_9998_4399_512 lchunk_9998_4399_512
private theorem lprefix_9998_4399_1024 :
    (∑ d∈Finset.range 1024,localSlice 9998 4399 d) = 1082560331178752 := by
  exact sum_add (localSlice 9998 4399) 768 256 _ _ lprefix_9998_4399_768 lchunk_9998_4399_768
private theorem lprefix_9998_4399_1280 :
    (∑ d∈Finset.range 1280,localSlice 9998 4399 d) = 1309274541620160 := by
  exact sum_add (localSlice 9998 4399) 1024 256 _ _ lprefix_9998_4399_1024 lchunk_9998_4399_1024
private theorem lprefix_9998_4399_1536 :
    (∑ d∈Finset.range 1536,localSlice 9998 4399 d) = 1519687784060032 := by
  exact sum_add (localSlice 9998 4399) 1280 256 _ _ lprefix_9998_4399_1280 lchunk_9998_4399_1280
private theorem lprefix_9998_4399_1792 :
    (∑ d∈Finset.range 1792,localSlice 9998 4399 d) = 1714427232775488 := by
  exact sum_add (localSlice 9998 4399) 1536 256 _ _ lprefix_9998_4399_1536 lchunk_9998_4399_1536
private theorem lprefix_9998_4399_2048 :
    (∑ d∈Finset.range 2048,localSlice 9998 4399 d) = 1894115767076352 := by
  exact sum_add (localSlice 9998 4399) 1792 256 _ _ lprefix_9998_4399_1792 lchunk_9998_4399_1792
private theorem lprefix_9998_4399_2304 :
    (∑ d∈Finset.range 2304,localSlice 9998 4399 d) = 2059371971305152 := by
  exact sum_add (localSlice 9998 4399) 2048 256 _ _ lprefix_9998_4399_2048 lchunk_9998_4399_2048
private theorem lprefix_9998_4399_2560 :
    (∑ d∈Finset.range 2560,localSlice 9998 4399 d) = 2210810134837120 := by
  exact sum_add (localSlice 9998 4399) 2304 256 _ _ lprefix_9998_4399_2304 lchunk_9998_4399_2304
private theorem lprefix_9998_4399_2816 :
    (∑ d∈Finset.range 2816,localSlice 9998 4399 d) = 2349040252080192 := by
  exact sum_add (localSlice 9998 4399) 2560 256 _ _ lprefix_9998_4399_2560 lchunk_9998_4399_2560
private theorem lprefix_9998_4399_3072 :
    (∑ d∈Finset.range 3072,localSlice 9998 4399 d) = 2474668022475008 := by
  exact sum_add (localSlice 9998 4399) 2816 256 _ _ lprefix_9998_4399_2816 lchunk_9998_4399_2816
private theorem lprefix_9998_4399_3328 :
    (∑ d∈Finset.range 3328,localSlice 9998 4399 d) = 2588294850494912 := by
  exact sum_add (localSlice 9998 4399) 3072 256 _ _ lprefix_9998_4399_3072 lchunk_9998_4399_3072
private theorem lprefix_9998_4399_3584 :
    (∑ d∈Finset.range 3584,localSlice 9998 4399 d) = 2690517845645952 := by
  exact sum_add (localSlice 9998 4399) 3328 256 _ _ lprefix_9998_4399_3328 lchunk_9998_4399_3328
private theorem lprefix_9998_4399_3840 :
    (∑ d∈Finset.range 3840,localSlice 9998 4399 d) = 2781929822466880 := by
  exact sum_add (localSlice 9998 4399) 3584 256 _ _ lprefix_9998_4399_3584 lchunk_9998_4399_3584
private theorem lprefix_9998_4399_4096 :
    (∑ d∈Finset.range 4096,localSlice 9998 4399 d) = 2863119300529152 := by
  exact sum_add (localSlice 9998 4399) 3840 256 _ _ lprefix_9998_4399_3840 lchunk_9998_4399_3840
private theorem lprefix_9998_4399_4352 :
    (∑ d∈Finset.range 4352,localSlice 9998 4399 d) = 2934670504436928 := by
  exact sum_add (localSlice 9998 4399) 4096 256 _ _ lprefix_9998_4399_4096 lchunk_9998_4399_4096
private theorem lprefix_9998_4399_4400 :
    (∑ d∈Finset.range 4400,localSlice 9998 4399 d) = 2946933060795702 := by
  exact sum_add (localSlice 9998 4399) 4352 48 _ _ lprefix_9998_4399_4352 lchunk_9998_4399_4352
theorem local_9998_4399 : rankKerD 9998 4399=357247034199 ∧ localMoment 9998 4399=2946933060795702 :=
  ⟨rank_9998_4399, lprefix_9998_4399_4400⟩

private theorem rank_10000_4400 : rankKerD 10000 4400=357469337600 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_10000_4400_0 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (0+d)) = 298460995124160 := by decide +kernel
private theorem lchunk_10000_4400_256 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (256+d)) = 279600519953344 := by decide +kernel
private theorem lchunk_10000_4400_512 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (512+d)) = 261384533146560 := by decide +kernel
private theorem lchunk_10000_4400_768 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (768+d)) = 243808739736512 := by decide +kernel
private theorem lchunk_10000_4400_1024 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (1024+d)) = 226868844755904 := by decide +kernel
private theorem lchunk_10000_4400_1280 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (1280+d)) = 210560553237440 := by decide +kernel
private theorem lchunk_10000_4400_1536 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (1536+d)) = 194879570213824 := by decide +kernel
private theorem lchunk_10000_4400_1792 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (1792+d)) = 179821600717760 := by decide +kernel
private theorem lchunk_10000_4400_2048 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (2048+d)) = 165382349781952 := by decide +kernel
private theorem lchunk_10000_4400_2304 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (2304+d)) = 151557522439104 := by decide +kernel
private theorem lchunk_10000_4400_2560 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (2560+d)) = 138342823721920 := by decide +kernel
private theorem lchunk_10000_4400_2816 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (2816+d)) = 125733958663104 := by decide +kernel
private theorem lchunk_10000_4400_3072 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (3072+d)) = 113726632295360 := by decide +kernel
private theorem lchunk_10000_4400_3328 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (3328+d)) = 102316549651392 := by decide +kernel
private theorem lchunk_10000_4400_3584 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (3584+d)) = 91499415763904 := by decide +kernel
private theorem lchunk_10000_4400_3840 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (3840+d)) = 81270935665600 := by decide +kernel
private theorem lchunk_10000_4400_4096 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 (4096+d)) = 71626814389184 := by decide +kernel
private theorem lchunk_10000_4400_4352 :
    (∑ d∈Finset.range 49,localSlice 10000 4400 (4352+d)) = 12531067266676 := by decide +kernel
private theorem lprefix_10000_4400_256 :
    (∑ d∈Finset.range 256,localSlice 10000 4400 d) = 298460995124160 := by
  simpa only [Nat.zero_add] using lchunk_10000_4400_0
private theorem lprefix_10000_4400_512 :
    (∑ d∈Finset.range 512,localSlice 10000 4400 d) = 578061515077504 := by
  exact sum_add (localSlice 10000 4400) 256 256 _ _ lprefix_10000_4400_256 lchunk_10000_4400_256
private theorem lprefix_10000_4400_768 :
    (∑ d∈Finset.range 768,localSlice 10000 4400 d) = 839446048224064 := by
  exact sum_add (localSlice 10000 4400) 512 256 _ _ lprefix_10000_4400_512 lchunk_10000_4400_512
private theorem lprefix_10000_4400_1024 :
    (∑ d∈Finset.range 1024,localSlice 10000 4400 d) = 1083254787960576 := by
  exact sum_add (localSlice 10000 4400) 768 256 _ _ lprefix_10000_4400_768 lchunk_10000_4400_768
private theorem lprefix_10000_4400_1280 :
    (∑ d∈Finset.range 1280,localSlice 10000 4400 d) = 1310123632716480 := by
  exact sum_add (localSlice 10000 4400) 1024 256 _ _ lprefix_10000_4400_1024 lchunk_10000_4400_1024
private theorem lprefix_10000_4400_1536 :
    (∑ d∈Finset.range 1536,localSlice 10000 4400 d) = 1520684185953920 := by
  exact sum_add (localSlice 10000 4400) 1280 256 _ _ lprefix_10000_4400_1280 lchunk_10000_4400_1280
private theorem lprefix_10000_4400_1792 :
    (∑ d∈Finset.range 1792,localSlice 10000 4400 d) = 1715563756167744 := by
  exact sum_add (localSlice 10000 4400) 1536 256 _ _ lprefix_10000_4400_1536 lchunk_10000_4400_1536
private theorem lprefix_10000_4400_2048 :
    (∑ d∈Finset.range 2048,localSlice 10000 4400 d) = 1895385356885504 := by
  exact sum_add (localSlice 10000 4400) 1792 256 _ _ lprefix_10000_4400_1792 lchunk_10000_4400_1792
private theorem lprefix_10000_4400_2304 :
    (∑ d∈Finset.range 2304,localSlice 10000 4400 d) = 2060767706667456 := by
  exact sum_add (localSlice 10000 4400) 2048 256 _ _ lprefix_10000_4400_2048 lchunk_10000_4400_2048
private theorem lprefix_10000_4400_2560 :
    (∑ d∈Finset.range 2560,localSlice 10000 4400 d) = 2212325229106560 := by
  exact sum_add (localSlice 10000 4400) 2304 256 _ _ lprefix_10000_4400_2304 lchunk_10000_4400_2304
private theorem lprefix_10000_4400_2816 :
    (∑ d∈Finset.range 2816,localSlice 10000 4400 d) = 2350668052828480 := by
  exact sum_add (localSlice 10000 4400) 2560 256 _ _ lprefix_10000_4400_2560 lchunk_10000_4400_2560
private theorem lprefix_10000_4400_3072 :
    (∑ d∈Finset.range 3072,localSlice 10000 4400 d) = 2476402011491584 := by
  exact sum_add (localSlice 10000 4400) 2816 256 _ _ lprefix_10000_4400_2816 lchunk_10000_4400_2816
private theorem lprefix_10000_4400_3328 :
    (∑ d∈Finset.range 3328,localSlice 10000 4400 d) = 2590128643786944 := by
  exact sum_add (localSlice 10000 4400) 3072 256 _ _ lprefix_10000_4400_3072 lchunk_10000_4400_3072
private theorem lprefix_10000_4400_3584 :
    (∑ d∈Finset.range 3584,localSlice 10000 4400 d) = 2692445193438336 := by
  exact sum_add (localSlice 10000 4400) 3328 256 _ _ lprefix_10000_4400_3328 lchunk_10000_4400_3328
private theorem lprefix_10000_4400_3840 :
    (∑ d∈Finset.range 3840,localSlice 10000 4400 d) = 2783944609202240 := by
  exact sum_add (localSlice 10000 4400) 3584 256 _ _ lprefix_10000_4400_3584 lchunk_10000_4400_3584
private theorem lprefix_10000_4400_4096 :
    (∑ d∈Finset.range 4096,localSlice 10000 4400 d) = 2865215544867840 := by
  exact sum_add (localSlice 10000 4400) 3840 256 _ _ lprefix_10000_4400_3840 lchunk_10000_4400_3840
private theorem lprefix_10000_4400_4352 :
    (∑ d∈Finset.range 4352,localSlice 10000 4400 d) = 2936842359257024 := by
  exact sum_add (localSlice 10000 4400) 4096 256 _ _ lprefix_10000_4400_4096 lchunk_10000_4400_4096
private theorem lprefix_10000_4400_4401 :
    (∑ d∈Finset.range 4401,localSlice 10000 4400 d) = 2949373426523700 := by
  exact sum_add (localSlice 10000 4400) 4352 49 _ _ lprefix_10000_4400_4352 lchunk_10000_4400_4352
theorem local_10000_4400 : rankKerD 10000 4400=357469337600 ∧ localMoment 10000 4400=2949373426523700 :=
  ⟨rank_10000_4400, lprefix_10000_4400_4401⟩

private theorem rank_5808_3079 : rankKerD 5808 3079=81223622304 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_5808_3079_0 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (0+d)) = 63608894382272 := by decide +kernel
private theorem lchunk_5808_3079_256 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (256+d)) = 56925882261696 := by decide +kernel
private theorem lchunk_5808_3079_512 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (512+d)) = 50632042832064 := by decide +kernel
private theorem lchunk_5808_3079_768 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (768+d)) = 44723081126080 := by decide +kernel
private theorem lchunk_5808_3079_1024 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (1024+d)) = 39194702176448 := by decide +kernel
private theorem lchunk_5808_3079_1280 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (1280+d)) = 34042611015872 := by decide +kernel
private theorem lchunk_5808_3079_1536 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (1536+d)) = 29262512677056 := by decide +kernel
private theorem lchunk_5808_3079_1792 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (1792+d)) = 24850112192704 := by decide +kernel
private theorem lchunk_5808_3079_2048 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (2048+d)) = 20801114595520 := by decide +kernel
private theorem lchunk_5808_3079_2304 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (2304+d)) = 17111224918208 := by decide +kernel
private theorem lchunk_5808_3079_2560 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (2560+d)) = 13776148193472 := by decide +kernel
private theorem lchunk_5808_3079_2816 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 (2816+d)) = 10791589454016 := by decide +kernel
private theorem lchunk_5808_3079_3072 :
    (∑ d∈Finset.range 8,localSlice 5808 3079 (3072+d)) = 274702689814 := by decide +kernel
private theorem lprefix_5808_3079_256 :
    (∑ d∈Finset.range 256,localSlice 5808 3079 d) = 63608894382272 := by
  simpa only [Nat.zero_add] using lchunk_5808_3079_0
private theorem lprefix_5808_3079_512 :
    (∑ d∈Finset.range 512,localSlice 5808 3079 d) = 120534776643968 := by
  exact sum_add (localSlice 5808 3079) 256 256 _ _ lprefix_5808_3079_256 lchunk_5808_3079_256
private theorem lprefix_5808_3079_768 :
    (∑ d∈Finset.range 768,localSlice 5808 3079 d) = 171166819476032 := by
  exact sum_add (localSlice 5808 3079) 512 256 _ _ lprefix_5808_3079_512 lchunk_5808_3079_512
private theorem lprefix_5808_3079_1024 :
    (∑ d∈Finset.range 1024,localSlice 5808 3079 d) = 215889900602112 := by
  exact sum_add (localSlice 5808 3079) 768 256 _ _ lprefix_5808_3079_768 lchunk_5808_3079_768
private theorem lprefix_5808_3079_1280 :
    (∑ d∈Finset.range 1280,localSlice 5808 3079 d) = 255084602778560 := by
  exact sum_add (localSlice 5808 3079) 1024 256 _ _ lprefix_5808_3079_1024 lchunk_5808_3079_1024
private theorem lprefix_5808_3079_1536 :
    (∑ d∈Finset.range 1536,localSlice 5808 3079 d) = 289127213794432 := by
  exact sum_add (localSlice 5808 3079) 1280 256 _ _ lprefix_5808_3079_1280 lchunk_5808_3079_1280
private theorem lprefix_5808_3079_1792 :
    (∑ d∈Finset.range 1792,localSlice 5808 3079 d) = 318389726471488 := by
  exact sum_add (localSlice 5808 3079) 1536 256 _ _ lprefix_5808_3079_1536 lchunk_5808_3079_1536
private theorem lprefix_5808_3079_2048 :
    (∑ d∈Finset.range 2048,localSlice 5808 3079 d) = 343239838664192 := by
  exact sum_add (localSlice 5808 3079) 1792 256 _ _ lprefix_5808_3079_1792 lchunk_5808_3079_1792
private theorem lprefix_5808_3079_2304 :
    (∑ d∈Finset.range 2304,localSlice 5808 3079 d) = 364040953259712 := by
  exact sum_add (localSlice 5808 3079) 2048 256 _ _ lprefix_5808_3079_2048 lchunk_5808_3079_2048
private theorem lprefix_5808_3079_2560 :
    (∑ d∈Finset.range 2560,localSlice 5808 3079 d) = 381152178177920 := by
  exact sum_add (localSlice 5808 3079) 2304 256 _ _ lprefix_5808_3079_2304 lchunk_5808_3079_2304
private theorem lprefix_5808_3079_2816 :
    (∑ d∈Finset.range 2816,localSlice 5808 3079 d) = 394928326371392 := by
  exact sum_add (localSlice 5808 3079) 2560 256 _ _ lprefix_5808_3079_2560 lchunk_5808_3079_2560
private theorem lprefix_5808_3079_3072 :
    (∑ d∈Finset.range 3072,localSlice 5808 3079 d) = 405719915825408 := by
  exact sum_add (localSlice 5808 3079) 2816 256 _ _ lprefix_5808_3079_2816 lchunk_5808_3079_2816
private theorem lprefix_5808_3079_3080 :
    (∑ d∈Finset.range 3080,localSlice 5808 3079 d) = 405994618515222 := by
  exact sum_add (localSlice 5808 3079) 3072 8 _ _ lprefix_5808_3079_3072 lchunk_5808_3079_3072
theorem local_5808_3079 : rankKerD 5808 3079=81223622304 ∧ localMoment 5808 3079=405994618515222 :=
  ⟨rank_5808_3079, lprefix_5808_3079_3080⟩

private theorem rank_5809_3079 : rankKerD 5809 3079=81254658275 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_5809_3079_0 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (0+d)) = 63635586004032 := by decide +kernel
private theorem lchunk_5809_3079_256 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (256+d)) = 56950697980992 := by decide +kernel
private theorem lchunk_5809_3079_512 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (512+d)) = 50655032980544 := by decide +kernel
private theorem lchunk_5809_3079_768 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (768+d)) = 44744296035392 := by decide +kernel
private theorem lchunk_5809_3079_1024 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (1024+d)) = 39214192178240 := by decide +kernel
private theorem lchunk_5809_3079_1280 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (1280+d)) = 34060426441792 := by decide +kernel
private theorem lchunk_5809_3079_1536 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (1536+d)) = 29278703858752 := by decide +kernel
private theorem lchunk_5809_3079_1792 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (1792+d)) = 24864729461824 := by decide +kernel
private theorem lchunk_5809_3079_2048 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (2048+d)) = 20814208283712 := by decide +kernel
private theorem lchunk_5809_3079_2304 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (2304+d)) = 17122845357120 := by decide +kernel
private theorem lchunk_5809_3079_2560 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (2560+d)) = 13786345714752 := by decide +kernel
private theorem lchunk_5809_3079_2816 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 (2816+d)) = 10800414389312 := by decide +kernel
private theorem lchunk_5809_3079_3072 :
    (∑ d∈Finset.range 8,localSlice 5809 3079 (3072+d)) = 274941051266 := by decide +kernel
private theorem lprefix_5809_3079_256 :
    (∑ d∈Finset.range 256,localSlice 5809 3079 d) = 63635586004032 := by
  simpa only [Nat.zero_add] using lchunk_5809_3079_0
private theorem lprefix_5809_3079_512 :
    (∑ d∈Finset.range 512,localSlice 5809 3079 d) = 120586283985024 := by
  exact sum_add (localSlice 5809 3079) 256 256 _ _ lprefix_5809_3079_256 lchunk_5809_3079_256
private theorem lprefix_5809_3079_768 :
    (∑ d∈Finset.range 768,localSlice 5809 3079 d) = 171241316965568 := by
  exact sum_add (localSlice 5809 3079) 512 256 _ _ lprefix_5809_3079_512 lchunk_5809_3079_512
private theorem lprefix_5809_3079_1024 :
    (∑ d∈Finset.range 1024,localSlice 5809 3079 d) = 215985613000960 := by
  exact sum_add (localSlice 5809 3079) 768 256 _ _ lprefix_5809_3079_768 lchunk_5809_3079_768
private theorem lprefix_5809_3079_1280 :
    (∑ d∈Finset.range 1280,localSlice 5809 3079 d) = 255199805179200 := by
  exact sum_add (localSlice 5809 3079) 1024 256 _ _ lprefix_5809_3079_1024 lchunk_5809_3079_1024
private theorem lprefix_5809_3079_1536 :
    (∑ d∈Finset.range 1536,localSlice 5809 3079 d) = 289260231620992 := by
  exact sum_add (localSlice 5809 3079) 1280 256 _ _ lprefix_5809_3079_1280 lchunk_5809_3079_1280
private theorem lprefix_5809_3079_1792 :
    (∑ d∈Finset.range 1792,localSlice 5809 3079 d) = 318538935479744 := by
  exact sum_add (localSlice 5809 3079) 1536 256 _ _ lprefix_5809_3079_1536 lchunk_5809_3079_1536
private theorem lprefix_5809_3079_2048 :
    (∑ d∈Finset.range 2048,localSlice 5809 3079 d) = 343403664941568 := by
  exact sum_add (localSlice 5809 3079) 1792 256 _ _ lprefix_5809_3079_1792 lchunk_5809_3079_1792
private theorem lprefix_5809_3079_2304 :
    (∑ d∈Finset.range 2304,localSlice 5809 3079 d) = 364217873225280 := by
  exact sum_add (localSlice 5809 3079) 2048 256 _ _ lprefix_5809_3079_2048 lchunk_5809_3079_2048
private theorem lprefix_5809_3079_2560 :
    (∑ d∈Finset.range 2560,localSlice 5809 3079 d) = 381340718582400 := by
  exact sum_add (localSlice 5809 3079) 2304 256 _ _ lprefix_5809_3079_2304 lchunk_5809_3079_2304
private theorem lprefix_5809_3079_2816 :
    (∑ d∈Finset.range 2816,localSlice 5809 3079 d) = 395127064297152 := by
  exact sum_add (localSlice 5809 3079) 2560 256 _ _ lprefix_5809_3079_2560 lchunk_5809_3079_2560
private theorem lprefix_5809_3079_3072 :
    (∑ d∈Finset.range 3072,localSlice 5809 3079 d) = 405927478686464 := by
  exact sum_add (localSlice 5809 3079) 2816 256 _ _ lprefix_5809_3079_2816 lchunk_5809_3079_2816
private theorem lprefix_5809_3079_3080 :
    (∑ d∈Finset.range 3080,localSlice 5809 3079 d) = 406202419737730 := by
  exact sum_add (localSlice 5809 3079) 3072 8 _ _ lprefix_5809_3079_3072 lchunk_5809_3079_3072
theorem local_5809_3079 : rankKerD 5809 3079=81254658275 ∧ localMoment 5809 3079=406202419737730 :=
  ⟨rank_5809_3079, lprefix_5809_3079_3080⟩

private theorem rank_5810_3079 : rankKerD 5810 3079=81285700405 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_5810_3079_0 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (0+d)) = 63662285019840 := by decide +kernel
private theorem lchunk_5810_3079_256 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (256+d)) = 56975520832192 := by decide +kernel
private theorem lchunk_5810_3079_512 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (512+d)) = 50678029998784 := by decide +kernel
private theorem lchunk_5810_3079_768 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (768+d)) = 44765517552320 := by decide +kernel
private theorem lchunk_5810_3079_1024 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (1024+d)) = 39233688525504 := by decide +kernel
private theorem lchunk_5810_3079_1280 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (1280+d)) = 34078247951040 := by decide +kernel
private theorem lchunk_5810_3079_1536 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (1536+d)) = 29294900861632 := by decide +kernel
private theorem lchunk_5810_3079_1792 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (1792+d)) = 24879352289984 := by decide +kernel
private theorem lchunk_5810_3079_2048 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (2048+d)) = 20827307268800 := by decide +kernel
private theorem lchunk_5810_3079_2304 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (2304+d)) = 17134470830784 := by decide +kernel
private theorem lchunk_5810_3079_2560 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (2560+d)) = 13796548008640 := by decide +kernel
private theorem lchunk_5810_3079_2816 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 (2816+d)) = 10809243835072 := by decide +kernel
private theorem lchunk_5810_3079_3072 :
    (∑ d∈Finset.range 8,localSlice 5810 3079 (3072+d)) = 275179540908 := by decide +kernel
private theorem lprefix_5810_3079_256 :
    (∑ d∈Finset.range 256,localSlice 5810 3079 d) = 63662285019840 := by
  simpa only [Nat.zero_add] using lchunk_5810_3079_0
private theorem lprefix_5810_3079_512 :
    (∑ d∈Finset.range 512,localSlice 5810 3079 d) = 120637805852032 := by
  exact sum_add (localSlice 5810 3079) 256 256 _ _ lprefix_5810_3079_256 lchunk_5810_3079_256
private theorem lprefix_5810_3079_768 :
    (∑ d∈Finset.range 768,localSlice 5810 3079 d) = 171315835850816 := by
  exact sum_add (localSlice 5810 3079) 512 256 _ _ lprefix_5810_3079_512 lchunk_5810_3079_512
private theorem lprefix_5810_3079_1024 :
    (∑ d∈Finset.range 1024,localSlice 5810 3079 d) = 216081353403136 := by
  exact sum_add (localSlice 5810 3079) 768 256 _ _ lprefix_5810_3079_768 lchunk_5810_3079_768
private theorem lprefix_5810_3079_1280 :
    (∑ d∈Finset.range 1280,localSlice 5810 3079 d) = 255315041928640 := by
  exact sum_add (localSlice 5810 3079) 1024 256 _ _ lprefix_5810_3079_1024 lchunk_5810_3079_1024
private theorem lprefix_5810_3079_1536 :
    (∑ d∈Finset.range 1536,localSlice 5810 3079 d) = 289393289879680 := by
  exact sum_add (localSlice 5810 3079) 1280 256 _ _ lprefix_5810_3079_1280 lchunk_5810_3079_1280
private theorem lprefix_5810_3079_1792 :
    (∑ d∈Finset.range 1792,localSlice 5810 3079 d) = 318688190741312 := by
  exact sum_add (localSlice 5810 3079) 1536 256 _ _ lprefix_5810_3079_1536 lchunk_5810_3079_1536
private theorem lprefix_5810_3079_2048 :
    (∑ d∈Finset.range 2048,localSlice 5810 3079 d) = 343567543031296 := by
  exact sum_add (localSlice 5810 3079) 1792 256 _ _ lprefix_5810_3079_1792 lchunk_5810_3079_1792
private theorem lprefix_5810_3079_2304 :
    (∑ d∈Finset.range 2304,localSlice 5810 3079 d) = 364394850300096 := by
  exact sum_add (localSlice 5810 3079) 2048 256 _ _ lprefix_5810_3079_2048 lchunk_5810_3079_2048
private theorem lprefix_5810_3079_2560 :
    (∑ d∈Finset.range 2560,localSlice 5810 3079 d) = 381529321130880 := by
  exact sum_add (localSlice 5810 3079) 2304 256 _ _ lprefix_5810_3079_2304 lchunk_5810_3079_2304
private theorem lprefix_5810_3079_2816 :
    (∑ d∈Finset.range 2816,localSlice 5810 3079 d) = 395325869139520 := by
  exact sum_add (localSlice 5810 3079) 2560 256 _ _ lprefix_5810_3079_2560 lchunk_5810_3079_2560
private theorem lprefix_5810_3079_3072 :
    (∑ d∈Finset.range 3072,localSlice 5810 3079 d) = 406135112974592 := by
  exact sum_add (localSlice 5810 3079) 2816 256 _ _ lprefix_5810_3079_2816 lchunk_5810_3079_2816
private theorem lprefix_5810_3079_3080 :
    (∑ d∈Finset.range 3080,localSlice 5810 3079 d) = 406410292515500 := by
  exact sum_add (localSlice 5810 3079) 3072 8 _ _ lprefix_5810_3079_3072 lchunk_5810_3079_3072
theorem local_5810_3079 : rankKerD 5810 3079=81285700405 ∧ localMoment 5810 3079=406410292515500 :=
  ⟨rank_5810_3079, lprefix_5810_3079_3080⟩

private theorem rank_5810_3080 : rankKerD 5810 3080=81306309175 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_5810_3080_0 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (0+d)) = 63675031947200 := by decide +kernel
private theorem lchunk_5810_3080_256 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (256+d)) = 56987337934784 := by decide +kernel
private theorem lchunk_5810_3080_512 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (512+d)) = 50688950831040 := by decide +kernel
private theorem lchunk_5810_3080_768 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (768+d)) = 44775575668672 := by decide +kernel
private theorem lchunk_5810_3080_1024 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (1024+d)) = 39242917480384 := by decide +kernel
private theorem lchunk_5810_3080_1280 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (1280+d)) = 34086681298880 := by decide +kernel
private theorem lchunk_5810_3080_1536 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (1536+d)) = 29302572156864 := by decide +kernel
private theorem lchunk_5810_3080_1792 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (1792+d)) = 24886295087040 := by decide +kernel
private theorem lchunk_5810_3080_2048 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (2048+d)) = 20833555122112 := by decide +kernel
private theorem lchunk_5810_3080_2304 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (2304+d)) = 17140057294784 := by decide +kernel
private theorem lchunk_5810_3080_2560 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (2560+d)) = 13801506637760 := by decide +kernel
private theorem lchunk_5810_3080_2816 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 (2816+d)) = 10813608183744 := by decide +kernel
private theorem lchunk_5810_3080_3072 :
    (∑ d∈Finset.range 9,localSlice 5810 3080 (3072+d)) = 311834333656 := by decide +kernel
private theorem lprefix_5810_3080_256 :
    (∑ d∈Finset.range 256,localSlice 5810 3080 d) = 63675031947200 := by
  simpa only [Nat.zero_add] using lchunk_5810_3080_0
private theorem lprefix_5810_3080_512 :
    (∑ d∈Finset.range 512,localSlice 5810 3080 d) = 120662369881984 := by
  exact sum_add (localSlice 5810 3080) 256 256 _ _ lprefix_5810_3080_256 lchunk_5810_3080_256
private theorem lprefix_5810_3080_768 :
    (∑ d∈Finset.range 768,localSlice 5810 3080 d) = 171351320713024 := by
  exact sum_add (localSlice 5810 3080) 512 256 _ _ lprefix_5810_3080_512 lchunk_5810_3080_512
private theorem lprefix_5810_3080_1024 :
    (∑ d∈Finset.range 1024,localSlice 5810 3080 d) = 216126896381696 := by
  exact sum_add (localSlice 5810 3080) 768 256 _ _ lprefix_5810_3080_768 lchunk_5810_3080_768
private theorem lprefix_5810_3080_1280 :
    (∑ d∈Finset.range 1280,localSlice 5810 3080 d) = 255369813862080 := by
  exact sum_add (localSlice 5810 3080) 1024 256 _ _ lprefix_5810_3080_1024 lchunk_5810_3080_1024
private theorem lprefix_5810_3080_1536 :
    (∑ d∈Finset.range 1536,localSlice 5810 3080 d) = 289456495160960 := by
  exact sum_add (localSlice 5810 3080) 1280 256 _ _ lprefix_5810_3080_1280 lchunk_5810_3080_1280
private theorem lprefix_5810_3080_1792 :
    (∑ d∈Finset.range 1792,localSlice 5810 3080 d) = 318759067317824 := by
  exact sum_add (localSlice 5810 3080) 1536 256 _ _ lprefix_5810_3080_1536 lchunk_5810_3080_1536
private theorem lprefix_5810_3080_2048 :
    (∑ d∈Finset.range 2048,localSlice 5810 3080 d) = 343645362404864 := by
  exact sum_add (localSlice 5810 3080) 1792 256 _ _ lprefix_5810_3080_1792 lchunk_5810_3080_1792
private theorem lprefix_5810_3080_2304 :
    (∑ d∈Finset.range 2304,localSlice 5810 3080 d) = 364478917526976 := by
  exact sum_add (localSlice 5810 3080) 2048 256 _ _ lprefix_5810_3080_2048 lchunk_5810_3080_2048
private theorem lprefix_5810_3080_2560 :
    (∑ d∈Finset.range 2560,localSlice 5810 3080 d) = 381618974821760 := by
  exact sum_add (localSlice 5810 3080) 2304 256 _ _ lprefix_5810_3080_2304 lchunk_5810_3080_2304
private theorem lprefix_5810_3080_2816 :
    (∑ d∈Finset.range 2816,localSlice 5810 3080 d) = 395420481459520 := by
  exact sum_add (localSlice 5810 3080) 2560 256 _ _ lprefix_5810_3080_2560 lchunk_5810_3080_2560
private theorem lprefix_5810_3080_3072 :
    (∑ d∈Finset.range 3072,localSlice 5810 3080 d) = 406234089643264 := by
  exact sum_add (localSlice 5810 3080) 2816 256 _ _ lprefix_5810_3080_2816 lchunk_5810_3080_2816
private theorem lprefix_5810_3080_3081 :
    (∑ d∈Finset.range 3081,localSlice 5810 3080 d) = 406545923976920 := by
  exact sum_add (localSlice 5810 3080) 3072 9 _ _ lprefix_5810_3080_3072 lchunk_5810_3080_3072
theorem local_5810_3080 : rankKerD 5810 3080=81306309175 ∧ localMoment 5810 3080=406545923976920 :=
  ⟨rank_5810_3080, lprefix_5810_3080_3081⟩

private theorem rank_6997_3079 : rankKerD 6997 3079=122475284117 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_6997_3079_0 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (0+d)) = 100853549975616 := by decide +kernel
private theorem lchunk_6997_3079_256 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (256+d)) = 91754946431040 := by decide +kernel
private theorem lchunk_6997_3079_512 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (512+d)) = 83105359906880 := by decide +kernel
private theorem lchunk_6997_3079_768 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (768+d)) = 74900495435840 := by decide +kernel
private theorem lchunk_6997_3079_1024 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (1024+d)) = 67136058050624 := by decide +kernel
private theorem lchunk_6997_3079_1280 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (1280+d)) = 59807752783936 := by decide +kernel
private theorem lchunk_6997_3079_1536 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (1536+d)) = 52911284668480 := by decide +kernel
private theorem lchunk_6997_3079_1792 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (1792+d)) = 46442358736960 := by decide +kernel
private theorem lchunk_6997_3079_2048 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (2048+d)) = 40396680022080 := by decide +kernel
private theorem lchunk_6997_3079_2304 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (2304+d)) = 34769953556544 := by decide +kernel
private theorem lchunk_6997_3079_2560 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (2560+d)) = 29557884373056 := by decide +kernel
private theorem lchunk_6997_3079_2816 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 (2816+d)) = 24756177504320 := by decide +kernel
private theorem lchunk_6997_3079_3072 :
    (∑ d∈Finset.range 8,localSlice 6997 3079 (3072+d)) = 657034072202 := by decide +kernel
private theorem lprefix_6997_3079_256 :
    (∑ d∈Finset.range 256,localSlice 6997 3079 d) = 100853549975616 := by
  simpa only [Nat.zero_add] using lchunk_6997_3079_0
private theorem lprefix_6997_3079_512 :
    (∑ d∈Finset.range 512,localSlice 6997 3079 d) = 192608496406656 := by
  exact sum_add (localSlice 6997 3079) 256 256 _ _ lprefix_6997_3079_256 lchunk_6997_3079_256
private theorem lprefix_6997_3079_768 :
    (∑ d∈Finset.range 768,localSlice 6997 3079 d) = 275713856313536 := by
  exact sum_add (localSlice 6997 3079) 512 256 _ _ lprefix_6997_3079_512 lchunk_6997_3079_512
private theorem lprefix_6997_3079_1024 :
    (∑ d∈Finset.range 1024,localSlice 6997 3079 d) = 350614351749376 := by
  exact sum_add (localSlice 6997 3079) 768 256 _ _ lprefix_6997_3079_768 lchunk_6997_3079_768
private theorem lprefix_6997_3079_1280 :
    (∑ d∈Finset.range 1280,localSlice 6997 3079 d) = 417750409800000 := by
  exact sum_add (localSlice 6997 3079) 1024 256 _ _ lprefix_6997_3079_1024 lchunk_6997_3079_1024
private theorem lprefix_6997_3079_1536 :
    (∑ d∈Finset.range 1536,localSlice 6997 3079 d) = 477558162583936 := by
  exact sum_add (localSlice 6997 3079) 1280 256 _ _ lprefix_6997_3079_1280 lchunk_6997_3079_1280
private theorem lprefix_6997_3079_1792 :
    (∑ d∈Finset.range 1792,localSlice 6997 3079 d) = 530469447252416 := by
  exact sum_add (localSlice 6997 3079) 1536 256 _ _ lprefix_6997_3079_1536 lchunk_6997_3079_1536
private theorem lprefix_6997_3079_2048 :
    (∑ d∈Finset.range 2048,localSlice 6997 3079 d) = 576911805989376 := by
  exact sum_add (localSlice 6997 3079) 1792 256 _ _ lprefix_6997_3079_1792 lchunk_6997_3079_1792
private theorem lprefix_6997_3079_2304 :
    (∑ d∈Finset.range 2304,localSlice 6997 3079 d) = 617308486011456 := by
  exact sum_add (localSlice 6997 3079) 2048 256 _ _ lprefix_6997_3079_2048 lchunk_6997_3079_2048
private theorem lprefix_6997_3079_2560 :
    (∑ d∈Finset.range 2560,localSlice 6997 3079 d) = 652078439568000 := by
  exact sum_add (localSlice 6997 3079) 2304 256 _ _ lprefix_6997_3079_2304 lchunk_6997_3079_2304
private theorem lprefix_6997_3079_2816 :
    (∑ d∈Finset.range 2816,localSlice 6997 3079 d) = 681636323941056 := by
  exact sum_add (localSlice 6997 3079) 2560 256 _ _ lprefix_6997_3079_2560 lchunk_6997_3079_2560
private theorem lprefix_6997_3079_3072 :
    (∑ d∈Finset.range 3072,localSlice 6997 3079 d) = 706392501445376 := by
  exact sum_add (localSlice 6997 3079) 2816 256 _ _ lprefix_6997_3079_2816 lchunk_6997_3079_2816
private theorem lprefix_6997_3079_3080 :
    (∑ d∈Finset.range 3080,localSlice 6997 3079 d) = 707049535517578 := by
  exact sum_add (localSlice 6997 3079) 3072 8 _ _ lprefix_6997_3079_3072 lchunk_6997_3079_3072
theorem local_6997_3079 : rankKerD 6997 3079=122475284117 ∧ localMoment 6997 3079=707049535517578 :=
  ⟨rank_6997_3079, lprefix_6997_3079_3080⟩

private theorem rank_6998_3079 : rankKerD 6998 3079=122513643139 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_6998_3079_0 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (0+d)) = 100889756336832 := by decide +kernel
private theorem lchunk_6998_3079_256 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (256+d)) = 91788965200576 := by decide +kernel
private theorem lchunk_6998_3079_512 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (512+d)) = 83137241416384 := by decide +kernel
private theorem lchunk_6998_3079_768 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (768+d)) = 74930290016960 := by decide +kernel
private theorem lchunk_6998_3079_1024 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (1024+d)) = 67163816035008 := by decide +kernel
private theorem lchunk_6998_3079_1280 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (1280+d)) = 59833524503232 := by decide +kernel
private theorem lchunk_6998_3079_1536 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (1536+d)) = 52935120454336 := by decide +kernel
private theorem lchunk_6998_3079_1792 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (1792+d)) = 46464308921024 := by decide +kernel
private theorem lchunk_6998_3079_2048 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (2048+d)) = 40416794936000 := by decide +kernel
private theorem lchunk_6998_3079_2304 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (2304+d)) = 34788283531968 := by decide +kernel
private theorem lchunk_6998_3079_2560 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (2560+d)) = 29574479741632 := by decide +kernel
private theorem lchunk_6998_3079_2816 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 (2816+d)) = 24771088597696 := by decide +kernel
private theorem lchunk_6998_3079_3072 :
    (∑ d∈Finset.range 8,localSlice 6998 3079 (3072+d)) = 657446039544 := by decide +kernel
private theorem lprefix_6998_3079_256 :
    (∑ d∈Finset.range 256,localSlice 6998 3079 d) = 100889756336832 := by
  simpa only [Nat.zero_add] using lchunk_6998_3079_0
private theorem lprefix_6998_3079_512 :
    (∑ d∈Finset.range 512,localSlice 6998 3079 d) = 192678721537408 := by
  exact sum_add (localSlice 6998 3079) 256 256 _ _ lprefix_6998_3079_256 lchunk_6998_3079_256
private theorem lprefix_6998_3079_768 :
    (∑ d∈Finset.range 768,localSlice 6998 3079 d) = 275815962953792 := by
  exact sum_add (localSlice 6998 3079) 512 256 _ _ lprefix_6998_3079_512 lchunk_6998_3079_512
private theorem lprefix_6998_3079_1024 :
    (∑ d∈Finset.range 1024,localSlice 6998 3079 d) = 350746252970752 := by
  exact sum_add (localSlice 6998 3079) 768 256 _ _ lprefix_6998_3079_768 lchunk_6998_3079_768
private theorem lprefix_6998_3079_1280 :
    (∑ d∈Finset.range 1280,localSlice 6998 3079 d) = 417910069005760 := by
  exact sum_add (localSlice 6998 3079) 1024 256 _ _ lprefix_6998_3079_1024 lchunk_6998_3079_1024
private theorem lprefix_6998_3079_1536 :
    (∑ d∈Finset.range 1536,localSlice 6998 3079 d) = 477743593508992 := by
  exact sum_add (localSlice 6998 3079) 1280 256 _ _ lprefix_6998_3079_1280 lchunk_6998_3079_1280
private theorem lprefix_6998_3079_1792 :
    (∑ d∈Finset.range 1792,localSlice 6998 3079 d) = 530678713963328 := by
  exact sum_add (localSlice 6998 3079) 1536 256 _ _ lprefix_6998_3079_1536 lchunk_6998_3079_1536
private theorem lprefix_6998_3079_2048 :
    (∑ d∈Finset.range 2048,localSlice 6998 3079 d) = 577143022884352 := by
  exact sum_add (localSlice 6998 3079) 1792 256 _ _ lprefix_6998_3079_1792 lchunk_6998_3079_1792
private theorem lprefix_6998_3079_2304 :
    (∑ d∈Finset.range 2304,localSlice 6998 3079 d) = 617559817820352 := by
  exact sum_add (localSlice 6998 3079) 2048 256 _ _ lprefix_6998_3079_2048 lchunk_6998_3079_2048
private theorem lprefix_6998_3079_2560 :
    (∑ d∈Finset.range 2560,localSlice 6998 3079 d) = 652348101352320 := by
  exact sum_add (localSlice 6998 3079) 2304 256 _ _ lprefix_6998_3079_2304 lchunk_6998_3079_2304
private theorem lprefix_6998_3079_2816 :
    (∑ d∈Finset.range 2816,localSlice 6998 3079 d) = 681922581093952 := by
  exact sum_add (localSlice 6998 3079) 2560 256 _ _ lprefix_6998_3079_2560 lchunk_6998_3079_2560
private theorem lprefix_6998_3079_3072 :
    (∑ d∈Finset.range 3072,localSlice 6998 3079 d) = 706693669691648 := by
  exact sum_add (localSlice 6998 3079) 2816 256 _ _ lprefix_6998_3079_2816 lchunk_6998_3079_2816
private theorem lprefix_6998_3079_3080 :
    (∑ d∈Finset.range 3080,localSlice 6998 3079 d) = 707351115731192 := by
  exact sum_add (localSlice 6998 3079) 3072 8 _ _ lprefix_6998_3079_3072 lchunk_6998_3079_3072
theorem local_6998_3079 : rankKerD 6998 3079=122513643139 ∧ localMoment 6998 3079=707351115731192 :=
  ⟨rank_6998_3079, lprefix_6998_3079_3080⟩

private theorem rank_7000_3080 : rankKerD 7000 3080=122622568320 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem lchunk_7000_3080_0 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (0+d)) = 100979704564160 := by decide +kernel
private theorem lchunk_7000_3080_256 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (256+d)) = 91873451657664 := by decide +kernel
private theorem lchunk_7000_3080_512 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (512+d)) = 83216400320960 := by decide +kernel
private theorem lchunk_7000_3080_768 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (768+d)) = 75004255586752 := by decide +kernel
private theorem lchunk_7000_3080_1024 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (1024+d)) = 67232722487744 := by decide +kernel
private theorem lchunk_7000_3080_1280 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (1280+d)) = 59897506056640 := by decide +kernel
private theorem lchunk_7000_3080_1536 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (1536+d)) = 52994311326144 := by decide +kernel
private theorem lchunk_7000_3080_1792 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (1792+d)) = 46518843328960 := by decide +kernel
private theorem lchunk_7000_3080_2048 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (2048+d)) = 40466807097792 := by decide +kernel
private theorem lchunk_7000_3080_2304 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (2304+d)) = 34833907665344 := by decide +kernel
private theorem lchunk_7000_3080_2560 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (2560+d)) = 29615850064320 := by decide +kernel
private theorem lchunk_7000_3080_2816 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 (2816+d)) = 24808339327424 := by decide +kernel
private theorem lchunk_7000_3080_3072 :
    (∑ d∈Finset.range 9,localSlice 7000 3080 (3072+d)) = 745988456086 := by decide +kernel
private theorem lprefix_7000_3080_256 :
    (∑ d∈Finset.range 256,localSlice 7000 3080 d) = 100979704564160 := by
  simpa only [Nat.zero_add] using lchunk_7000_3080_0
private theorem lprefix_7000_3080_512 :
    (∑ d∈Finset.range 512,localSlice 7000 3080 d) = 192853156221824 := by
  exact sum_add (localSlice 7000 3080) 256 256 _ _ lprefix_7000_3080_256 lchunk_7000_3080_256
private theorem lprefix_7000_3080_768 :
    (∑ d∈Finset.range 768,localSlice 7000 3080 d) = 276069556542784 := by
  exact sum_add (localSlice 7000 3080) 512 256 _ _ lprefix_7000_3080_512 lchunk_7000_3080_512
private theorem lprefix_7000_3080_1024 :
    (∑ d∈Finset.range 1024,localSlice 7000 3080 d) = 351073812129536 := by
  exact sum_add (localSlice 7000 3080) 768 256 _ _ lprefix_7000_3080_768 lchunk_7000_3080_768
private theorem lprefix_7000_3080_1280 :
    (∑ d∈Finset.range 1280,localSlice 7000 3080 d) = 418306534617280 := by
  exact sum_add (localSlice 7000 3080) 1024 256 _ _ lprefix_7000_3080_1024 lchunk_7000_3080_1024
private theorem lprefix_7000_3080_1536 :
    (∑ d∈Finset.range 1536,localSlice 7000 3080 d) = 478204040673920 := by
  exact sum_add (localSlice 7000 3080) 1280 256 _ _ lprefix_7000_3080_1280 lchunk_7000_3080_1280
private theorem lprefix_7000_3080_1792 :
    (∑ d∈Finset.range 1792,localSlice 7000 3080 d) = 531198352000064 := by
  exact sum_add (localSlice 7000 3080) 1536 256 _ _ lprefix_7000_3080_1536 lchunk_7000_3080_1536
private theorem lprefix_7000_3080_2048 :
    (∑ d∈Finset.range 2048,localSlice 7000 3080 d) = 577717195329024 := by
  exact sum_add (localSlice 7000 3080) 1792 256 _ _ lprefix_7000_3080_1792 lchunk_7000_3080_1792
private theorem lprefix_7000_3080_2304 :
    (∑ d∈Finset.range 2304,localSlice 7000 3080 d) = 618184002426816 := by
  exact sum_add (localSlice 7000 3080) 2048 256 _ _ lprefix_7000_3080_2048 lchunk_7000_3080_2048
private theorem lprefix_7000_3080_2560 :
    (∑ d∈Finset.range 2560,localSlice 7000 3080 d) = 653017910092160 := by
  exact sum_add (localSlice 7000 3080) 2304 256 _ _ lprefix_7000_3080_2304 lchunk_7000_3080_2304
private theorem lprefix_7000_3080_2816 :
    (∑ d∈Finset.range 2816,localSlice 7000 3080 d) = 682633760156480 := by
  exact sum_add (localSlice 7000 3080) 2560 256 _ _ lprefix_7000_3080_2560 lchunk_7000_3080_2560
private theorem lprefix_7000_3080_3072 :
    (∑ d∈Finset.range 3072,localSlice 7000 3080 d) = 707442099483904 := by
  exact sum_add (localSlice 7000 3080) 2816 256 _ _ lprefix_7000_3080_2816 lchunk_7000_3080_2816
private theorem lprefix_7000_3080_3081 :
    (∑ d∈Finset.range 3081,localSlice 7000 3080 d) = 708188087939990 := by
  exact sum_add (localSlice 7000 3080) 3072 9 _ _ lprefix_7000_3080_3072 lchunk_7000_3080_3072
theorem local_7000_3080 : rankKerD 7000 3080=122622568320 ∧ localMoment 7000 3080=708188087939990 :=
  ⟨rank_7000_3080, lprefix_7000_3080_3081⟩

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
