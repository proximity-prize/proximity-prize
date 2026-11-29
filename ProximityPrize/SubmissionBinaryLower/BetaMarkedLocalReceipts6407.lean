import ProximityPrize.SubmissionBinaryLower.LocalMoments
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
open B6402LocalMoments B6401ContactKerD
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 5000

private def localSlice (m s q : ℕ) :=
  let n:=m-q
  basic q n + (if q+1≤s then basic (q+1) n else 0) +
      (if q+2≤s then high q n (s-q+1-2) else 0)

private theorem sum_add (f : ℕ→ℕ) (a b av bv : ℕ)
    (left : (∑ j∈Finset.range a,f j)=av)
    (right : (∑ j∈Finset.range b,f (a+j))=bv) :
    (∑ j∈Finset.range (a+b),f j)=av+bv := by
  rw [Finset.sum_range_add,left,right]

theorem rank_6823_4953 : rankKerD 6823 4953 = 167178522473 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6823_4953_0 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (0+d)) = 129091540927424 := by decide +kernel

private theorem chunk_6823_4953_256 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (256+d)) = 118263257727936 := by decide +kernel

private theorem chunk_6823_4953_512 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (512+d)) = 107938114847680 := by decide +kernel

private theorem chunk_6823_4953_768 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (768+d)) = 98111817319360 := by decide +kernel

private theorem chunk_6823_4953_1024 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (1024+d)) = 88780070175680 := by decide +kernel

private theorem chunk_6823_4953_1280 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (1280+d)) = 79938578449344 := by decide +kernel

private theorem chunk_6823_4953_1536 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (1536+d)) = 71583047173056 := by decide +kernel

private theorem chunk_6823_4953_1792 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (1792+d)) = 63709181379520 := by decide +kernel

private theorem chunk_6823_4953_2048 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (2048+d)) = 56312686101440 := by decide +kernel

private theorem chunk_6823_4953_2304 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (2304+d)) = 49389266371520 := by decide +kernel

private theorem chunk_6823_4953_2560 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (2560+d)) = 42934627222464 := by decide +kernel

private theorem chunk_6823_4953_2816 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (2816+d)) = 36944473686976 := by decide +kernel

private theorem chunk_6823_4953_3072 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (3072+d)) = 31414510797760 := by decide +kernel

private theorem chunk_6823_4953_3328 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (3328+d)) = 26340443587520 := by decide +kernel

private theorem chunk_6823_4953_3584 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (3584+d)) = 21717977088960 := by decide +kernel

private theorem chunk_6823_4953_3840 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (3840+d)) = 17542816334784 := by decide +kernel

private theorem chunk_6823_4953_4096 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (4096+d)) = 13810666357696 := by decide +kernel

private theorem chunk_6823_4953_4352 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (4352+d)) = 10517232190400 := by decide +kernel

private theorem chunk_6823_4953_4608 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 (4608+d)) = 7658218865600 := by decide +kernel

private theorem chunk_6823_4953_4864 :
    (∑ d∈Finset.range 90,localSlice 6823 4953 (4864+d)) = 2082497580905 := by decide +kernel

private theorem prefix_6823_4953_256 :
    (∑ d∈Finset.range 256,localSlice 6823 4953 d)=129091540927424 := by

  simpa only [zero_add] using chunk_6823_4953_0

private theorem prefix_6823_4953_512 :
    (∑ d∈Finset.range 512,localSlice 6823 4953 d)=247354798655360 := by

  exact sum_add (localSlice 6823 4953) 256 256 _ _ prefix_6823_4953_256 chunk_6823_4953_256

private theorem prefix_6823_4953_768 :
    (∑ d∈Finset.range 768,localSlice 6823 4953 d)=355292913503040 := by

  exact sum_add (localSlice 6823 4953) 512 256 _ _ prefix_6823_4953_512 chunk_6823_4953_512

private theorem prefix_6823_4953_1024 :
    (∑ d∈Finset.range 1024,localSlice 6823 4953 d)=453404730822400 := by

  exact sum_add (localSlice 6823 4953) 768 256 _ _ prefix_6823_4953_768 chunk_6823_4953_768

private theorem prefix_6823_4953_1280 :
    (∑ d∈Finset.range 1280,localSlice 6823 4953 d)=542184800998080 := by

  exact sum_add (localSlice 6823 4953) 1024 256 _ _ prefix_6823_4953_1024 chunk_6823_4953_1024

private theorem prefix_6823_4953_1536 :
    (∑ d∈Finset.range 1536,localSlice 6823 4953 d)=622123379447424 := by

  exact sum_add (localSlice 6823 4953) 1280 256 _ _ prefix_6823_4953_1280 chunk_6823_4953_1280

private theorem prefix_6823_4953_1792 :
    (∑ d∈Finset.range 1792,localSlice 6823 4953 d)=693706426620480 := by

  exact sum_add (localSlice 6823 4953) 1536 256 _ _ prefix_6823_4953_1536 chunk_6823_4953_1536

private theorem prefix_6823_4953_2048 :
    (∑ d∈Finset.range 2048,localSlice 6823 4953 d)=757415608000000 := by

  exact sum_add (localSlice 6823 4953) 1792 256 _ _ prefix_6823_4953_1792 chunk_6823_4953_1792

private theorem prefix_6823_4953_2304 :
    (∑ d∈Finset.range 2304,localSlice 6823 4953 d)=813728294101440 := by

  exact sum_add (localSlice 6823 4953) 2048 256 _ _ prefix_6823_4953_2048 chunk_6823_4953_2048

private theorem prefix_6823_4953_2560 :
    (∑ d∈Finset.range 2560,localSlice 6823 4953 d)=863117560472960 := by

  exact sum_add (localSlice 6823 4953) 2304 256 _ _ prefix_6823_4953_2304 chunk_6823_4953_2304

private theorem prefix_6823_4953_2816 :
    (∑ d∈Finset.range 2816,localSlice 6823 4953 d)=906052187695424 := by

  exact sum_add (localSlice 6823 4953) 2560 256 _ _ prefix_6823_4953_2560 chunk_6823_4953_2560

private theorem prefix_6823_4953_3072 :
    (∑ d∈Finset.range 3072,localSlice 6823 4953 d)=942996661382400 := by

  exact sum_add (localSlice 6823 4953) 2816 256 _ _ prefix_6823_4953_2816 chunk_6823_4953_2816

private theorem prefix_6823_4953_3328 :
    (∑ d∈Finset.range 3328,localSlice 6823 4953 d)=974411172180160 := by

  exact sum_add (localSlice 6823 4953) 3072 256 _ _ prefix_6823_4953_3072 chunk_6823_4953_3072

private theorem prefix_6823_4953_3584 :
    (∑ d∈Finset.range 3584,localSlice 6823 4953 d)=1000751615767680 := by

  exact sum_add (localSlice 6823 4953) 3328 256 _ _ prefix_6823_4953_3328 chunk_6823_4953_3328

private theorem prefix_6823_4953_3840 :
    (∑ d∈Finset.range 3840,localSlice 6823 4953 d)=1022469592856640 := by

  exact sum_add (localSlice 6823 4953) 3584 256 _ _ prefix_6823_4953_3584 chunk_6823_4953_3584

private theorem prefix_6823_4953_4096 :
    (∑ d∈Finset.range 4096,localSlice 6823 4953 d)=1040012409191424 := by

  exact sum_add (localSlice 6823 4953) 3840 256 _ _ prefix_6823_4953_3840 chunk_6823_4953_3840

private theorem prefix_6823_4953_4352 :
    (∑ d∈Finset.range 4352,localSlice 6823 4953 d)=1053823075549120 := by

  exact sum_add (localSlice 6823 4953) 4096 256 _ _ prefix_6823_4953_4096 chunk_6823_4953_4096

private theorem prefix_6823_4953_4608 :
    (∑ d∈Finset.range 4608,localSlice 6823 4953 d)=1064340307739520 := by

  exact sum_add (localSlice 6823 4953) 4352 256 _ _ prefix_6823_4953_4352 chunk_6823_4953_4352

private theorem prefix_6823_4953_4864 :
    (∑ d∈Finset.range 4864,localSlice 6823 4953 d)=1071998526605120 := by

  exact sum_add (localSlice 6823 4953) 4608 256 _ _ prefix_6823_4953_4608 chunk_6823_4953_4608

private theorem prefix_6823_4953_4954 :
    (∑ d∈Finset.range 4954,localSlice 6823 4953 d)=1074081024186025 := by

  exact sum_add (localSlice 6823 4953) 4864 90 _ _ prefix_6823_4953_4864 chunk_6823_4953_4864

theorem moment_6823_4953 : localMoment 6823 4953=1074081024186025 :=
  prefix_6823_4953_4954

theorem rank_6915_4953 : rankKerD 6915 4953 = 172310977579 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6915_4953_0 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (0+d)) = 133093858714560 := by decide +kernel

private theorem chunk_6915_4953_256 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (256+d)) = 122044818285504 := by decide +kernel

private theorem chunk_6915_4953_512 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (512+d)) = 111503548687296 := by decide +kernel

private theorem chunk_6915_4953_768 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (768+d)) = 101465754952640 := by decide +kernel

private theorem chunk_6915_4953_1024 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (1024+d)) = 91927142114240 := by decide +kernel

private theorem chunk_6915_4953_1280 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (1280+d)) = 82883415204800 := by decide +kernel

private theorem chunk_6915_4953_1536 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (1536+d)) = 74330279257024 := by decide +kernel

private theorem chunk_6915_4953_1792 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (1792+d)) = 66263439303616 := by decide +kernel

private theorem chunk_6915_4953_2048 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (2048+d)) = 58678600377280 := by decide +kernel

private theorem chunk_6915_4953_2304 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (2304+d)) = 51571467510720 := by decide +kernel

private theorem chunk_6915_4953_2560 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (2560+d)) = 44937745736640 := by decide +kernel

private theorem chunk_6915_4953_2816 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (2816+d)) = 38773140087744 := by decide +kernel

private theorem chunk_6915_4953_3072 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (3072+d)) = 33073355596736 := by decide +kernel

private theorem chunk_6915_4953_3328 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (3328+d)) = 27834097296320 := by decide +kernel

private theorem chunk_6915_4953_3584 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (3584+d)) = 23051070219200 := by decide +kernel

private theorem chunk_6915_4953_3840 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (3840+d)) = 18719979398080 := by decide +kernel

private theorem chunk_6915_4953_4096 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (4096+d)) = 14836529865664 := by decide +kernel

private theorem chunk_6915_4953_4352 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (4352+d)) = 11396426654656 := by decide +kernel

private theorem chunk_6915_4953_4608 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 (4608+d)) = 8395374797760 := by decide +kernel

private theorem chunk_6915_4953_4864 :
    (∑ d∈Finset.range 90,localSlice 6915 4953 (4864+d)) = 2307560397501 := by decide +kernel

private theorem prefix_6915_4953_256 :
    (∑ d∈Finset.range 256,localSlice 6915 4953 d)=133093858714560 := by

  simpa only [zero_add] using chunk_6915_4953_0

private theorem prefix_6915_4953_512 :
    (∑ d∈Finset.range 512,localSlice 6915 4953 d)=255138677000064 := by

  exact sum_add (localSlice 6915 4953) 256 256 _ _ prefix_6915_4953_256 chunk_6915_4953_256

private theorem prefix_6915_4953_768 :
    (∑ d∈Finset.range 768,localSlice 6915 4953 d)=366642225687360 := by

  exact sum_add (localSlice 6915 4953) 512 256 _ _ prefix_6915_4953_512 chunk_6915_4953_512

private theorem prefix_6915_4953_1024 :
    (∑ d∈Finset.range 1024,localSlice 6915 4953 d)=468107980640000 := by

  exact sum_add (localSlice 6915 4953) 768 256 _ _ prefix_6915_4953_768 chunk_6915_4953_768

private theorem prefix_6915_4953_1280 :
    (∑ d∈Finset.range 1280,localSlice 6915 4953 d)=560035122754240 := by

  exact sum_add (localSlice 6915 4953) 1024 256 _ _ prefix_6915_4953_1024 chunk_6915_4953_1024

private theorem prefix_6915_4953_1536 :
    (∑ d∈Finset.range 1536,localSlice 6915 4953 d)=642918537959040 := by

  exact sum_add (localSlice 6915 4953) 1280 256 _ _ prefix_6915_4953_1280 chunk_6915_4953_1280

private theorem prefix_6915_4953_1792 :
    (∑ d∈Finset.range 1792,localSlice 6915 4953 d)=717248817216064 := by

  exact sum_add (localSlice 6915 4953) 1536 256 _ _ prefix_6915_4953_1536 chunk_6915_4953_1536

private theorem prefix_6915_4953_2048 :
    (∑ d∈Finset.range 2048,localSlice 6915 4953 d)=783512256519680 := by

  exact sum_add (localSlice 6915 4953) 1792 256 _ _ prefix_6915_4953_1792 chunk_6915_4953_1792

private theorem prefix_6915_4953_2304 :
    (∑ d∈Finset.range 2304,localSlice 6915 4953 d)=842190856896960 := by

  exact sum_add (localSlice 6915 4953) 2048 256 _ _ prefix_6915_4953_2048 chunk_6915_4953_2048

private theorem prefix_6915_4953_2560 :
    (∑ d∈Finset.range 2560,localSlice 6915 4953 d)=893762324407680 := by

  exact sum_add (localSlice 6915 4953) 2304 256 _ _ prefix_6915_4953_2304 chunk_6915_4953_2304

private theorem prefix_6915_4953_2816 :
    (∑ d∈Finset.range 2816,localSlice 6915 4953 d)=938700070144320 := by

  exact sum_add (localSlice 6915 4953) 2560 256 _ _ prefix_6915_4953_2560 chunk_6915_4953_2560

private theorem prefix_6915_4953_3072 :
    (∑ d∈Finset.range 3072,localSlice 6915 4953 d)=977473210232064 := by

  exact sum_add (localSlice 6915 4953) 2816 256 _ _ prefix_6915_4953_2816 chunk_6915_4953_2816

private theorem prefix_6915_4953_3328 :
    (∑ d∈Finset.range 3328,localSlice 6915 4953 d)=1010546565828800 := by

  exact sum_add (localSlice 6915 4953) 3072 256 _ _ prefix_6915_4953_3072 chunk_6915_4953_3072

private theorem prefix_6915_4953_3584 :
    (∑ d∈Finset.range 3584,localSlice 6915 4953 d)=1038380663125120 := by

  exact sum_add (localSlice 6915 4953) 3328 256 _ _ prefix_6915_4953_3328 chunk_6915_4953_3328

private theorem prefix_6915_4953_3840 :
    (∑ d∈Finset.range 3840,localSlice 6915 4953 d)=1061431733344320 := by

  exact sum_add (localSlice 6915 4953) 3584 256 _ _ prefix_6915_4953_3584 chunk_6915_4953_3584

private theorem prefix_6915_4953_4096 :
    (∑ d∈Finset.range 4096,localSlice 6915 4953 d)=1080151712742400 := by

  exact sum_add (localSlice 6915 4953) 3840 256 _ _ prefix_6915_4953_3840 chunk_6915_4953_3840

private theorem prefix_6915_4953_4352 :
    (∑ d∈Finset.range 4352,localSlice 6915 4953 d)=1094988242608064 := by

  exact sum_add (localSlice 6915 4953) 4096 256 _ _ prefix_6915_4953_4096 chunk_6915_4953_4096

private theorem prefix_6915_4953_4608 :
    (∑ d∈Finset.range 4608,localSlice 6915 4953 d)=1106384669262720 := by

  exact sum_add (localSlice 6915 4953) 4352 256 _ _ prefix_6915_4953_4352 chunk_6915_4953_4352

private theorem prefix_6915_4953_4864 :
    (∑ d∈Finset.range 4864,localSlice 6915 4953 d)=1114780044060480 := by

  exact sum_add (localSlice 6915 4953) 4608 256 _ _ prefix_6915_4953_4608 chunk_6915_4953_4608

private theorem prefix_6915_4953_4954 :
    (∑ d∈Finset.range 4954,localSlice 6915 4953 d)=1117087604457981 := by

  exact sum_add (localSlice 6915 4953) 4864 90 _ _ prefix_6915_4953_4864 chunk_6915_4953_4864

theorem moment_6915_4953 : localMoment 6915 4953=1117087604457981 :=
  prefix_6915_4953_4954

theorem rank_8500_4953 : rankKerD 8500 4953 = 273900878954 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_8500_4953_0 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (0+d)) = 215331331433280 := by decide +kernel

private theorem chunk_8500_4953_256 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (256+d)) = 200130632590144 := by decide +kernel

private theorem chunk_8500_4953_512 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (512+d)) = 185517480239936 := by decide +kernel

private theorem chunk_8500_4953_768 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (768+d)) = 171487579415360 := by decide +kernel

private theorem chunk_8500_4953_1024 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (1024+d)) = 158036635149120 := by decide +kernel

private theorem chunk_8500_4953_1280 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (1280+d)) = 145160352473920 := by decide +kernel

private theorem chunk_8500_4953_1536 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (1536+d)) = 132854436422464 := by decide +kernel

private theorem chunk_8500_4953_1792 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (1792+d)) = 121114592027456 := by decide +kernel

private theorem chunk_8500_4953_2048 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (2048+d)) = 109936524321600 := by decide +kernel

private theorem chunk_8500_4953_2304 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (2304+d)) = 99315938337600 := by decide +kernel

private theorem chunk_8500_4953_2560 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (2560+d)) = 89248539108160 := by decide +kernel

private theorem chunk_8500_4953_2816 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (2816+d)) = 79730031665984 := by decide +kernel

private theorem chunk_8500_4953_3072 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (3072+d)) = 70756121043776 := by decide +kernel

private theorem chunk_8500_4953_3328 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (3328+d)) = 62322512274240 := by decide +kernel

private theorem chunk_8500_4953_3584 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (3584+d)) = 54424910390080 := by decide +kernel

private theorem chunk_8500_4953_3840 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (3840+d)) = 47059020424000 := by decide +kernel

private theorem chunk_8500_4953_4096 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (4096+d)) = 40220547408704 := by decide +kernel

private theorem chunk_8500_4953_4352 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (4352+d)) = 33905196376896 := by decide +kernel

private theorem chunk_8500_4953_4608 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 (4608+d)) = 28108672361280 := by decide +kernel

private theorem chunk_8500_4953_4864 :
    (∑ d∈Finset.range 90,localSlice 8500 4953 (4864+d)) = 8554752981126 := by decide +kernel

private theorem prefix_8500_4953_256 :
    (∑ d∈Finset.range 256,localSlice 8500 4953 d)=215331331433280 := by

  simpa only [zero_add] using chunk_8500_4953_0

private theorem prefix_8500_4953_512 :
    (∑ d∈Finset.range 512,localSlice 8500 4953 d)=415461964023424 := by

  exact sum_add (localSlice 8500 4953) 256 256 _ _ prefix_8500_4953_256 chunk_8500_4953_256

private theorem prefix_8500_4953_768 :
    (∑ d∈Finset.range 768,localSlice 8500 4953 d)=600979444263360 := by

  exact sum_add (localSlice 8500 4953) 512 256 _ _ prefix_8500_4953_512 chunk_8500_4953_512

private theorem prefix_8500_4953_1024 :
    (∑ d∈Finset.range 1024,localSlice 8500 4953 d)=772467023678720 := by

  exact sum_add (localSlice 8500 4953) 768 256 _ _ prefix_8500_4953_768 chunk_8500_4953_768

private theorem prefix_8500_4953_1280 :
    (∑ d∈Finset.range 1280,localSlice 8500 4953 d)=930503658827840 := by

  exact sum_add (localSlice 8500 4953) 1024 256 _ _ prefix_8500_4953_1024 chunk_8500_4953_1024

private theorem prefix_8500_4953_1536 :
    (∑ d∈Finset.range 1536,localSlice 8500 4953 d)=1075664011301760 := by

  exact sum_add (localSlice 8500 4953) 1280 256 _ _ prefix_8500_4953_1280 chunk_8500_4953_1280

private theorem prefix_8500_4953_1792 :
    (∑ d∈Finset.range 1792,localSlice 8500 4953 d)=1208518447724224 := by

  exact sum_add (localSlice 8500 4953) 1536 256 _ _ prefix_8500_4953_1536 chunk_8500_4953_1536

private theorem prefix_8500_4953_2048 :
    (∑ d∈Finset.range 2048,localSlice 8500 4953 d)=1329633039751680 := by

  exact sum_add (localSlice 8500 4953) 1792 256 _ _ prefix_8500_4953_1792 chunk_8500_4953_1792

private theorem prefix_8500_4953_2304 :
    (∑ d∈Finset.range 2304,localSlice 8500 4953 d)=1439569564073280 := by

  exact sum_add (localSlice 8500 4953) 2048 256 _ _ prefix_8500_4953_2048 chunk_8500_4953_2048

private theorem prefix_8500_4953_2560 :
    (∑ d∈Finset.range 2560,localSlice 8500 4953 d)=1538885502410880 := by

  exact sum_add (localSlice 8500 4953) 2304 256 _ _ prefix_8500_4953_2304 chunk_8500_4953_2304

private theorem prefix_8500_4953_2816 :
    (∑ d∈Finset.range 2816,localSlice 8500 4953 d)=1628134041519040 := by

  exact sum_add (localSlice 8500 4953) 2560 256 _ _ prefix_8500_4953_2560 chunk_8500_4953_2560

private theorem prefix_8500_4953_3072 :
    (∑ d∈Finset.range 3072,localSlice 8500 4953 d)=1707864073185024 := by

  exact sum_add (localSlice 8500 4953) 2816 256 _ _ prefix_8500_4953_2816 chunk_8500_4953_2816

private theorem prefix_8500_4953_3328 :
    (∑ d∈Finset.range 3328,localSlice 8500 4953 d)=1778620194228800 := by

  exact sum_add (localSlice 8500 4953) 3072 256 _ _ prefix_8500_4953_3072 chunk_8500_4953_3072

private theorem prefix_8500_4953_3584 :
    (∑ d∈Finset.range 3584,localSlice 8500 4953 d)=1840942706503040 := by

  exact sum_add (localSlice 8500 4953) 3328 256 _ _ prefix_8500_4953_3328 chunk_8500_4953_3328

private theorem prefix_8500_4953_3840 :
    (∑ d∈Finset.range 3840,localSlice 8500 4953 d)=1895367616893120 := by

  exact sum_add (localSlice 8500 4953) 3584 256 _ _ prefix_8500_4953_3584 chunk_8500_4953_3584

private theorem prefix_8500_4953_4096 :
    (∑ d∈Finset.range 4096,localSlice 8500 4953 d)=1942426637317120 := by

  exact sum_add (localSlice 8500 4953) 3840 256 _ _ prefix_8500_4953_3840 chunk_8500_4953_3840

private theorem prefix_8500_4953_4352 :
    (∑ d∈Finset.range 4352,localSlice 8500 4953 d)=1982647184725824 := by

  exact sum_add (localSlice 8500 4953) 4096 256 _ _ prefix_8500_4953_4096 chunk_8500_4953_4096

private theorem prefix_8500_4953_4608 :
    (∑ d∈Finset.range 4608,localSlice 8500 4953 d)=2016552381102720 := by

  exact sum_add (localSlice 8500 4953) 4352 256 _ _ prefix_8500_4953_4352 chunk_8500_4953_4352

private theorem prefix_8500_4953_4864 :
    (∑ d∈Finset.range 4864,localSlice 8500 4953 d)=2044661053464000 := by

  exact sum_add (localSlice 8500 4953) 4608 256 _ _ prefix_8500_4953_4608 chunk_8500_4953_4608

private theorem prefix_8500_4953_4954 :
    (∑ d∈Finset.range 4954,localSlice 8500 4953 d)=2053215806445126 := by

  exact sum_add (localSlice 8500 4953) 4864 90 _ _ prefix_8500_4953_4864 chunk_8500_4953_4864

theorem moment_8500_4953 : localMoment 8500 4953=2053215806445126 :=
  prefix_8500_4953_4954

theorem rank_6823_4952 : rankKerD 6823 4952 = 167153493012 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6823_4952_0 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (0+d)) = 129071575155264 := by decide +kernel

private theorem chunk_6823_4952_256 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (256+d)) = 118244477305408 := by decide +kernel

private theorem chunk_6823_4952_512 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (512+d)) = 107920486220352 := by decide +kernel

private theorem chunk_6823_4952_768 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (768+d)) = 98095306932800 := by decide +kernel

private theorem chunk_6823_4952_1024 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (1024+d)) = 88764644475456 := by decide +kernel

private theorem chunk_6823_4952_1280 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (1280+d)) = 79924203881024 := by decide +kernel

private theorem chunk_6823_4952_1536 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (1536+d)) = 71569690182208 := by decide +kernel

private theorem chunk_6823_4952_1792 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (1792+d)) = 63696808411712 := by decide +kernel

private theorem chunk_6823_4952_2048 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (2048+d)) = 56301263602240 := by decide +kernel

private theorem chunk_6823_4952_2304 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (2304+d)) = 49378760786496 := by decide +kernel

private theorem chunk_6823_4952_2560 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (2560+d)) = 42925004997184 := by decide +kernel

private theorem chunk_6823_4952_2816 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (2816+d)) = 36935701267008 := by decide +kernel

private theorem chunk_6823_4952_3072 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (3072+d)) = 31406554628672 := by decide +kernel

private theorem chunk_6823_4952_3328 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (3328+d)) = 26333270114880 := by decide +kernel

private theorem chunk_6823_4952_3584 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (3584+d)) = 21711552758336 := by decide +kernel

private theorem chunk_6823_4952_3840 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (3840+d)) = 17537107591744 := by decide +kernel

private theorem chunk_6823_4952_4096 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (4096+d)) = 13805639647808 := by decide +kernel

private theorem chunk_6823_4952_4352 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (4352+d)) = 10512853959232 := by decide +kernel

private theorem chunk_6823_4952_4608 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 (4608+d)) = 7654455558720 := by decide +kernel

private theorem chunk_6823_4952_4864 :
    (∑ d∈Finset.range 89,localSlice 6823 4952 (4864+d)) = 2059638269790 := by decide +kernel

private theorem prefix_6823_4952_256 :
    (∑ d∈Finset.range 256,localSlice 6823 4952 d)=129071575155264 := by

  simpa only [zero_add] using chunk_6823_4952_0

private theorem prefix_6823_4952_512 :
    (∑ d∈Finset.range 512,localSlice 6823 4952 d)=247316052460672 := by

  exact sum_add (localSlice 6823 4952) 256 256 _ _ prefix_6823_4952_256 chunk_6823_4952_256

private theorem prefix_6823_4952_768 :
    (∑ d∈Finset.range 768,localSlice 6823 4952 d)=355236538681024 := by

  exact sum_add (localSlice 6823 4952) 512 256 _ _ prefix_6823_4952_512 chunk_6823_4952_512

private theorem prefix_6823_4952_1024 :
    (∑ d∈Finset.range 1024,localSlice 6823 4952 d)=453331845613824 := by

  exact sum_add (localSlice 6823 4952) 768 256 _ _ prefix_6823_4952_768 chunk_6823_4952_768

private theorem prefix_6823_4952_1280 :
    (∑ d∈Finset.range 1280,localSlice 6823 4952 d)=542096490089280 := by

  exact sum_add (localSlice 6823 4952) 1024 256 _ _ prefix_6823_4952_1024 chunk_6823_4952_1024

private theorem prefix_6823_4952_1536 :
    (∑ d∈Finset.range 1536,localSlice 6823 4952 d)=622020693970304 := by

  exact sum_add (localSlice 6823 4952) 1280 256 _ _ prefix_6823_4952_1280 chunk_6823_4952_1280

private theorem prefix_6823_4952_1792 :
    (∑ d∈Finset.range 1792,localSlice 6823 4952 d)=693590384152512 := by

  exact sum_add (localSlice 6823 4952) 1536 256 _ _ prefix_6823_4952_1536 chunk_6823_4952_1536

private theorem prefix_6823_4952_2048 :
    (∑ d∈Finset.range 2048,localSlice 6823 4952 d)=757287192564224 := by

  exact sum_add (localSlice 6823 4952) 1792 256 _ _ prefix_6823_4952_1792 chunk_6823_4952_1792

private theorem prefix_6823_4952_2304 :
    (∑ d∈Finset.range 2304,localSlice 6823 4952 d)=813588456166464 := by

  exact sum_add (localSlice 6823 4952) 2048 256 _ _ prefix_6823_4952_2048 chunk_6823_4952_2048

private theorem prefix_6823_4952_2560 :
    (∑ d∈Finset.range 2560,localSlice 6823 4952 d)=862967216952960 := by

  exact sum_add (localSlice 6823 4952) 2304 256 _ _ prefix_6823_4952_2304 chunk_6823_4952_2304

private theorem prefix_6823_4952_2816 :
    (∑ d∈Finset.range 2816,localSlice 6823 4952 d)=905892221950144 := by

  exact sum_add (localSlice 6823 4952) 2560 256 _ _ prefix_6823_4952_2560 chunk_6823_4952_2560

private theorem prefix_6823_4952_3072 :
    (∑ d∈Finset.range 3072,localSlice 6823 4952 d)=942827923217152 := by

  exact sum_add (localSlice 6823 4952) 2816 256 _ _ prefix_6823_4952_2816 chunk_6823_4952_2816

private theorem prefix_6823_4952_3328 :
    (∑ d∈Finset.range 3328,localSlice 6823 4952 d)=974234477845824 := by

  exact sum_add (localSlice 6823 4952) 3072 256 _ _ prefix_6823_4952_3072 chunk_6823_4952_3072

private theorem prefix_6823_4952_3584 :
    (∑ d∈Finset.range 3584,localSlice 6823 4952 d)=1000567747960704 := by

  exact sum_add (localSlice 6823 4952) 3328 256 _ _ prefix_6823_4952_3328 chunk_6823_4952_3328

private theorem prefix_6823_4952_3840 :
    (∑ d∈Finset.range 3840,localSlice 6823 4952 d)=1022279300719040 := by

  exact sum_add (localSlice 6823 4952) 3584 256 _ _ prefix_6823_4952_3584 chunk_6823_4952_3584

private theorem prefix_6823_4952_4096 :
    (∑ d∈Finset.range 4096,localSlice 6823 4952 d)=1039816408310784 := by

  exact sum_add (localSlice 6823 4952) 3840 256 _ _ prefix_6823_4952_3840 chunk_6823_4952_3840

private theorem prefix_6823_4952_4352 :
    (∑ d∈Finset.range 4352,localSlice 6823 4952 d)=1053622047958592 := by

  exact sum_add (localSlice 6823 4952) 4096 256 _ _ prefix_6823_4952_4096 chunk_6823_4952_4096

private theorem prefix_6823_4952_4608 :
    (∑ d∈Finset.range 4608,localSlice 6823 4952 d)=1064134901917824 := by

  exact sum_add (localSlice 6823 4952) 4352 256 _ _ prefix_6823_4952_4352 chunk_6823_4952_4352

private theorem prefix_6823_4952_4864 :
    (∑ d∈Finset.range 4864,localSlice 6823 4952 d)=1071789357476544 := by

  exact sum_add (localSlice 6823 4952) 4608 256 _ _ prefix_6823_4952_4608 chunk_6823_4952_4608

private theorem prefix_6823_4952_4953 :
    (∑ d∈Finset.range 4953,localSlice 6823 4952 d)=1073848995746334 := by

  exact sum_add (localSlice 6823 4952) 4864 89 _ _ prefix_6823_4952_4864 chunk_6823_4952_4864

theorem moment_6823_4952 : localMoment 6823 4952=1073848995746334 :=
  prefix_6823_4952_4953

theorem rank_6822_4952 : rankKerD 6822 4952 = 167098174825 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6822_4952_0 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (0+d)) = 129028514563008 := by decide +kernel

private theorem chunk_6822_4952_256 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (256+d)) = 118203803927488 := by decide +kernel

private theorem chunk_6822_4952_512 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (512+d)) = 107882149725120 := by decide +kernel

private theorem chunk_6822_4952_768 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (768+d)) = 98059256988608 := by decide +kernel

private theorem chunk_6822_4952_1024 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (1024+d)) = 88730830750656 := by decide +kernel

private theorem chunk_6822_4952_1280 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (1280+d)) = 79892576043968 := by decide +kernel

private theorem chunk_6822_4952_1536 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (1536+d)) = 71540197901248 := by decide +kernel

private theorem chunk_6822_4952_1792 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (1792+d)) = 63669401355200 := by decide +kernel

private theorem chunk_6822_4952_2048 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (2048+d)) = 56275891438528 := by decide +kernel

private theorem chunk_6822_4952_2304 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (2304+d)) = 49355373183936 := by decide +kernel

private theorem chunk_6822_4952_2560 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (2560+d)) = 42903551624128 := by decide +kernel

private theorem chunk_6822_4952_2816 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (2816+d)) = 36916131791808 := by decide +kernel

private theorem chunk_6822_4952_3072 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (3072+d)) = 31388818719680 := by decide +kernel

private theorem chunk_6822_4952_3328 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (3328+d)) = 26317317440448 := by decide +kernel

private theorem chunk_6822_4952_3584 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (3584+d)) = 21697332986816 := by decide +kernel

private theorem chunk_6822_4952_3840 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (3840+d)) = 17524570391488 := by decide +kernel

private theorem chunk_6822_4952_4096 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (4096+d)) = 13794734687168 := by decide +kernel

private theorem chunk_6822_4952_4352 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (4352+d)) = 10503530906560 := by decide +kernel

private theorem chunk_6822_4952_4608 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 (4608+d)) = 7646664082368 := by decide +kernel

private theorem chunk_6822_4952_4864 :
    (∑ d∈Finset.range 89,localSlice 6822 4952 (4864+d)) = 2057291832552 := by decide +kernel

private theorem prefix_6822_4952_256 :
    (∑ d∈Finset.range 256,localSlice 6822 4952 d)=129028514563008 := by

  simpa only [zero_add] using chunk_6822_4952_0

private theorem prefix_6822_4952_512 :
    (∑ d∈Finset.range 512,localSlice 6822 4952 d)=247232318490496 := by

  exact sum_add (localSlice 6822 4952) 256 256 _ _ prefix_6822_4952_256 chunk_6822_4952_256

private theorem prefix_6822_4952_768 :
    (∑ d∈Finset.range 768,localSlice 6822 4952 d)=355114468215616 := by

  exact sum_add (localSlice 6822 4952) 512 256 _ _ prefix_6822_4952_512 chunk_6822_4952_512

private theorem prefix_6822_4952_1024 :
    (∑ d∈Finset.range 1024,localSlice 6822 4952 d)=453173725204224 := by

  exact sum_add (localSlice 6822 4952) 768 256 _ _ prefix_6822_4952_768 chunk_6822_4952_768

private theorem prefix_6822_4952_1280 :
    (∑ d∈Finset.range 1280,localSlice 6822 4952 d)=541904555954880 := by

  exact sum_add (localSlice 6822 4952) 1024 256 _ _ prefix_6822_4952_1024 chunk_6822_4952_1024

private theorem prefix_6822_4952_1536 :
    (∑ d∈Finset.range 1536,localSlice 6822 4952 d)=621797131998848 := by

  exact sum_add (localSlice 6822 4952) 1280 256 _ _ prefix_6822_4952_1280 chunk_6822_4952_1280

private theorem prefix_6822_4952_1792 :
    (∑ d∈Finset.range 1792,localSlice 6822 4952 d)=693337329900096 := by

  exact sum_add (localSlice 6822 4952) 1536 256 _ _ prefix_6822_4952_1536 chunk_6822_4952_1536

private theorem prefix_6822_4952_2048 :
    (∑ d∈Finset.range 2048,localSlice 6822 4952 d)=757006731255296 := by

  exact sum_add (localSlice 6822 4952) 1792 256 _ _ prefix_6822_4952_1792 chunk_6822_4952_1792

private theorem prefix_6822_4952_2304 :
    (∑ d∈Finset.range 2304,localSlice 6822 4952 d)=813282622693824 := by

  exact sum_add (localSlice 6822 4952) 2048 256 _ _ prefix_6822_4952_2048 chunk_6822_4952_2048

private theorem prefix_6822_4952_2560 :
    (∑ d∈Finset.range 2560,localSlice 6822 4952 d)=862637995877760 := by

  exact sum_add (localSlice 6822 4952) 2304 256 _ _ prefix_6822_4952_2304 chunk_6822_4952_2304

private theorem prefix_6822_4952_2816 :
    (∑ d∈Finset.range 2816,localSlice 6822 4952 d)=905541547501888 := by

  exact sum_add (localSlice 6822 4952) 2560 256 _ _ prefix_6822_4952_2560 chunk_6822_4952_2560

private theorem prefix_6822_4952_3072 :
    (∑ d∈Finset.range 3072,localSlice 6822 4952 d)=942457679293696 := by

  exact sum_add (localSlice 6822 4952) 2816 256 _ _ prefix_6822_4952_2816 chunk_6822_4952_2816

private theorem prefix_6822_4952_3328 :
    (∑ d∈Finset.range 3328,localSlice 6822 4952 d)=973846498013376 := by

  exact sum_add (localSlice 6822 4952) 3072 256 _ _ prefix_6822_4952_3072 chunk_6822_4952_3072

private theorem prefix_6822_4952_3584 :
    (∑ d∈Finset.range 3584,localSlice 6822 4952 d)=1000163815453824 := by

  exact sum_add (localSlice 6822 4952) 3328 256 _ _ prefix_6822_4952_3328 chunk_6822_4952_3328

private theorem prefix_6822_4952_3840 :
    (∑ d∈Finset.range 3840,localSlice 6822 4952 d)=1021861148440640 := by

  exact sum_add (localSlice 6822 4952) 3584 256 _ _ prefix_6822_4952_3584 chunk_6822_4952_3584

private theorem prefix_6822_4952_4096 :
    (∑ d∈Finset.range 4096,localSlice 6822 4952 d)=1039385718832128 := by

  exact sum_add (localSlice 6822 4952) 3840 256 _ _ prefix_6822_4952_3840 chunk_6822_4952_3840

private theorem prefix_6822_4952_4352 :
    (∑ d∈Finset.range 4352,localSlice 6822 4952 d)=1053180453519296 := by

  exact sum_add (localSlice 6822 4952) 4096 256 _ _ prefix_6822_4952_4096 chunk_6822_4952_4096

private theorem prefix_6822_4952_4608 :
    (∑ d∈Finset.range 4608,localSlice 6822 4952 d)=1063683984425856 := by

  exact sum_add (localSlice 6822 4952) 4352 256 _ _ prefix_6822_4952_4352 chunk_6822_4952_4352

private theorem prefix_6822_4952_4864 :
    (∑ d∈Finset.range 4864,localSlice 6822 4952 d)=1071330648508224 := by

  exact sum_add (localSlice 6822 4952) 4608 256 _ _ prefix_6822_4952_4608 chunk_6822_4952_4608

private theorem prefix_6822_4952_4953 :
    (∑ d∈Finset.range 4953,localSlice 6822 4952 d)=1073387940340776 := by

  exact sum_add (localSlice 6822 4952) 4864 89 _ _ prefix_6822_4952_4864 chunk_6822_4952_4864

theorem moment_6822_4952 : localMoment 6822 4952=1073387940340776 :=
  prefix_6822_4952_4953

theorem rank_6914_4952 : rankKerD 6914 4952 = 172228910359 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6914_4952_0 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (0+d)) = 133029529877440 := by decide +kernel

private theorem chunk_6914_4952_256 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (256+d)) = 121984098188224 := by decide +kernel

private theorem chunk_6914_4952_512 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (512+d)) = 111446353443776 := by decide +kernel

private theorem chunk_6914_4952_768 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (768+d)) = 101412000676800 := by decide +kernel

private theorem chunk_6914_4952_1024 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (1024+d)) = 91876744920000 := by decide +kernel

private theorem chunk_6914_4952_1280 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (1280+d)) = 82836291206080 := by decide +kernel

private theorem chunk_6914_4952_1536 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (1536+d)) = 74286344567744 := by decide +kernel

private theorem chunk_6914_4952_1792 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (1792+d)) = 66222610037696 := by decide +kernel

private theorem chunk_6914_4952_2048 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (2048+d)) = 58640792648640 := by decide +kernel

private theorem chunk_6914_4952_2304 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (2304+d)) = 51536597433280 := by decide +kernel

private theorem chunk_6914_4952_2560 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (2560+d)) = 44905729424320 := by decide +kernel

private theorem chunk_6914_4952_2816 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (2816+d)) = 38743893654464 := by decide +kernel

private theorem chunk_6914_4952_3072 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (3072+d)) = 33046795156416 := by decide +kernel

private theorem chunk_6914_4952_3328 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (3328+d)) = 27810138962880 := by decide +kernel

private theorem chunk_6914_4952_3584 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (3584+d)) = 23029630106560 := by decide +kernel

private theorem chunk_6914_4952_3840 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (3840+d)) = 18700973620160 := by decide +kernel

private theorem chunk_6914_4952_4096 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (4096+d)) = 14819874536384 := by decide +kernel

private theorem chunk_6914_4952_4352 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (4352+d)) = 11382037887936 := by decide +kernel

private theorem chunk_6914_4952_4608 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 (4608+d)) = 8383168707520 := by decide +kernel

private theorem chunk_6914_4952_4864 :
    (∑ d∈Finset.range 89,localSlice 6914 4952 (4864+d)) = 2279715290772 := by decide +kernel

private theorem prefix_6914_4952_256 :
    (∑ d∈Finset.range 256,localSlice 6914 4952 d)=133029529877440 := by

  simpa only [zero_add] using chunk_6914_4952_0

private theorem prefix_6914_4952_512 :
    (∑ d∈Finset.range 512,localSlice 6914 4952 d)=255013628065664 := by

  exact sum_add (localSlice 6914 4952) 256 256 _ _ prefix_6914_4952_256 chunk_6914_4952_256

private theorem prefix_6914_4952_768 :
    (∑ d∈Finset.range 768,localSlice 6914 4952 d)=366459981509440 := by

  exact sum_add (localSlice 6914 4952) 512 256 _ _ prefix_6914_4952_512 chunk_6914_4952_512

private theorem prefix_6914_4952_1024 :
    (∑ d∈Finset.range 1024,localSlice 6914 4952 d)=467871982186240 := by

  exact sum_add (localSlice 6914 4952) 768 256 _ _ prefix_6914_4952_768 chunk_6914_4952_768

private theorem prefix_6914_4952_1280 :
    (∑ d∈Finset.range 1280,localSlice 6914 4952 d)=559748727106240 := by

  exact sum_add (localSlice 6914 4952) 1024 256 _ _ prefix_6914_4952_1024 chunk_6914_4952_1024

private theorem prefix_6914_4952_1536 :
    (∑ d∈Finset.range 1536,localSlice 6914 4952 d)=642585018312320 := by

  exact sum_add (localSlice 6914 4952) 1280 256 _ _ prefix_6914_4952_1280 chunk_6914_4952_1280

private theorem prefix_6914_4952_1792 :
    (∑ d∈Finset.range 1792,localSlice 6914 4952 d)=716871362880064 := by

  exact sum_add (localSlice 6914 4952) 1536 256 _ _ prefix_6914_4952_1536 chunk_6914_4952_1536

private theorem prefix_6914_4952_2048 :
    (∑ d∈Finset.range 2048,localSlice 6914 4952 d)=783093972917760 := by

  exact sum_add (localSlice 6914 4952) 1792 256 _ _ prefix_6914_4952_1792 chunk_6914_4952_1792

private theorem prefix_6914_4952_2304 :
    (∑ d∈Finset.range 2304,localSlice 6914 4952 d)=841734765566400 := by

  exact sum_add (localSlice 6914 4952) 2048 256 _ _ prefix_6914_4952_2048 chunk_6914_4952_2048

private theorem prefix_6914_4952_2560 :
    (∑ d∈Finset.range 2560,localSlice 6914 4952 d)=893271362999680 := by

  exact sum_add (localSlice 6914 4952) 2304 256 _ _ prefix_6914_4952_2304 chunk_6914_4952_2304

private theorem prefix_6914_4952_2816 :
    (∑ d∈Finset.range 2816,localSlice 6914 4952 d)=938177092424000 := by

  exact sum_add (localSlice 6914 4952) 2560 256 _ _ prefix_6914_4952_2560 chunk_6914_4952_2560

private theorem prefix_6914_4952_3072 :
    (∑ d∈Finset.range 3072,localSlice 6914 4952 d)=976920986078464 := by

  exact sum_add (localSlice 6914 4952) 2816 256 _ _ prefix_6914_4952_2816 chunk_6914_4952_2816

private theorem prefix_6914_4952_3328 :
    (∑ d∈Finset.range 3328,localSlice 6914 4952 d)=1009967781234880 := by

  exact sum_add (localSlice 6914 4952) 3072 256 _ _ prefix_6914_4952_3072 chunk_6914_4952_3072

private theorem prefix_6914_4952_3584 :
    (∑ d∈Finset.range 3584,localSlice 6914 4952 d)=1037777920197760 := by

  exact sum_add (localSlice 6914 4952) 3328 256 _ _ prefix_6914_4952_3328 chunk_6914_4952_3328

private theorem prefix_6914_4952_3840 :
    (∑ d∈Finset.range 3840,localSlice 6914 4952 d)=1060807550304320 := by

  exact sum_add (localSlice 6914 4952) 3584 256 _ _ prefix_6914_4952_3584 chunk_6914_4952_3584

private theorem prefix_6914_4952_4096 :
    (∑ d∈Finset.range 4096,localSlice 6914 4952 d)=1079508523924480 := by

  exact sum_add (localSlice 6914 4952) 3840 256 _ _ prefix_6914_4952_3840 chunk_6914_4952_3840

private theorem prefix_6914_4952_4352 :
    (∑ d∈Finset.range 4352,localSlice 6914 4952 d)=1094328398460864 := by

  exact sum_add (localSlice 6914 4952) 4096 256 _ _ prefix_6914_4952_4096 chunk_6914_4952_4096

private theorem prefix_6914_4952_4608 :
    (∑ d∈Finset.range 4608,localSlice 6914 4952 d)=1105710436348800 := by

  exact sum_add (localSlice 6914 4952) 4352 256 _ _ prefix_6914_4952_4352 chunk_6914_4952_4352

private theorem prefix_6914_4952_4864 :
    (∑ d∈Finset.range 4864,localSlice 6914 4952 d)=1114093605056320 := by

  exact sum_add (localSlice 6914 4952) 4608 256 _ _ prefix_6914_4952_4608 chunk_6914_4952_4608

private theorem prefix_6914_4952_4953 :
    (∑ d∈Finset.range 4953,localSlice 6914 4952 d)=1116373320347092 := by

  exact sum_add (localSlice 6914 4952) 4864 89 _ _ prefix_6914_4952_4864 chunk_6914_4952_4864

theorem moment_6914_4952 : localMoment 6914 4952=1116373320347092 :=
  prefix_6914_4952_4953

theorem rank_6821_4952 : rankKerD 6821 4952 = 167042866543 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6821_4952_0 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (0+d)) = 128985463361088 := by decide +kernel

private theorem chunk_6821_4952_256 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (256+d)) = 118163139677760 := by decide +kernel

private theorem chunk_6821_4952_512 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (512+d)) = 107843822095936 := by decide +kernel

private theorem chunk_6821_4952_768 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (768+d)) = 98023215648320 := by decide +kernel

private theorem chunk_6821_4952_1024 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (1024+d)) = 88697025367616 := by decide +kernel

private theorem chunk_6821_4952_1280 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (1280+d)) = 79860956286528 := by decide +kernel

private theorem chunk_6821_4952_1536 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (1536+d)) = 71510713437760 := by decide +kernel

private theorem chunk_6821_4952_1792 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (1792+d)) = 63642001854016 := by decide +kernel

private theorem chunk_6821_4952_2048 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (2048+d)) = 56250526568000 := by decide +kernel

private theorem chunk_6821_4952_2304 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (2304+d)) = 49331992612416 := by decide +kernel

private theorem chunk_6821_4952_2560 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (2560+d)) = 42882105019968 := by decide +kernel

private theorem chunk_6821_4952_2816 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (2816+d)) = 36896568823360 := by decide +kernel

private theorem chunk_6821_4952_3072 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (3072+d)) = 31371089055296 := by decide +kernel

private theorem chunk_6821_4952_3328 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (3328+d)) = 26301370748480 := by decide +kernel

private theorem chunk_6821_4952_3584 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (3584+d)) = 21683118935616 := by decide +kernel

private theorem chunk_6821_4952_3840 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (3840+d)) = 17512038649408 := by decide +kernel

private theorem chunk_6821_4952_4096 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (4096+d)) = 13783834922560 := by decide +kernel

private theorem chunk_6821_4952_4352 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (4352+d)) = 10494212787776 := by decide +kernel

private theorem chunk_6821_4952_4608 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 (4608+d)) = 7638877277760 := by decide +kernel

private theorem chunk_6821_4952_4864 :
    (∑ d∈Finset.range 89,localSlice 6821 4952 (4864+d)) = 2054946949374 := by decide +kernel

private theorem prefix_6821_4952_256 :
    (∑ d∈Finset.range 256,localSlice 6821 4952 d)=128985463361088 := by

  simpa only [zero_add] using chunk_6821_4952_0

private theorem prefix_6821_4952_512 :
    (∑ d∈Finset.range 512,localSlice 6821 4952 d)=247148603038848 := by

  exact sum_add (localSlice 6821 4952) 256 256 _ _ prefix_6821_4952_256 chunk_6821_4952_256

private theorem prefix_6821_4952_768 :
    (∑ d∈Finset.range 768,localSlice 6821 4952 d)=354992425134784 := by

  exact sum_add (localSlice 6821 4952) 512 256 _ _ prefix_6821_4952_512 chunk_6821_4952_512

private theorem prefix_6821_4952_1024 :
    (∑ d∈Finset.range 1024,localSlice 6821 4952 d)=453015640783104 := by

  exact sum_add (localSlice 6821 4952) 768 256 _ _ prefix_6821_4952_768 chunk_6821_4952_768

private theorem prefix_6821_4952_1280 :
    (∑ d∈Finset.range 1280,localSlice 6821 4952 d)=541712666150720 := by

  exact sum_add (localSlice 6821 4952) 1024 256 _ _ prefix_6821_4952_1024 chunk_6821_4952_1024

private theorem prefix_6821_4952_1536 :
    (∑ d∈Finset.range 1536,localSlice 6821 4952 d)=621573622437248 := by

  exact sum_add (localSlice 6821 4952) 1280 256 _ _ prefix_6821_4952_1280 chunk_6821_4952_1280

private theorem prefix_6821_4952_1792 :
    (∑ d∈Finset.range 1792,localSlice 6821 4952 d)=693084335875008 := by

  exact sum_add (localSlice 6821 4952) 1536 256 _ _ prefix_6821_4952_1536 chunk_6821_4952_1536

private theorem prefix_6821_4952_2048 :
    (∑ d∈Finset.range 2048,localSlice 6821 4952 d)=756726337729024 := by

  exact sum_add (localSlice 6821 4952) 1792 256 _ _ prefix_6821_4952_1792 chunk_6821_4952_1792

private theorem prefix_6821_4952_2304 :
    (∑ d∈Finset.range 2304,localSlice 6821 4952 d)=812976864297024 := by

  exact sum_add (localSlice 6821 4952) 2048 256 _ _ prefix_6821_4952_2048 chunk_6821_4952_2048

private theorem prefix_6821_4952_2560 :
    (∑ d∈Finset.range 2560,localSlice 6821 4952 d)=862308856909440 := by

  exact sum_add (localSlice 6821 4952) 2304 256 _ _ prefix_6821_4952_2304 chunk_6821_4952_2304

private theorem prefix_6821_4952_2816 :
    (∑ d∈Finset.range 2816,localSlice 6821 4952 d)=905190961929408 := by

  exact sum_add (localSlice 6821 4952) 2560 256 _ _ prefix_6821_4952_2560 chunk_6821_4952_2560

private theorem prefix_6821_4952_3072 :
    (∑ d∈Finset.range 3072,localSlice 6821 4952 d)=942087530752768 := by

  exact sum_add (localSlice 6821 4952) 2816 256 _ _ prefix_6821_4952_2816 chunk_6821_4952_2816

private theorem prefix_6821_4952_3328 :
    (∑ d∈Finset.range 3328,localSlice 6821 4952 d)=973458619808064 := by

  exact sum_add (localSlice 6821 4952) 3072 256 _ _ prefix_6821_4952_3072 chunk_6821_4952_3072

private theorem prefix_6821_4952_3584 :
    (∑ d∈Finset.range 3584,localSlice 6821 4952 d)=999759990556544 := by

  exact sum_add (localSlice 6821 4952) 3328 256 _ _ prefix_6821_4952_3328 chunk_6821_4952_3328

private theorem prefix_6821_4952_3840 :
    (∑ d∈Finset.range 3840,localSlice 6821 4952 d)=1021443109492160 := by

  exact sum_add (localSlice 6821 4952) 3584 256 _ _ prefix_6821_4952_3584 chunk_6821_4952_3584

private theorem prefix_6821_4952_4096 :
    (∑ d∈Finset.range 4096,localSlice 6821 4952 d)=1038955148141568 := by

  exact sum_add (localSlice 6821 4952) 3840 256 _ _ prefix_6821_4952_3840 chunk_6821_4952_3840

private theorem prefix_6821_4952_4352 :
    (∑ d∈Finset.range 4352,localSlice 6821 4952 d)=1052738983064128 := by

  exact sum_add (localSlice 6821 4952) 4096 256 _ _ prefix_6821_4952_4096 chunk_6821_4952_4096

private theorem prefix_6821_4952_4608 :
    (∑ d∈Finset.range 4608,localSlice 6821 4952 d)=1063233195851904 := by

  exact sum_add (localSlice 6821 4952) 4352 256 _ _ prefix_6821_4952_4352 chunk_6821_4952_4352

private theorem prefix_6821_4952_4864 :
    (∑ d∈Finset.range 4864,localSlice 6821 4952 d)=1070872073129664 := by

  exact sum_add (localSlice 6821 4952) 4608 256 _ _ prefix_6821_4952_4608 chunk_6821_4952_4608

private theorem prefix_6821_4952_4953 :
    (∑ d∈Finset.range 4953,localSlice 6821 4952 d)=1072927020079038 := by

  exact sum_add (localSlice 6821 4952) 4864 89 _ _ prefix_6821_4952_4864 chunk_6821_4952_4864

theorem moment_6821_4952 : localMoment 6821 4952=1072927020079038 :=
  prefix_6821_4952_4953

theorem rank_8498_4952 : rankKerD 8498 4952 = 273714609487 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_8498_4952_0 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (0+d)) = 215182284028864 := by decide +kernel

private theorem chunk_8498_4952_256 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (256+d)) = 199988643740608 := by decide +kernel

private theorem chunk_8498_4952_512 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (512+d)) = 185382415727552 := by decide +kernel

private theorem chunk_8498_4952_768 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (768+d)) = 171359305022400 := by decide +kernel

private theorem chunk_8498_4952_1024 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (1024+d)) = 157915016657856 := by decide +kernel

private theorem chunk_8498_4952_1280 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (1280+d)) = 145045255666624 := by decide +kernel

private theorem chunk_8498_4952_1536 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (1536+d)) = 132745727081408 := by decide +kernel

private theorem chunk_8498_4952_1792 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (1792+d)) = 121012135934912 := by decide +kernel

private theorem chunk_8498_4952_2048 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (2048+d)) = 109840187259840 := by decide +kernel

private theorem chunk_8498_4952_2304 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (2304+d)) = 99225586088896 := by decide +kernel

private theorem chunk_8498_4952_2560 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (2560+d)) = 89164037454784 := by decide +kernel

private theorem chunk_8498_4952_2816 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (2816+d)) = 79651246390208 := by decide +kernel

private theorem chunk_8498_4952_3072 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (3072+d)) = 70682917927872 := by decide +kernel

private theorem chunk_8498_4952_3328 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (3328+d)) = 62254757100480 := by decide +kernel

private theorem chunk_8498_4952_3584 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (3584+d)) = 54362468940736 := by decide +kernel

private theorem chunk_8498_4952_3840 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (3840+d)) = 47001758481344 := by decide +kernel

private theorem chunk_8498_4952_4096 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (4096+d)) = 40168330755008 := by decide +kernel

private theorem chunk_8498_4952_4352 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (4352+d)) = 33857890794432 := by decide +kernel

private theorem chunk_8498_4952_4608 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 (4608+d)) = 28066143632320 := by decide +kernel

private theorem chunk_8498_4952_4864 :
    (∑ d∈Finset.range 89,localSlice 8498 4952 (4864+d)) = 8449039646340 := by decide +kernel

private theorem prefix_8498_4952_256 :
    (∑ d∈Finset.range 256,localSlice 8498 4952 d)=215182284028864 := by

  simpa only [zero_add] using chunk_8498_4952_0

private theorem prefix_8498_4952_512 :
    (∑ d∈Finset.range 512,localSlice 8498 4952 d)=415170927769472 := by

  exact sum_add (localSlice 8498 4952) 256 256 _ _ prefix_8498_4952_256 chunk_8498_4952_256

private theorem prefix_8498_4952_768 :
    (∑ d∈Finset.range 768,localSlice 8498 4952 d)=600553343497024 := by

  exact sum_add (localSlice 8498 4952) 512 256 _ _ prefix_8498_4952_512 chunk_8498_4952_512

private theorem prefix_8498_4952_1024 :
    (∑ d∈Finset.range 1024,localSlice 8498 4952 d)=771912648519424 := by

  exact sum_add (localSlice 8498 4952) 768 256 _ _ prefix_8498_4952_768 chunk_8498_4952_768

private theorem prefix_8498_4952_1280 :
    (∑ d∈Finset.range 1280,localSlice 8498 4952 d)=929827665177280 := by

  exact sum_add (localSlice 8498 4952) 1024 256 _ _ prefix_8498_4952_1024 chunk_8498_4952_1024

private theorem prefix_8498_4952_1536 :
    (∑ d∈Finset.range 1536,localSlice 8498 4952 d)=1074872920843904 := by

  exact sum_add (localSlice 8498 4952) 1280 256 _ _ prefix_8498_4952_1280 chunk_8498_4952_1280

private theorem prefix_8498_4952_1792 :
    (∑ d∈Finset.range 1792,localSlice 8498 4952 d)=1207618647925312 := by

  exact sum_add (localSlice 8498 4952) 1536 256 _ _ prefix_8498_4952_1536 chunk_8498_4952_1536

private theorem prefix_8498_4952_2048 :
    (∑ d∈Finset.range 2048,localSlice 8498 4952 d)=1328630783860224 := by

  exact sum_add (localSlice 8498 4952) 1792 256 _ _ prefix_8498_4952_1792 chunk_8498_4952_1792

private theorem prefix_8498_4952_2304 :
    (∑ d∈Finset.range 2304,localSlice 8498 4952 d)=1438470971120064 := by

  exact sum_add (localSlice 8498 4952) 2048 256 _ _ prefix_8498_4952_2048 chunk_8498_4952_2048

private theorem prefix_8498_4952_2560 :
    (∑ d∈Finset.range 2560,localSlice 8498 4952 d)=1537696557208960 := by

  exact sum_add (localSlice 8498 4952) 2304 256 _ _ prefix_8498_4952_2304 chunk_8498_4952_2304

private theorem prefix_8498_4952_2816 :
    (∑ d∈Finset.range 2816,localSlice 8498 4952 d)=1626860594663744 := by

  exact sum_add (localSlice 8498 4952) 2560 256 _ _ prefix_8498_4952_2560 chunk_8498_4952_2560

private theorem prefix_8498_4952_3072 :
    (∑ d∈Finset.range 3072,localSlice 8498 4952 d)=1706511841053952 := by

  exact sum_add (localSlice 8498 4952) 2816 256 _ _ prefix_8498_4952_2816 chunk_8498_4952_2816

private theorem prefix_8498_4952_3328 :
    (∑ d∈Finset.range 3328,localSlice 8498 4952 d)=1777194758981824 := by

  exact sum_add (localSlice 8498 4952) 3072 256 _ _ prefix_8498_4952_3072 chunk_8498_4952_3072

private theorem prefix_8498_4952_3584 :
    (∑ d∈Finset.range 3584,localSlice 8498 4952 d)=1839449516082304 := by

  exact sum_add (localSlice 8498 4952) 3328 256 _ _ prefix_8498_4952_3328 chunk_8498_4952_3328

private theorem prefix_8498_4952_3840 :
    (∑ d∈Finset.range 3840,localSlice 8498 4952 d)=1893811985023040 := by

  exact sum_add (localSlice 8498 4952) 3584 256 _ _ prefix_8498_4952_3584 chunk_8498_4952_3584

private theorem prefix_8498_4952_4096 :
    (∑ d∈Finset.range 4096,localSlice 8498 4952 d)=1940813743504384 := by

  exact sum_add (localSlice 8498 4952) 3840 256 _ _ prefix_8498_4952_3840 chunk_8498_4952_3840

private theorem prefix_8498_4952_4352 :
    (∑ d∈Finset.range 4352,localSlice 8498 4952 d)=1980982074259392 := by

  exact sum_add (localSlice 8498 4952) 4096 256 _ _ prefix_8498_4952_4096 chunk_8498_4952_4096

private theorem prefix_8498_4952_4608 :
    (∑ d∈Finset.range 4608,localSlice 8498 4952 d)=2014839965053824 := by

  exact sum_add (localSlice 8498 4952) 4352 256 _ _ prefix_8498_4952_4352 chunk_8498_4952_4352

private theorem prefix_8498_4952_4864 :
    (∑ d∈Finset.range 4864,localSlice 8498 4952 d)=2042906108686144 := by

  exact sum_add (localSlice 8498 4952) 4608 256 _ _ prefix_8498_4952_4608 chunk_8498_4952_4608

private theorem prefix_8498_4952_4953 :
    (∑ d∈Finset.range 4953,localSlice 8498 4952 d)=2051355148332484 := by

  exact sum_add (localSlice 8498 4952) 4864 89 _ _ prefix_8498_4952_4864 chunk_8498_4952_4864

theorem moment_8498_4952 : localMoment 8498 4952=2051355148332484 :=
  prefix_8498_4952_4953

theorem rank_8497_4952 : rankKerD 8497 4952 = 273642700425 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_8497_4952_0 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (0+d)) = 215122057286208 := by decide +kernel

private theorem chunk_8497_4952_256 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (256+d)) = 199931243303488 := by decide +kernel

private theorem chunk_8497_4952_512 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (512+d)) = 185327791264320 := by decide +kernel

private theorem chunk_8497_4952_768 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (768+d)) = 171307406201408 := by decide +kernel

private theorem chunk_8497_4952_1024 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (1024+d)) = 157865793147456 := by decide +kernel

private theorem chunk_8497_4952_1280 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (1280+d)) = 144998657135168 := by decide +kernel

private theorem chunk_8497_4952_1536 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (1536+d)) = 132701703197248 := by decide +kernel

private theorem chunk_8497_4952_1792 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (1792+d)) = 120970636366400 := by decide +kernel

private theorem chunk_8497_4952_2048 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (2048+d)) = 109801161675328 := by decide +kernel

private theorem chunk_8497_4952_2304 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (2304+d)) = 99188984156736 := by decide +kernel

private theorem chunk_8497_4952_2560 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (2560+d)) = 89129808843328 := by decide +kernel

private theorem chunk_8497_4952_2816 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (2816+d)) = 79619340767808 := by decide +kernel

private theorem chunk_8497_4952_3072 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (3072+d)) = 70653284962880 := by decide +kernel

private theorem chunk_8497_4952_3328 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (3328+d)) = 62227346461248 := by decide +kernel

private theorem chunk_8497_4952_3584 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (3584+d)) = 54337230295616 := by decide +kernel

private theorem chunk_8497_4952_3840 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (3840+d)) = 46978641498688 := by decide +kernel

private theorem chunk_8497_4952_4096 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (4096+d)) = 40147285103168 := by decide +kernel

private theorem chunk_8497_4952_4352 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (4352+d)) = 33838866141760 := by decide +kernel

private theorem chunk_8497_4952_4608 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 (4608+d)) = 28049089647168 := by decide +kernel

private theorem chunk_8497_4952_4864 :
    (∑ d∈Finset.range 89,localSlice 8497 4952 (4864+d)) = 8443593266502 := by decide +kernel

private theorem prefix_8497_4952_256 :
    (∑ d∈Finset.range 256,localSlice 8497 4952 d)=215122057286208 := by

  simpa only [zero_add] using chunk_8497_4952_0

private theorem prefix_8497_4952_512 :
    (∑ d∈Finset.range 512,localSlice 8497 4952 d)=415053300589696 := by

  exact sum_add (localSlice 8497 4952) 256 256 _ _ prefix_8497_4952_256 chunk_8497_4952_256

private theorem prefix_8497_4952_768 :
    (∑ d∈Finset.range 768,localSlice 8497 4952 d)=600381091854016 := by

  exact sum_add (localSlice 8497 4952) 512 256 _ _ prefix_8497_4952_512 chunk_8497_4952_512

private theorem prefix_8497_4952_1024 :
    (∑ d∈Finset.range 1024,localSlice 8497 4952 d)=771688498055424 := by

  exact sum_add (localSlice 8497 4952) 768 256 _ _ prefix_8497_4952_768 chunk_8497_4952_768

private theorem prefix_8497_4952_1280 :
    (∑ d∈Finset.range 1280,localSlice 8497 4952 d)=929554291202880 := by

  exact sum_add (localSlice 8497 4952) 1024 256 _ _ prefix_8497_4952_1024 chunk_8497_4952_1024

private theorem prefix_8497_4952_1536 :
    (∑ d∈Finset.range 1536,localSlice 8497 4952 d)=1074552948338048 := by

  exact sum_add (localSlice 8497 4952) 1280 256 _ _ prefix_8497_4952_1280 chunk_8497_4952_1280

private theorem prefix_8497_4952_1792 :
    (∑ d∈Finset.range 1792,localSlice 8497 4952 d)=1207254651535296 := by

  exact sum_add (localSlice 8497 4952) 1536 256 _ _ prefix_8497_4952_1536 chunk_8497_4952_1536

private theorem prefix_8497_4952_2048 :
    (∑ d∈Finset.range 2048,localSlice 8497 4952 d)=1328225287901696 := by

  exact sum_add (localSlice 8497 4952) 1792 256 _ _ prefix_8497_4952_1792 chunk_8497_4952_1792

private theorem prefix_8497_4952_2304 :
    (∑ d∈Finset.range 2304,localSlice 8497 4952 d)=1438026449577024 := by

  exact sum_add (localSlice 8497 4952) 2048 256 _ _ prefix_8497_4952_2048 chunk_8497_4952_2048

private theorem prefix_8497_4952_2560 :
    (∑ d∈Finset.range 2560,localSlice 8497 4952 d)=1537215433733760 := by

  exact sum_add (localSlice 8497 4952) 2304 256 _ _ prefix_8497_4952_2304 chunk_8497_4952_2304

private theorem prefix_8497_4952_2816 :
    (∑ d∈Finset.range 2816,localSlice 8497 4952 d)=1626345242577088 := by

  exact sum_add (localSlice 8497 4952) 2560 256 _ _ prefix_8497_4952_2560 chunk_8497_4952_2560

private theorem prefix_8497_4952_3072 :
    (∑ d∈Finset.range 3072,localSlice 8497 4952 d)=1705964583344896 := by

  exact sum_add (localSlice 8497 4952) 2816 256 _ _ prefix_8497_4952_2816 chunk_8497_4952_2816

private theorem prefix_8497_4952_3328 :
    (∑ d∈Finset.range 3328,localSlice 8497 4952 d)=1776617868307776 := by

  exact sum_add (localSlice 8497 4952) 3072 256 _ _ prefix_8497_4952_3072 chunk_8497_4952_3072

private theorem prefix_8497_4952_3584 :
    (∑ d∈Finset.range 3584,localSlice 8497 4952 d)=1838845214769024 := by

  exact sum_add (localSlice 8497 4952) 3328 256 _ _ prefix_8497_4952_3328 chunk_8497_4952_3328

private theorem prefix_8497_4952_3840 :
    (∑ d∈Finset.range 3840,localSlice 8497 4952 d)=1893182445064640 := by

  exact sum_add (localSlice 8497 4952) 3584 256 _ _ prefix_8497_4952_3584 chunk_8497_4952_3584

private theorem prefix_8497_4952_4096 :
    (∑ d∈Finset.range 4096,localSlice 8497 4952 d)=1940161086563328 := by

  exact sum_add (localSlice 8497 4952) 3840 256 _ _ prefix_8497_4952_3840 chunk_8497_4952_3840

private theorem prefix_8497_4952_4352 :
    (∑ d∈Finset.range 4352,localSlice 8497 4952 d)=1980308371666496 := by

  exact sum_add (localSlice 8497 4952) 4096 256 _ _ prefix_8497_4952_4096 chunk_8497_4952_4096

private theorem prefix_8497_4952_4608 :
    (∑ d∈Finset.range 4608,localSlice 8497 4952 d)=2014147237808256 := by

  exact sum_add (localSlice 8497 4952) 4352 256 _ _ prefix_8497_4952_4352 chunk_8497_4952_4352

private theorem prefix_8497_4952_4864 :
    (∑ d∈Finset.range 4864,localSlice 8497 4952 d)=2042196327455424 := by

  exact sum_add (localSlice 8497 4952) 4608 256 _ _ prefix_8497_4952_4608 chunk_8497_4952_4608

private theorem prefix_8497_4952_4953 :
    (∑ d∈Finset.range 4953,localSlice 8497 4952 d)=2050639920721926 := by

  exact sum_add (localSlice 8497 4952) 4864 89 _ _ prefix_8497_4952_4864 chunk_8497_4952_4864

theorem moment_8497_4952 : localMoment 8497 4952=2050639920721926 :=
  prefix_8497_4952_4953





























end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked