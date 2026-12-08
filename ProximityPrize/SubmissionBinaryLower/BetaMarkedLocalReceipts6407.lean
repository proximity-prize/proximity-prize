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

theorem rank_6850_4850 : rankKerD 6850 4850 = 166063658450 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6850_4850_0 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (0+d)) = 128197344586560 := by decide +kernel

private theorem chunk_6850_4850_256 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (256+d)) = 117426615233344 := by decide +kernel

private theorem chunk_6850_4850_512 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (512+d)) = 107156929047360 := by decide +kernel

private theorem chunk_6850_4850_768 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (768+d)) = 97383991061312 := by decide +kernel

private theorem chunk_6850_4850_1024 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (1024+d)) = 88103506307904 := by decide +kernel

private theorem chunk_6850_4850_1280 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (1280+d)) = 79311179819840 := by decide +kernel

private theorem chunk_6850_4850_1536 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (1536+d)) = 71002716629824 := by decide +kernel

private theorem chunk_6850_4850_1792 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (1792+d)) = 63173821770560 := by decide +kernel

private theorem chunk_6850_4850_2048 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (2048+d)) = 55820200274752 := by decide +kernel

private theorem chunk_6850_4850_2304 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (2304+d)) = 48937557175104 := by decide +kernel

private theorem chunk_6850_4850_2560 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (2560+d)) = 42521597504320 := by decide +kernel

private theorem chunk_6850_4850_2816 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (2816+d)) = 36568026295104 := by decide +kernel

private theorem chunk_6850_4850_3072 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (3072+d)) = 31072548580160 := by decide +kernel

private theorem chunk_6850_4850_3328 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (3328+d)) = 26030869392192 := by decide +kernel

private theorem chunk_6850_4850_3584 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (3584+d)) = 21438693763904 := by decide +kernel

private theorem chunk_6850_4850_3840 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (3840+d)) = 17291726728000 := by decide +kernel

private theorem chunk_6850_4850_4096 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (4096+d)) = 13585673317184 := by decide +kernel

private theorem chunk_6850_4850_4352 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 (4352+d)) = 10316238564160 := by decide +kernel

private theorem chunk_6850_4850_4608 :
    (∑ d∈Finset.range 243,localSlice 6850 4850 (4608+d)) = 7148625783516 := by decide +kernel

private theorem prefix_6850_4850_256 :
    (∑ d∈Finset.range 256,localSlice 6850 4850 d)=128197344586560 := by
  simpa only [Nat.zero_add] using chunk_6850_4850_0

private theorem prefix_6850_4850_512 :
    (∑ d∈Finset.range 512,localSlice 6850 4850 d)=245623959819904 := by
  exact sum_add (localSlice 6850 4850) 256 256 _ _ prefix_6850_4850_256 chunk_6850_4850_256

private theorem prefix_6850_4850_768 :
    (∑ d∈Finset.range 768,localSlice 6850 4850 d)=352780888867264 := by
  exact sum_add (localSlice 6850 4850) 512 256 _ _ prefix_6850_4850_512 chunk_6850_4850_512

private theorem prefix_6850_4850_1024 :
    (∑ d∈Finset.range 1024,localSlice 6850 4850 d)=450164879928576 := by
  exact sum_add (localSlice 6850 4850) 768 256 _ _ prefix_6850_4850_768 chunk_6850_4850_768

private theorem prefix_6850_4850_1280 :
    (∑ d∈Finset.range 1280,localSlice 6850 4850 d)=538268386236480 := by
  exact sum_add (localSlice 6850 4850) 1024 256 _ _ prefix_6850_4850_1024 chunk_6850_4850_1024

private theorem prefix_6850_4850_1536 :
    (∑ d∈Finset.range 1536,localSlice 6850 4850 d)=617579566056320 := by
  exact sum_add (localSlice 6850 4850) 1280 256 _ _ prefix_6850_4850_1280 chunk_6850_4850_1280

private theorem prefix_6850_4850_1792 :
    (∑ d∈Finset.range 1792,localSlice 6850 4850 d)=688582282686144 := by
  exact sum_add (localSlice 6850 4850) 1536 256 _ _ prefix_6850_4850_1536 chunk_6850_4850_1536

private theorem prefix_6850_4850_2048 :
    (∑ d∈Finset.range 2048,localSlice 6850 4850 d)=751756104456704 := by
  exact sum_add (localSlice 6850 4850) 1792 256 _ _ prefix_6850_4850_1792 chunk_6850_4850_1792

private theorem prefix_6850_4850_2304 :
    (∑ d∈Finset.range 2304,localSlice 6850 4850 d)=807576304731456 := by
  exact sum_add (localSlice 6850 4850) 2048 256 _ _ prefix_6850_4850_2048 chunk_6850_4850_2048

private theorem prefix_6850_4850_2560 :
    (∑ d∈Finset.range 2560,localSlice 6850 4850 d)=856513861906560 := by
  exact sum_add (localSlice 6850 4850) 2304 256 _ _ prefix_6850_4850_2304 chunk_6850_4850_2304

private theorem prefix_6850_4850_2816 :
    (∑ d∈Finset.range 2816,localSlice 6850 4850 d)=899035459410880 := by
  exact sum_add (localSlice 6850 4850) 2560 256 _ _ prefix_6850_4850_2560 chunk_6850_4850_2560

private theorem prefix_6850_4850_3072 :
    (∑ d∈Finset.range 3072,localSlice 6850 4850 d)=935603485705984 := by
  exact sum_add (localSlice 6850 4850) 2816 256 _ _ prefix_6850_4850_2816 chunk_6850_4850_2816

private theorem prefix_6850_4850_3328 :
    (∑ d∈Finset.range 3328,localSlice 6850 4850 d)=966676034286144 := by
  exact sum_add (localSlice 6850 4850) 3072 256 _ _ prefix_6850_4850_3072 chunk_6850_4850_3072

private theorem prefix_6850_4850_3584 :
    (∑ d∈Finset.range 3584,localSlice 6850 4850 d)=992706903678336 := by
  exact sum_add (localSlice 6850 4850) 3328 256 _ _ prefix_6850_4850_3328 chunk_6850_4850_3328

private theorem prefix_6850_4850_3840 :
    (∑ d∈Finset.range 3840,localSlice 6850 4850 d)=1014145597442240 := by
  exact sum_add (localSlice 6850 4850) 3584 256 _ _ prefix_6850_4850_3584 chunk_6850_4850_3584

private theorem prefix_6850_4850_4096 :
    (∑ d∈Finset.range 4096,localSlice 6850 4850 d)=1031437324170240 := by
  exact sum_add (localSlice 6850 4850) 3840 256 _ _ prefix_6850_4850_3840 chunk_6850_4850_3840

private theorem prefix_6850_4850_4352 :
    (∑ d∈Finset.range 4352,localSlice 6850 4850 d)=1045022997487424 := by
  exact sum_add (localSlice 6850 4850) 4096 256 _ _ prefix_6850_4850_4096 chunk_6850_4850_4096

private theorem prefix_6850_4850_4608 :
    (∑ d∈Finset.range 4608,localSlice 6850 4850 d)=1055339236051584 := by
  exact sum_add (localSlice 6850 4850) 4352 256 _ _ prefix_6850_4850_4352 chunk_6850_4850_4352

private theorem prefix_6850_4850_4851 :
    (∑ d∈Finset.range 4851,localSlice 6850 4850 d)=1062487861835100 := by
  exact sum_add (localSlice 6850 4850) 4608 243 _ _ prefix_6850_4850_4608 chunk_6850_4850_4608

theorem moment_6850_4850 : localMoment 6850 4850=1062487861835100 :=
  prefix_6850_4850_4851

theorem rank_6942_4850 : rankKerD 6942 4850 = 171136471428 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6942_4850_0 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (0+d)) = 132178415195968 := by decide +kernel

private theorem chunk_6942_4850_256 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (256+d)) = 121187519485760 := by decide +kernel

private theorem chunk_6942_4850_512 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (512+d)) = 110702297454400 := by decide +kernel

private theorem chunk_6942_4850_768 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (768+d)) = 100718454134592 := by decide +kernel

private theorem chunk_6942_4850_1024 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (1024+d)) = 91231694559040 := by decide +kernel

private theorem chunk_6942_4850_1280 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (1280+d)) = 82237723760448 := by decide +kernel

private theorem chunk_6942_4850_1536 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (1536+d)) = 73732246771520 := by decide +kernel

private theorem chunk_6942_4850_1792 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (1792+d)) = 65710968624960 := by decide +kernel

private theorem chunk_6942_4850_2048 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (2048+d)) = 58169594353472 := by decide +kernel

private theorem chunk_6942_4850_2304 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (2304+d)) = 51103828989760 := by decide +kernel

private theorem chunk_6942_4850_2560 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (2560+d)) = 44509377566528 := by decide +kernel

private theorem chunk_6942_4850_2816 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (2816+d)) = 38381945116480 := by decide +kernel

private theorem chunk_6942_4850_3072 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (3072+d)) = 32717236672320 := by decide +kernel

private theorem chunk_6942_4850_3328 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (3328+d)) = 27510957266752 := by decide +kernel

private theorem chunk_6942_4850_3584 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (3584+d)) = 22758811932480 := by decide +kernel

private theorem chunk_6942_4850_3840 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (3840+d)) = 18456505702208 := by decide +kernel

private theorem chunk_6942_4850_4096 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (4096+d)) = 14599743608640 := by decide +kernel

private theorem chunk_6942_4850_4352 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 (4352+d)) = 11184230684480 := by decide +kernel

private theorem chunk_6942_4850_4608 :
    (∑ d∈Finset.range 243,localSlice 6942 4850 (4608+d)) = 7840314261724 := by decide +kernel

private theorem prefix_6942_4850_256 :
    (∑ d∈Finset.range 256,localSlice 6942 4850 d)=132178415195968 := by
  simpa only [Nat.zero_add] using chunk_6942_4850_0

private theorem prefix_6942_4850_512 :
    (∑ d∈Finset.range 512,localSlice 6942 4850 d)=253365934681728 := by
  exact sum_add (localSlice 6942 4850) 256 256 _ _ prefix_6942_4850_256 chunk_6942_4850_256

private theorem prefix_6942_4850_768 :
    (∑ d∈Finset.range 768,localSlice 6942 4850 d)=364068232136128 := by
  exact sum_add (localSlice 6942 4850) 512 256 _ _ prefix_6942_4850_512 chunk_6942_4850_512

private theorem prefix_6942_4850_1024 :
    (∑ d∈Finset.range 1024,localSlice 6942 4850 d)=464786686270720 := by
  exact sum_add (localSlice 6942 4850) 768 256 _ _ prefix_6942_4850_768 chunk_6942_4850_768

private theorem prefix_6942_4850_1280 :
    (∑ d∈Finset.range 1280,localSlice 6942 4850 d)=556018380829760 := by
  exact sum_add (localSlice 6942 4850) 1024 256 _ _ prefix_6942_4850_1024 chunk_6942_4850_1024

private theorem prefix_6942_4850_1536 :
    (∑ d∈Finset.range 1536,localSlice 6942 4850 d)=638256104590208 := by
  exact sum_add (localSlice 6942 4850) 1280 256 _ _ prefix_6942_4850_1280 chunk_6942_4850_1280

private theorem prefix_6942_4850_1792 :
    (∑ d∈Finset.range 1792,localSlice 6942 4850 d)=711988351361728 := by
  exact sum_add (localSlice 6942 4850) 1536 256 _ _ prefix_6942_4850_1536 chunk_6942_4850_1536

private theorem prefix_6942_4850_2048 :
    (∑ d∈Finset.range 2048,localSlice 6942 4850 d)=777699319986688 := by
  exact sum_add (localSlice 6942 4850) 1792 256 _ _ prefix_6942_4850_1792 chunk_6942_4850_1792

private theorem prefix_6942_4850_2304 :
    (∑ d∈Finset.range 2304,localSlice 6942 4850 d)=835868914340160 := by
  exact sum_add (localSlice 6942 4850) 2048 256 _ _ prefix_6942_4850_2048 chunk_6942_4850_2048

private theorem prefix_6942_4850_2560 :
    (∑ d∈Finset.range 2560,localSlice 6942 4850 d)=886972743329920 := by
  exact sum_add (localSlice 6942 4850) 2304 256 _ _ prefix_6942_4850_2304 chunk_6942_4850_2304

private theorem prefix_6942_4850_2816 :
    (∑ d∈Finset.range 2816,localSlice 6942 4850 d)=931482120896448 := by
  exact sum_add (localSlice 6942 4850) 2560 256 _ _ prefix_6942_4850_2560 chunk_6942_4850_2560

private theorem prefix_6942_4850_3072 :
    (∑ d∈Finset.range 3072,localSlice 6942 4850 d)=969864066012928 := by
  exact sum_add (localSlice 6942 4850) 2816 256 _ _ prefix_6942_4850_2816 chunk_6942_4850_2816

private theorem prefix_6942_4850_3328 :
    (∑ d∈Finset.range 3328,localSlice 6942 4850 d)=1002581302685248 := by
  exact sum_add (localSlice 6942 4850) 3072 256 _ _ prefix_6942_4850_3072 chunk_6942_4850_3072

private theorem prefix_6942_4850_3584 :
    (∑ d∈Finset.range 3584,localSlice 6942 4850 d)=1030092259952000 := by
  exact sum_add (localSlice 6942 4850) 3328 256 _ _ prefix_6942_4850_3328 chunk_6942_4850_3328

private theorem prefix_6942_4850_3840 :
    (∑ d∈Finset.range 3840,localSlice 6942 4850 d)=1052851071884480 := by
  exact sum_add (localSlice 6942 4850) 3584 256 _ _ prefix_6942_4850_3584 chunk_6942_4850_3584

private theorem prefix_6942_4850_4096 :
    (∑ d∈Finset.range 4096,localSlice 6942 4850 d)=1071307577586688 := by
  exact sum_add (localSlice 6942 4850) 3840 256 _ _ prefix_6942_4850_3840 chunk_6942_4850_3840

private theorem prefix_6942_4850_4352 :
    (∑ d∈Finset.range 4352,localSlice 6942 4850 d)=1085907321195328 := by
  exact sum_add (localSlice 6942 4850) 4096 256 _ _ prefix_6942_4850_4096 chunk_6942_4850_4096

private theorem prefix_6942_4850_4608 :
    (∑ d∈Finset.range 4608,localSlice 6942 4850 d)=1097091551879808 := by
  exact sum_add (localSlice 6942 4850) 4352 256 _ _ prefix_6942_4850_4352 chunk_6942_4850_4352

private theorem prefix_6942_4850_4851 :
    (∑ d∈Finset.range 4851,localSlice 6942 4850 d)=1104931866141532 := by
  exact sum_add (localSlice 6942 4850) 4608 243 _ _ prefix_6942_4850_4608 chunk_6942_4850_4608

theorem moment_6942_4850 : localMoment 6942 4850=1104931866141532 :=
  prefix_6942_4850_4851

theorem rank_8600_4850 : rankKerD 8600 4850 = 276631109325 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_8600_4850_0 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (0+d)) = 218425231818560 := by decide +kernel

private theorem chunk_8600_4850_256 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (256+d)) = 203086250049344 := by decide +kernel

private theorem chunk_8600_4850_512 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (512+d)) = 188336391831360 := by decide +kernel

private theorem chunk_8600_4850_768 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (768+d)) = 174171362197312 := by decide +kernel

private theorem chunk_8600_4850_1024 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (1024+d)) = 160586866179904 := by decide +kernel

private theorem chunk_8600_4850_1280 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (1280+d)) = 147578608811840 := by decide +kernel

private theorem chunk_8600_4850_1536 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (1536+d)) = 135142295125824 := by decide +kernel

private theorem chunk_8600_4850_1792 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (1792+d)) = 123273630154560 := by decide +kernel

private theorem chunk_8600_4850_2048 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (2048+d)) = 111968318930752 := by decide +kernel

private theorem chunk_8600_4850_2304 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (2304+d)) = 101222066487104 := by decide +kernel

private theorem chunk_8600_4850_2560 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (2560+d)) = 91030577856320 := by decide +kernel

private theorem chunk_8600_4850_2816 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (2816+d)) = 81389558071104 := by decide +kernel

private theorem chunk_8600_4850_3072 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (3072+d)) = 72294712164160 := by decide +kernel

private theorem chunk_8600_4850_3328 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (3328+d)) = 63741745168192 := by decide +kernel

private theorem chunk_8600_4850_3584 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (3584+d)) = 55726362115904 := by decide +kernel

private theorem chunk_8600_4850_3840 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (3840+d)) = 48244268040000 := by decide +kernel

private theorem chunk_8600_4850_4096 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (4096+d)) = 41291167973184 := by decide +kernel

private theorem chunk_8600_4850_4352 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 (4352+d)) = 34862766948160 := by decide +kernel

private theorem chunk_8600_4850_4608 :
    (∑ d∈Finset.range 243,localSlice 8600 4850 (4608+d)) = 27567037475516 := by decide +kernel

private theorem prefix_8600_4850_256 :
    (∑ d∈Finset.range 256,localSlice 8600 4850 d)=218425231818560 := by
  simpa only [Nat.zero_add] using chunk_8600_4850_0

private theorem prefix_8600_4850_512 :
    (∑ d∈Finset.range 512,localSlice 8600 4850 d)=421511481867904 := by
  exact sum_add (localSlice 8600 4850) 256 256 _ _ prefix_8600_4850_256 chunk_8600_4850_256

private theorem prefix_8600_4850_768 :
    (∑ d∈Finset.range 768,localSlice 8600 4850 d)=609847873699264 := by
  exact sum_add (localSlice 8600 4850) 512 256 _ _ prefix_8600_4850_512 chunk_8600_4850_512

private theorem prefix_8600_4850_1024 :
    (∑ d∈Finset.range 1024,localSlice 8600 4850 d)=784019235896576 := by
  exact sum_add (localSlice 8600 4850) 768 256 _ _ prefix_8600_4850_768 chunk_8600_4850_768

private theorem prefix_8600_4850_1280 :
    (∑ d∈Finset.range 1280,localSlice 8600 4850 d)=944606102076480 := by
  exact sum_add (localSlice 8600 4850) 1024 256 _ _ prefix_8600_4850_1024 chunk_8600_4850_1024

private theorem prefix_8600_4850_1536 :
    (∑ d∈Finset.range 1536,localSlice 8600 4850 d)=1092184710888320 := by
  exact sum_add (localSlice 8600 4850) 1280 256 _ _ prefix_8600_4850_1280 chunk_8600_4850_1280

private theorem prefix_8600_4850_1792 :
    (∑ d∈Finset.range 1792,localSlice 8600 4850 d)=1227327006014144 := by
  exact sum_add (localSlice 8600 4850) 1536 256 _ _ prefix_8600_4850_1536 chunk_8600_4850_1536

private theorem prefix_8600_4850_2048 :
    (∑ d∈Finset.range 2048,localSlice 8600 4850 d)=1350600636168704 := by
  exact sum_add (localSlice 8600 4850) 1792 256 _ _ prefix_8600_4850_1792 chunk_8600_4850_1792

private theorem prefix_8600_4850_2304 :
    (∑ d∈Finset.range 2304,localSlice 8600 4850 d)=1462568955099456 := by
  exact sum_add (localSlice 8600 4850) 2048 256 _ _ prefix_8600_4850_2048 chunk_8600_4850_2048

private theorem prefix_8600_4850_2560 :
    (∑ d∈Finset.range 2560,localSlice 8600 4850 d)=1563791021586560 := by
  exact sum_add (localSlice 8600 4850) 2304 256 _ _ prefix_8600_4850_2304 chunk_8600_4850_2304

private theorem prefix_8600_4850_2816 :
    (∑ d∈Finset.range 2816,localSlice 8600 4850 d)=1654821599442880 := by
  exact sum_add (localSlice 8600 4850) 2560 256 _ _ prefix_8600_4850_2560 chunk_8600_4850_2560

private theorem prefix_8600_4850_3072 :
    (∑ d∈Finset.range 3072,localSlice 8600 4850 d)=1736211157513984 := by
  exact sum_add (localSlice 8600 4850) 2816 256 _ _ prefix_8600_4850_2816 chunk_8600_4850_2816

private theorem prefix_8600_4850_3328 :
    (∑ d∈Finset.range 3328,localSlice 8600 4850 d)=1808505869678144 := by
  exact sum_add (localSlice 8600 4850) 3072 256 _ _ prefix_8600_4850_3072 chunk_8600_4850_3072

private theorem prefix_8600_4850_3584 :
    (∑ d∈Finset.range 3584,localSlice 8600 4850 d)=1872247614846336 := by
  exact sum_add (localSlice 8600 4850) 3328 256 _ _ prefix_8600_4850_3328 chunk_8600_4850_3328

private theorem prefix_8600_4850_3840 :
    (∑ d∈Finset.range 3840,localSlice 8600 4850 d)=1927973976962240 := by
  exact sum_add (localSlice 8600 4850) 3584 256 _ _ prefix_8600_4850_3584 chunk_8600_4850_3584

private theorem prefix_8600_4850_4096 :
    (∑ d∈Finset.range 4096,localSlice 8600 4850 d)=1976218245002240 := by
  exact sum_add (localSlice 8600 4850) 3840 256 _ _ prefix_8600_4850_3840 chunk_8600_4850_3840

private theorem prefix_8600_4850_4352 :
    (∑ d∈Finset.range 4352,localSlice 8600 4850 d)=2017509412975424 := by
  exact sum_add (localSlice 8600 4850) 4096 256 _ _ prefix_8600_4850_4096 chunk_8600_4850_4096

private theorem prefix_8600_4850_4608 :
    (∑ d∈Finset.range 4608,localSlice 8600 4850 d)=2052372179923584 := by
  exact sum_add (localSlice 8600 4850) 4352 256 _ _ prefix_8600_4850_4352 chunk_8600_4850_4352

private theorem prefix_8600_4850_4851 :
    (∑ d∈Finset.range 4851,localSlice 8600 4850 d)=2079939217399100 := by
  exact sum_add (localSlice 8600 4850) 4608 243 _ _ prefix_8600_4850_4608 chunk_8600_4850_4608

theorem moment_8600_4850 : localMoment 8600 4850=2079939217399100 :=
  prefix_8600_4850_4851

theorem rank_6850_4849 : rankKerD 6850 4849 = 166038192775 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6850_4849_0 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (0+d)) = 128177429099840 := by decide +kernel

private theorem chunk_6850_4849_256 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (256+d)) = 117407881884992 := by decide +kernel

private theorem chunk_6850_4849_512 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (512+d)) = 107139344282944 := by decide +kernel

private theorem chunk_6850_4849_768 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (768+d)) = 97367521326400 := by decide +kernel

private theorem chunk_6850_4849_1024 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (1024+d)) = 88088118048064 := by decide +kernel

private theorem chunk_6850_4849_1280 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (1280+d)) = 79296839480640 := by decide +kernel

private theorem chunk_6850_4849_1536 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (1536+d)) = 70989390656832 := by decide +kernel

private theorem chunk_6850_4849_1792 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (1792+d)) = 63161476609344 := by decide +kernel

private theorem chunk_6850_4849_2048 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (2048+d)) = 55808802370880 := by decide +kernel

private theorem chunk_6850_4849_2304 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (2304+d)) = 48927072974144 := by decide +kernel

private theorem chunk_6850_4849_2560 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (2560+d)) = 42511993451840 := by decide +kernel

private theorem chunk_6850_4849_2816 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (2816+d)) = 36559268836672 := by decide +kernel

private theorem chunk_6850_4849_3072 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (3072+d)) = 31064604161344 := by decide +kernel

private theorem chunk_6850_4849_3328 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (3328+d)) = 26023704458560 := by decide +kernel

private theorem chunk_6850_4849_3584 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (3584+d)) = 21432274761024 := by decide +kernel

private theorem chunk_6850_4849_3840 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (3840+d)) = 17286020101440 := by decide +kernel

private theorem chunk_6850_4849_4096 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (4096+d)) = 13580645512512 := by decide +kernel

private theorem chunk_6850_4849_4352 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 (4352+d)) = 10311856026944 := by decide +kernel

private theorem chunk_6850_4849_4608 :
    (∑ d∈Finset.range 242,localSlice 6850 4849 (4608+d)) = 7120302894884 := by decide +kernel

private theorem prefix_6850_4849_256 :
    (∑ d∈Finset.range 256,localSlice 6850 4849 d)=128177429099840 := by
  simpa only [Nat.zero_add] using chunk_6850_4849_0

private theorem prefix_6850_4849_512 :
    (∑ d∈Finset.range 512,localSlice 6850 4849 d)=245585310984832 := by
  exact sum_add (localSlice 6850 4849) 256 256 _ _ prefix_6850_4849_256 chunk_6850_4849_256

private theorem prefix_6850_4849_768 :
    (∑ d∈Finset.range 768,localSlice 6850 4849 d)=352724655267776 := by
  exact sum_add (localSlice 6850 4849) 512 256 _ _ prefix_6850_4849_512 chunk_6850_4849_512

private theorem prefix_6850_4849_1024 :
    (∑ d∈Finset.range 1024,localSlice 6850 4849 d)=450092176594176 := by
  exact sum_add (localSlice 6850 4849) 768 256 _ _ prefix_6850_4849_768 chunk_6850_4849_768

private theorem prefix_6850_4849_1280 :
    (∑ d∈Finset.range 1280,localSlice 6850 4849 d)=538180294642240 := by
  exact sum_add (localSlice 6850 4849) 1024 256 _ _ prefix_6850_4849_1024 chunk_6850_4849_1024

private theorem prefix_6850_4849_1536 :
    (∑ d∈Finset.range 1536,localSlice 6850 4849 d)=617477134122880 := by
  exact sum_add (localSlice 6850 4849) 1280 256 _ _ prefix_6850_4849_1280 chunk_6850_4849_1280

private theorem prefix_6850_4849_1792 :
    (∑ d∈Finset.range 1792,localSlice 6850 4849 d)=688466524779712 := by
  exact sum_add (localSlice 6850 4849) 1536 256 _ _ prefix_6850_4849_1536 chunk_6850_4849_1536

private theorem prefix_6850_4849_2048 :
    (∑ d∈Finset.range 2048,localSlice 6850 4849 d)=751628001389056 := by
  exact sum_add (localSlice 6850 4849) 1792 256 _ _ prefix_6850_4849_1792 chunk_6850_4849_1792

private theorem prefix_6850_4849_2304 :
    (∑ d∈Finset.range 2304,localSlice 6850 4849 d)=807436803759936 := by
  exact sum_add (localSlice 6850 4849) 2048 256 _ _ prefix_6850_4849_2048 chunk_6850_4849_2048

private theorem prefix_6850_4849_2560 :
    (∑ d∈Finset.range 2560,localSlice 6850 4849 d)=856363876734080 := by
  exact sum_add (localSlice 6850 4849) 2304 256 _ _ prefix_6850_4849_2304 chunk_6850_4849_2304

private theorem prefix_6850_4849_2816 :
    (∑ d∈Finset.range 2816,localSlice 6850 4849 d)=898875870185920 := by
  exact sum_add (localSlice 6850 4849) 2560 256 _ _ prefix_6850_4849_2560 chunk_6850_4849_2560

private theorem prefix_6850_4849_3072 :
    (∑ d∈Finset.range 3072,localSlice 6850 4849 d)=935435139022592 := by
  exact sum_add (localSlice 6850 4849) 2816 256 _ _ prefix_6850_4849_2816 chunk_6850_4849_2816

private theorem prefix_6850_4849_3328 :
    (∑ d∈Finset.range 3328,localSlice 6850 4849 d)=966499743183936 := by
  exact sum_add (localSlice 6850 4849) 3072 256 _ _ prefix_6850_4849_3072 chunk_6850_4849_3072

private theorem prefix_6850_4849_3584 :
    (∑ d∈Finset.range 3584,localSlice 6850 4849 d)=992523447642496 := by
  exact sum_add (localSlice 6850 4849) 3328 256 _ _ prefix_6850_4849_3328 chunk_6850_4849_3328

private theorem prefix_6850_4849_3840 :
    (∑ d∈Finset.range 3840,localSlice 6850 4849 d)=1013955722403520 := by
  exact sum_add (localSlice 6850 4849) 3584 256 _ _ prefix_6850_4849_3584 chunk_6850_4849_3584

private theorem prefix_6850_4849_4096 :
    (∑ d∈Finset.range 4096,localSlice 6850 4849 d)=1031241742504960 := by
  exact sum_add (localSlice 6850 4849) 3840 256 _ _ prefix_6850_4849_3840 chunk_6850_4849_3840

private theorem prefix_6850_4849_4352 :
    (∑ d∈Finset.range 4352,localSlice 6850 4849 d)=1044822388017472 := by
  exact sum_add (localSlice 6850 4849) 4096 256 _ _ prefix_6850_4849_4096 chunk_6850_4849_4096

private theorem prefix_6850_4849_4608 :
    (∑ d∈Finset.range 4608,localSlice 6850 4849 d)=1055134244044416 := by
  exact sum_add (localSlice 6850 4849) 4352 256 _ _ prefix_6850_4849_4352 chunk_6850_4849_4352

private theorem prefix_6850_4849_4850 :
    (∑ d∈Finset.range 4850,localSlice 6850 4849 d)=1062254546939300 := by
  exact sum_add (localSlice 6850 4849) 4608 242 _ _ prefix_6850_4849_4608 chunk_6850_4849_4608

theorem moment_6850_4849 : localMoment 6850 4849=1062254546939300 :=
  prefix_6850_4849_4850

theorem rank_6849_4849 : rankKerD 6849 4849 = 165983513450 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6849_4849_0 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (0+d)) = 128134598276032 := by decide +kernel

private theorem chunk_6849_4849_256 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (256+d)) = 117367431852992 := by decide +kernel

private theorem chunk_6849_4849_512 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (512+d)) = 107101224711104 := by decide +kernel

private theorem chunk_6849_4849_768 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (768+d)) = 97331681883072 := by decide +kernel

private theorem chunk_6849_4849_1024 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (1024+d)) = 88054508401600 := by decide +kernel

private theorem chunk_6849_4849_1280 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (1280+d)) = 79265409299392 := by decide +kernel

private theorem chunk_6849_4849_1536 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (1536+d)) = 70960089609152 := by decide +kernel

private theorem chunk_6849_4849_1792 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (1792+d)) = 63134254363584 := by decide +kernel

private theorem chunk_6849_4849_2048 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (2048+d)) = 55783608595392 := by decide +kernel

private theorem chunk_6849_4849_2304 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (2304+d)) = 48903857337280 := by decide +kernel

private theorem chunk_6849_4849_2560 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (2560+d)) = 42490705621952 := by decide +kernel

private theorem chunk_6849_4849_2816 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (2816+d)) = 36539858482112 := by decide +kernel

private theorem chunk_6849_4849_3072 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (3072+d)) = 31047020950464 := by decide +kernel

private theorem chunk_6849_4849_3328 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (3328+d)) = 26007898059712 := by decide +kernel

private theorem chunk_6849_4849_3584 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (3584+d)) = 21418194842560 := by decide +kernel

private theorem chunk_6849_4849_3840 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (3840+d)) = 17273616331712 := by decide +kernel

private theorem chunk_6849_4849_4096 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (4096+d)) = 13569867559872 := by decide +kernel

private theorem chunk_6849_4849_4352 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 (4352+d)) = 10302653559744 := by decide +kernel

private theorem chunk_6849_4849_4608 :
    (∑ d∈Finset.range 242,localSlice 6849 4849 (4608+d)) = 7113020553397 := by decide +kernel

private theorem prefix_6849_4849_256 :
    (∑ d∈Finset.range 256,localSlice 6849 4849 d)=128134598276032 := by
  simpa only [Nat.zero_add] using chunk_6849_4849_0

private theorem prefix_6849_4849_512 :
    (∑ d∈Finset.range 512,localSlice 6849 4849 d)=245502030129024 := by
  exact sum_add (localSlice 6849 4849) 256 256 _ _ prefix_6849_4849_256 chunk_6849_4849_256

private theorem prefix_6849_4849_768 :
    (∑ d∈Finset.range 768,localSlice 6849 4849 d)=352603254840128 := by
  exact sum_add (localSlice 6849 4849) 512 256 _ _ prefix_6849_4849_512 chunk_6849_4849_512

private theorem prefix_6849_4849_1024 :
    (∑ d∈Finset.range 1024,localSlice 6849 4849 d)=449934936723200 := by
  exact sum_add (localSlice 6849 4849) 768 256 _ _ prefix_6849_4849_768 chunk_6849_4849_768

private theorem prefix_6849_4849_1280 :
    (∑ d∈Finset.range 1280,localSlice 6849 4849 d)=537989445124800 := by
  exact sum_add (localSlice 6849 4849) 1024 256 _ _ prefix_6849_4849_1024 chunk_6849_4849_1024

private theorem prefix_6849_4849_1536 :
    (∑ d∈Finset.range 1536,localSlice 6849 4849 d)=617254854424192 := by
  exact sum_add (localSlice 6849 4849) 1280 256 _ _ prefix_6849_4849_1280 chunk_6849_4849_1280

private theorem prefix_6849_4849_1792 :
    (∑ d∈Finset.range 1792,localSlice 6849 4849 d)=688214944033344 := by
  exact sum_add (localSlice 6849 4849) 1536 256 _ _ prefix_6849_4849_1536 chunk_6849_4849_1536

private theorem prefix_6849_4849_2048 :
    (∑ d∈Finset.range 2048,localSlice 6849 4849 d)=751349198396928 := by
  exact sum_add (localSlice 6849 4849) 1792 256 _ _ prefix_6849_4849_1792 chunk_6849_4849_1792

private theorem prefix_6849_4849_2304 :
    (∑ d∈Finset.range 2304,localSlice 6849 4849 d)=807132806992320 := by
  exact sum_add (localSlice 6849 4849) 2048 256 _ _ prefix_6849_4849_2048 chunk_6849_4849_2048

private theorem prefix_6849_4849_2560 :
    (∑ d∈Finset.range 2560,localSlice 6849 4849 d)=856036664329600 := by
  exact sum_add (localSlice 6849 4849) 2304 256 _ _ prefix_6849_4849_2304 chunk_6849_4849_2304

private theorem prefix_6849_4849_2816 :
    (∑ d∈Finset.range 2816,localSlice 6849 4849 d)=898527369951552 := by
  exact sum_add (localSlice 6849 4849) 2560 256 _ _ prefix_6849_4849_2560 chunk_6849_4849_2560

private theorem prefix_6849_4849_3072 :
    (∑ d∈Finset.range 3072,localSlice 6849 4849 d)=935067228433664 := by
  exact sum_add (localSlice 6849 4849) 2816 256 _ _ prefix_6849_4849_2816 chunk_6849_4849_2816

private theorem prefix_6849_4849_3328 :
    (∑ d∈Finset.range 3328,localSlice 6849 4849 d)=966114249384128 := by
  exact sum_add (localSlice 6849 4849) 3072 256 _ _ prefix_6849_4849_3072 chunk_6849_4849_3072

private theorem prefix_6849_4849_3584 :
    (∑ d∈Finset.range 3584,localSlice 6849 4849 d)=992122147443840 := by
  exact sum_add (localSlice 6849 4849) 3328 256 _ _ prefix_6849_4849_3328 chunk_6849_4849_3328

private theorem prefix_6849_4849_3840 :
    (∑ d∈Finset.range 3840,localSlice 6849 4849 d)=1013540342286400 := by
  exact sum_add (localSlice 6849 4849) 3584 256 _ _ prefix_6849_4849_3584 chunk_6849_4849_3584

private theorem prefix_6849_4849_4096 :
    (∑ d∈Finset.range 4096,localSlice 6849 4849 d)=1030813958618112 := by
  exact sum_add (localSlice 6849 4849) 3840 256 _ _ prefix_6849_4849_3840 chunk_6849_4849_3840

private theorem prefix_6849_4849_4352 :
    (∑ d∈Finset.range 4352,localSlice 6849 4849 d)=1044383826177984 := by
  exact sum_add (localSlice 6849 4849) 4096 256 _ _ prefix_6849_4849_4096 chunk_6849_4849_4096

private theorem prefix_6849_4849_4608 :
    (∑ d∈Finset.range 4608,localSlice 6849 4849 d)=1054686479737728 := by
  exact sum_add (localSlice 6849 4849) 4352 256 _ _ prefix_6849_4849_4352 chunk_6849_4849_4352

private theorem prefix_6849_4849_4850 :
    (∑ d∈Finset.range 4850,localSlice 6849 4849 d)=1061799500291125 := by
  exact sum_add (localSlice 6849 4849) 4608 242 _ _ prefix_6849_4849_4608 chunk_6849_4849_4608

theorem moment_6849_4849 : localMoment 6849 4849=1061799500291125 :=
  prefix_6849_4849_4850

theorem rank_6941_4849 : rankKerD 6941 4849 = 171054611364 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6941_4849_0 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (0+d)) = 132114369874880 := by decide +kernel

private theorem chunk_6941_4849_256 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (256+d)) = 121127073270720 := by decide +kernel

private theorem chunk_6941_4849_512 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (512+d)) = 110645366459328 := by decide +kernel

private theorem chunk_6941_4849_768 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (768+d)) = 100664954473408 := by decide +kernel

private theorem chunk_6941_4849_1024 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (1024+d)) = 91181542345664 := by decide +kernel

private theorem chunk_6941_4849_1280 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (1280+d)) = 82190835108800 := by decide +kernel

private theorem chunk_6941_4849_1536 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (1536+d)) = 73688537795520 := by decide +kernel

private theorem chunk_6941_4849_1792 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (1792+d)) = 65670355438528 := by decide +kernel

private theorem chunk_6941_4849_2048 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (2048+d)) = 58131993070528 := by decide +kernel

private theorem chunk_6941_4849_2304 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (2304+d)) = 51069155724224 := by decide +kernel

private theorem chunk_6941_4849_2560 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (2560+d)) = 44477548432320 := by decide +kernel

private theorem chunk_6941_4849_2816 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (2816+d)) = 38352876227520 := by decide +kernel

private theorem chunk_6941_4849_3072 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (3072+d)) = 32690844142528 := by decide +kernel

private theorem chunk_6941_4849_3328 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (3328+d)) = 27487157210048 := by decide +kernel

private theorem chunk_6941_4849_3584 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (3584+d)) = 22737520462784 := by decide +kernel

private theorem chunk_6941_4849_3840 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (3840+d)) = 18437638933440 := by decide +kernel

private theorem chunk_6941_4849_4096 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (4096+d)) = 14583217654720 := by decide +kernel

private theorem chunk_6941_4849_4352 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 (4352+d)) = 11169961659328 := by decide +kernel

private theorem chunk_6941_4849_4608 :
    (∑ d∈Finset.range 242,localSlice 6941 4849 (4608+d)) = 7801499831577 := by decide +kernel

private theorem prefix_6941_4849_256 :
    (∑ d∈Finset.range 256,localSlice 6941 4849 d)=132114369874880 := by
  simpa only [Nat.zero_add] using chunk_6941_4849_0

private theorem prefix_6941_4849_512 :
    (∑ d∈Finset.range 512,localSlice 6941 4849 d)=253241443145600 := by
  exact sum_add (localSlice 6941 4849) 256 256 _ _ prefix_6941_4849_256 chunk_6941_4849_256

private theorem prefix_6941_4849_768 :
    (∑ d∈Finset.range 768,localSlice 6941 4849 d)=363886809604928 := by
  exact sum_add (localSlice 6941 4849) 512 256 _ _ prefix_6941_4849_512 chunk_6941_4849_512

private theorem prefix_6941_4849_1024 :
    (∑ d∈Finset.range 1024,localSlice 6941 4849 d)=464551764078336 := by
  exact sum_add (localSlice 6941 4849) 768 256 _ _ prefix_6941_4849_768 chunk_6941_4849_768

private theorem prefix_6941_4849_1280 :
    (∑ d∈Finset.range 1280,localSlice 6941 4849 d)=555733306424000 := by
  exact sum_add (localSlice 6941 4849) 1024 256 _ _ prefix_6941_4849_1024 chunk_6941_4849_1024

private theorem prefix_6941_4849_1536 :
    (∑ d∈Finset.range 1536,localSlice 6941 4849 d)=637924141532800 := by
  exact sum_add (localSlice 6941 4849) 1280 256 _ _ prefix_6941_4849_1280 chunk_6941_4849_1280

private theorem prefix_6941_4849_1792 :
    (∑ d∈Finset.range 1792,localSlice 6941 4849 d)=711612679328320 := by
  exact sum_add (localSlice 6941 4849) 1536 256 _ _ prefix_6941_4849_1536 chunk_6941_4849_1536

private theorem prefix_6941_4849_2048 :
    (∑ d∈Finset.range 2048,localSlice 6941 4849 d)=777283034766848 := by
  exact sum_add (localSlice 6941 4849) 1792 256 _ _ prefix_6941_4849_1792 chunk_6941_4849_1792

private theorem prefix_6941_4849_2304 :
    (∑ d∈Finset.range 2304,localSlice 6941 4849 d)=835415027837376 := by
  exact sum_add (localSlice 6941 4849) 2048 256 _ _ prefix_6941_4849_2048 chunk_6941_4849_2048

private theorem prefix_6941_4849_2560 :
    (∑ d∈Finset.range 2560,localSlice 6941 4849 d)=886484183561600 := by
  exact sum_add (localSlice 6941 4849) 2304 256 _ _ prefix_6941_4849_2304 chunk_6941_4849_2304

private theorem prefix_6941_4849_2816 :
    (∑ d∈Finset.range 2816,localSlice 6941 4849 d)=930961731993920 := by
  exact sum_add (localSlice 6941 4849) 2560 256 _ _ prefix_6941_4849_2560 chunk_6941_4849_2560

private theorem prefix_6941_4849_3072 :
    (∑ d∈Finset.range 3072,localSlice 6941 4849 d)=969314608221440 := by
  exact sum_add (localSlice 6941 4849) 2816 256 _ _ prefix_6941_4849_2816 chunk_6941_4849_2816

private theorem prefix_6941_4849_3328 :
    (∑ d∈Finset.range 3328,localSlice 6941 4849 d)=1002005452363968 := by
  exact sum_add (localSlice 6941 4849) 3072 256 _ _ prefix_6941_4849_3072 chunk_6941_4849_3072

private theorem prefix_6941_4849_3584 :
    (∑ d∈Finset.range 3584,localSlice 6941 4849 d)=1029492609574016 := by
  exact sum_add (localSlice 6941 4849) 3328 256 _ _ prefix_6941_4849_3328 chunk_6941_4849_3328

private theorem prefix_6941_4849_3840 :
    (∑ d∈Finset.range 3840,localSlice 6941 4849 d)=1052230130036800 := by
  exact sum_add (localSlice 6941 4849) 3584 256 _ _ prefix_6941_4849_3584 chunk_6941_4849_3584

private theorem prefix_6941_4849_4096 :
    (∑ d∈Finset.range 4096,localSlice 6941 4849 d)=1070667768970240 := by
  exact sum_add (localSlice 6941 4849) 3840 256 _ _ prefix_6941_4849_3840 chunk_6941_4849_3840

private theorem prefix_6941_4849_4352 :
    (∑ d∈Finset.range 4352,localSlice 6941 4849 d)=1085250986624960 := by
  exact sum_add (localSlice 6941 4849) 4096 256 _ _ prefix_6941_4849_4096 chunk_6941_4849_4096

private theorem prefix_6941_4849_4608 :
    (∑ d∈Finset.range 4608,localSlice 6941 4849 d)=1096420948284288 := by
  exact sum_add (localSlice 6941 4849) 4352 256 _ _ prefix_6941_4849_4352 chunk_6941_4849_4352

private theorem prefix_6941_4849_4850 :
    (∑ d∈Finset.range 4850,localSlice 6941 4849 d)=1104222448115865 := by
  exact sum_add (localSlice 6941 4849) 4608 242 _ _ prefix_6941_4849_4608 chunk_6941_4849_4608

theorem moment_6941_4849 : localMoment 6941 4849=1104222448115865 :=
  prefix_6941_4849_4850

theorem rank_6848_4849 : rankKerD 6848 4849 = 165928843824 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_6848_4849_0 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (0+d)) = 128091776817472 := by decide +kernel

private theorem chunk_6848_4849_256 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (256+d)) = 117326990924096 := by decide +kernel

private theorem chunk_6848_4849_512 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (512+d)) = 107063113980224 := by decide +kernel

private theorem chunk_6848_4849_768 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (768+d)) = 97295851018560 := by decide +kernel

private theorem chunk_6848_4849_1024 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (1024+d)) = 88020907071808 := by decide +kernel

private theorem chunk_6848_4849_1280 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (1280+d)) = 79233987172672 := by decide +kernel

private theorem chunk_6848_4849_1536 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (1536+d)) = 70930796353856 := by decide +kernel

private theorem chunk_6848_4849_1792 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (1792+d)) = 63107039648064 := by decide +kernel

private theorem chunk_6848_4849_2048 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (2048+d)) = 55758422088000 := by decide +kernel

private theorem chunk_6848_4849_2304 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (2304+d)) = 48880648706368 := by decide +kernel

private theorem chunk_6848_4849_2560 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (2560+d)) = 42469424535872 := by decide +kernel

private theorem chunk_6848_4849_2816 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (2816+d)) = 36520454609216 := by decide +kernel

private theorem chunk_6848_4849_3072 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (3072+d)) = 31029443959104 := by decide +kernel

private theorem chunk_6848_4849_3328 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (3328+d)) = 25992097618240 := by decide +kernel

private theorem chunk_6848_4849_3584 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (3584+d)) = 21404120619328 := by decide +kernel

private theorem chunk_6848_4849_3840 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (3840+d)) = 17261217995072 := by decide +kernel

private theorem chunk_6848_4849_4096 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (4096+d)) = 13559094778176 := by decide +kernel

private theorem chunk_6848_4849_4352 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 (4352+d)) = 10293456001344 := by decide +kernel

private theorem chunk_6848_4849_4608 :
    (∑ d∈Finset.range 242,localSlice 6848 4849 (4608+d)) = 7105742602380 := by decide +kernel

private theorem prefix_6848_4849_256 :
    (∑ d∈Finset.range 256,localSlice 6848 4849 d)=128091776817472 := by
  simpa only [Nat.zero_add] using chunk_6848_4849_0

private theorem prefix_6848_4849_512 :
    (∑ d∈Finset.range 512,localSlice 6848 4849 d)=245418767741568 := by
  exact sum_add (localSlice 6848 4849) 256 256 _ _ prefix_6848_4849_256 chunk_6848_4849_256

private theorem prefix_6848_4849_768 :
    (∑ d∈Finset.range 768,localSlice 6848 4849 d)=352481881721792 := by
  exact sum_add (localSlice 6848 4849) 512 256 _ _ prefix_6848_4849_512 chunk_6848_4849_512

private theorem prefix_6848_4849_1024 :
    (∑ d∈Finset.range 1024,localSlice 6848 4849 d)=449777732740352 := by
  exact sum_add (localSlice 6848 4849) 768 256 _ _ prefix_6848_4849_768 chunk_6848_4849_768

private theorem prefix_6848_4849_1280 :
    (∑ d∈Finset.range 1280,localSlice 6848 4849 d)=537798639812160 := by
  exact sum_add (localSlice 6848 4849) 1024 256 _ _ prefix_6848_4849_1024 chunk_6848_4849_1024

private theorem prefix_6848_4849_1536 :
    (∑ d∈Finset.range 1536,localSlice 6848 4849 d)=617032626984832 := by
  exact sum_add (localSlice 6848 4849) 1280 256 _ _ prefix_6848_4849_1280 chunk_6848_4849_1280

private theorem prefix_6848_4849_1792 :
    (∑ d∈Finset.range 1792,localSlice 6848 4849 d)=687963423338688 := by
  exact sum_add (localSlice 6848 4849) 1536 256 _ _ prefix_6848_4849_1536 chunk_6848_4849_1536

private theorem prefix_6848_4849_2048 :
    (∑ d∈Finset.range 2048,localSlice 6848 4849 d)=751070462986752 := by
  exact sum_add (localSlice 6848 4849) 1792 256 _ _ prefix_6848_4849_1792 chunk_6848_4849_1792

private theorem prefix_6848_4849_2304 :
    (∑ d∈Finset.range 2304,localSlice 6848 4849 d)=806828885074752 := by
  exact sum_add (localSlice 6848 4849) 2048 256 _ _ prefix_6848_4849_2048 chunk_6848_4849_2048

private theorem prefix_6848_4849_2560 :
    (∑ d∈Finset.range 2560,localSlice 6848 4849 d)=855709533781120 := by
  exact sum_add (localSlice 6848 4849) 2304 256 _ _ prefix_6848_4849_2304 chunk_6848_4849_2304

private theorem prefix_6848_4849_2816 :
    (∑ d∈Finset.range 2816,localSlice 6848 4849 d)=898178958316992 := by
  exact sum_add (localSlice 6848 4849) 2560 256 _ _ prefix_6848_4849_2560 chunk_6848_4849_2560

private theorem prefix_6848_4849_3072 :
    (∑ d∈Finset.range 3072,localSlice 6848 4849 d)=934699412926208 := by
  exact sum_add (localSlice 6848 4849) 2816 256 _ _ prefix_6848_4849_2816 chunk_6848_4849_2816

private theorem prefix_6848_4849_3328 :
    (∑ d∈Finset.range 3328,localSlice 6848 4849 d)=965728856885312 := by
  exact sum_add (localSlice 6848 4849) 3072 256 _ _ prefix_6848_4849_3072 chunk_6848_4849_3072

private theorem prefix_6848_4849_3584 :
    (∑ d∈Finset.range 3584,localSlice 6848 4849 d)=991720954503552 := by
  exact sum_add (localSlice 6848 4849) 3328 256 _ _ prefix_6848_4849_3328 chunk_6848_4849_3328

private theorem prefix_6848_4849_3840 :
    (∑ d∈Finset.range 3840,localSlice 6848 4849 d)=1013125075122880 := by
  exact sum_add (localSlice 6848 4849) 3584 256 _ _ prefix_6848_4849_3584 chunk_6848_4849_3584

private theorem prefix_6848_4849_4096 :
    (∑ d∈Finset.range 4096,localSlice 6848 4849 d)=1030386293117952 := by
  exact sum_add (localSlice 6848 4849) 3840 256 _ _ prefix_6848_4849_3840 chunk_6848_4849_3840

private theorem prefix_6848_4849_4352 :
    (∑ d∈Finset.range 4352,localSlice 6848 4849 d)=1043945387896128 := by
  exact sum_add (localSlice 6848 4849) 4096 256 _ _ prefix_6848_4849_4096 chunk_6848_4849_4096

private theorem prefix_6848_4849_4608 :
    (∑ d∈Finset.range 4608,localSlice 6848 4849 d)=1054238843897472 := by
  exact sum_add (localSlice 6848 4849) 4352 256 _ _ prefix_6848_4849_4352 chunk_6848_4849_4352

private theorem prefix_6848_4849_4850 :
    (∑ d∈Finset.range 4850,localSlice 6848 4849 d)=1061344586499852 := by
  exact sum_add (localSlice 6848 4849) 4608 242 _ _ prefix_6848_4849_4608 chunk_6848_4849_4608

theorem moment_6848_4849 : localMoment 6848 4849=1061344586499852 :=
  prefix_6848_4849_4850

theorem rank_8598_4849 : rankKerD 8598 4849 = 276443796449 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_8598_4849_0 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (0+d)) = 218274769969472 := by decide +kernel

private theorem chunk_8598_4849_256 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (256+d)) = 202942878540096 := by decide +kernel

private theorem chunk_8598_4849_512 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (512+d)) = 188199976444224 := by decide +kernel

private theorem chunk_8598_4849_768 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (768+d)) = 174041768714560 := by decide +kernel

private theorem chunk_8598_4849_1024 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (1024+d)) = 160463960383808 := by decide +kernel

private theorem chunk_8598_4849_1280 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (1280+d)) = 147462256484672 := by decide +kernel

private theorem chunk_8598_4849_1536 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (1536+d)) = 135032362049856 := by decide +kernel

private theorem chunk_8598_4849_1792 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (1792+d)) = 123169982112064 := by decide +kernel

private theorem chunk_8598_4849_2048 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (2048+d)) = 111870821704000 := by decide +kernel

private theorem chunk_8598_4849_2304 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (2304+d)) = 101130585858368 := by decide +kernel

private theorem chunk_8598_4849_2560 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (2560+d)) = 90944979607872 := by decide +kernel

private theorem chunk_8598_4849_2816 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (2816+d)) = 81309707985216 := by decide +kernel

private theorem chunk_8598_4849_3072 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (3072+d)) = 72220476023104 := by decide +kernel

private theorem chunk_8598_4849_3328 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (3328+d)) = 63672988754240 := by decide +kernel

private theorem chunk_8598_4849_3584 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (3584+d)) = 55662951211328 := by decide +kernel

private theorem chunk_8598_4849_3840 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (3840+d)) = 48186068427072 := by decide +kernel

private theorem chunk_8598_4849_4096 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (4096+d)) = 41238045434176 := by decide +kernel

private theorem chunk_8598_4849_4352 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 (4352+d)) = 34814587265344 := by decide +kernel

private theorem chunk_8598_4849_4608 :
    (∑ d∈Finset.range 242,localSlice 8598 4849 (4608+d)) = 27422603159380 := by decide +kernel

private theorem prefix_8598_4849_256 :
    (∑ d∈Finset.range 256,localSlice 8598 4849 d)=218274769969472 := by
  simpa only [Nat.zero_add] using chunk_8598_4849_0

private theorem prefix_8598_4849_512 :
    (∑ d∈Finset.range 512,localSlice 8598 4849 d)=421217648509568 := by
  exact sum_add (localSlice 8598 4849) 256 256 _ _ prefix_8598_4849_256 chunk_8598_4849_256

private theorem prefix_8598_4849_768 :
    (∑ d∈Finset.range 768,localSlice 8598 4849 d)=609417624953792 := by
  exact sum_add (localSlice 8598 4849) 512 256 _ _ prefix_8598_4849_512 chunk_8598_4849_512

private theorem prefix_8598_4849_1024 :
    (∑ d∈Finset.range 1024,localSlice 8598 4849 d)=783459393668352 := by
  exact sum_add (localSlice 8598 4849) 768 256 _ _ prefix_8598_4849_768 chunk_8598_4849_768

private theorem prefix_8598_4849_1280 :
    (∑ d∈Finset.range 1280,localSlice 8598 4849 d)=943923354052160 := by
  exact sum_add (localSlice 8598 4849) 1024 256 _ _ prefix_8598_4849_1024 chunk_8598_4849_1024

private theorem prefix_8598_4849_1536 :
    (∑ d∈Finset.range 1536,localSlice 8598 4849 d)=1091385610536832 := by
  exact sum_add (localSlice 8598 4849) 1280 256 _ _ prefix_8598_4849_1280 chunk_8598_4849_1280

private theorem prefix_8598_4849_1792 :
    (∑ d∈Finset.range 1792,localSlice 8598 4849 d)=1226417972586688 := by
  exact sum_add (localSlice 8598 4849) 1536 256 _ _ prefix_8598_4849_1536 chunk_8598_4849_1536

private theorem prefix_8598_4849_2048 :
    (∑ d∈Finset.range 2048,localSlice 8598 4849 d)=1349587954698752 := by
  exact sum_add (localSlice 8598 4849) 1792 256 _ _ prefix_8598_4849_1792 chunk_8598_4849_1792

private theorem prefix_8598_4849_2304 :
    (∑ d∈Finset.range 2304,localSlice 8598 4849 d)=1461458776402752 := by
  exact sum_add (localSlice 8598 4849) 2048 256 _ _ prefix_8598_4849_2048 chunk_8598_4849_2048

private theorem prefix_8598_4849_2560 :
    (∑ d∈Finset.range 2560,localSlice 8598 4849 d)=1562589362261120 := by
  exact sum_add (localSlice 8598 4849) 2304 256 _ _ prefix_8598_4849_2304 chunk_8598_4849_2304

private theorem prefix_8598_4849_2816 :
    (∑ d∈Finset.range 2816,localSlice 8598 4849 d)=1653534341868992 := by
  exact sum_add (localSlice 8598 4849) 2560 256 _ _ prefix_8598_4849_2560 chunk_8598_4849_2560

private theorem prefix_8598_4849_3072 :
    (∑ d∈Finset.range 3072,localSlice 8598 4849 d)=1734844049854208 := by
  exact sum_add (localSlice 8598 4849) 2816 256 _ _ prefix_8598_4849_2816 chunk_8598_4849_2816

private theorem prefix_8598_4849_3328 :
    (∑ d∈Finset.range 3328,localSlice 8598 4849 d)=1807064525877312 := by
  exact sum_add (localSlice 8598 4849) 3072 256 _ _ prefix_8598_4849_3072 chunk_8598_4849_3072

private theorem prefix_8598_4849_3584 :
    (∑ d∈Finset.range 3584,localSlice 8598 4849 d)=1870737514631552 := by
  exact sum_add (localSlice 8598 4849) 3328 256 _ _ prefix_8598_4849_3328 chunk_8598_4849_3328

private theorem prefix_8598_4849_3840 :
    (∑ d∈Finset.range 3840,localSlice 8598 4849 d)=1926400465842880 := by
  exact sum_add (localSlice 8598 4849) 3584 256 _ _ prefix_8598_4849_3584 chunk_8598_4849_3584

private theorem prefix_8598_4849_4096 :
    (∑ d∈Finset.range 4096,localSlice 8598 4849 d)=1974586534269952 := by
  exact sum_add (localSlice 8598 4849) 3840 256 _ _ prefix_8598_4849_3840 chunk_8598_4849_3840

private theorem prefix_8598_4849_4352 :
    (∑ d∈Finset.range 4352,localSlice 8598 4849 d)=2015824579704128 := by
  exact sum_add (localSlice 8598 4849) 4096 256 _ _ prefix_8598_4849_4096 chunk_8598_4849_4096

private theorem prefix_8598_4849_4608 :
    (∑ d∈Finset.range 4608,localSlice 8598 4849 d)=2050639166969472 := by
  exact sum_add (localSlice 8598 4849) 4352 256 _ _ prefix_8598_4849_4352 chunk_8598_4849_4352

private theorem prefix_8598_4849_4850 :
    (∑ d∈Finset.range 4850,localSlice 8598 4849 d)=2078061770128852 := by
  exact sum_add (localSlice 8598 4849) 4608 242 _ _ prefix_8598_4849_4608 chunk_8598_4849_4608

theorem moment_8598_4849 : localMoment 8598 4849=2078061770128852 :=
  prefix_8598_4849_4850

theorem rank_8597_4849 : rankKerD 8597 4849 = 276372163272 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem chunk_8597_4849_0 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (0+d)) = 218214003379136 := by decide +kernel

private theorem chunk_8597_4849_256 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (256+d)) = 202884950969280 := by decide +kernel

private theorem chunk_8597_4849_512 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (512+d)) = 188144837561280 := by decide +kernel

private theorem chunk_8597_4849_768 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (768+d)) = 173989368187840 := by decide +kernel

private theorem chunk_8597_4849_1024 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (1024+d)) = 160414247881664 := by decide +kernel

private theorem chunk_8597_4849_1280 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (1280+d)) = 147415181675456 := by decide +kernel

private theorem chunk_8597_4849_1536 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (1536+d)) = 134987874601920 := by decide +kernel

private theorem chunk_8597_4849_1792 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (1792+d)) = 123128031693760 := by decide +kernel

private theorem chunk_8597_4849_2048 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (2048+d)) = 111831357983680 := by decide +kernel

private theorem chunk_8597_4849_2304 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (2304+d)) = 101093558504384 := by decide +kernel

private theorem chunk_8597_4849_2560 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (2560+d)) = 90910338288576 := by decide +kernel

private theorem chunk_8597_4849_2816 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (2816+d)) = 81277402368960 := by decide +kernel

private theorem chunk_8597_4849_3072 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (3072+d)) = 72190455778240 := by decide +kernel

private theorem chunk_8597_4849_3328 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (3328+d)) = 63645203549120 := by decide +kernel

private theorem chunk_8597_4849_3584 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (3584+d)) = 55637350714304 := by decide +kernel

private theorem chunk_8597_4849_3840 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (3840+d)) = 48162602306496 := by decide +kernel

private theorem chunk_8597_4849_4096 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (4096+d)) = 41216663358400 := by decide +kernel

private theorem chunk_8597_4849_4352 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 (4352+d)) = 34795238902720 := by decide +kernel

private theorem chunk_8597_4849_4608 :
    (∑ d∈Finset.range 242,localSlice 8597 4849 (4608+d)) = 27406169623617 := by decide +kernel

private theorem prefix_8597_4849_256 :
    (∑ d∈Finset.range 256,localSlice 8597 4849 d)=218214003379136 := by
  simpa only [Nat.zero_add] using chunk_8597_4849_0

private theorem prefix_8597_4849_512 :
    (∑ d∈Finset.range 512,localSlice 8597 4849 d)=421098954348416 := by
  exact sum_add (localSlice 8597 4849) 256 256 _ _ prefix_8597_4849_256 chunk_8597_4849_256

private theorem prefix_8597_4849_768 :
    (∑ d∈Finset.range 768,localSlice 8597 4849 d)=609243791909696 := by
  exact sum_add (localSlice 8597 4849) 512 256 _ _ prefix_8597_4849_512 chunk_8597_4849_512

private theorem prefix_8597_4849_1024 :
    (∑ d∈Finset.range 1024,localSlice 8597 4849 d)=783233160097536 := by
  exact sum_add (localSlice 8597 4849) 768 256 _ _ prefix_8597_4849_768 chunk_8597_4849_768

private theorem prefix_8597_4849_1280 :
    (∑ d∈Finset.range 1280,localSlice 8597 4849 d)=943647407979200 := by
  exact sum_add (localSlice 8597 4849) 1024 256 _ _ prefix_8597_4849_1024 chunk_8597_4849_1024

private theorem prefix_8597_4849_1536 :
    (∑ d∈Finset.range 1536,localSlice 8597 4849 d)=1091062589654656 := by
  exact sum_add (localSlice 8597 4849) 1280 256 _ _ prefix_8597_4849_1280 chunk_8597_4849_1280

private theorem prefix_8597_4849_1792 :
    (∑ d∈Finset.range 1792,localSlice 8597 4849 d)=1226050464256576 := by
  exact sum_add (localSlice 8597 4849) 1536 256 _ _ prefix_8597_4849_1536 chunk_8597_4849_1536

private theorem prefix_8597_4849_2048 :
    (∑ d∈Finset.range 2048,localSlice 8597 4849 d)=1349178495950336 := by
  exact sum_add (localSlice 8597 4849) 1792 256 _ _ prefix_8597_4849_1792 chunk_8597_4849_1792

private theorem prefix_8597_4849_2304 :
    (∑ d∈Finset.range 2304,localSlice 8597 4849 d)=1461009853934016 := by
  exact sum_add (localSlice 8597 4849) 2048 256 _ _ prefix_8597_4849_2048 chunk_8597_4849_2048

private theorem prefix_8597_4849_2560 :
    (∑ d∈Finset.range 2560,localSlice 8597 4849 d)=1562103412438400 := by
  exact sum_add (localSlice 8597 4849) 2304 256 _ _ prefix_8597_4849_2304 chunk_8597_4849_2304

private theorem prefix_8597_4849_2816 :
    (∑ d∈Finset.range 2816,localSlice 8597 4849 d)=1653013750726976 := by
  exact sum_add (localSlice 8597 4849) 2560 256 _ _ prefix_8597_4849_2560 chunk_8597_4849_2560

private theorem prefix_8597_4849_3072 :
    (∑ d∈Finset.range 3072,localSlice 8597 4849 d)=1734291153095936 := by
  exact sum_add (localSlice 8597 4849) 2816 256 _ _ prefix_8597_4849_2816 chunk_8597_4849_2816

private theorem prefix_8597_4849_3328 :
    (∑ d∈Finset.range 3328,localSlice 8597 4849 d)=1806481608874176 := by
  exact sum_add (localSlice 8597 4849) 3072 256 _ _ prefix_8597_4849_3072 chunk_8597_4849_3072

private theorem prefix_8597_4849_3584 :
    (∑ d∈Finset.range 3584,localSlice 8597 4849 d)=1870126812423296 := by
  exact sum_add (localSlice 8597 4849) 3328 256 _ _ prefix_8597_4849_3328 chunk_8597_4849_3328

private theorem prefix_8597_4849_3840 :
    (∑ d∈Finset.range 3840,localSlice 8597 4849 d)=1925764163137600 := by
  exact sum_add (localSlice 8597 4849) 3584 256 _ _ prefix_8597_4849_3584 chunk_8597_4849_3584

private theorem prefix_8597_4849_4096 :
    (∑ d∈Finset.range 4096,localSlice 8597 4849 d)=1973926765444096 := by
  exact sum_add (localSlice 8597 4849) 3840 256 _ _ prefix_8597_4849_3840 chunk_8597_4849_3840

private theorem prefix_8597_4849_4352 :
    (∑ d∈Finset.range 4352,localSlice 8597 4849 d)=2015143428802496 := by
  exact sum_add (localSlice 8597 4849) 4096 256 _ _ prefix_8597_4849_4096 chunk_8597_4849_4096

private theorem prefix_8597_4849_4608 :
    (∑ d∈Finset.range 4608,localSlice 8597 4849 d)=2049938667705216 := by
  exact sum_add (localSlice 8597 4849) 4352 256 _ _ prefix_8597_4849_4352 chunk_8597_4849_4352

private theorem prefix_8597_4849_4850 :
    (∑ d∈Finset.range 4850,localSlice 8597 4849 d)=2077344837328833 := by
  exact sum_add (localSlice 8597 4849) 4608 242 _ _ prefix_8597_4849_4608 chunk_8597_4849_4608

theorem moment_8597_4849 : localMoment 8597 4849=2077344837328833 :=
  prefix_8597_4849_4850

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
