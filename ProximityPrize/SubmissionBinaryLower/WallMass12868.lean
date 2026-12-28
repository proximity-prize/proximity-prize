import ProximityPrize.SubmissionBinaryLower.NarrowPair74
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.FinalTiny73
import ProximityPrize.SubmissionBinaryLower.TransferF73
import ProximityPrize.SubmissionBinaryLower.FinalJoint73
import ProximityPrize.SubmissionBinaryLower.JointEleven73
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option Elab.async false
set_option linter.all false
section UnitJClose53
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
theorem uA2h (G U:K[X]) (sites:Finset L):Mass G U sites≤(U.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x∈sites,(((U.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[ucj,ucj]
  split<;>omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=U.map jK) sites).trans natDegree_map_le
private theorem fine64 (J U:K[X]) (j:ℕ) (jn:J≠0) (ys:U.Separable)
  (sites:Finset L):Mass (J^(2^j)) U sites≤(J.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x∈sites,(((J.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[ucj,ucj]
  split
  ·next pos =>
    have pos':0<((J ^ (2^j)).map jK).rootMultiplicity x:=by omega
    have jn':J.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr jn
    have hr:(((J ^ (2^j)).map jK).eval x)=0 :=
     (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
      (pow_ne_zero _ jn))).mp pos'
    rw[Polynomial.map_pow,eval_pow] at hr
    have jz:(J.map jK).eval x=0:=by
     by_contra ne
     exact (pow_ne_zero _ ne) hr
    have jp:0<(J.map jK).rootMultiplicity x:=(rootMultiplicity_pos jn').mpr jz
    have yp:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
    omega
  omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=J.map jK) sites).trans natDegree_map_le
structure Joint53 (H z y m:ℤ):Prop where
 joint64_76:H=64→4*z+16384≤y∨1408*m≤2097152+395*y∨((y=4*z+4096∨y=4*z+8192)∧12288≤y∧1792*m≤6291456+277*y)∨(16128<y∧y=4*z+8192)
 joint32_76:H=32→4*z+4096≤y∨704*m≤2097152+203*y∨(y=4*z+1024∧(32768<y∨896*m≤6291456+149*y))∨y=4*z+2048∨(z=0∧(y=512∨y=1024))
 joint256_76:H=256→(z=0∨1536<y∨m≤148)∧(z=0∨2560<y∨1023*m≤30783+93*y)∧(z=0∨3584<y∨1023*m≤30783+108*y)∧(z=0∨4608<y∨1023*m≤30783+123*y)
 direct:m≤y
 fine2048:2048≤H→2048*m≤524288+z
 fine512:512≤H→512*m≤524288+z
 fine256:256≤H→256*m≤524288+z
 fine:128≤H→128*m≤524288+z
 band66:H=32→y≤5504 ∨ 7424<y ∨ (5568≤y∧640*m≤2097152+261*y)
 uAho:H=32→y≤7040 ∨ 32768≤y ∨ (20*m≤11*y ∧ (y≤15744 ∨ 128*m≤24576+65*y))
 low6471:H=64→2304<y ∨ 2*m≤y+8 ∨ (768≤y ∧ 256*m≤8768+129*y)
 ujm:H=64→y≤2304 ∨ 32768≤y ∨ (20*m≤11*y ∧ (y≤9344 ∨ 25*m≤13*y) ∧ 2432≤y ∧ 256*m≤9258+132*y)
 rev32:H=32→18624≤y→19200≤y ∨ 3*m≤16834+y
 p32:H=32→(64≤y∧y≤12736∧1152*m≤8388608+164*y)∨(12800≤y∧y≤14016∧896*m≤6291456+149*y)∨
  (14080≤y∧y≤15104∧640*m≤4194304+138*y)∨(15168≤y∧y≤15744∧384*m≤2097152+131*y)∨
  (15808≤y∧y≤18560∧3*m≤16819+y)∨18624≤y
 p64:H=64→(128≤y∧y≤3072)∨(3200≤y∧y≤9344∧256*m≤8319+164*y)∨
  (9472≤y∧y≤10880∧3*m≤8319+y)∨11008≤y
 p128:H=128→(256≤y∧y≤768∧m≤278∧(y=256→m≤1))∨(1024≤y∧y≤3840∧2*m+160≤y)∨
  (4096≤y∧y≤6144∧2*m+z≤y+120)∨6400≤y
 p256:H=256→(y=512∧m≤1)∨(y=1024∧m≤64)∨(y=1536∧m≤172)∨
  (2048≤y∧y≤2560∧m≤266)∨(3072≤y∧y≤3584∧m≤698)∨(4096≤y∧y≤4608∧m≤698)∨5120≤y
 p512:H=512→(y=1024∧m≤1)∨(y=2048∧m≤128)∨(y=3072∧m≤205)∨
  (y=4096∧2*m+z≤2048)∨5120≤y
 p1024:H=1024→(y=2048∧z=0∧m≤1)∨4096≤y
 pow:1024<H→2048≤H
 pair1671:H=16→(32767≤y ∨ 320*m≤2097152+133*y ∧ (y≤17248 ∨ 576*m≤2097152+265*y)) ∧ (13520≤y ∨ 448*m≤2097152+199*y)
 joint16:H=16→31000≤y ∨ 320*m≤2097152+133*y ∧ (y≤17248 ∨ 576*m≤2097152+265*y)
 uAA3:H=32→y≤1408 ∨ 7104≤y ∨ (y=2048 ∧ z=0) ∨ 128*m≤17408+68*y
 medium68:H=32→y≤2432 ∨ 7040<y ∨ (2496≤y ∧ y≤7040 ∧ 4*m≤3*y)
 envelope64:H=64→y≤3072 ∨ (y≤9344 ∧ 256*m≤9258+132*y) ∨ (9472≤y ∧ 255*m≤12867+128*y) ∨ 14336≤y
 uBOe:H=128→y≤512 ∨ (y=768∧z=128∧m≤161) ∨ (y=1024∧z≤128∧m≤210) ∨ (y=1280∧z=256∧m≤249) ∨ (y=1536∧z≤256∧m≤316) ∨ (y=1792∧z=384∧m≤350) ∨ (y=2048∧z≤384∧m≤550∧4*m+z≤2200) ∨ (2304≤y∧2*m+1370≤y∧(y≤3840∨2*m+1460≤y)) ∨ 7936≤y
 middle128:H=128→y≤6144 ∨ 8192≤y ∨ (6400≤y ∧ 2*m+2000≤y)
 envelope128:H=128→(y=512→m≤64) ∧ (y≤768 ∨ 4096≤y ∨ 512*m≤28735+148*y ∨ (z=0 ∧ ((y=1536∧m≤532) ∨ (y=2048∧m≤834) ∨ (y=2560∧m≤560) ∨ (y=3072∧m≤1048) ∨ (y=3584∧m≤596)))) ∧ (y≤3840 ∨ 5*m≤2*y+400 ∨ 8704≤y)
 pole256x73:H=256→y≤5120→z=0 ∨ 1024*m≤30783+139*y
 eleven73:2048≤H→4096≤H ∨ (y=4096 ∧ m≤1) ∨ 8192≤y
 tight32x74:H=32→y≤20928 ∨ 32768≤y ∨ (7552*m≤2097152+3771*y ∧ (25088≤y ∨ 640*m≤4194304+138*y))
 upper16x74:H=16→36000≤y ∨ 320*m≤2097152+133*y ∧ (y≤17248 ∨ 576*m≤2097152+265*y)
 narrow64x74:H=64→(y≤9856 ∨ 17280≤y ∨ (5*m≤17054+y ∧ 1280*m≤4194304+266*y)) ∧
  (y≤12416 ∨ 14976≤y ∨ 8*m≤17312+2*y ∨ ((y=4*z+2048 ∨ y=4*z+4096) ∧ 7*m≤25794+y) ∨ y=4*z+8192)
 triple64x73:H=64→3*m≤4550+y
 wedge73:H=128→y≤6144 ∨ 512*m≤28735+176*y ∨ 8448≤y
 shape73:H=128→y≤4608 ∨ 12032≤y ∨ 1000*m≤899376+246*y-276*z ∨ (10240≤y ∧ 4*z+4096≤y)
 joint64:H=64→(y≤3072∨9344<y∨65280*m≤2097152+32868*y)∧(y≤8192∨9856<y∨4*m≤8496+y)∧(y≤8192∨12288≤y∨4*m≤8656+y)∧(y≤12287∨14976<y∨4*m≤8656+y∨((y=4*z+4096∨y=4*z+8192)∧7*m≤25731+y)∨(14080<y∧(y=4*z+2048∨y=4*z+4096)∧7*m≤25794+y)∨(14080<y∧y=4*z+8192))
 joint32:H=32→(y≤8832∨15744<y∨128*m≤18946+67*y)∧(y<9536∨32768≤y∨7552*m≤2097152+3771*y)∧(y<20608∨25408<y∨640*m≤4194304+138*y)
 joint64v2:H=64→(y≤8192∨12288≤y∨128*m≤262144+33*y)∧(y≤8192∨4*z+16384≤y∨128*m≤262144+33*y∨(y≤14080∧(y=4*z+4096∨y=4*z+8192)∧7*m≤25731+y)∨(14080<y∧y≤14976∧(y=4*z+2048∨y=4*z+4096)∧7*m≤25794+y)∨(14080<y∧(y=4*z+2048∨y=4*z+4096∨y=4*z+8192)))
 joint32v2:H=32→y<20608∨26239<y∨640*m≤4194304+138*y
 joint512v3:H=512→(y≤3072∨4096<y∨m≤267)∧(y≤3072∨4096<y∨0<z∨m≤256)
 joint128v3:H=128→(z=0∨4608<y∨512*m≤28735+127*y)∧(y≤4096∨4608<y∨512*m≤28735+127*y)∧(y≤4096∨5120<y∨512*m≤28735+134*y)∧(y≤4096∨5632<y∨512*m≤28735+141*y)∧(y≤4096∨6144<y∨m≤2080)∧(z=0∨6400<y∨512*m≤28735+148*y)
 joint64v3:H=64→y≤8192∨4*z+16384≤y∨128*m≤262144+33*y∨((y=4*z+4096∨y=4*z+8192)∧1792*m≤6291456+277*y)∨(16128<y∧y=4*z+8192)
 joint32v4:H=32→y≤16384∨32768≤y∨4*z+32768≤y∨(y≤21119∧1408*m≤10373120+183*y)∨(21120≤y∧100*m≤245000+37*y)∨(y=4*z+16384∧m≤y-15360)∨(y=4*z+1024∧896*m≤6291456+149*y)
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uoB (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem joint64_75_v2 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (y≤8192 ∨ 12288≤y ∨ 128*m≤262144+33*y) ∧
  (y≤8192 ∨ 4*z+16384≤y ∨ 128*m≤262144+33*y ∨
    (y≤14080 ∧ (y=4*z+4096 ∨ y=4*z+8192) ∧ 7*m≤25731+y) ∨
    (14080<y ∧ y≤14976 ∧ (y=4*z+2048 ∨ y=4*z+4096) ∧ 7*m≤25794+y) ∨
    (14080<y ∧ (y=4*z+2048 ∨ y=4*z+4096 ∨ y=4*z+8192))):=by
 intro U y z m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 obtain ⟨M,w,a1,a2⟩:=Frame.uBPV75_hi f
 have val:=bound _ w
 constructor
 ·clear a2;unfold y m;omega
 ·clear a1;unfold y z m;omega

theorem joint32_75_v2 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^5)) (ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  y<20608 ∨ 26239<y ∨ 640*m≤4194304+138*y:=by
 intro U y m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 by_cases lo:S.U.natDegree<20608
 ·left;unfold y;omega
 by_cases hi:26239<S.U.natDegree
 ·right;left;unfold y;omega
 right;right
 by_cases mid:S.U.natDegree≤25408
 ·have u:=f.witness (uAoE.uC8x75 emb f (by omega) mid)
  have pay:=bound _ u
  unfold y m;omega
 have u:=f.witness (uAoE.uC8x75_hi emb f (by omega) (by omega))
 have pay:=bound _ u
 unfold y m;omega



theorem joint512_75 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^9)) (ed:B.den=e^(2^9))
  (num:2^9*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (y≤3072 ∨ 4096<y ∨ m≤267) ∧ (y≤3072 ∨ 4096<y ∨ 0<z ∨ m≤256):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
  (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=512*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
 constructor
 ·by_cases out:S.U.natDegree≤3072 ∨ 4096<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uApK emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (utN.rank92 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree≤3072 ∨ 4096<S.U.natDegree ∨ 0<S.e.natDegree
  ·omega
  have v:=bound _ (f.witness (utN.rank92 emb f (by omega) (by omega)))
  omega

theorem joint128_75 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^7)) (ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (z=0 ∨ 4608<y ∨ 512*m≤28735+127*y) ∧
  (y≤4096 ∨ 4608<y ∨ 512*m≤28735+127*y) ∧
  (y≤4096 ∨ 5120<y ∨ 512*m≤28735+134*y) ∧
  (y≤4096 ∨ 5632<y ∨ 512*m≤28735+141*y) ∧
  (y≤4096 ∨ 6144<y ∨ m≤2080) ∧
  (z=0 ∨ 6400<y ∨ 512*m≤28735+148*y):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·by_cases out:S.e.natDegree=0 ∨ 4608<S.U.natDegree
  ·omega
  have v:=bound _ (f.witness (uk4.uARl_4608 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree≤4096 ∨ 4608<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uARl_4608 emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree≤4096 ∨ 5120<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uARl_5120 emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree≤4096 ∨ 5632<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uARl_5632 emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  by_cases d10:a.natDegree=10
  ·have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) d10))
   omega
  have v:=bound _ (f.witness (unL.uC87_5632 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree≤4096 ∨ 6144<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.uARl emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.uC87_4608 emb f (by omega) d9))
   omega
  by_cases d10:a.natDegree=10
  ·have v:=bound _ (f.witness (unL.uC87_5120 emb f (by omega) d10))
   omega
  by_cases d11:a.natDegree=11
  ·have v:=bound _ (f.witness (unL.uC87_5632 emb f (by omega) d11))
   omega
  have v:=bound _ (f.witness (unL.uC87_6144 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.e.natDegree=0 ∨ 6400<S.U.natDegree
  ·omega
  have v:=bound _ (f.witness (uk4.uARl emb f (by omega) (by omega)))
  omega

theorem joint64_75_v3 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  y≤8192 ∨ 4*z+16384≤y ∨ 128*m≤262144+33*y ∨
  ((y=4*z+4096 ∨ y=4*z+8192) ∧ 1792*m≤6291456+277*y) ∨
  (16128<y ∧ y=4*z+8192):=by
 intro U y z m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 obtain ⟨M,wm,hb⟩:=f.uBPV75_v3
 have pay:=bound M wm
 omega

theorem joint32_75_v4 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 5)) (ed : B.den = e ^ (2 ^ 5))
    (num : 2 ^ 5 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    y ≤ 16384 ∨ 32768 ≤ y ∨ 4 * z + 32768 ≤ y ∨
      (y ≤ 21119 ∧ 1408 * m ≤ 10373120 + 183 * y) ∨
      (21120 ≤ y ∧ 100 * m ≤ 245000 + 37 * y) ∨
      (y = 4 * z + 16384 ∧ m ≤ y - 15360) ∨
      (y = 4 * z + 1024 ∧ 896 * m ≤ 6291456 + 149 * y) := by
  intro U y z m
  obtain ⟨S, a, f, dy, sep, dz, bound⟩ := urb A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 32 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M → Mass (A.secondG B) U sites ≤ (M : ℤ) at bound
  obtain ⟨M, w, hM⟩ := f.uBPV75_32
  have pay := bound M w
  rcases hM with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; unfold y; omega
  · right; left; unfold y; omega
  · right; right; left; unfold y z; omega
  · right; right; right; left; unfold y m; exact ⟨by omega, by omega⟩
  · right; right; right; right; left; unfold y m; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; left; unfold y z m; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; unfold y z m; exact ⟨by omega, by omega⟩

theorem joint64_75 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (y≤3072 ∨ 9344<y ∨ 65280*m≤2097152+32868*y) ∧
  (y≤8192 ∨ 9856<y ∨ 4*m≤8496+y) ∧
  (y≤8192 ∨ 12288≤y ∨ 4*m≤8656+y) ∧
  (y≤12287 ∨ 14976<y ∨ 4*m≤8656+y ∨
    ((y=4*z+4096 ∨ y=4*z+8192) ∧ 7*m≤25731+y) ∨
    (14080<y ∧ (y=4*z+2048 ∨ y=4*z+4096) ∧ 7*m≤25794+y) ∨
    (14080<y ∧ y=4*z+8192)):=by
 intro U y z m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 constructor
 ·by_cases lo:S.U.natDegree≤3072
  ·left;unfold y;omega
  by_cases hi:9344<S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
  let B0:=(9258+132*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
   (by omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(8192+100*c+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (100*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by unfold c;omega)
  have v:=bound _ u2
  unfold B1 c at v
  unfold y m;omega
 obtain ⟨M,w,a1,a2,a3⟩:=Frame.uBPV75 f
 have val:=bound _ w
 refine ⟨?_,?_,?_⟩
 ·clear a2 a3;unfold y m;omega
 ·clear a1 a3;unfold y m;omega
 ·clear a1 a2;unfold y z m;omega

theorem joint32_75 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^5)) (ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  (y≤8832 ∨ 15744<y ∨ 128*m≤18946+67*y) ∧
  (y<9536 ∨ 32768≤y ∨ 7552*m≤2097152+3771*y) ∧
  (y<20608 ∨ 25408<y ∨ 640*m≤4194304+138*y):=by
 intro U y m
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
  (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
 refine ⟨?_,?_,?_⟩
 ·by_cases lo:S.U.natDegree≤8832
  ·left;unfold y;omega
  by_cases hi:15744<S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  let M:=(16384+369+S.U.natDegree)/3
  have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(16687+84*S.U.natDegree)/121
  have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let B1:=(18946+67*S.U.natDegree)/128
  have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
   (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
   (by unfold B1;omega) (by decide)
  have v:=bound _ u2
  unfold B1 at v;unfold y m;omega
 ·by_cases lo:S.U.natDegree<9536
  ·left;unfold y;omega
  by_cases hi:32768≤S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree≤c:=by unfold c;omega
  let B1:=(16384+59*c+29*S.U.natDegree)/59
  have finish {M0:ℕ} (w0:Witness S M0) (rm:M0+59*c<S.U.natDegree):7552*m≤2097152+3771*y:=by
   have u2:=f.ujm sep hd w0 c (59*c) 29 59 B1 dc rm (by unfold B1 c;omega) (by decide) (by decide)
    (by unfold B1 c;omega) (by omega)
   have v:=bound _ u2
   unfold B1 c at v;unfold y m;omega
  by_cases ub15744:S.U.natDegree≤15744
  ·let M:=(16384+369+S.U.natDegree)/3
   have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd (f.witness cut) 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B0b:=(18946+67*S.U.natDegree)/128
   have u1b:=f.ujm sep hd u1 123 2562 67 128 B0b (by omega)
    (by unfold B0;omega) (by unfold B0b;omega) (by decide) (by decide)
    (by unfold B0b;omega) (by decide)
   exact finish u1b (by unfold B0b c;omega)
  by_cases ub18560:S.U.natDegree≤18560
  ·have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   exact finish u1 (by unfold B0 c;omega)
  let M:=(16384+768+S.U.natDegree)/3
  have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  by_cases small73:S.U.natDegree<20992
  ·let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness cut) 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   exact finish u1 (by unfold B0 c;omega)
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd (f.witness cut) 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  exact finish u1 (by unfold B0 c;omega)
 ·by_cases lo:S.U.natDegree<20608
  ·left;unfold y;omega
  by_cases hi:25408<S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  have u:=f.witness (uAoE.uC8x75 emb f (by omega) (by omega))
  have pay:=bound _ u
  unfold y m;omega


-- === 64.76 Director Overlay: joint64_76, joint32_76, joint256_76 ===
private def cert84_76 : uk4.Certificate 6 4 high8 :=
  ⟨[elt 8542211722908621158, elt 10187867019154914841, elt 11861957741012952159, elt 14513158262217778723],
   [elt 13311555161612622764, elt 11907540216788691547, elt 4127530190234881313, elt 1947129985300564261],
   by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem joint64_76 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 6)) (ed : B.den = e ^ (2 ^ 6))
    (num : 2 ^ 6 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    4 * z + 16384 ≤ y ∨
    1408 * m ≤ 2097152 + 395 * y ∨
    ((y = 4 * z + 4096 ∨ y = 4 * z + 8192) ∧ 12288 ≤ y ∧ 1792 * m ≤ 6291456 + 277 * y) ∨
    (16128 < y ∧ y = 4 * z + 8192) := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 6 J e jn en gd ed num sites low6 high6 8192
    (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 64 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M → Mass (A.secondG B) U sites ≤ (M : ℤ) at bound
  obtain ⟨M, wm, hb⟩ := f.uBPV76_64
  have pay := bound M wm
  unfold y z m
  rcases hb with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · left; omega
  · right; left; omega
  · right; right; left; exact ⟨by rcases h1 with h1 | h1 <;> [left; right] <;> omega, by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩

theorem joint32_76 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 5)) (ed : B.den = e ^ (2 ^ 5))
    (num : 2 ^ 5 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    4 * z + 4096 ≤ y ∨
    704 * m ≤ 2097152 + 203 * y ∨
    (y = 4 * z + 1024 ∧ (32768 < y ∨ 896 * m ≤ 6291456 + 149 * y)) ∨
    y = 4 * z + 2048 ∨
    (z = 0 ∧ (y = 512 ∨ y = 1024)) := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 32 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M → Mass (A.secondG B) U sites ≤ (M : ℤ) at bound
  obtain ⟨M, wm, hb⟩ := f.uBPV76_32
  have pay := bound M wm
  unfold y z m
  rcases hb with h | h | ⟨h1, h2⟩ | h | ⟨h1, h2⟩
  · left; omega
  · right; left; omega
  · right; right; left; exact ⟨by omega, by rcases h2 with h2 | h2 <;> [left; right] <;> omega⟩
  · right; right; right; left; omega
  · right; right; right; right; exact ⟨by omega, by rcases h2 with h2 | h2 <;> [left; right] <;> omega⟩

theorem joint256_76 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (jn : J ≠ 0) (en : e ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ 8)) (ed : B.den = e ^ (2 ^ 8))
    (num : 2 ^ 8 * J.natDegree = 524288 + B.den.natDegree)
    (sites : Finset L) :
    let U := alphaY (C A.eta) B.num B.den
    let y : ℤ := (U.natDegree : ℤ)
    let z : ℤ := (B.den.natDegree : ℤ)
    let m : ℤ := Mass (A.secondG B) U sites
    (z = 0 ∨ 1536 < y ∨ m ≤ 148) ∧
    (z = 0 ∨ 2560 < y ∨ 1023 * m ≤ 30783 + 93 * y) ∧
    (z = 0 ∨ 3584 < y ∨ 1023 * m ≤ 30783 + 108 * y) ∧
    (z = 0 ∨ 4608 < y ∨ 1023 * m ≤ 30783 + 123 * y) := by
  intro U y z m
  obtain ⟨S, a, f, dy, dz, bound⟩ := prepare A B 8 J e jn en gd ed num sites low8 high8 2048
    (by decide) (udv emb low8 9 (by decide) (by decide +kernel)) split8
  change S.U.natDegree = U.natDegree at dy
  change B.den.natDegree = 256 * S.e.natDegree at dz
  change ∀ M : ℕ, Witness S M → Mass (A.secondG B) U sites ≤ (M : ℤ) at bound
  have top : S.U.natDegree = max (1024 * S.e.natDegree + 512) (1024 * a.natDegree) := f.top
  have hd : (linear emb high8).natDegree = 2048 := udv emb high8 11 uAS1.1 uAS1.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases out : S.e.natDegree = 0 ∨ 1536 < S.U.natDegree
    · unfold y z; omega
    have ep : 0 < S.e.natDegree := by omega
    have v := bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 1 79 1024 ((30783 + 79 * S.U.natDegree) / 1024)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m; omega
  · by_cases out : S.e.natDegree = 0 ∨ 2560 < S.U.natDegree
    · unfold y z; omega
    have ep : 0 < S.e.natDegree := by omega
    have v := bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 2 93 1023 ((30783 + 93 * S.U.natDegree) / 1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m; omega
  · by_cases out : S.e.natDegree = 0 ∨ 3584 < S.U.natDegree
    · unfold y z; omega
    have ep : 0 < S.e.natDegree := by omega
    have v := bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 3 108 1023 ((30783 + 108 * S.U.natDegree) / 1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m; omega
  · by_cases out : S.e.natDegree = 0 ∨ 4608 < S.U.natDegree
    · unfold y z; omega
    have ep : 0 < S.e.natDegree := by omega
    have v := bound _ (f.witness (Frame.uv6 emb cert84_76 f hd ep 15 63 4 123 1023 ((30783 + 123 * S.U.natDegree) / 1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m; omega

theorem usJ (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Joint53 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 have cap:=caps A B j J e jn en gd ed num sites
 refine ⟨?_,?_,?_,uA2h _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cap.level1024,cap.pow,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_ ⟩
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_76 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_76 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=8:=uoB _ 8 hh
  subst j
  exact joint256_76 A B J e jn en gd ed num sites
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:2048≤(2^j:ℕ):=by exact_mod_cast large
  have c:2048*J.natDegree≤524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:512≤(2^j:ℕ):=by exact_mod_cast large
  have c:512*J.natDegree≤524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:256≤(2^j:ℕ):=by exact_mod_cast large
  have c:256*J.natDegree≤524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:128≤(2^j:ℕ):=by exact_mod_cast large
  have c:128*J.natDegree≤524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤5504
  ·left;omega
  right
  by_cases tl:7424<S.U.natDegree
  ·left;omega
  right
  refine ⟨by omega,?_⟩
  let c:=S.U.natDegree/128
  let M:=(16384+5*c+2*S.U.natDegree)/5
  have u:=f.uAu3 (by omega) (by omega) (5*c) 2 c 5 M (by unfold c;omega) rfl
    (by unfold c;omega) (by unfold c;omega) (by unfold M;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound M u
  unfold M c at pay
  omega
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤7040
  ·left;omega
  right
  by_cases sm2:S.U.natDegree≤8384
  ·right
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let M:=(16709+2*S.U.natDegree)/5
   have u0:=f.uAu3 (by omega) sm2 325 2 65 5 M (by decide) rfl (by decide)
     (by omega) (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(17304+67*S.U.natDegree)/127
   have u1:=f.ujm sep hd u0 65 920 67 127 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have pay:=bound B0 u1
   unfold B0 at pay
   omega
  have sm:¬S.U.natDegree≤8384:=sm2
  by_cases far:32768≤S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  by_cases ub8832:S.U.natDegree≤8832
  ·let M:=(16384+207+S.U.natDegree)/3
   have cut:=f.u1E hd 1 69 207 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16485+103*S.U.natDegree)/124
   have u1:=f.ujm sep hd u0 69 101 103 124 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(17681+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 69 1297 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=bound _ u2
   unfold B1 at v
   omega
  by_cases ub15744:S.U.natDegree≤15744
  ·let M:=(16384+369+S.U.natDegree)/3
   have cut:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(18946+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=bound _ u2
   unfold B1 at v
   omega
  by_cases ub18560:S.U.natDegree≤18560
  ·have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let M:=(16384+768+S.U.natDegree)/3
  have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  by_cases small73:S.U.natDegree<20992
  ·let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd u0 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=bound _ u1
  unfold B0 at v
  omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  by_cases hi:S.U.natDegree≤2304
  ·obtain ⟨M,q,w⟩:=u57.uCY9 f sep hi
   have l:=bound M q
   omega
  omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤2304
  ·left;omega
  right
  by_cases far:32768≤S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  by_cases mid69:S.U.natDegree≤2560
  ·obtain ⟨B0,u1,pay69⟩:=f.uDQF hd sep (by omega) mid69
   have v:=bound _ u1
   omega
  by_cases ub3072:S.U.natDegree≤3072
  ·have u0:=f.witness (unL.uAea emb f (by omega) (by omega))
   let B0:=(9087+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 12 895 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  by_cases ub9344:S.U.natDegree≤9344
  ·have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  by_cases ub10880:S.U.natDegree≤10880
  ·have u0:=f.witness (unL.uBCC emb f (by omega) (by omega))
   let B0:=(11349+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 42 3157 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(12671+131*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 128 4479 131 256 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=bound _ u1
  unfold B0 at v
  omega
 ·intro hh lo
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:19200≤S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
  let M:=(16834+S.U.natDegree)/3
  have cut:=f.u1E hd 1 150 450 3 M (by omega) (.inr ⟨by decide,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have v:=bound _ (f.witness cut)
  unfold M at v
  omega
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases l12736:S.U.natDegree≤12736
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(65536+S.U.natDegree+36*c)/9
   have cut:=f.u8T hd 4 c (36*c) 9 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l14016:S.U.natDegree≤14016
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(49152+S.U.natDegree+21*c)/7
   have cut:=f.u8T hd 3 c (21*c) 7 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15104:S.U.natDegree≤15104
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(32768+S.U.natDegree+10*c)/5
   have cut:=f.u8T hd 2 c (10*c) 5 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15744:S.U.natDegree≤15744
  ·left
   have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(16384+S.U.natDegree+3*c)/3
   have cut:=f.u8T hd 1 c (3*c) 3 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l18560:S.U.natDegree≤18560
  ·left
   have v:=bound _ (f.witness (ukN.u8E emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases l3072:S.U.natDegree≤3072
  ·left
   omega
  right
  by_cases l9344:S.U.natDegree≤9344
  ·left
   have v:=bound _ (f.witness (unL.uAHQ emb f (by omega) (by omega)))
   omega
  right
  by_cases l10880:S.U.natDegree≤10880
  ·left
   have v:=bound _ (f.witness (unL.uBCC emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases l768:S.U.natDegree≤768
  ·left
   have v:=bound _ (f.witness (unL.uC85 emb f (by omega)))
   have v1:S.U.natDegree=256 → Mass (A.secondG B) U sites≤1:=by
    intro hy
    have vb:=bound _ (f.single (by omega) (by omega) (uCOU _))
    omega
   omega
  right
  by_cases l3840:S.U.natDegree≤3840
  ·left
   have v:=bound _ (f.witness (unL.uC86 emb f (by omega) (by omega)))
   omega
  right
  by_cases l6144:S.U.natDegree≤6144
  ·left
   have v:=bound _ (f.witness (unL.uC87 emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=8:=uoB _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases l512:S.U.natDegree≤512
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (uA0A _))
   omega
  right
  by_cases l1024:S.U.natDegree≤1024
  ·left
   have v:=bound _ (f.witness (utN.uDCW emb f (by omega) (by omega)))
   omega
  right
  by_cases l1536:S.U.natDegree≤1536
  ·left
   have v:=bound _ (f.witness (uk4.uApJ emb f (by omega) (by omega)))
   omega
  right
  by_cases l2560:S.U.natDegree≤2560
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.uApJ emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (utN.rank82 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3584:S.U.natDegree≤3584
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (u1Z.cut83 emb f (by omega) (by omega)))
   omega
  right
  by_cases l4608:S.U.natDegree≤4608
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
    omega
   by_cases miss:a.coeff 3=0
   ·have v:=bound _ (f.witness (utN.rank84 emb f (by omega) (by omega) miss))
    omega
   have v:=bound _ (f.witness (u1Z.cut84 emb f (by omega) (by omega) miss))
   omega
  right
  omega
 ·intro hh
  have hp:j=9:=uoB _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases l1024:S.U.natDegree≤1024
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (uA0B _))
   omega
  right
  by_cases l2048:S.U.natDegree≤2048
  ·left
   have v:=bound _ (f.witness (utN.rank91 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3072:S.U.natDegree≤3072
  ·left
   have v:=bound _ (f.witness (uk4.uApK emb f (by omega) (by omega)))
   omega
  right
  by_cases l4096:S.U.natDegree≤4096
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.uApK emb f ep (by omega)))
    omega
   have jd:=f.jd
   have small:Cut S 1024:=by
    refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound _ (f.witness small)
   omega
  right
  omega
 ·intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact ⟨uA2e A B J e jn en gd ed num sites, uCRJ A B J e jn en gd ed num sites⟩

 ·intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact uCRL A B J e jn en gd ed num sites
 ·intro eq
  have h:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases low:S.U.natDegree≤1408
  ·left;omega
  right
  by_cases high:7104≤S.U.natDegree
  ·left;omega
  right
  by_cases flat:S.U.natDegree=2048 ∧ S.e.natDegree=0
  ·left;constructor <;> omega
  right
  obtain ⟨M,mw,ml⟩:=u57.uAA3 f sep (by omega) (by omega) (by exact fun hy hz=>flat ⟨hy,hz⟩)
  have pay:=bound M mw
  omega
 ·intro eq
  have h:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,_,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤2432
  ·left;omega
  right
  by_cases bg:7040<S.U.natDegree
  ·left;omega
  right
  obtain ⟨M,mw,ml⟩:=f.uA8y sep (by omega) (by omega)
  have pay:=bound M mw
  exact ⟨by omega,by omega,by omega⟩
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
  by_cases sm:S.U.natDegree≤3072
  ·left;omega
  right
  by_cases ub9344:S.U.natDegree≤9344
  ·have u0:=f.witness (unL.uAHQ emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  right
  by_cases far:14336≤S.U.natDegree
  ·right;omega
  left
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(10997+129*S.U.natDegree)/255
  have u1:=f.ujm sep hd u0 55 2805 129 255 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(12867+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (85*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by omega)
  have v:=bound _ u2
  unfold B1 at v
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases small:S.U.natDegree≤512
  ·left;omega
  right
  by_cases y768:S.U.natDegree=768
  ·left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 161 1 70 510 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1024:S.U.natDegree=1024
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.pole70 emb f ep 210 2 77 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (utT.uDCV emb f (by omega) (by omega)))
   omega
  right
  by_cases y1280:S.U.natDegree=1280
  ·left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 249 2 76 505 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1536:S.U.natDegree=1536
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.pole70 emb f ep 316 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (u1Z.uBj5 emb f (by omega) (by omega)))
   omega
  right
  by_cases y1792:S.U.natDegree=1792
  ·left
   have val:=bound _ (f.witness (ut4.pole70 emb f (by omega) 350 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y2048:S.U.natDegree=2048
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.pole70 emb f ep 422 4 91 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   by_cases miss:a.coeff 3=0
   ·have val:=bound _ (f.witness (utN.rank74 emb f (by omega) (by omega) miss))
    omega
   have val:=bound _ (f.witness (u1Z.cut74 emb f (by omega) (by omega) miss))
   omega
  right
  by_cases big:7936≤S.U.natDegree
  ·right;omega
  left
  have val:=bound _ (f.witness (ut4.span70 emb f (by omega) (by omega)))
  split at val <;> omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree≤6144
  ·left;omega
  right
  by_cases high:8192≤S.U.natDegree
  ·left;omega
  right
  have lower:6400≤S.U.natDegree:=by omega
  have upper:S.U.natDegree≤7936:=by omega
  refine ⟨by omega,?_⟩
  by_cases ep:0<S.e.natDegree
  ·have val:=bound _ (f.witness (ut4.pole70 emb f ep ((S.U.natDegree-2000)/2) 15 169 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases h:S.U.natDegree=6656
  ·have val:=bound _ (f.witness (f.uAg4 ge h))
   omega
  by_cases h:S.U.natDegree=7168
  ·have val:=bound _ (f.witness (f.uAg5 ge h))
   omega
  have val:=bound _ (f.witness (f.uAg6 ge (by omega)))
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  refine ⟨?_,?_,?_⟩
  ·intro eq512
   have v:=bound _ (f.witness (uzx.uDCU emb f (by omega) (by omega)))
   omega
  ·by_cases lo:S.U.natDegree≤768
   ·left;omega
   right
   by_cases hi:4096≤S.U.natDegree
   ·left;omega
   right
   by_cases ep:0<S.e.natDegree
   ·left
    have v:=bound _ (f.witness (uk4.uARl emb f ep (by omega)))
    omega
   have e0:S.e.natDegree=0:=by omega
   by_cases q:S.U.natDegree≤1024
   ·left
    have v:=bound _ (f.witness (utN.rank72 emb f e0 (by omega)))
    omega
   right
   refine ⟨by omega,?_⟩
   by_cases q3:S.U.natDegree=1536
   ·left
    have v:=bound _ (f.witness (f.uCMz e0 q3))
    omega
   right
   by_cases q4:S.U.natDegree=2048
   ·left
    by_cases miss:a.coeff 3=0
    ·have v:=bound _ (f.witness (utN.rank74 emb f e0 (by omega) miss))
     omega
    have v:=bound _ (f.witness (u1Z.cut74 emb f e0 (by omega) miss))
    omega
   right
   by_cases q5:S.U.natDegree=2560
   ·left
    have v:=bound _ (f.witness (f.uAzf e0 q5))
    omega
   right
   by_cases q6:S.U.natDegree=3072
   ·left
    have v:=bound _ (f.witness (f.uCM0 e0 q6))
    omega
   right
   have v:=bound _ (f.witness (f.uAzg e0 (by omega)))
   omega
  ·by_cases lo:S.U.natDegree≤3840
   ·left;omega
   right
   by_cases hi:S.U.natDegree≤8192
   ·left
    have v:=bound _ (f.witness (ut4.across emb f (by omega) hi))
    omega
   by_cases eq73:S.U.natDegree=8448
   ·left
    have ep73:0<S.e.natDegree:=by omega
    have v:=bound _ (f.witness (ut4.pole70 emb f ep73 2960 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   right;omega
 ·intro hh lim73
  have hp:j=8:=uoB _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases ep:0<S.e.natDegree
  ·right
   have v:=bound _ (f.witness (uk4.uAZg emb f ep (by omega)))
   omega
  left;omega
 ·intro large
  by_cases hi:12≤j
  ·left
   have big:(2:ℕ)^12≤2^j:=Nat.pow_le_pow_right (by decide) hi
   omega
  right
  have hp:j=11:=by
   by_contra b
   have small:(2:ℕ)^j≤2^10:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 11 J e jn en gd ed num sites low11 high11 256
   (by decide) (udv emb low11 12 (by decide) (by decide +kernel)) uDdG
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have top:S.U.natDegree=max (8192*S.e.natDegree+4096) (8192*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<8192
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (uCOT _))
   omega
  right;omega
 ·intro eq
  have hp:j=5:=uoB _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases lo:S.U.natDegree≤20928
  ·left;omega
  right
  by_cases hi:32768≤S.U.natDegree
  ·left;omega
  right
  have bot:20992≤S.U.natDegree:=by omega
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree≤c:=by unfold c;omega
  have cc:128*c≤S.U.natDegree ∧ S.U.natDegree<128*c+128:=by unfold c;omega
  constructor
  ·have hd:(linear emb high5).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
   let M:=(16384+768+S.U.natDegree)/3
   have cut:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(24576+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness cut) 256 8192 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(16384+59*c+29*S.U.natDegree)/59
   have u2:=f.ujm sep hd u1 c (59*c) 29 59 B1 dc
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by omega)
   have h:=bound _ u2
   unfold B1 at h;omega
  by_cases h:25088≤S.U.natDegree
  ·left;omega
  right
  have u:=f.witness (uAoE.uC8x emb f bot (by omega))
  have pay:=bound _ u
  omega
 ·intro eq
  have h:j=4:=uoB _ 4 eq
  subst j
  exact uA2f A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  obtain ⟨M,w,_,a1,a2⟩:=Frame.uBPV f
  have val:=bound _ w
  constructor
  ·clear a2;omega
  ·clear a1;omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  obtain ⟨M,w,t,_⟩:=Frame.uBPV f
  have val:=bound _ w
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree≤6144
  ·left;omega
  right
  by_cases high:8448≤S.U.natDegree
  ·right;omega
  left
  have hh73:S.U.natDegree≤8192:=by omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (ut4.pole70 emb f ep ((28735+176*S.U.natDegree)/512) 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases t:S.U.natDegree=6656
  ·have v:=bound _ (f.witness (f.uAg4 ge t))
   omega
  by_cases t:S.U.natDegree=7168
  ·have v:=bound _ (f.witness (f.uAg5 ge t))
   omega
  by_cases t:S.U.natDegree=7680
  ·have v:=bound _ (f.witness (f.uAg6 ge t))
   omega
  have v:=bound _ (f.witness (ut4.uAsq emb f ge (by omega)))
  omega
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have q:=uxY.pass emb f (B.den.natDegree:ℤ) (U.natDegree:ℤ) (Mass (A.secondG B) U sites)
    ((U.natDegree:ℤ)-4*(B.den.natDegree:ℤ)) (by omega) (by omega) (by omega)
    (by intro dv;omega) (fun i ci=>bound i (f.witness ci)) (by intros;omega)
  unfold uxY.Shape at q
  omega
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75_v2 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75_v2 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=9:=uoB _ 9 hh
  subst j
  exact joint512_75 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=7:=uoB _ 7 hh
  subst j
  exact joint128_75 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=6:=uoB _ 6 hh
  subst j
  exact joint64_75_v3 A B J e jn en gd ed num sites
 ·intro hh
  have hp:j=5:=uoB _ 5 hh
  subst j
  exact joint32_75_v4 A B J e jn en gd ed num sites

end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJClose53
