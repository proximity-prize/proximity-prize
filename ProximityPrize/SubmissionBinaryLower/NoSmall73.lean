import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 22000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw J65
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)
open BinaryField
def qNd (a b:ℕ):ℕ -> ℕ
 | 0 => 0
 | n+1 => if a.testBit n then (qNd a b n) ^^^ (b <<< n) else qNd a b n
theorem qNr (a b:BitVec 64) (n:ℕ):
 BitVec.ofNat 128 (qNd a.toNat b.toNat n) =
 Fin.foldl n (fun (acc:BitVec 128) (i:Fin n) => if a.getLsbD i then acc ^^^ (zeroExtendTo b <<< (i:ℕ)) else acc) 0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw[Fin.foldl_succ_last,qNd]
  change BitVec.ofNat 128 (if a.toNat.testBit n then _ else _) =
    if a.toNat.testBit n then _ else _
  split
  ·rw[BitVec.ofNat_xor,ih]
   congr 1
  exact ih
theorem qPg (a b:BitVec 64) :
 carryLessMul (w:=128) a b=carryLessMul b a:=by
 apply BitVec.xor_eq_zero_iff.mp
 by_contra h
 have k:=(toPoly_ne_zero_iff_ne_zero _).mpr h
 rw [toPoly_xor,toPoly_carryLessMul _ _ (by decide),toPoly_carryLessMul _ _ (by decide),mul_comm] at k
 exact k (CharTwo.add_self_eq_zero _)
def qOv (t:ℕ):ℕ:=(((t <<< 0) ^^^ (t <<< 1)) ^^^ (t <<< 3)) ^^^ (t <<< 4)
theorem t27 (t:ℕ):qOv t=qNd 27 t 64:=by
 unfold qOv
 change _=qNd 27 t 5
 simp [qNd,Nat.testBit]
def qNl (x:BitVec 128):BitVec 128:=
 (BitVec.ofNat 128 (qOv (BF64.highHalf x).toNat)) ^^^ zeroExtendTo (BF64.lowHalf x)
theorem qOJ (x:BitVec 128):qNl x=BF64.foldStep x:=by
 unfold qNl
 rw[t27,show (27:ℕ)=BF64.reductionConstant.toNat by rfl,qNr]
 unfold BF64.foldStep
 rw[qPg (BF64.highHalf x)]
 rfl
def qNo (a b:ℕ):ℕ:=
 ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0 ^^^ (if a.testBit 0 then b <<< 0 else 0)) ^^^ (if a.testBit 1 then b <<< 1 else 0)) ^^^ (if a.testBit 2 then b <<< 2 else 0)) ^^^ (if a.testBit 3 then b <<< 3 else 0)) ^^^ (if a.testBit 4 then b <<< 4 else 0)) ^^^ (if a.testBit 5 then b <<< 5 else 0)) ^^^ (if a.testBit 6 then b <<< 6 else 0)) ^^^ (if a.testBit 7 then b <<< 7 else 0)) ^^^ (if a.testBit 8 then b <<< 8 else 0)) ^^^ (if a.testBit 9 then b <<< 9 else 0)) ^^^ (if a.testBit 10 then b <<< 10 else 0)) ^^^ (if a.testBit 11 then b <<< 11 else 0)) ^^^ (if a.testBit 12 then b <<< 12 else 0)) ^^^ (if a.testBit 13 then b <<< 13 else 0)) ^^^ (if a.testBit 14 then b <<< 14 else 0)) ^^^ (if a.testBit 15 then b <<< 15 else 0)) ^^^ (if a.testBit 16 then b <<< 16 else 0)) ^^^ (if a.testBit 17 then b <<< 17 else 0)) ^^^ (if a.testBit 18 then b <<< 18 else 0)) ^^^ (if a.testBit 19 then b <<< 19 else 0)) ^^^ (if a.testBit 20 then b <<< 20 else 0)) ^^^ (if a.testBit 21 then b <<< 21 else 0)) ^^^ (if a.testBit 22 then b <<< 22 else 0)) ^^^ (if a.testBit 23 then b <<< 23 else 0)) ^^^ (if a.testBit 24 then b <<< 24 else 0)) ^^^ (if a.testBit 25 then b <<< 25 else 0)) ^^^ (if a.testBit 26 then b <<< 26 else 0)) ^^^ (if a.testBit 27 then b <<< 27 else 0)) ^^^ (if a.testBit 28 then b <<< 28 else 0)) ^^^ (if a.testBit 29 then b <<< 29 else 0)) ^^^ (if a.testBit 30 then b <<< 30 else 0)) ^^^ (if a.testBit 31 then b <<< 31 else 0)) ^^^ (if a.testBit 32 then b <<< 32 else 0)) ^^^ (if a.testBit 33 then b <<< 33 else 0)) ^^^ (if a.testBit 34 then b <<< 34 else 0)) ^^^ (if a.testBit 35 then b <<< 35 else 0)) ^^^ (if a.testBit 36 then b <<< 36 else 0)) ^^^ (if a.testBit 37 then b <<< 37 else 0)) ^^^ (if a.testBit 38 then b <<< 38 else 0)) ^^^ (if a.testBit 39 then b <<< 39 else 0)) ^^^ (if a.testBit 40 then b <<< 40 else 0)) ^^^ (if a.testBit 41 then b <<< 41 else 0)) ^^^ (if a.testBit 42 then b <<< 42 else 0)) ^^^ (if a.testBit 43 then b <<< 43 else 0)) ^^^ (if a.testBit 44 then b <<< 44 else 0)) ^^^ (if a.testBit 45 then b <<< 45 else 0)) ^^^ (if a.testBit 46 then b <<< 46 else 0)) ^^^ (if a.testBit 47 then b <<< 47 else 0)) ^^^ (if a.testBit 48 then b <<< 48 else 0)) ^^^ (if a.testBit 49 then b <<< 49 else 0)) ^^^ (if a.testBit 50 then b <<< 50 else 0)) ^^^ (if a.testBit 51 then b <<< 51 else 0)) ^^^ (if a.testBit 52 then b <<< 52 else 0)) ^^^ (if a.testBit 53 then b <<< 53 else 0)) ^^^ (if a.testBit 54 then b <<< 54 else 0)) ^^^ (if a.testBit 55 then b <<< 55 else 0)) ^^^ (if a.testBit 56 then b <<< 56 else 0)) ^^^ (if a.testBit 57 then b <<< 57 else 0)) ^^^ (if a.testBit 58 then b <<< 58 else 0)) ^^^ (if a.testBit 59 then b <<< 59 else 0)) ^^^ (if a.testBit 60 then b <<< 60 else 0)) ^^^ (if a.testBit 61 then b <<< 61 else 0)) ^^^ (if a.testBit 62 then b <<< 62 else 0)) ^^^ (if a.testBit 63 then b <<< 63 else 0))
theorem qPh (a b n:ℕ) :
 qNd a b (n+1)=qNd a b n ^^^ (if a.testBit n then b <<< n else 0):=by
 rw[qNd]
 split <;> simp
theorem qOw (a b:ℕ):qNo a b=qNd a b 64:=by
 unfold qNo
 simp only [qPh,show qNd a b 0=0 by rfl]
def fm (a b:BF64):BF64:=
 BF64.ofBitVec (BF64.lowHalf (qNl (qNl (BitVec.ofNat 128 (qNo a.toBitVec.toNat b.toBitVec.toNat)))))
theorem fm_eq (a b:BF64):fm a b=a*b:=by
 unfold fm
 rw[qOJ,qOJ,qOw,qNr]
 rfl
def fpow (x:BF64):ℕ ->BF64
 | 0 => x
 | n+1 => let w:=fpow x n;fm w w
abbrev V:=List BF64
def plus:V->V->V
 | [],b => b
 | a::p,[] => a::p
 | a::p,b::q => (a+b)::plus p q
def sc (k:BF64) (a:V):V:=a.map (fun x => fm k x)
def val:List F->V->F
 | _,[] => 0
 | [],_::_ => 0
 | x::xs,a::p => η a*x+val xs p
theorem vplus (xs:List F) (p q:V):val η xs (plus p q)=val η xs p+val η xs q:=by
 induction p generalizing xs q with
 | nil => simp [val,plus]
 | cons a p ih =>
  cases q with
  | nil => simp [val,plus]
  | cons b q =>
   cases xs <;> simp [val,plus,ih,map_add]
   ring
theorem vsc (xs:List F) (k:BF64) (p:V):val η xs (sc k p)=η k*val η xs p:=by
 simp only [sc,fm_eq]
 induction p generalizing xs with
 | nil => simp [val]
 | cons a p ih =>
  cases xs <;> simp [val,ih,map_mul]
  ring
theorem scale_vars (xs:List F) (k:F) (p:V):val η (xs.map (k*·)) p=k*val η xs p:=by
 induction p generalizing xs with
 | nil => simp [val]
 | cons a p ih =>
  cases xs <;> simp [val,ih]
  ring
theorem sqBF (x:BF64) (n:ℕ):fpow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp [fpow]
 | succ n ih=>
  rw[fpow];rw[fm_eq,ih,←_root_.sq,←pow_mul,pow_succ]
theorem vpow (xs:List F) (k:ℕ) (p:V) :
 val η (xs.map (·^(2^k))) (p.map (fun x=>fpow x k))=(val η xs p)^(2^k):=by
 induction p generalizing xs with
 | nil => simp [val]
 | cons a p ih =>
  cases xs <;> simp only [val,List.map_cons,List.map_nil,ih] <;> try simp only [sqBF,map_pow,mul_pow,add_pow_char_pow _ _ 2 k] <;> try rfl
  simp
def ev (t:F):V->F
 | [] => 0
 | a::p => η a+t*ev t p
theorem eplus (t:F) (p q:V):ev η t (plus p q)=ev η t p+ev η t q:=by
 induction p generalizing q with
 | nil => simp [ev,plus]
 | cons a p ih =>
  cases q <;> simp [ev,plus,ih,map_add]
  ring
theorem esc (t:F) (k:BF64) (p:V):ev η t (sc k p)=η k*ev η t p:=by
 simp only [sc,fm_eq]
 induction p with
 | nil => simp [ev]
 | cons a p ih =>
  simp [ev,ih,map_mul]
  ring
def prod (q:V):V->V
 | [] => []
 | a::p => if a=0 then 0::prod q p else plus (sc a q) (0::prod q p)
theorem eprod (t:F) (q p:V):ev η t (prod q p)=ev η t q*ev η t p:=by
 induction p with
 | nil => simp [ev,prod]
 | cons a p ih =>
  by_cases h:a=0 <;> simp [prod,h,ev,eplus,esc,ih] <;> ring
theorem qNz (x y:F):(x+y)^2=x^2+y^2:=add_pow_char_pow x y 2 1
theorem qNb (x y:F):(x+y)^32=x^32+y^32:=add_pow_char_pow x y 2 5
theorem qNc (x y:F):(x+y)^64=x^64+y^64:=add_pow_char_pow x y 2 6
def f0:V:=[0,(elt 0x2ea3c7819a3a1dab),(elt 0xe0538f93bb4ea660),0,(elt 0x3f15fcebfd3eccb3),0,0,0,(elt 0x6151439926145bf9),0,0,0,0,0,0,0,(elt 0x8bb6c67ae7fa39f7),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
def g0:V:=[0,0,(elt 0x6415fa6540cd80f4),0,(elt 0x508b59863f3f8542),0,0,0,(elt 0x71d925e75b19162d),0,0,0,0,0,0,0,(elt 0xb250ee5384a7cfee),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x8770cb54bbf674f2),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x44a68221aa4a44f7)]
def f1:V:=[0,(elt 0x3ff93823cc8590a8),(elt 83446254490209500),0,(elt 0xa47edf3f3a5118d7),0,0,0,(elt 0x2664adf8ebbe816e),0,0,0,0,0,0,0,(elt 0xb29ae31b9128096),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xd3d9c82da1427e9c)]
def g1:V:=[0,0,(elt 0xa78a51448ca97ccc),0,(elt 0x55452bc55a90c599),0,0,0,(elt 0x9eb268d02cc9e864),0,0,0,0,0,0,0,(elt 0x2552302c4b398202),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xfc1494cff79545f0),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xfe13024c4b04a7c5)]
def f2:V:=[0,(elt 0xf5ed9b1daa4829e8),(elt 0xa0921deea5dc6590),0,(elt 0xf12893fca729ef45),0,0,0,(elt 0x689cf39e98d17415),0,0,0,0,0,0,0,(elt 0xac6a33436defedbb),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xc4c4754c0530f0a7)]
def g2:V:=[0,0,(elt 0x7a0bf59927fbe745),0,(elt 0xfa21b739e89853dd),0,0,0,(elt 0x8cf16ca93f540008),0,0,0,0,0,0,0,(elt 0x4fdb161c3a3372c8),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xd30659ffb83605df),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xa611e068195c9ff2)]
def e0:V:=[0,0,0,(elt 0xc3edfb080564002b),(elt 0x2c7d45de507fc246),(elt 0x62d302d898362637),(elt 0x358d6d0889da238),0,(elt 0x6af24b7e9037046),(elt 0x31f18d5161ae6dd6),(elt 0xef8ea7b77fe7fdf4),0,(elt 0x31684e53e2ef6889),0,0,0,(elt 0x27458908e6d3b566),(elt 0x6a9b77861d2cafe6),(elt 0x5559e5bccf33ffe3),0,(elt 0xe41cff9462ac4b25),0,0,0,(elt 0x62ac3b597ef06fd2),0,0,0,0,0,0,0,(elt 0xb535c9d08bc4e1cb),(elt 0x94873addfeb51c4),(elt 0xb88c19d43bc928e2),0,(elt 0x65bff2b8b13d7223),0,0,0,(elt 0x7189f9584f5e2554),0,0,0,0,0,0,0,(elt 0x7a04784a237b7b71),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x99e47f670d123abe),(elt 0x5271b5546a49a59e),(elt 0x164757ce19bb5042),0,(elt 0x4fa53c1e9f1866a6),0,0,0,(elt 0xe42bcb1c68c6194),0,0,0,0,0,0,0,(elt 0xb91d10acf47deff7),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x4677663b442c6f1d)]
def k0:V:=[(elt 0x68427bc29309f063),(elt 0xfc07799326d69bc0),(elt 0xb90fb46c5c5656f0),(elt 0x3c0e9c2ce6171541),(elt 0x3442e44056dd7f75),(elt 0x1393c66bde277418),(elt 0x8cf38220e4f9e93f),(elt 0x9ea45ed27a1a9dce),(elt 0x441a317c10e6e3c9),(elt 0xd281b360300b490b),(elt 0x143cce713db8fe04),(elt 0x9f521e5781b07983),(elt 0x311d36859eeacc93),(elt 0x510b3e80bc1f2d51),(elt 0x35b52f37fe43f2a6),(elt 0x26f4eca1330c1aa6),(elt 0xb6e8fe1b14ff0a94),(elt 0xedd6c9502e96da44),(elt 0x10ce2e6a045e8dab),(elt 0xb761558f835f8a3c),(elt 0x347aeaf21a5e6dd0),(elt 0x2761c21a3027c3a1),(elt 0x14bfc6ddb791ef78),(elt 0x73e911b962eea8ae),(elt 0x6304dc93f6845447),(elt 0xd0ef46136065df07),(elt 0x1f3d10eac36ae847),(elt 0x6900da388b603c9a),(elt 0xd8afa88644fcc0fe),(elt 0xc9b1c5ff6ba74577),(elt 0xb58ec2c0ee3bafd0),(elt 0xe882100e3072b501),(elt 0x234e3a2258f2ee17),(elt 0x4f52b2b57fd02ec),(elt 0xae560b03e0b1d298),(elt 0x3bc2f6b2f238af09),(elt 0x88bfb6c51b4f5b03),(elt 0xcc231be277a699eb),(elt 0xf70774e049894a24),(elt 0x25eb84b5b20b9ef3),(elt 0xcf728ab6523614f9),(elt 0xeada7201fcbcc9bf),(elt 0xbf5e0f2bf5b6e5fd),(elt 0xdf54ba99d622c1f0),(elt 0x81fb862d2e8af35a),(elt 0x73d32200cfbb4dc9),(elt 0xe8c1d63ce55567af),(elt 0x86ac934feda51467),(elt 0xe11eaa39bc9d5c80),(elt 0x4536944d1be96bf2),(elt 0x944a4cf379b1d468),(elt 0x25533345198defcc),(elt 0x4390bda416c51e4a),(elt 0xb58939febfd5adf0),(elt 0x971d7dd15a879ae9),(elt 0x83ac8b6da995f0cf),(elt 0xa21f177693638c1b),(elt 0xd7967ede13df9de9),(elt 0xd490ef9aef731604),(elt 0x839d3dd0f7a5175f),(elt 0x769deac430f3dd88),(elt 0x4bc3ef5584d6ef48),(elt 0xbae033821f2f2e54),(elt 0xc2aefcd3c5f5cd),(elt 0xb1527c9b5e58d21c),(elt 0x282a4851d87492da),(elt 0xef4665f54a725c0d),(elt 0x178f1a73aa0df240),(elt 0x791d47d58f03e2f7),(elt 0x93f3a04747c5c4d3),(elt 0x61147a208af7a55f),(elt 0x3959b34ba432c37d),(elt 0xb300f1145848b775),(elt 0xba3a872961a41644),(elt 0xb1036214ca39de03),(elt 0xf1ee643371a0c88a),(elt 0x584498c522f79125),(elt 0x943de93dd15c0179),(elt 0x213f09e694839a8d),(elt 0x1be8291a27622e5e),(elt 0xe6e1886ad6301309),(elt 0x4249ff322bc5305a),(elt 0x369200c924d5f4aa),(elt 0xba30484de79d0c93),(elt 0x6a4dc78ee27a678),(elt 0xceb88306f77053ea),(elt 0x1438c9d92f501be7),(elt 0x5f68a15bb5035468),(elt 0x55980936518d2908),(elt 0x7b1a361072a202fb),(elt 0xb3d63295e677a398),(elt 0x4b405d90a05c9b4b),(elt 0xe5fcdf0f2064bbf)]
theorem qPi:e0=plus (prod f0 g1) (prod f1 g0):=by decide +kernel
def e1:V:=[0,0,0,(elt 0x569b67956ab174f3),(elt 0xf1b06cb6ba251d4c),(elt 0xa9e6afdcf1cae2c0),(elt 0x5d94b0d221a1b87a),0,(elt 0xd5719def5871764a),(elt 0xe342a2214eb3f9b3),(elt 0xcd56f1d7c5cd07a4),0,(elt 0x4466fcee6f7b9e5),0,0,0,(elt 0xf5b6c8ce4fbe0c0b),(elt 0x8d38357b1b864224),(elt 0x8af0711d663541ff),0,(elt 0xcb4a79a32a4f289e),0,0,0,(elt 0x1253165d797f0fd7),0,0,0,0,0,0,0,(elt 0x57fd87ff3492bdc),(elt 0xb518d16feffe73e4),(elt 0x38d5eb06c181fd41),0,(elt 0x6fa73a88dbb8066c),0,0,0,(elt 0x2deb93d14aa74aaa),0,0,0,0,0,0,0,(elt 0x18796be17575e00b),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x238c92d8d8126777),(elt 0xd9f52814518ae6b9),(elt 0x86cb0cb3815ddefb),0,(elt 0x7033050aa8676f68),0,0,0,(elt 0x7fb3fc138ac27681),0,0,0,0,0,0,0,(elt 0xb163a97e5a1710be),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x7970c88d8034f2d8)]
def k1:V:=[(elt 0x35c6d3c5d2163651),(elt 0x2f19e12230573a16),(elt 0xbd96179f20435cfd),(elt 0xe3ba74dc3200451),(elt 0xacf7700561dc082d),(elt 0xc99d948773a266b5),(elt 0x8d1d4cc6acb2db95),(elt 0xdde154a2a62654f4),(elt 0xa692a2064ff829b),(elt 0xa111101c170fabab),(elt 0x8917acd7dd39e63f),(elt 0x2a78255f37c9e786),(elt 0x1749890cf6081404),(elt 0x85b438267291b68e),(elt 0xd6b8bd0179efbaba),(elt 0xd5b0f82026904b8f),(elt 0x926a2ec565ac4a37),(elt 0x4c9e59cbab20aaa8),(elt 0x82c5d822563af51c),(elt 0x18f9fae000621489),(elt 0xfbb9b802f7847978),(elt 0xaad01d6c9845cb3a),(elt 0xc255f8a64c6c3751),(elt 0x8f159e58c0f73a5f),(elt 0xea4c3b00bd411464),(elt 0x337698df89acc5d7),(elt 0x8f3807e0ceb3047d),(elt 0x231111ff48b73099),(elt 0xd9dcca8a576624e7),(elt 0xd05e456fa32b2f9b),(elt 0xa14783b1b0990c65),(elt 0xd2e9f253b5a36593),(elt 0x2ead83a37d766d67),(elt 0xb604a3f9ee5f329),(elt 0x4ae59a4660226130),(elt 0x3f1ca6163db12def),(elt 0x3ad97b6f980829a3),(elt 0xfddd24a89709cdc6),(elt 0x8ef924a0534a3556),(elt 0x5e0d266d9a59aff5),(elt 0x459cd441c2542c9),(elt 0x3c0bf21155f91af3),(elt 0xfa1d6acaaab4d22f),(elt 0xc2c5c11656eba2fe),(elt 0xbd00ce8f7deae01b),(elt 0xd90d01e686e7ff07),(elt 0x510fbae373dd4fc0),(elt 0xb24e49d6cfbb5dac),(elt 0xe6a20c69437cdefc),(elt 0x266d00fd3ba05de8),(elt 0x7410673e57dfa2cc),(elt 76933528737061198),(elt 0xc772eaa9eba43545),(elt 0x6de397f74758de15),(elt 0x57da3ef5a60f0712),(elt 0x25e9a873f012c97),(elt 0x328ecdd1d8a4bf3d),(elt 0xb57186186047a5bd),(elt 0x97b5333bb2d9a258),(elt 0x725b546569d6dc6f),(elt 0x480423db648351a1),(elt 0xa74da50385e12f6d),(elt 0x87d481ed1715e23a),(elt 0x1c188b907c4b60bc),(elt 0x4a90b1f730df84fe),(elt 0xe256ba0815462129),(elt 0x2b31da81c692ba99),(elt 0x2cd01862879b6505),(elt 0x612d9fd3b52dcba6),(elt 0xfb56703a415e9c23),(elt 0xbed63b26ee73e3cd),(elt 0x80a169744b2ae5d7),(elt 0x3813b44bad138b7e),(elt 0x63efed4dacb94d3b),(elt 0x7c9135583034f238),(elt 0xc42994a828e661f4),(elt 0x4d8e89795c387ecc),(elt 0x187fac8341ab69c),(elt 0x3846fc3e4eb6d38a),(elt 0x3641cefe48ba5b2d),(elt 0x34e85a014b6d5ccb),(elt 0x9a19b70ce500089d),(elt 0x12b7cb6ed21cb040),(elt 0x4712b29309afed0b),(elt 0x932aa352cc8af518),(elt 0xc9cedd2dd7129323),(elt 0x1bfd6471c46e8304),(elt 0xbb2eb6aa27b34ac8),(elt 0x9d4fefc2a62e7b0e),(elt 0x25eb1424f71d2e0b),(elt 0x281bfa0db5d1229a),(elt 0xcdba39015fa64770),(elt 0x465224e665a0e51b)]
theorem qPj:e1=plus (prod f0 g2) (prod f2 g0):=by decide +kernel
def fin:V:=[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def qNT:V:=[0,0,0,(elt 0xc3edfb080564002b),(elt 0x2c7d45de507fc246),(elt 0x62d302d898362637),(elt 0x358d6d0889da238)]
def qNU:V:=[0,0,0,(elt 0x2ba04b48e04363f2),(elt 0x3670561d4290d6e1),(elt 0xf5e7ad4be8081170),(elt 0x68125cc031179009),(elt 0x4d33946bf6e97a62),(elt 0x16472c3e9f775430),(elt 0x75cbf2df830cff7f),(elt 0x72c0bb862e564d18),(elt 0xc3b2b384fe5dd6f7),(elt 0x60afb5ac62fd9d8f),(elt 0xca42b447923bba0e),(elt 0xdee0840f63e35469),(elt 0x965a5ae2529a8396),(elt 0xc97efd52cc9f8f19),(elt 0xe6a9c98cbb056dfc),(elt 0x49894507df930216),(elt 0xc56c4ec8a7ab9b83),(elt 0x831d006f01518f60),(elt 0xa4cc5fa49fb13bee),(elt 0x878604799128bcf6),(elt 0xc7cf72b6576f0db3),(elt 0x1856f7ff5a4e5909),(elt 0x22a1105f91ec8b9f),(elt 0x4e4328347f09901d),(elt 0x774b3e7dffa0642f),(elt 0xbe0e54ba2d17d32c),(elt 0xd9b94c56516254de),(elt 0xc589726292e05b04),(elt 0xe9cf001e04a556b9),(elt 0x48aecc6a48d30272),(elt 0x6d585389733f112a),(elt 0x141f77f2ee5e1df2),(elt 0xaf1d4e405fa26012),(elt 0xd81ed6ebd771efd2),(elt 0x72f88bf891d0063d),(elt 0x64d339813dcaf6bd),(elt 0x1bb2a59b6dcfc3f0),(elt 0xb7e30a8224bc05d8),(elt 0x13988511ff2922e6),(elt 0xc176a7ffde2f2789),(elt 0x5bd72127252ebb64),(elt 0x3c76b342d3e9ae88),(elt 0x9aa72c63fd0180f3),(elt 0xacc63d01e2a0c9fc),(elt 0xd1a363ca57e5881e),(elt 0xf42555b4d74234de),(elt 0xea57e171da3fad06),(elt 0xdce338275394d74a),(elt 0x8b19b6c8228ee259),(elt 0xbbe52d74ab6bcb9b),(elt 0xbb2f00cf739178a4),(elt 0xb590dbdb2f3fd1dc),(elt 0x5c1b9a42045d0cc2),(elt 0xe7355d03146a45bb),(elt 0xe4ae4842b321fd16),(elt 0x2ca626c16be47f06),(elt 0x9743dbee538b53b),(elt 0xdfdecc4ddc7655f0),(elt 0x3a76d01276b7394c),(elt 0x8649efc9a27dd260),(elt 0xd1bb6eee8fe55908),(elt 0x227b7b2ac3db514e),(elt 0xccab6bc12f88bd40),(elt 0x21b4fab66e70cfd9),(elt 0x434849b5e77409fe),(elt 0xbf89dcdbdc2f83b3),(elt 0xc2339509ed2c62b0),(elt 0x585240d6780b90a8),(elt 0xc18b5725c89d242f),(elt 0x24be3821ad7c7566),(elt 0x6a1c6040f242ee4a),(elt 0x9a671fdb33231023),(elt 0x4bf77c64776caea7),(elt 0xf3c8e5750beddfd0),(elt 0x2b89cb20dca76c2d),(elt 0xe3ee51e4558b9d6f),(elt 0xda7f23c4b9212fa6),(elt 0xbfa1d88bd06efb96),(elt 0x38b60d5f962a604f),(elt 0x8b2480cdb610e72f),(elt 0xaea42bb6fb3e01d5),(elt 0x30afe566427f5b63),(elt 0x92ce0513104e6fe6),(elt 0x61af9a270c89d76),(elt 0xc64887ec73191bf4),(elt 0xaff6cd564814a88a),(elt 0x396f99ed88e0552),(elt 0xa9f14adc28acb83f),(elt 0xfe9633223ac5390a),(elt 0x752036ac17dfcb3a),(elt 0x6e046a056b631c9e),(elt 0xfbf31858b38e835a),(elt 0x72252de8618ab014),(elt 0x35450a538f852a31),(elt 0x18dce2f777dc9886),(elt 0x1dfde9645e1d78a2)]
theorem qOK:qNU=prod k0 qNT:=by decide +kernel
def qNV:V:=[0,0,0,0,0,0,0,0,(elt 0x6af24b7e9037046),(elt 0x31f18d5161ae6dd6),(elt 0xef8ea7b77fe7fdf4),0,(elt 0x31684e53e2ef6889)]
def qNW:V:=[0,0,0,0,0,0,0,0,(elt 0x7f13c672ef7a11a4),(elt 0xa20b003a430c1eb8),(elt 0xd19e9c6f0570e6c4),(elt 0x987649ce1106c3eb),(elt 0xd324f2d9e7ae934c),(elt 0x670ccb5a18ead224),(elt 0xeae6d8ee59d45edc),(elt 0x9587bd7e8b338661),(elt 0xd15ec8e9ec3928ce),(elt 0x42821a0c8bcb6803),(elt 0x4410820738ff878f),(elt 0x1bd18583a440d652),(elt 0x44786cfa1e2550d4),(elt 0x1e52886e0339ab67),(elt 0x59968b6b71e37ab6),(elt 0x4052b2601b5da84f),(elt 0xae492a32a367ecb4),(elt 0x6c837927ceb26d2e),(elt 0x5177a51387e29661),(elt 0xb42d1bbb85aa6213),(elt 0x5af37d8b95ef0255),(elt 0xdc288cbe1c5bba6a),(elt 0xdab779f9340cd047),(elt 0xff194f31664f1996),(elt 0xb0a8494f0b0e4bcf),(elt 0x382cf9ffd5638fce),(elt 0xdeeae3d1f499f5cc),(elt 0xee3f018348825c8a),(elt 0x523c5841dec3d7e),(elt 0xba136062fdb77c38),(elt 0xa17c1957d5896935),(elt 0xc49a0b7750bdc0f9),(elt 0x5d3deffcf5eae0f7),(elt 0x5a5bd3c7bbaf8a4c),(elt 0xfe6543f875b13336),(elt 0x852b887014be55df),(elt 0x95cf0e5e836cf531),(elt 0x8c26dffc5aec8e15),(elt 0x4f4c265b368184e2),(elt 0x412b6c2a37c2f104),(elt 0xa652352dbff10a90),(elt 0x60d24121e1385e09),(elt 0x89a5ee346291543a),(elt 0xc1d427f4d2a623ff),(elt 0xac44461fdc5037d5),(elt 0x7d29e8676cddf241),(elt 0x2d0c18b875be9a4f),(elt 0xe5397ad010d8e7d7),(elt 0x14597778e6f6ffd8),(elt 0x125104a427f88e5d),(elt 0x1549b55ae84fe4a4),(elt 0x6438bac0b444bcd5),(elt 0xf7f8628ebd2e5801),(elt 0x7cef978c407b9cf6),(elt 0x70c86eb6001913d0),(elt 0x3ba123dfea92b3f4),(elt 0xb738d339b074259d),(elt 0x94059a276cae0e12),(elt 0x90b2b5b5512f9d61),(elt 0x2ba2b128e297b4f1),(elt 0xf05446336ca23faa),(elt 0x533546495cbec1c7),(elt 0xb815b239506edcae),(elt 0x2531ac7aceebab9c),(elt 0x7e3c87e6664bcd8a),(elt 0xac57d380b919f3f1),(elt 0xc6e47a2d19ff7208),(elt 0xe5a6d71d8f2dd9e0),(elt 0xdd074110a881b33d),(elt 0xf8b5350ed8fcc801),(elt 0xa75dfc7bf0d51eb1),(elt 0xa535cc640eaa9c51),(elt 0x4e41c346f0454c59),(elt 0x83df480620cb1e2a),(elt 0xfdc25a73a3ea0491),(elt 0x75508311ace4484c),(elt 0x292ed451bcb9fcfc),(elt 0x480699e01c37f0dd),(elt 0xfa230cf2d0b660f5),(elt 0x4fceabed39eaf7bc),(elt 0xf2f893a114a234a8),(elt 0xf7bc970a296b1065),(elt 0xa4895d5a1c58fe05),(elt 0x644adc17d22ce438),(elt 0xd9d3c822b51079e1),(elt 0xd3cf9da4b1b953fe),(elt 0xfac40e74a5b56ec9),(elt 0x5026b9422ddc015a),(elt 0xdc3e0e648448f3d6),(elt 0xfc7bade5aaca7eb1),(elt 0x96337b4038ed21a9),(elt 0x9954cec30328d65b),(elt 0x9bd48750808972a),(elt 0x4d81e8fff63932ae),(elt 0x8f47ca1eb174e883),(elt 0x2392c6c2ccec4bc8),(elt 0x59bf6eec7216973b)]
theorem qOL:qNW=prod k0 qNV:=by decide +kernel
def qNX:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x27458908e6d3b566),(elt 0x6a9b77861d2cafe6),(elt 0x5559e5bccf33ffe3),0,(elt 0xe41cff9462ac4b25)]
def qNY:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x94ea7670b1c4a2ed),(elt 0x44cd5c30df5cfaec),(elt 0xffef8f0d5deea239),(elt 0xa74e706d5edebe78),(elt 0x7c837d767cd9af3d),(elt 0xc1e7c3590115d446),(elt 0x89481faf673e5133),(elt 0x191f416e49a3d328),(elt 0x8c04934c050ee174),(elt 0xe32aec8f699e368),(elt 0x5b02105f44662bb6),(elt 0x14eff8fc4056b275),(elt 0xc6cce1cb55bf55f8),(elt 0x63e04bb80c124e6b),(elt 0xefe12d2a67771966),(elt 0xe720ae1850efbf39),(elt 0x95604146abcc0a23),(elt 0x240bee7b50b1575a),(elt 0x98d1ee789528d6a6),(elt 0xef2de394c60c2491),(elt 0xc0066a8f22579026),(elt 0x91d6051004afa13c),(elt 0x42358c415a9cf885),(elt 0xb60964dedb337f7d),(elt 0xd4e67ddea2bc21d3),(elt 0x85cd876c14d4ddab),(elt 0xc12228b3233e41ea),(elt 0x17bb90c80a6938bf),(elt 0xe61c92f57da690a8),(elt 0x955c14fe1330b7e6),(elt 0xea03581079cbc42f),(elt 0x8f48a12ed089fc4c),(elt 0x32fce05d4b08384a),(elt 0x47ab6fec79d916c6),(elt 0x1d575f281ce12f6),(elt 0x566497b82e5980fc),(elt 0xaedd3d9788ab0ce1),(elt 0xbe3109315d6fe4ac),(elt 0xdcf621974bcf746a),(elt 0x2ff78aa56afe99d8),(elt 0x967533750840a304),(elt 0xcf327b95a9796bc5),(elt 0x62017e8a32dca1fd),(elt 0xe750ac8b106e3d1),(elt 0x1a7d48715b1c0aeb),(elt 0xa201cc90891dca2d),(elt 0xbc35cc63a14f2134),(elt 0x51f2c58c89a44150),(elt 0x787d750fc7edb91e),(elt 0xc681dac01a25bc21),(elt 0x9baa4be63f0bf435),(elt 0x6942f3119e008cd),(elt 0x93f97097fc6dc8ef),(elt 0x6b63bd157c93a6e2),(elt 0x721ed2239d89f78),(elt 0xa7c4357a2fa1aded),(elt 0x75381dfcb127b376),(elt 0x484838d1e0ea4ccd),(elt 0x853f49b0f0187654),(elt 0x31ba7bf0b2e821ef),(elt 0x6b92191cd115ab1f),(elt 0x348ac04e93e7dbc5),(elt 0xa46b5ca502f860f3),(elt 0xd75edb2ce7f8a5a8),(elt 0x6ff37fec9253d08a),(elt 0xf8cdc99a17b8ec0d),(elt 0x75fc03b672274b2d),(elt 0x46ee84ee0265e72e),(elt 0x4eba33f2733d310f),(elt 0x63a3b047fe92a3b7),(elt 0xce9a3749be76cda3),(elt 0x9012a6f545e64799),(elt 0x1e9cca3f89ade7af),(elt 0x7dfb38cc39a92d4),(elt 0x604a9f6f24f86004),(elt 0x38b31658271a1bed),(elt 0xd12f390822ff269a),(elt 0x3bf48a7eecfe6944),(elt 0xfb4f3aeebd466cad),(elt 0x28f19a61da3dcefd),(elt 0x294dbd504d46dc39),(elt 0x4fb7c55998ce83d9),(elt 0xdd5646362c8cda8c),(elt 0x5784be05755176cf),(elt 0xc896a90e77a4e1e8),(elt 0x590ae2e83ff5092a),(elt 0x7029038bc88a7417),(elt 0xf14663aa681c502c),(elt 0xef870037fd9def3b),(elt 0xbc96fa1ad1937953),(elt 0x5a668ae284d19966),(elt 0xb08277624120b7c6),(elt 0xca34d164a20f058d),(elt 0x587e9ba4bd5ab38),(elt 0x69a057e9cd9ec964),(elt 0x8a94effded28c64d),(elt 0xf9497aeaf19e1a21)]
theorem qOM:qNY=prod k0 qNX:=by decide +kernel
def qNZ:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x62ac3b597ef06fd2),0,0,0,0,0,0,0,(elt 0xb535c9d08bc4e1cb),(elt 0x94873addfeb51c4),(elt 0xb88c19d43bc928e2)]
def qOa:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x153bb1043027e654),(elt 0x2013cd290633dabb),(elt 0xf68c3cc83be70609),(elt 0xcc3d61842e4a1d71),(elt 0x2d16b049c58b924b),(elt 0xd92747708c72ec48),(elt 0x7fd31d8897e9f294),(elt 0xbc66eaf78f29055c),(elt 0xfa3a55d1c6ad15d),(elt 0x55c94e566b44a45c),(elt 0x9ebdfdbc8c5fbcfc),(elt 0x17b7fa9d03f463b7),(elt 0x408a9203bd8fbfa),(elt 0x31cf34450416bba9),(elt 0x795b675a801aa30),(elt 0x48782cec1f2e1a1b),(elt 0x68403ecd1d502bd0),(elt 0x31f5dfd0079015df),(elt 0xe750e514288536d5),(elt 0x21334d218da16661),(elt 0xab4a42d8522bc9e4),(elt 0x97aa8ddeee7935ba),(elt 0xc4018aaa0d6f7d41),(elt 0x764c3c6fa2f1d546),(elt 0x3564bdd078dd977f),(elt 0x3a33d6d0d0117773),(elt 0xacd87a9130dfd34),(elt 0xd9bb2f9ed450e47),(elt 0x667511aa547bdbcb),(elt 0x2a58c29472799efa),(elt 0x20ab28a17b0452d9),(elt 0x225c1637d96fa017),(elt 0x7635cbc95e97b6da),(elt 0xc80d6001ff021295),(elt 0x6b4d7da26c8a867c),(elt 0xef0918d7ff42982),(elt 0x475bb0298bbb6098),(elt 0x47e84cd6567d4988),(elt 0xfe00204c14050e4e),(elt 0x5627536d8ef935e1),(elt 0x2f96569940542eb7),(elt 0xce268ce82bfaa9a),(elt 0x22618044eed7f461),(elt 0xf08bef9d095ee87b),(elt 0x93dbfe8a0620961),(elt 0xdf6aa994017425ab),(elt 0x39827327b6629ba1),(elt 0x367725d0a9ece361),(elt 0x77f6bb9e21faa22),(elt 0xfb117186b5ce682a),(elt 0x17286834aa88cf5b),(elt 0x10540441a5b5deb2),(elt 0x166dccaca1eebf08),(elt 0x4e0c9f7c41c7ccaf),(elt 0x30e5f78b2cce03a1),(elt 0x91afbbed4f85b4b6),(elt 0x8b1c30392c8adce9),(elt 0x3a557cef0923ec59),(elt 0x27d7481241a50ae0),(elt 0x31ba0c0a3b45d631),(elt 0xb54906cee8b314f4),(elt 0xcd17587ee3fefcd1),(elt 0x717c94d00cc0113b),(elt 0xc0e5686b5b221cd1),(elt 0x8e5e3dbfc224aeba),(elt 0xca9424fa033aba99),(elt 0x739a2788f5d44527),(elt 0x40f0f9d6a4ecb150),(elt 0x5b548f8359b8a210),(elt 0xe31b54ed133cae6b),(elt 0xcdaf1ca2959e980d),(elt 0x66ef1dbb32bb183d),(elt 0xb4ae5a78ff2646f1),(elt 0x4227e03b27bcbfe5),(elt 0x8982354819861d22),(elt 0x7bf9f4531457482d),(elt 0x22bcc779676e5b29),(elt 0xa597807807125010),(elt 0xa10e167c234eee21),(elt 0x3cb58022f5f0f4),(elt 0x1d5e5c170219137d),(elt 0x1f6194a57abbf8f3),(elt 0xfb71df0479da1bbb),(elt 0x16dfb39661bd7435),(elt 0xaf51678b24d5ca68),(elt 0x8ba6865c7c60ccf),(elt 0xf001878a2249975c),(elt 0x44144c82ed835ab7),(elt 0x9fbe4ce72527dba3),(elt 0x1da7f53cd0b40f5c),(elt 0x199c71878b0bb265),(elt 0xfddf795716d6a0e5),(elt 89581796568694531),(elt 0xfc1e12dd3aabb40b),(elt 0x1372565322b0063e),(elt 0x44f42df874828aa4),(elt 0x96eb5cf0f47244a5),(elt 0x9392a7ba637598ed),(elt 0x23d79f6ef460083f),(elt 0xe2325b791339b03c),(elt 0x7fbb87cb9d6b4d5f),(elt 0x8199054dcc28400),(elt 0x69cd8c58866557db)]
theorem qON:qOa=prod k0 qNZ:=by decide +kernel
def qOb:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x65bff2b8b13d7223),0,0,0,(elt 0x7189f9584f5e2554),0,0,0,0,0,0,0,(elt 0x7a04784a237b7b71),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x99e47f670d123abe)]
def qOc:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x30d8e4d0dba8354),(elt 0xc8a9b3056fea4be0),(elt 0xe0f6427a4053745f),(elt 0xea9f09eada27788),(elt 0xe2743cb64a2e715e),(elt 0xadcba571f7ba949c),(elt 0xea614c479186a0ff),(elt 0x432f192c447526fe),(elt 0x4b5609001a049fe7),(elt 0xf5114339d9edc747),(elt 0x932f93bcb1d22280),(elt 0x9af5f4230472214),(elt 0x47ac926b50a9366),(elt 0x7bed387a0fafb499),(elt 0x6737347068f26fe9),(elt 0xdfafa1011f831518),(elt 0xd41c85b65f8c1776),(elt 0xd81dbe6e60f0b3c1),(elt 0x76c6411a172edc39),(elt 0xf8c12aa1012b8071),(elt 0xb237470a14d1979b),(elt 0x68634d229b076984),(elt 0xa98f82a5dd3bf92e),(elt 0x4fad18caee0c813d),(elt 0xbda9e46a60a5dfd1),(elt 0x205112a00d199d35),(elt 0x5a5a3d9e7b390c97),(elt 0x79f68c51c1612339),(elt 0xf511939148b53bf3),(elt 0xf1a4dda4928e5b),(elt 0xfc2cdab98003256d),(elt 0x663ec2a5e128087),(elt 0x3762969638f23976),(elt 0x1f0578097dccab7a),(elt 0x366a0aa60d616eb4),(elt 0x5c995460c25fd199),(elt 0x3795df521f396a),(elt 0x8cb20eebc2909f0b),(elt 0x6fc14bcfaed6ed1c),(elt 0x2a2eb4db8e109bfe),(elt 0x6d52b26dc9fe3cf2),(elt 0x6294fef34a650285),(elt 0xd578801e412d4ada),(elt 0x235d5fa52e7f5716),(elt 0xf6211a93bd43fc0f),(elt 0x838aedae37f33dec),(elt 0xa46640513a7820f0),(elt 0x934b25cf6f32a828),(elt 0x8f303e1578555fb5),(elt 0xb8e20ad9fbb4c85a),(elt 0xc9407dcb5d79d10b),(elt 0xf4a4eaa3b37acf94),(elt 0x9857490125357c6a),(elt 0x3d22f0b2b34db871),(elt 0x5e7c011516a8bd77),(elt 0xe0fda4e17f867db4),(elt 0x26c254031c71ec98),(elt 0xdeb5b21d0bb1b054),(elt 0x30866c957960ad62),(elt 0xf74b3aafae553157),(elt 0x109147a63b39129c),(elt 0x1d99e8cb893ebb65),(elt 0x956623be25586ca2),(elt 0xc82df27244c931e2),(elt 0x126a13364974fcb9),(elt 0x402164eeb9e5ba7a),(elt 0x7488ba8b839fa35f),(elt 0x59f009b6bfef1e00),(elt 0xf159605f0555f4d6),(elt 0x7d140aec4b0b631),(elt 0xe4427cc92ff99d75),(elt 0x858549411178e898),(elt 0x8dc78ad58512b715),(elt 0x8d75bc477c810f10),(elt 0x6ee0026356081ba6),(elt 0x4caacec049e49ef6),(elt 0xbd5259768ecd2674),(elt 0xf29b0247b5a2c187),(elt 0x7f342fd255ef1212),(elt 0x47368d6005689fcc),(elt 0xd81facf6c87fb71a),(elt 0x4b64a26a4a3574fa),(elt 0xcc04b467eb688b1a),(elt 0x28208a895f2bb241),(elt 0x82d63e3d77b7aff1),(elt 0xecb64eb9988d8382),(elt 0x229e90d88d9cc2c7),(elt 0xb5345a024ea48480),(elt 0x7e7593d487781ee2),(elt 0xed03f55fc1e33f0),(elt 0x48ab8d58ab2ed544),(elt 0xed8b49595db3f2b4),(elt 0xbc882e79927ec3ac),(elt 0x68108bb20435553),(elt 0x903dbe0688965ca0),(elt 0xf5c8148276be0865),(elt 0x339890a343da1a1a),(elt 0x1b62097e221c7b09),(elt 0x2e38d25386ee850f),(elt 0xe47b10f3eb2bf403),(elt 0x1d33ffbaac3ee591),(elt 0x329e3ad9bf7b48b4),(elt 0x7866b6a2422a16e2),(elt 0x3ccd55cb65f5c743),(elt 0xae4cc0aa18fdcdfa),(elt 0x6e9f78a8e7a046f),(elt 0xaa5485799307acc1),(elt 0xe81c38baa6804c32),(elt 0xf3c96193ce828376),(elt 0xa24d5eb9aa49354b),(elt 0xd96fee8c66a4b92b),(elt 0xd132946dfc5af85e),(elt 0xdebd024cfbd91253),(elt 0x9372230e4d7fb1c7),(elt 0x5453dc0a386b8356),(elt 0xb91ead5fe57c3d2f),(elt 0x88c46e28d67ab5b3),(elt 0xe5d9f12971a1e6af),(elt 0x4c7934b3e2bcaae3),(elt 0x4994b61f51ec8775),(elt 0xf3e00f604e74ddf4)]
theorem qOO:qOc=prod k0 qOb:=by decide +kernel
def qOd:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x5271b5546a49a59e),(elt 0x164757ce19bb5042),0,(elt 0x4fa53c1e9f1866a6),0,0,0,(elt 0xe42bcb1c68c6194)]
def qOe:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x83d5aabe7426148a),(elt 0x1d43f4a2792cc9f5),(elt 0x66c8b32591aacd5c),(elt 0x1f63cbee8508ec5d),(elt 0x97281ca1d1b94f8a),(elt 0xfce279b671c1826d),(elt 0x396e835c126c4d1f),(elt 0x8987980ee26f3c6b),(elt 92082268389098793),(elt 0x3f04f98ae97b2f9b),(elt 0xb3408e749c2d8ba),(elt 0xc879ef4f66f31463),(elt 0x967cc57de98fb44b),(elt 0x1ef22b15737a362c),(elt 0xaa3a3209da0ec683),(elt 0x8d8290eb3342375d),(elt 0x5ee0c8ccc2334f35),(elt 0x8310a7d591048f8c),(elt 0x2894db1ea3444cb7),(elt 0xca810a29cb470704),(elt 0x6d74b813d283730b),(elt 0x6732c2275ae0861e),(elt 0x8dfd9ae86b61d5d),(elt 0xa3ac017970a04aa1),(elt 0x50e799e133c212c8),(elt 0xf4ed9776ca8838b6),(elt 0x4f9ff0e05d1924b5),(elt 0x4a524be705dd9f82),(elt 0x28a888899df3bce5),(elt 0xfb6ea8c5d2969617),(elt 0x711558202148878c),(elt 0xf7174e0d7c821e2e),(elt 0x53abd0f40287b223),(elt 0x13a3078b9a141207),(elt 0x3559ef66be47b512),(elt 0xcfe32adbdb572b78),(elt 0x93812a50491ae230),(elt 0x5ac65e91d5811eab),(elt 0xd6017f3068a9d0c6),(elt 0xd9530d61f4a49dac),(elt 0xb46b07014acf9ab),(elt 0xa9fbfe5722abb851),(elt 0xcf91b712e58e0875),(elt 0x8a49a6b58693da1),(elt 0xf9e16f2591ba1bce),(elt 0x5ccea8dfb7a92f88),(elt 0xb1cd72ea4d1e9ca9),(elt 0x8bd24b87b02f5166),(elt 0x80679789932d18cf),(elt 0x61b6122dc068f371),(elt 0xd83a68ff17c44579),(elt 0x3344a30ce9ea28ef),(elt 0xd9cb160114fe608e),(elt 0x4814945d69a9fa4e),(elt 0xdd3c6723d44cd477),(elt 0xf298da52cd8b0ff0),(elt 0x6be5b501cfdc237a),(elt 0x9d18ce7144dd2629),(elt 0xe53d257a0929701f),(elt 0xccd95680aa2a441),(elt 0x75170759bc78aa99),(elt 0xac5357544461a53a),(elt 0x7859e0da6d9e4d4a),(elt 0x313e45434f3a14f3),(elt 0xabe4291265e5d7f0),(elt 0xc9611a1eaef472cf),(elt 0x9ff11344c8125e92),(elt 0x7d860424f239e922),(elt 0x4a56fa7fc62a4adf),(elt 0x7ba4f57e65c5eedb),(elt 0xa86f2ca7fa9634fe),(elt 0x5bf3796c1a8a6b4a),(elt 0x74725fa453b6caa1),(elt 0xd116d72309ccc1e8),(elt 0x84e2f3771a42b1c3),(elt 0xd1bd8c8279f72f77),(elt 0xe43a70e1da042eeb),(elt 84949022806370140),(elt 0x628f76bdcaf6b78),(elt 0x45087a66338c68b),(elt 0x83e1c4009d08beec),(elt 0x560d5791c27a91b0),(elt 0x1ba9ba30fa80e8fa),(elt 0xa29d8b621cef8f37),(elt 0x2bfc858efa0eb55c),(elt 0xe48fb5ca7e0f2e17),(elt 0x24df3e360948ffc2),(elt 0x3a9dbdc5c15d4adb),(elt 0x75de0e2284b7378a),(elt 0xbb51d72d6d02521a),(elt 0x69223a65328cd10c),(elt 0xfca5e1371ea2e841),(elt 0xe435ead89e8601d0),(elt 0xa2bd37585fc12b90),(elt 0x2f2252cf923a8b7e),(elt 0x809f1cd74a79f115),(elt 0xc420fd05d62b8f7a),(elt 0x455a37d353da4686),(elt 0xfa9af0eeab47b38),(elt 0x56ba814040d89de1)]
theorem qOP:qOe=prod k0 qOd:=by decide +kernel
def qOf:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xb91d10acf47deff7),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x4677663b442c6f1d)]
def qOg:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xae4a607d1699fb64),(elt 0x8fe8b9ab5c27ce48),(elt 0x5b12b1ca48c5709b),(elt 0x6214ca948c6d7ef4),(elt 0x1dcbe47e3ef28ce0),(elt 0x65f8c32f2d099142),(elt 0x8d2148451a24d3c9),(elt 0xd0500ca045bf6fa3),(elt 0x178890d8a856aa32),(elt 0xd31dff3f70bfe88c),(elt 0xff5e0a08a3067738),(elt 0x81c7f668b73b9979),(elt 0xb77abc9d781aaa8e),(elt 0xeb31bee6c24a006f),(elt 0x34f13ddc99f6c760),(elt 0x8bfbc1627b94a824),(elt 0x91ce2b7aa875628e),(elt 0xf639c90ec3b5df11),(elt 0x7f3cd06897c17af6),(elt 0x1768200a277eb44e),(elt 0xbb3d40c23c1d5d45),(elt 0xe3eb12bf3a7e567b),(elt 0x24b34cbc58571a1b),(elt 0xd67b6f924b77bde4),(elt 0xf2b4243449ce5fde),(elt 0xea60fe33e39d0bf6),(elt 0x62da112c36429bf2),(elt 0x3d61afe2c9f0865a),(elt 0xbce578ca30167acb),(elt 0x6cc9e8cd3653bd7),(elt 0x3cefc7a5d4bffa66),(elt 0xa333ebcf871f0d4f),(elt 0xf96ff3bbb5724515),(elt 0x6779649f1ea43b0f),(elt 0xeb8eaabcbda6b5ad),(elt 0x815f4b6c3dd48a97),(elt 0x675a25f67f6c78e3),(elt 0xb7a5872f5c8d8975),(elt 0xdd9a9cad6cc6536d),(elt 0x4991824062d3f589),(elt 0x1ee82e17bb6b06f4),(elt 0xa0e17f02ae99cc79),(elt 0x17ac1ab07e7a4ac7),(elt 0x20fd19bfe000a261),(elt 0x7b8dc617a3674ec6),(elt 0x4730a3151e504c),(elt 0x722c4a4e88b21a91),(elt 0x4d6eb4930e2c345c),(elt 0x55aba265d9172574),(elt 0x1ed6bb2f32ad2047),(elt 0x3f6ec5d14ff08048),(elt 0xb21ee4ccb5d73235),(elt 0xf327453c82887260),(elt 0x6b1c40f3d41adde4),(elt 0x189ac8f142385c0d),(elt 0xc467087430c6a7c0),(elt 0xe665c25756394d05),(elt 0x2f61a5adead608de),(elt 0xbd6def57337e0802),(elt 0x494a0d0002dbac22),(elt 0x2358ec355404d28),(elt 0x612e4fd8c6cf97c8),(elt 0xfe4fa4c9e1240585),(elt 0x60422ff882195466),(elt 0xf187c26cad16c16c),(elt 0xc1588080f08c7a7a),(elt 0xf101e1623af0ab20),(elt 0x32551575e59db2cd),(elt 0x589207c1deb1c9f1),(elt 0xda3bde6f88a5ff4c),(elt 0x9a5238604b9c8650),(elt 0xe983447d8885633d),(elt 0x4fe892b1eaf3f2af),(elt 0x19890f72d8e7e5b1),(elt 0xf6ca410b1b53cac4),(elt 0x47f11aec4717a40e),(elt 0x769b278d90b19cd7),(elt 0x701d45ba9f8ff989),(elt 0x843fb46329a391f5),(elt 0x973ba27abfc93cc9),(elt 0xccd6f6fb0e597b89),(elt 0xb36b72119533f1c2),(elt 0x2c523eca25239bc3),(elt 0x62c288d3cda456b6),(elt 0x59fc3bb128f5adfb),(elt 0x88a9c588e6cafdbe),(elt 0xb6d9d6f43a248483),(elt 0x43eb2f7357b45fa8),(elt 0xdea6099ae6e6a4d3),(elt 0x5964a84b71e1db5a),(elt 0x6d907eed10b6f96e),(elt 0xa006ade72a3a154b),(elt 0x416a39a70aff6289),(elt 0x737f870bd459f037),(elt 0xcbd5329bb7b5a074),(elt 0xc5289efde5470070),(elt 0xd43636df22c9f709),(elt 0xc225c1e4a582fd4f),(elt 0xa569d767aecf8d6d),(elt 0xf17d9fd9e67549),(elt 0x9a45d4a603f34952),(elt 0x559b8624969e7569),(elt 0xf454a4cf3b2f84d4),(elt 0xbfe951777ecd3534),(elt 0xa000d65237e5ddc4),(elt 0x1fe8348d646764eb),(elt 0xd36c8cb446808b71),(elt 0xab902c72cb44234a),(elt 0xcbfa876d92cac771)]
theorem qOQ:qOg=prod k0 qOf:=by decide +kernel
theorem qOx:e0=(plus (plus (plus (plus (plus (plus qNT qNV) qNX) qNZ) qOb) qOd) qOf):=by decide +kernel
def qOh:V:=[0,0,0,(elt 0x569b67956ab174f3),(elt 0xf1b06cb6ba251d4c),(elt 0xa9e6afdcf1cae2c0),(elt 0x5d94b0d221a1b87a)]
def qOi:V:=[0,0,0,(elt 0x2ba04b48e04363f3),(elt 0x3670561d4290d6e1),(elt 0xf5e7ad4be8081170),(elt 0x68125cc031179009),(elt 0x4d33946bf6e97a62),(elt 0xdbd0877ebcb3d050),(elt 0xd24d53d364ed2445),(elt 0x5858ac4e0efffeef),(elt 0x6ad1fa69ffcda642),(elt 0xe87666b27e947342),(elt 0x8a11d7bf63736b25),(elt 0xe584cefe3031cf54),(elt 0x91a6e6db7ab9931b),(elt 0x3b76c441a3e34568),(elt 0xda47023222ced027),(elt 0xc1b5b45410b2fd2),(elt 0x562c886ae025c7c8),(elt 0x6e907cd3069c2fc5),(elt 0x51b9f6d4159947e8),(elt 0xdbdffbd5311fe510),(elt 0x70a86a92a0d228c2),(elt 0x3cb5bbe79961946c),(elt 0xc90e680b157ffd82),(elt 0x65e304874b990340),(elt 0x1afee703d528d032),(elt 0xb115a5f9fc6ea72f),(elt 0x788044530c761189),(elt 0x5ca43d6430a49270),(elt 0xe9feb9591682a4a3),(elt 0xd9509b3628c77172),(elt 0x591d1242006263ec),(elt 0x181997f983119b23),(elt 0x5ecd551b4aef13c3),(elt 0x87c10283425d371),(elt 0x203f5b2a76bc2cb6),(elt 0xebf9df0b9f250c85),(elt 0x597b0027dce2ad53),(elt 0x1bb1a36e3c6b3c71),(elt 0xd82f3f7dcfc072ed),(elt 0x4824e607ec0bea37),(elt 0xe7abe49873a81a9),(elt 0xb0006a8840224698),(elt 0x58761a08402bae8b),(elt 0xb4303f9d0dcdb59b),(elt 0x74039f7264b8e169),(elt 0xeda8113b8396468c),(elt 0xd7d7843822292b58),(elt 0xf9e984dad2ac1b6),(elt 0x364151e1103a7917),(elt 0x1e36934005938475),(elt 0x96588f9478ffdee0),(elt 0xb70900b7860f6c70),(elt 0x5a42f278882d0820),(elt 0x590e23e5e1f5c262),(elt 0x87f6937f90473bb),(elt 0x453ffee1d6a50b5c),(elt 0x6e1908a361fe54ea),(elt 0x9f6f89b048aa415c),(elt 0x741d0def71b60dec),(elt 0x4d81530dac60ccd1),(elt 0x4ffc0ca7ccdf0043),(elt 0x6bbd1f29868a8ba8),(elt 0xf916d29635208258),(elt 0x65dd2d8c03048d28),(elt 0x4a99a104da294c98),(elt 0xb5a04b2555bd7b2b),(elt 0x46373f37a4125669),(elt 0x84036648aa5a8510),(elt 0xae578571069ee02),(elt 0x31ad4f69c012a334),(elt 0xe3131c24bb60312e),(elt 0xd4f4e32c568439a4),(elt 0x31bf082ae4238c4f),(elt 0xee4ddde662f7b754),(elt 0xa64bcc1a577166e8),(elt 0xe999daec1f87a491),(elt 0x4f70440584d8df12),(elt 0x4160ca0c96e180fa),(elt 0xd833613de8a2ecd3),(elt 0xab298af98bbfa0b4),(elt 0x81c6e842c3773625),(elt 0x864371513ece5577),(elt 0xfb1f93434518bdb0),(elt 0xb995523c22e78271),(elt 0xcfa07766e2fdbc8b),(elt 0x4fe50fb2d74ae110),(elt 0x9274661412321ef3),(elt 0x1ac47bbbbcbda76a),(elt 0xf1f70ebeec943b11),(elt 0x7523dc57f4e83ee1),(elt 0xe99d540716f23223),(elt 0x6b6a49ab26c23f7d),(elt 0x42b1eec35ae49edc),(elt 0x1e924acffad0af4b),(elt 0xab7229a365b31cd3),(elt 0xba0b0e6a12f97e16)]
theorem qOR:qOi=prod k1 qOh:=by decide +kernel
def qOj:V:=[0,0,0,0,0,0,0,0,(elt 0xd5719def5871764a),(elt 0xe342a2214eb3f9b3),(elt 0xcd56f1d7c5cd07a4),0,(elt 0x4466fcee6f7b9e5)]
def qOk:V:=[0,0,0,0,0,0,0,0,(elt 0xb2846d32ccbe95c4),(elt 0x58da136a4edc582),(elt 0xfb068ba725d95533),(elt 0x311500231096b35e),(elt 0x5bfd21c7fbc77d81),(elt 0x275fa8a2e9a2030f),(elt 0xd182921f0a06c5e1),(elt 0x927b0147a31096ec),(elt 0x30f8bd6c5e688035),(elt 0x639a6bc1069476ad),(elt 0x69fd8a240966ea0),(elt 0xbbc76c79845bcc5a),(elt 0x242f6400a8e288cf),(elt 0x3831f1d54243a2ab),(elt 0x1456b61e3ac95ec3),(elt 0xb356027572d9b9fb),(elt 0x95f124c5d17ff5b),(elt 0x382cc33f2d2997e1),(elt 0xab7f942b07128f4d),(elt 0xd5f5cd15476f0326),(elt 0x18377c76dd114cc5),(elt 0x259bac9a651cfa8a),(elt 0x2bf5afbdab93f634),(elt 0x4dcd372ff8711b7b),(elt 0x26ba61d35dcaa807),(elt 0x66f3dfa94d8aa531),(elt 0xf09be0c229abd8e7),(elt 0x7e6396284cf956b5),(elt 0x89da9d1e2511d814),(elt 0x1dbe345da53c85d5),(elt 0x7d6eb9dc36760601),(elt 0x7eaf916360cd3445),(elt 0x5f80f9fe7fef57c4),(elt 0xfb7cd0948fb4e82b),(elt 0xd2a18579e228b97c),(elt 0x84f88066492acc14),(elt 0xea504b1450041029),(elt 0xb84d630c631f7b8d),(elt 0x3e1b0c9e1e0b2cdc),(elt 0x980aef8966e20719),(elt 0x595a4eed7c7ada2a),(elt 0x8e843f1d716edef1),(elt 0xcc616eccd2e55bf),(elt 0x49a02ad503797cc5),(elt 0xf44ca61c0811f2bc),(elt 0x8090d91f3bb688c8),(elt 0xe0cbe716ff09a0),(elt 0x40496fd68fcbd079),(elt 0xd2547f528035ca52),(elt 0x9b810fda226b7793),(elt 0x4a3ab7bf5e8ebbff),(elt 0xd29cd01e136b9213),(elt 0x7f215f7088005e07),(elt 0x12ac3176de93118b),(elt 0xc525fa9253b1db63),(elt 0x6ad6021a7c477b5),(elt 0xe7d51ef47b34d56b),(elt 0x104c0b28c04cfed8),(elt 0x755460fb846a8b1),(elt 0x2c821e5fcd525e86),(elt 0x1513308a35322fff),(elt 0x7fd852d3fdd0ba4e),(elt 0x58a0a9fdee20ece9),(elt 0xf3e822b4635f25d),(elt 0x3e59a73dcb725007),(elt 0xcf986ff95a2a777b),(elt 0x6ad98d9421f1ceb4),(elt 0x3d6a48d90ab21e00),(elt 0xcfdaf75ac732e962),(elt 0xd64b14a99b18e1fd),(elt 0x60a5f12992fbdbd),(elt 0xe94fce789e30dbac),(elt 0xcf4ded0ee7799b96),(elt 0xdca45671efaad606),(elt 0x5c398e2b5ea740b3),(elt 0x80dc0defc1c608b3),(elt 0x3b27f345584a9422),(elt 0x2c4bd199162150bf),(elt 0x986505fe0139f1c8),(elt 0x6183ccfb780eca92),(elt 0x43cea66b69f0f270),(elt 0x220a4c89f88e7aae),(elt 0x474cf8169283166c),(elt 0x953db5a5d0be6d00),(elt 0x3cb646e8a8129e8d),(elt 0x8a3d4687400ee635),(elt 0xe850b2f919459f11),(elt 0x745890b6ae689422),(elt 0xe219e90e02a08a24),(elt 0xde956be5cf9af0fc),(elt 0x49e63e4a744dc95f),(elt 0xe68be688ff4f430d),(elt 0xc5ee8f6e6a4893ca),(elt 0xcad8fee883d645c7),(elt 0x8b76b85be3a491e8),(elt 0xdb60cd4b0c5d6abe),(elt 0x2c220a66520877d8)]
theorem qOS:qOk=prod k1 qOj:=by decide +kernel
def qOl:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xf5b6c8ce4fbe0c0b),(elt 0x8d38357b1b864224),(elt 0x8af0711d663541ff),0,(elt 0xcb4a79a32a4f289e)]
def qOm:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x87443ae66ce9c067),(elt 0x593be643cbc85999),(elt 0xf8f2cbeabb1f66d2),(elt 0x94185f35394bf83b),(elt 0xf1590930cdd3d783),(elt 0x12f11392ca47a18c),(elt 0x98d1dd768c232ca0),(elt 0x5d7ce95fd79ae7ed),(elt 0xdcb290e3cdb86498),(elt 0x93305e72c3db502f),(elt 0xb3d2a6f8b31532e0),(elt 0xcc797dbe36944003),(elt 0x20726ec93dfe94e9),(elt 0x3ad791af8ec84268),(elt 0x67ee563c00ed5c04),(elt 0x5e95ef22997e8e01),(elt 0x76e9ad03559593a7),(elt 0x7fe49355a546a611),(elt 0xdf051b71bb9919ae),(elt 0x44d1a07ef85d9369),(elt 0xabce8f529679f0b4),(elt 0x84629715e24c6060),(elt 0xbc31cb9b26e8736d),(elt 0x8ca011a088cfc5db),(elt 0xe5fdf9bdb91c2f4f),(elt 0x887bd93ac9765292),(elt 0x40573e71e9232ba6),(elt 0x2f3ca86ea520516d),(elt 0xdce4be0e0a12f2c5),(elt 0x8ce17c2f2160eed0),(elt 0x57031593836e16fe),(elt 0xd6e8b2aba2a14873),(elt 0x741ad1169a506d80),(elt 0x9938684fa23a4ef7),(elt 0x56746e35cf17084b),(elt 0xd6e4963d52203187),(elt 0xeec843d3feb6c2e5),(elt 0xdf1b3adc51620bc),(elt 0x43525a9ca0c4ac91),(elt 0x6de9d7377796330d),(elt 0x37c1be2f648afcd1),(elt 0xe8bf1cfe29d76110),(elt 0xe8cf88c36148f133),(elt 0x8756b15cfaf898d6),(elt 0x54e68ddbe8f88c7e),(elt 0x48b8af58dbf4ef92),(elt 0xd24a445cfc4ede09),(elt 0xf59b6f056e319625),(elt 0x3f96fc58efca3f80),(elt 0x3ac3c7ddaded30fd),(elt 0xa862fd3cc5e82174),(elt 0x311fe15e7926cf6b),(elt 0x16778d449196ad64),(elt 0xe6b2023b128ce79c),(elt 0xc9465cbfcaf4e25c),(elt 0xd0a5de69223e91cc),(elt 0xceae7c648fede9b8),(elt 0x660b9d6d34bddf66),(elt 0x4682d0a9f18a52ff),(elt 0x6d3586ec3eee3ac0),(elt 0xac7d39ee8ac15ae2),(elt 0x506c2da6c9bcc0b8),(elt 0xb8821827f7d5d173),(elt 0xa9590ea2f85ec578),(elt 0x4128b89a16331b8e),(elt 0xd6d07337c7a0369d),(elt 0x97794e9a059eae40),(elt 0x1e002d448255430d),(elt 0x61a1318fdaecf921),(elt 0xb0fbeb69c88abe90),(elt 0x6457e446dc5b8faf),(elt 0x957677c4576bc8af),(elt 0x80c85bd2a9d85385),(elt 0xcc01c08ead366a7b),(elt 0x5c3e784908f88a68),(elt 0x722b2d076f6557b3),(elt 0xf77986f99d662be9),(elt 0xadd4a6794480a56a),(elt 0x22c63139d0ff4805),(elt 0x9560ea81ea399bd),(elt 0x30a046221fcb825c),(elt 0x9aadd37034c35c3a),(elt 0xb2bccf292dab3a0f),(elt 0x11b3c8c1b84d3b2f),(elt 0x4006d028849c4d08),(elt 0xc2b9fe2755c15eee),(elt 0x8266901f956e9559),(elt 0x51394532a60a704d),(elt 0x82cbbec7d8ecde2),(elt 0x79aea1e7e59db1b5),(elt 0x78a3c3c749c0b116),(elt 0x5bb336ab94d68996),(elt 0x42924f5e43f8efa2),(elt 0xf59f99ecf40ae38e),(elt 77560482696163600),(elt 0xa49949a08714575),(elt 0x6d44435b705012ff)]
theorem qOT:qOm=prod k1 qOl:=by decide +kernel
def qOn:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x1253165d797f0fd7),0,0,0,0,0,0,0,(elt 0x57fd87ff3492bdc),(elt 0xb518d16feffe73e4),(elt 0x38d5eb06c181fd41)]
def qOo:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xc678c6cdc5cebd32),(elt 0x211ffdf5479e52e),(elt 0xcff497e478f4952e),(elt 0x18c6eb16b0c53a2f),(elt 0x8677cff5344d69c9),(elt 0xd89ab5462afbe5fc),(elt 0x9fb3ffdccda858f1),(elt 0xb7366a94caa1c493),(elt 0xebc636d8d4e3d811),(elt 0x64bc54e575070d2e),(elt 0xfb1eebad1293d80e),(elt 0xddc735872c93ada1),(elt 0xf4f4e525dd7e3f5c),(elt 0x1e50e5cc2e5609e),(elt 0xc11dac46478f95ad),(elt 0xf70994af6887dc4d),(elt 0x670223a85c405d8d),(elt 0x7b2fa8211379a6fd),(elt 0xa5c5cf967752bc9e),(elt 0x4470ac3e1796a129),(elt 0xe7f3f3ab6075a709),(elt 0xa92db8db7e0efebc),(elt 0x50b37ec3957e2799),(elt 0xb7fad6653d176a6d),(elt 0x417f3da376916b65),(elt 0xbfea6c05664d6cc),(elt 0xb851b51c6d6e5979),(elt 0x653d3b7922ac37e3),(elt 0x696b58c79d685348),(elt 0x9f8405e1837c8e7a),(elt 0x18477b90e57cef9b),(elt 0x42522824045fcce0),(elt 0x284af275ee571887),(elt 95551122444368018),(elt 0x39f833544835924d),(elt 0xff1ea33d25ddba70),(elt 0xa71a9e21e8a97f1),(elt 0xa886e7498921a270),(elt 0xc3c12066a25fc943),(elt 0x8ebc9b165d11a7da),(elt 0x62ac76af14751586),(elt 0xe402da60c5b23a0f),(elt 0x3a86bba7bf978d59),(elt 0x466069ef2df9afd),(elt 0x17417c8558bae497),(elt 0xa45657a63b78e789),(elt 0x82f8d4652ba34ad0),(elt 0x1e2bde3a2dea8b39),(elt 0x50bf8429f5d2bda1),(elt 0x394628f8263b1ed6),(elt 0x680c21ae2e9010f1),(elt 0xcc9f07d7f906f738),(elt 0x74a3fd7b32cbe00),(elt 0xd48144bb34a4b4a2),(elt 0xbc9aa8d62dd3dd3f),(elt 0x737b17ed406933c8),(elt 0xa01128f5b8917dd7),(elt 0xa4b334f3f0ba6fd),(elt 0xef8a32a14487d380),(elt 0x4251a1ef75328a6a),(elt 0xf1c1b5e1ea2ad1e5),(elt 0x97909fe258446011),(elt 0xac7bb17e5d7074ee),(elt 0x3d9ee59b34ba9fe5),(elt 0xf5582c97ccdf5132),(elt 0x5bc0ba488abf1238),(elt 0x578f51047b813c5a),(elt 0x6c04bc808b113b60),(elt 0xc288dd2d05092dfe),(elt 0xe09536271e2e9872),(elt 0x36c3995fdd401d4c),(elt 0xcb000491298346c2),(elt 0x31d3a63a54e9a352),(elt 0x902fa6eca5b6f59e),(elt 0xf1f1b3de6f975268),(elt 0x8545821d3de9f59d),(elt 0xe72877498b0f4c3a),(elt 0x5aea06d759fbc343),(elt 0xfcf0e3b69b6f0729),(elt 0x5423dfc355d1503a),(elt 0xc9ecbc0046b0cd26),(elt 0xc9cb6defc1076bdb),(elt 0xc27c897df1efda8e),(elt 0xd75417608f4e9249),(elt 0x5cd0a5d51200f1f2),(elt 0x7df6e78ecfb7d7c2),(elt 0x82c413b2bb901898),(elt 0x68c534eff888f106),(elt 0x21a82405bd020d47),(elt 0x20dea93c04f344a6),(elt 0x244462dbb4f5bdf0),(elt 0x39ac18f7da330e39),(elt 0x5d70e8def7c3bd01),(elt 0x40beeb3f5587e097),(elt 0x1d181c2691e8329e),(elt 0xfd70a85d6a4207b3),(elt 0x2823a994cc695f5a),(elt 0xbf5d5e9b5690c7e2),(elt 0x9227f306fd9d8009),(elt 0xd276e77f8de94132),(elt 0x6f7fde3c96f49eb3),(elt 0x495b69f4f4360304),(elt 0x3df8977bee53bae1)]
theorem qOU:qOo=prod k1 qOn:=by decide +kernel
def qOp:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x6fa73a88dbb8066c),0,0,0,(elt 0x2deb93d14aa74aaa),0,0,0,0,0,0,0,(elt 0x18796be17575e00b),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x238c92d8d8126777)]
def qOq:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xc4a2b9cc849bfea9),(elt 0x185d9ff4f01d82ed),(elt 0x8b42599292b95526),(elt 0x738d020b08aa9167),(elt 0x72c21a5e824c8705),(elt 0x803735e93a039aeb),(elt 0x8c17f77ea1f1070c),(elt 0x4a9557ed8e8b2b62),(elt 0xcefe08081f4d9e6f),(elt 0x24919476ff138e97),(elt 0xd33c020f14817ed0),(elt 0xed38d9d6bff4b66a),(elt 0xd0024751fd41985e),(elt 0x476554bc3a794bb1),(elt 0xd41445b00949c660),(elt 0x2a5c30c4f7859b3),(elt 0x66cceca89a3bdb76),(elt 0xecf7da45589bb9c),(elt 0xfefb6113a82c97c3),(elt 0x79f8341cd210751f),(elt 0x35ca85205b87d440),(elt 0xe3b1177efc32be35),(elt 0x471ee0dfa19096d0),(elt 0xe6a9ce2ddc32a6df),(elt 0x76704008e782bc87),(elt 0x5aea1f01945eaaf),(elt 0x77c19d6bcdd7e2a5),(elt 0xa64fcf14fb70fb7d),(elt 0xe6eb933ebaa2ac4c),(elt 0x36c8dc1526e98b1c),(elt 0x4c87af01910779d0),(elt 0xd352f5e88540522),(elt 0x227bfff6ee036511),(elt 0x34cfa06ae89b01a8),(elt 0x6c6774d53c4fc7cb),(elt 0xb3d7232acf2baec5),(elt 0x89c005d54ef9107f),(elt 0x4daec63a70f93b39),(elt 0x9798c18d55f2e30a),(elt 0x1513d6fe4243053c),(elt 0xe226ca216b5f6450),(elt 0xf74a41fd1e934cd4),(elt 0x880f4835494440c7),(elt 0x96452e0111d9cb6a),(elt 0xb4de5111f9cff62c),(elt 0xe9b1a798fec3b2ce),(elt 0x89968bf90e209a7b),(elt 0xf45333038ebf11e1),(elt 0xee129c2ad56c2f50),(elt 0xbc89b5b3a665caee),(elt 0xbbc471f80b90ccbb),(elt 0x2e69cd584a63b6fe),(elt 0xe1f69d846ef8ce68),(elt 0xcd6d10065e3e36af),(elt 0x1a11d12ba2be5302),(elt 0x3251784465bc8d6f),(elt 0xb4a2c2dfe65d5415),(elt 0xce5c47276cdfe84b),(elt 0x8bb8a3e3c130e03b),(elt 0x9d93e060992c897f),(elt 0xa2687bd6e9736b4e),(elt 0x8201a19bafc1a426),(elt 0xb8818c9702fa5416),(elt 0xd8d6f4516da55700),(elt 0x96cc2c357d8ed49c),(elt 0xb872d17e89b5b100),(elt 0xcf0f2a42dd6eef8e),(elt 0x6e1e058474968e7a),(elt 0x375c3f7131c9446a),(elt 0xb1712aab51700cf4),(elt 0xa10ffce3d9d22b8b),(elt 0xee3d7237c8dd57fd),(elt 0xcf136aa40e98f100),(elt 0xb6ba03bb938fc97d),(elt 0xa46ce83a336cf11b),(elt 0x55c696abb3062451),(elt 0xc77c9c6c6d37dccb),(elt 0x3e5c8e3553e544a6),(elt 0x78c23dced6548f34),(elt 0xe9c59b88ab24c12),(elt 0x330c0bd19d5083d5),(elt 0x429c2d9c1e2319e2),(elt 0xf174694cfe126a6f),(elt 0x7591ab0cab8f7c43),(elt 0x4b943602e279b487),(elt 0x9fa1c903b48532ad),(elt 0x206afe692674de5a),(elt 0xcfb0dc24481465fc),(elt 0xc2255d2b64ecb405),(elt 0xddb1642b4a1f9960),(elt 0x91e4d3067cb4b691),(elt 0x8716d33432abcbb8),(elt 0x3cb09cb2ea30bf31),(elt 0x1f5c29adcab9824),(elt 0xbda626a68bcdc548),(elt 0x643ec025d15d10cf),(elt 0x5c303ed7aa1df8bb),(elt 0x8f17ef40da41dbf),(elt 0x24494cfae78277e6),(elt 0x491e656bf51e167c),(elt 0x7ddc14696f10a426),(elt 0x2eafb511b406448f),(elt 0x160b480509e6c1b8),(elt 0xcb0114929c48d754),(elt 0x41481e1bbcc4dea0),(elt 0x7ea4682cb38517c8),(elt 0x93a8ed8a4f1acb9a),(elt 0x6a92e2696449fc),(elt 0xa275abc87c1c70ab),(elt 0x52ba06569cb79741),(elt 0xc5d6b8bb00746643),(elt 0x673017ab9db046da),(elt 0x1315dd29b9892f89),(elt 0x2e4944aef7b40f1),(elt 0xf8cb8e5920a126cf),(elt 0xc7e72154e8a986cb),(elt 0x5bd358676fe211bc),(elt 0x3a0a83f77db6a699),(elt 0xca017a1e38cd6af8),(elt 0xd5ff8d59ef10dfff),(elt 0x3763ee761d481bda)]
theorem qOV:qOq=prod k1 qOp:=by decide +kernel
def qOr:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xd9f52814518ae6b9),(elt 0x86cb0cb3815ddefb),0,(elt 0x7033050aa8676f68),0,0,0,(elt 0x7fb3fc138ac27681)]
def qOs:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x10ba559db0d2c256),(elt 0x554928a347964e10),(elt 0xa00910fbce3352c8),(elt 0x7ee67d7716d8d08a),(elt 0xe2e63b7af8ad2954),(elt 0xef162c40421da2b8),(elt 0x687ce5ccc6abf5d6),(elt 0xb950d19f17d913ec),(elt 0xc68fd05b8eabdfa2),(elt 0x996aa805ca7c4fb7),(elt 0x16c97fc243f491d5),(elt 0x9e9dca538bed8eef),(elt 0x5ef56ac15a73ba53),(elt 0x7833d080acd5c9dd),(elt 0x5a845ffe58810a18),(elt 0xc6fdf636fabb3ffd),(elt 0xe22bb04774087de5),(elt 0xe21c209212cfa02e),(elt 0x57730e3396a5f53f),(elt 0xb3629c773f4e53d8),(elt 0x3aad72378ebd2e63),(elt 0x1320ecd6e18834bc),(elt 0xd675a4c5b8c208bb),(elt 0xd03b8e66d6f9112),(elt 0x7719d18a19f90456),(elt 0x10c8f2a1e115845b),(elt 0xa215a9dcd93a38d),(elt 0xbb1b56a23cadec2d),(elt 0x73c379d1db4cf6de),(elt 0x2c3853fed311f9bf),(elt 0x6527998c7912eafd),(elt 0x2c6350794661fc0b),(elt 0xfbafa2b53f59b4cc),(elt 0x576874dccbdd9752),(elt 0x67ea3a6e7ed3d87e),(elt 0xb3ee052c7a9d1faa),(elt 0x89924f9da1087646),(elt 0x835dafee51bd5426),(elt 0xc962b2b25efccb40),(elt 0xac58c922ecc65f4c),(elt 0x617f21185871070e),(elt 0x502ed296a0090998),(elt 0x178c51a4bcfebf14),(elt 0x94c3de1d88a3f921),(elt 0x7d9d4d29da67a039),(elt 0xbacc4ef280c25903),(elt 0x7a1a72a166723555),(elt 0x3589554b499c7570),(elt 0x5cfffc8c6f5e189a),(elt 0xe2d8d3fc3e7f50f2),(elt 0x390a29ad35a7fad3),(elt 0xa57dfbecf9d74825),(elt 0x9171ca89b2fac78a),(elt 0x2b499c94dc02a632),(elt 0x35f144b346fd9c2c),(elt 0x1b474555640a10bc),(elt 0xc70a74d4e38b05c2),(elt 0x542084f457008c74),(elt 0x616e0ba5a9d9f002),(elt 0xdcf572fdf834d04),(elt 0xada5e018b77ffb9d),(elt 0x7e59d6b0f2818ab4),(elt 0x1d8641516412a8f2),(elt 0xc8f3dccd7e105093),(elt 0x6ed0db46bf5c7c7d),(elt 0xea6a3bd346abd3d6),(elt 0x2902f06011ea2234),(elt 0x94b3de9c2ac16b77),(elt 0x21845a64624bc534),(elt 0x3243264668dd2ece),(elt 0x2cb43a055ed6bfa5),(elt 0x7f8ed4810ab3a9d9),(elt 0x9433b9ae1cc30e74),(elt 0x6a6ac10253004765),(elt 0x25f0985cee8ca5c),(elt 0x42396a6d49ea7f37),(elt 0x6c7faa56d12d4692),(elt 0xe75be0f28a9f0ffe),(elt 0xd2431bab0ed35d58),(elt 0xc5c809f10901b31e),(elt 0x91cd72e1a94745cb),(elt 0xac348fe2a23a8375),(elt 0x265dcfa2e3985125),(elt 0x9427ea6107c0c40c),(elt 0xf979620be97d0a53),(elt 0xf534b5a365245974),(elt 0xda1593fba3cb926c),(elt 0x8839b20abc9f81e3),(elt 0xb5c450bd641730df),(elt 0x66e16cfc082ea938),(elt 0x9b4db54bb491220f),(elt 0x5d965f06594b3459),(elt 0x2b523774e348bf9d),(elt 0xc8f8878b85f18d97),(elt 0x28b49a706173db72),(elt 0xb20edabd3176429e),(elt 0x6e5d0f067fadab61),(elt 0xada66671ad50ea82),(elt 0x36d3bb5c1613a1b8),(elt 0x69df6ad2b0ede8b8)]
theorem qOW:qOs=prod k1 qOr:=by decide +kernel
def qOt:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xb163a97e5a1710be),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0x7970c88d8034f2d8)]
def qOu:V:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(elt 0xddd1ae57da243f7e),(elt 0xf8e50c0e74f5a73e),(elt 0xbcc014d64d2fda06),(elt 0x8b004030c32df1c2),(elt 0xca7cd26e54c8c32c),(elt 0xb209f4fafe043d4d),(elt 0x21b43eb44798d538),(elt 0xb8d9d6d2fc7957c),(elt 0x74f18a2932d60763),(elt 0x1a72fe594b8751a8),(elt 0x1787ba608412418d),(elt 0x8eafaa978ecaa3d7),(elt 0x8ebfbe6aa65bf186),(elt 0xeb761168cad1730a),(elt 0xf8716ac52cfa0987),(elt 0x6db3bd3d73cbcf72),(elt 0x7123a9b84a23be37),(elt 0x57f7afb581ac593d),(elt 0x79aaa19b96d8869c),(elt 0x9274dbe0d643dac6),(elt 0xc2c15e3bd434fea1),(elt 0xe23c4e95a30e7a89),(elt 0xed2f3911358f6d6a),(elt 0xf264e970cfd897c1),(elt 0x73e801f819431e3),(elt 0x256ba7e9b5321458),(elt 0xc58aa29b07ef7580),(elt 0xa47e971d72205672),(elt 0x197180a9bc7429eb),(elt 0x3c2bfcc1c018d5f6),(elt 0xa1784d9c94151e0),(elt 0xdd84b0e5a6c3369d),(elt 0x1701793eb6d04586),(elt 0x4a5fdfe8d0d7f581),(elt 0x52ce6a2dfff4849d),(elt 0xedb6bf465c88483f),(elt 0x463e70c4976ceee4),(elt 0x4a472db3c1b317f5),(elt 0x8ddd033a7f4fdac4),(elt 0x456905f01a06fec7),(elt 0x80bd4c4bbf3f1931),(elt 0x53d6c04c9b2304e1),(elt 0x6d9052eccfb27431),(elt 0xee6e0d40d890320e),(elt 0xd61b93589e4dde88),(elt 0x4ad6753c80ec2cdc),(elt 0x2d5c8ed781febbf0),(elt 0x422c8f7568b8e8e8),(elt 0x2c5e892090731d89),(elt 0xdc96835a14fc46bd),(elt 0x31fe7cbca4f4b8b9),(elt 0x951bd34fcbcc5639),(elt 0x75ba31f0b3b71294),(elt 0x135d97625fc334b9),(elt 0x5b0c85602e4c6ef1),(elt 0xedd96b4e8ab3cee4),(elt 0xa2f78469852ece21),(elt 0xd311cc6faedec030),(elt 0x687c07d1227e59d5),(elt 0x383bb6ab2fccc7aa),(elt 0x7eb5b69dc1640e32),(elt 0x91260ac9f019ec16),(elt 0x21c5e0671fc58a7c),(elt 0x5c5f69609f816788),(elt 0x61a3866075b14724),(elt 0x23836e8ef23d2357),(elt 0x17816f263c60668d),(elt 0xb9a3e3219d6fb596),(elt 0xa380b9a787cebf10),(elt 0x99288eae39d2b175),(elt 0x27716a5a487d54aa),(elt 0x69b065bb2fd3b577),(elt 0x2e5bab312ea99d98),(elt 0x64023333450a2d2),(elt 0xad02b477a40ef1fd),(elt 0x29f5ae847ff60f87),(elt 0x132b78aa846486e1),(elt 0xbf7a9816e24147c4),(elt 0xee7a04b0f39337f2),(elt 0x90ad6ac54c806cc5),(elt 0xfe4730917556c802),(elt 0x191680123cb5d5d9),(elt 0xc4ae6f68dba937c7),(elt 0x5bb89c8131038c36),(elt 0x6699d023d8c0d8a2),(elt 0x88a9c588e6cafdbe),(elt 0xb6d9d6f43a248483),(elt 0x43eb2f7357b45fa8),(elt 0xdea6099ae6e6a4d3),(elt 0x5964a84b71e1db5a),(elt 0x6d907eed10b6f96e),(elt 0xa006ade72a3a154b),(elt 0x416a39a70aff6289),(elt 0x737f870bd459f037),(elt 0xcbd5329bb7b5a074),(elt 0xc5289efde5470070),(elt 0xd43636df22c9f709),(elt 0xc225c1e4a582fd4f),(elt 0xa569d767aecf8d6d),(elt 0xf17d9fd9e67549),(elt 0x9a45d4a603f34952),(elt 0x559b8624969e7569),(elt 0xf454a4cf3b2f84d4),(elt 0xbfe951777ecd3534),(elt 0xa000d65237e5ddc4),(elt 0x1fe8348d646764eb),(elt 0xd36c8cb446808b71),(elt 0xab902c72cb44234a),(elt 0xcbfa876d92cac771)]
theorem qOX:qOu=prod k1 qOt:=by decide +kernel
theorem qOy:e1=(plus (plus (plus (plus (plus (plus qOh qOj) qOl) qOn) qOp) qOr) qOt):=by decide +kernel
theorem qOz:fin=plus (plus (plus (plus (plus (plus (plus qNU qNW) qNY) qOa) qOc) qOe) qOg) (plus (plus (plus (plus (plus (plus qOi qOk) qOm) qOo) qOq) qOs) qOu):=by decide +kernel
theorem qNR (t m:F) (h0:ev η t f0=m*ev η t g0)
 (h1:ev η t f1=m*ev η t g1) (h2:ev η t f2=m*ev η t g2):t=0:=by
 have al:ev η t e0=0:=by
  rw[qPi]
  simp only [eplus,eprod,h0,h1]
  ring_nf
  simp [CharTwo.two_eq_zero]
 rw[qOx] at al
 simp only [eplus] at al
 have ak:ev η t e1=0:=by
  rw[qPj]
  simp only [eplus,eprod,h0,h2]
  ring_nf
  simp [CharTwo.two_eq_zero]
 rw[qOy] at ak
 simp only [eplus] at ak
 have z:ev η t fin=0:=by
  rw[qOz]
  simp only [eplus,eprod,qOK,qOL,qOM,qON,qOO,qOP,qOQ,qOR,qOS,qOT,qOU,qOV,qOW,qOX,←mul_add,al,ak,mul_zero,add_zero]
 have v:ev η t fin=t^3:=by
  simp only [fin,ev,map_zero,map_one,mul_zero,add_zero,zero_add,mul_one]
  ring
 rw[v] at z
 exact eq_zero_of_pow_eq_zero z
private def nt (j:ℕ):BF64:=YKN YKR j
private theorem low (U:F[X]) (i j:ℕ) (h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=uiL U j _ nz
 have pos:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have gt:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr gt) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)))
private theorem a9 (U:F[X]) (i j:ℕ) (h:j<=i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have eq:2^i=2^(i-j)*2^j:=by rw[←pow_add,Nat.sub_add_cancel h]
 rw[eq,power]
private def a8 (U:F[X]) (j:ℕ):F:=U.coeff (2^j)
private theorem a7 (U:F[X]) (x y:F)
 (eq:linear η YKR=U+C x*U^32+C y*U^64) (j:ℕ):
 a8 U j=η (nt j)+x*(if 5<=j then a8 U (j-5) else 0)^32+
 y*(if 6<=j then a8 U (j-6) else 0)^64:=by
 have obs:=congrArg (fun p:F[X]=>p.coeff (2^j)) eq
 simp only[coeff_add,coeff_C_mul,uek] at obs
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i<=j then a8 U (j-i) else 0)^(2^i):=by
  split
  ·exact a9 U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 5
 have b:=sh 6
 norm_num only [Nat.reducePow] at a b
 rw[a,b] at obs
 unfold a8 nt at *
 rw[obs]
 ring_nf
 simp [CharTwo.two_eq_zero]
def a5 (x y:F):F:=x*1^32
def a6 (x y:F):F:=y*1^64
def a10 (x y:F):F:=x*(a5 x y)^32
def a11 (x y:F):F:=x*(a6 x y)^32+y*(a5 x y)^64
def a12 (x y:F):F:=y*(a6 x y)^64
def a15 (x y:F):F:=x*(a10 x y)^32
def a16 (x y:F):F:=x*(a11 x y)^32+y*(a10 x y)^64
def a17 (x y:F):F:=x*(a12 x y)^32+y*(a11 x y)^64
def a18 (x y:F):F:=y*(a12 x y)^64
def a20 (x y:F):F:=x*(a15 x y)^32
def a21 (x y:F):F:=x*(a16 x y)^32+y*(a15 x y)^64
def raw (x y:F):List F:=[1,(a5 x y),(a6 x y),(a10 x y),(a11 x y),(a12 x y),(a15 x y),(a16 x y),(a17 x y),(a18 x y),(a20 x y),(a21 x y)]
def qNh:V:=[(elt 0xdcc642072daeec7c),(elt 0xbd9cf37ce9fb19f2),(elt 0xa1225d564a148531),(elt 0xf040899b5df5ed12),(elt 0x295adf45de1f0c9d),(elt 0xae9e0e54efa9c797),(elt 0xaec5e6d489c94fb4),(elt 0xd57d301db1a0d227),0,0,0,0]
def qNi:V:=[(elt 0x1738901e6edc6283),(elt 0xc8572660da2451a6),(elt 0xe42c89320637952e),(elt 0x892a21adbe525b63),(elt 0x1650e517928cdcf2),(elt 0x3b8eacfe6c56f0fa),(elt 0x30c05da618dc11a2),(elt 0xeb5a21ed0d8e2ffa),(elt 0x2fab846b2604183f),0,0,0]
def qNj:V:=[(elt 0x7841208c6a88ed24),(elt 0x8e5164cb509af548),(elt 0x2785aed77cdc9855),(elt 0x5fcbc1855183bf7d),(elt 0x838f7ba87d58bf34),(elt 0x5bd9eb574cfb4fc3),(elt 0x4593529ceb8f7d60),(elt 0x76472151ad6ce9d8),(elt 0x1ae7edf868494e6e),(elt 0x6f15aaa1c0f1dfe2),0,0]
def qNk:V:=[(elt 0xceba108d363f63e),(elt 0xb339f3e1d0f102bb),(elt 0xd61dea5e88a666ad),(elt 0x8bd1561f156c42d9),(elt 0xbd0136b53548d4e1),(elt 0xd520d64684e4af8a),(elt 0x5b5a5b61e387a54e),(elt 0xe5e89b23be3bc86b),(elt 0x828ca597385bfa40),(elt 0x9eb0d810b381594),0,0]
def qNp:V:=[(elt 0xac2945c98e28485c),(elt 0xd4a89f850cd76d77),(elt 0xe67724dd07745904),(elt 0xf9764cee9fcab2cf),(elt 0xc7a17f4abad84d1c),(elt 0xb57a105b27cae2f0),(elt 0xd382519107cf1694),(elt 0xf9b3edb8e9a7cc54),(elt 0x58f81f838df77873),(elt 0xc52ad633f8e9ca9d),(elt 0x93f25493e241ab3a),0]
def qNs:V:=[1,(elt 0x6ee86a9bee881dca),(elt 0x6ae6fbd3c850d4ff),(elt 0x117069fd70038596),(elt 0x408f9699f2734b08),(elt 0x3485fd5ad057b7bd),(elt 0xb3102ac5f69051f1),(elt 0x6b649038aa099a4a),(elt 0x559cf3654b3da091),(elt 0xed9654d50941d569),(elt 0x1cec88b5c010682),(elt 0x8f74176ceef3de69)]
theorem rawn (U:F[X]) (x y:F) (eq:linear η YKR=U+C x*U^32+C y*U^64)
 (bound:U.natDegree<65536) :
 y≠0/\
 val η (raw x y) qNh=0/\
 val η (raw x y) qNi=0/\
 val η (raw x y) qNj=0/\
 val η (raw x y) qNk=0/\
 val η (raw x y) qNp=0/\
 val η (raw x y) qNs=0:=by
 have high (j:ℕ) (lo:16<=j):a8 U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have yn:y≠0:=by
  intro z
  have h:=a7 η U x y eq 21
  rw[high 21 (by decide),ite_eq_left (by decide),high (21-5) (by decide),z,
    show nt 21=1 by decide +kernel] at h
  simp at h
 have h0:a8 U 0=η (nt 0)^1*1:=by
  rw[a7 η U x y eq 0]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  ring
 have h1:a8 U 1=η (nt 1)^1*1:=by
  rw[a7 η U x y eq 1]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  ring
 have h2:a8 U 2=η (nt 2)^1*1:=by
  rw[a7 η U x y eq 2]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  ring
 have h3:a8 U 3=η (nt 3)^1*1:=by
  rw[a7 η U x y eq 3]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  ring
 have h4:a8 U 4=η (nt 4)^1*1:=by
  rw[a7 η U x y eq 4]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  ring
 have h5:a8 U 5=η (nt 5)^1*1 + η (nt 0)^32*(a5 x y):=by
  rw[a7 η U x y eq 5]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h0]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5]
  ring
 have h6:a8 U 6=η (nt 6)^1*1 + η (nt 1)^32*(a5 x y) + η (nt 0)^64*(a6 x y):=by
  rw[a7 η U x y eq 6]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h1,h0]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6]
  ring
 have h7:a8 U 7=η (nt 7)^1*1 + η (nt 2)^32*(a5 x y) + η (nt 1)^64*(a6 x y):=by
  rw[a7 η U x y eq 7]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h2,h1]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6]
  ring
 have h8:a8 U 8=η (nt 8)^1*1 + η (nt 3)^32*(a5 x y) + η (nt 2)^64*(a6 x y):=by
  rw[a7 η U x y eq 8]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h3,h2]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6]
  ring
 have h9:a8 U 9=η (nt 9)^1*1 + η (nt 4)^32*(a5 x y) + η (nt 3)^64*(a6 x y):=by
  rw[a7 η U x y eq 9]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h4,h3]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6]
  ring
 have h10:a8 U 10=η (nt 10)^1*1 + η (nt 5)^32*(a5 x y) + η (nt 4)^64*(a6 x y) + η (nt 0)^1024*(a10 x y):=by
  rw[a7 η U x y eq 10]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h5,h4]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10]
  ring
 have h11:a8 U 11=η (nt 11)^1*1 + η (nt 6)^32*(a5 x y) + η (nt 5)^64*(a6 x y) + η (nt 1)^1024*(a10 x y) + η (nt 0)^2048*(a11 x y):=by
  rw[a7 η U x y eq 11]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h6,h5]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11]
  ring
 have h12:a8 U 12=η (nt 12)^1*1 + η (nt 7)^32*(a5 x y) + η (nt 6)^64*(a6 x y) + η (nt 2)^1024*(a10 x y) + η (nt 1)^2048*(a11 x y) + η (nt 0)^4096*(a12 x y):=by
  rw[a7 η U x y eq 12]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h7,h6]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12]
  ring
 have h13:a8 U 13=η (nt 13)^1*1 + η (nt 8)^32*(a5 x y) + η (nt 7)^64*(a6 x y) + η (nt 3)^1024*(a10 x y) + η (nt 2)^2048*(a11 x y) + η (nt 1)^4096*(a12 x y):=by
  rw[a7 η U x y eq 13]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h8,h7]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12]
  ring
 have h14:a8 U 14=η (nt 14)^1*1 + η (nt 9)^32*(a5 x y) + η (nt 8)^64*(a6 x y) + η (nt 4)^1024*(a10 x y) + η (nt 3)^2048*(a11 x y) + η (nt 2)^4096*(a12 x y):=by
  rw[a7 η U x y eq 14]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h9,h8]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12]
  ring
 have h15:a8 U 15=η (nt 15)^1*1 + η (nt 10)^32*(a5 x y) + η (nt 9)^64*(a6 x y) + η (nt 5)^1024*(a10 x y) + η (nt 4)^2048*(a11 x y) + η (nt 3)^4096*(a12 x y) + η (nt 0)^32768*(a15 x y):=by
  rw[a7 η U x y eq 15]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h10,h9]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12,a15]
  ring
 have h16:a8 U 16=η (nt 16)^1*1 + η (nt 11)^32*(a5 x y) + η (nt 10)^64*(a6 x y) + η (nt 6)^1024*(a10 x y) + η (nt 5)^2048*(a11 x y) + η (nt 4)^4096*(a12 x y) + η (nt 1)^32768*(a15 x y) + η (nt 0)^65536*(a16 x y):=by
  rw[a7 η U x y eq 16]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h11,h10]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12,a15,a16]
  ring
 have h17:a8 U 17=η (nt 17)^1*1 + η (nt 12)^32*(a5 x y) + η (nt 11)^64*(a6 x y) + η (nt 7)^1024*(a10 x y) + η (nt 6)^2048*(a11 x y) + η (nt 5)^4096*(a12 x y) + η (nt 2)^32768*(a15 x y) + η (nt 1)^65536*(a16 x y) + η (nt 0)^131072*(a17 x y):=by
  rw[a7 η U x y eq 17]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h12,h11]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12,a15,a16,a17]
  ring
 have h18:a8 U 18=η (nt 18)^1*1 + η (nt 13)^32*(a5 x y) + η (nt 12)^64*(a6 x y) + η (nt 8)^1024*(a10 x y) + η (nt 7)^2048*(a11 x y) + η (nt 6)^4096*(a12 x y) + η (nt 3)^32768*(a15 x y) + η (nt 2)^65536*(a16 x y) + η (nt 1)^131072*(a17 x y) + η (nt 0)^262144*(a18 x y):=by
  rw[a7 η U x y eq 18]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h13,h12]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12,a15,a16,a17,a18]
  ring
 have h19:a8 U 19=η (nt 19)^1*1 + η (nt 14)^32*(a5 x y) + η (nt 13)^64*(a6 x y) + η (nt 9)^1024*(a10 x y) + η (nt 8)^2048*(a11 x y) + η (nt 7)^4096*(a12 x y) + η (nt 4)^32768*(a15 x y) + η (nt 3)^65536*(a16 x y) + η (nt 2)^131072*(a17 x y) + η (nt 1)^262144*(a18 x y):=by
  rw[a7 η U x y eq 19]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h14,h13]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12,a15,a16,a17,a18]
  ring
 have h20:a8 U 20=η (nt 20)^1*1 + η (nt 15)^32*(a5 x y) + η (nt 14)^64*(a6 x y) + η (nt 10)^1024*(a10 x y) + η (nt 9)^2048*(a11 x y) + η (nt 8)^4096*(a12 x y) + η (nt 5)^32768*(a15 x y) + η (nt 4)^65536*(a16 x y) + η (nt 3)^131072*(a17 x y) + η (nt 2)^262144*(a18 x y) + η (nt 0)^1048576*(a20 x y):=by
  rw[a7 η U x y eq 20]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h15,h14]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12,a15,a16,a17,a18,a20]
  ring
 have h21:a8 U 21=η (nt 21)^1*1 + η (nt 16)^32*(a5 x y) + η (nt 15)^64*(a6 x y) + η (nt 11)^1024*(a10 x y) + η (nt 10)^2048*(a11 x y) + η (nt 9)^4096*(a12 x y) + η (nt 6)^32768*(a15 x y) + η (nt 5)^65536*(a16 x y) + η (nt 4)^131072*(a17 x y) + η (nt 3)^262144*(a18 x y) + η (nt 1)^1048576*(a20 x y) + η (nt 0)^2097152*(a21 x y):=by
  rw[a7 η U x y eq 21]
  norm_num only [Nat.reduceSub,if_true,if_false,ite_true,ite_false,h16,h15]
  try simp only [qNb,qNc,mul_pow,←pow_mul]
  conv_rhs => rw [a5,a6,a10,a11,a12,a15,a16,a17,a18,a20,a21]
  ring
 refine ⟨yn,?_,?_,?_,?_,?_,?_⟩
 ·rw[show qNh=[fpow (nt 16) 0,fpow (nt 11) 5,fpow (nt 10) 6,fpow (nt 6) 10,fpow (nt 5) 11,fpow (nt 4) 12,fpow (nt 1) 15,fpow (nt 0) 16,0,0,0,0] by decide +kernel]
  simp only [raw,val,sqBF,map_pow,map_zero,zero_mul,add_zero,←add_assoc]
  norm_num only [Nat.reducePow]
  rw[←h16,high _ (by decide)]
 ·rw[show qNi=[fpow (nt 17) 0,fpow (nt 12) 5,fpow (nt 11) 6,fpow (nt 7) 10,fpow (nt 6) 11,fpow (nt 5) 12,fpow (nt 2) 15,fpow (nt 1) 16,fpow (nt 0) 17,0,0,0] by decide +kernel]
  simp only [raw,val,sqBF,map_pow,map_zero,zero_mul,add_zero,←add_assoc]
  norm_num only [Nat.reducePow]
  rw[←h17,high _ (by decide)]
 ·rw[show qNj=[fpow (nt 18) 0,fpow (nt 13) 5,fpow (nt 12) 6,fpow (nt 8) 10,fpow (nt 7) 11,fpow (nt 6) 12,fpow (nt 3) 15,fpow (nt 2) 16,fpow (nt 1) 17,fpow (nt 0) 18,0,0] by decide +kernel]
  simp only [raw,val,sqBF,map_pow,map_zero,zero_mul,add_zero,←add_assoc]
  norm_num only [Nat.reducePow]
  rw[←h18,high _ (by decide)]
 ·rw[show qNk=[fpow (nt 19) 0,fpow (nt 14) 5,fpow (nt 13) 6,fpow (nt 9) 10,fpow (nt 8) 11,fpow (nt 7) 12,fpow (nt 4) 15,fpow (nt 3) 16,fpow (nt 2) 17,fpow (nt 1) 18,0,0] by decide +kernel]
  simp only [raw,val,sqBF,map_pow,map_zero,zero_mul,add_zero,←add_assoc]
  norm_num only [Nat.reducePow]
  rw[←h19,high _ (by decide)]
 ·rw[show qNp=[fpow (nt 20) 0,fpow (nt 15) 5,fpow (nt 14) 6,fpow (nt 10) 10,fpow (nt 9) 11,fpow (nt 8) 12,fpow (nt 5) 15,fpow (nt 4) 16,fpow (nt 3) 17,fpow (nt 2) 18,fpow (nt 0) 20,0] by decide +kernel]
  simp only [raw,val,sqBF,map_pow,map_zero,zero_mul,add_zero,←add_assoc]
  norm_num only [Nat.reducePow]
  rw[←h20,high _ (by decide)]
 ·rw[show qNs=[fpow (nt 21) 0,fpow (nt 16) 5,fpow (nt 15) 6,fpow (nt 11) 10,fpow (nt 10) 11,fpow (nt 9) 12,fpow (nt 6) 15,fpow (nt 5) 16,fpow (nt 4) 17,fpow (nt 3) 18,fpow (nt 1) 20,fpow (nt 0) 21] by decide +kernel]
  simp only [raw,val,sqBF,map_pow,map_zero,zero_mul,add_zero,←add_assoc]
  norm_num only [Nat.reducePow]
  rw[←h21,high _ (by decide)]
def packet (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F):List F:=[u0,u1,u2,u3,u4,u5,v0,v1,v2,v3,v4,v5,v0^2,v1^2,v2^2,v3^2,v4^2,v5^2]
def uuF:V:=[0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
def uvM:V:=[0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]
def uvN:V:=[0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
def uvO:V:=[0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0]
def uvP:V:=[0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0]
def uvQ:V:=[(elt 0x1276f75588696468),(elt 0xe997a41c5658eb38),(elt 0x3c626a20e8265042),(elt 0x20e619e1f358a87c),(elt 0xac79774280c2dd95),(elt 0xbc89dc387d9d4f6b),0,0,0,1,0,0,0,0,0,0,0,0]
def uvR:V:=[(elt 0x6b5292b9ad29f9f6),(elt 0xde37d563a432d95),(elt 0x91ab16239a963d8a),(elt 0x11e83c2c71e21f1b),(elt 0x57417a619744c0ba),(elt 0xa4450808e4662f33),0,0,0,0,1,0,0,0,0,1,0,0]
def uvS:V:=[(elt 0x866da60c15edca9a),(elt 0x97041a81768f3b35),(elt 0xb18e7ce46610e235),(elt 0x2447bb80af707b66),(elt 0x9f7de0fcb8eae2b2),(elt 0x4279c1a5071f2ffa),0,0,0,0,0,1,0,0,0,0,1,0]
def uvT:V:=[(elt 0xaf87e1babf349d09),(elt 0x851ece729af24b20),(elt 0xcb83e6344b9780a6),(elt 0x16cc7be07a8d8e91),(elt 0x9689493c2a5b5481),(elt 0x84d96a5cce84ae92),0,0,0,0,0,0,0,0,0,0,0,1]
def uvU:V:=[(elt 0x1ea63799a406cfa0),(elt 0x630a8a421af0bcd5),(elt 0x9a210ba820db660a),(elt 0x97e1e7a3db8e81ca),(elt 0x7d9121a69f6ea404),(elt 0x4a079f1af6353344),(elt 0xfe08148c759164b7),(elt 0xf3fea237779dffbc),(elt 0x39cce10d844899e5),(elt 0x6481961542a726ba),(elt 0xf2e9d53fa8260060),(elt 0xe93ea16935be8d31),0,0,0,0,0,0]
def uvL:V:=[(elt 0x41d0be7f269e24e0),(elt 0xe70c43a0062c08b6),(elt 0xa0805250e1a46a74),(elt 0x2e3ff217141f772e),(elt 0x75b27f9b5f5af87e),(elt 0x5e0303ee9b984197),(elt 0x24d48de77a231398),(elt 0x3065f854146bc87),(elt 0x23e93447ced02d83),(elt 0xbb64a49ec3a16cf3),(elt 0x5eed9dd41c3a4436),(elt 0xb8584decfc367e19),(elt 0x150d47c10ea68224),(elt 0x1265414bf93933d6),(elt 0x31cc67375d5a537a),(elt 0xcdb28408dec85ff4),(elt 0x432b1ec86aab6446),(elt 0x1fca354eec4bdf9b)]
def Good (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F):Prop:=
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uuF=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvM=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvN=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvO=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvP=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvQ=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvR=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvS=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvT=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvU=0/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) uvL=0
def hq0:V:=[(elt 0x1276f75588696468),(elt 0xe997a41c5658eb38),(elt 0x3c626a20e8265042),(elt 0x20e619e1f358a87c),(elt 0xac79774280c2dd95),(elt 0xbc89dc387d9d4f6b)]
def hq1:V:=[(elt 0x6b5292b9ad29f9f6),(elt 0xde37d563a432d95),(elt 0x91ab16239a963d8a),(elt 0x11e83c2c71e21f1b),(elt 0x57417a619744c0ba),(elt 0xa4450808e4662f33)]
def hq2:V:=[(elt 0x866da60c15edca9a),(elt 0x97041a81768f3b35),(elt 0xb18e7ce46610e235),(elt 0x2447bb80af707b66),(elt 0x9f7de0fcb8eae2b2),(elt 0x4279c1a5071f2ffa)]
def hq3:V:=[(elt 0xaf87e1babf349d09),(elt 0x851ece729af24b20),(elt 0xcb83e6344b9780a6),(elt 0x16cc7be07a8d8e91),(elt 0x9689493c2a5b5481),(elt 0x84d96a5cce84ae92)]
def hq4:V:=[(elt 0x1ea63799a406cfa0),(elt 0x630a8a421af0bcd5),(elt 0x9a210ba820db660a),(elt 0x97e1e7a3db8e81ca),(elt 0x7d9121a69f6ea404),(elt 0x4a079f1af6353344)]
def hq5:V:=[(elt 0x41d0be7f269e24e0),(elt 0xe70c43a0062c08b6),(elt 0xa0805250e1a46a74),(elt 0x2e3ff217141f772e),(elt 0x75b27f9b5f5af87e),(elt 0x5e0303ee9b984197)]
theorem nonzero (x y:F)
 (q0:val η (raw x y) qNh=0)
 (q1:val η (raw x y) qNi=0)
 (q2:val η (raw x y) qNj=0)
 (q3:val η (raw x y) qNk=0)
 (q4:val η (raw x y) qNp=0)
 (q5:val η (raw x y) qNs=0):x≠0:=by
 intro z
 subst x
 have h:val η (raw 0 y) [1,(elt 0x77c035508f38ed9),0,(elt 0x2b07c4624240d269),(elt 0xf0b8db35f3eb5a08),0,(elt 0xb1e8ba5edbf69454),(elt 0x133171ec553b8afe),(elt 0xff398784fea28987),0,0,0] =0:=by
  rw[show [1,(elt 0x77c035508f38ed9),0,(elt 0x2b07c4624240d269),(elt 0xf0b8db35f3eb5a08),0,(elt 0xb1e8ba5edbf69454),(elt 0x133171ec553b8afe),(elt 0xff398784fea28987),0,0,0]=(plus (plus (plus (sc (elt 0xcbe47af98ab11e5f) qNh) (sc (elt 0xeac632ed2db1b433) qNi)) (sc (elt 0x2bf627ea1d751460) qNj)) (sc (elt 0x5758a6fdacdc17c) qNk)) by decide +kernel]
  simp only [vplus,vsc,q0,q1,q2,q3,mul_zero,add_zero]
 simp [raw,val,a5,a6,a10,a11,a12,a15,a16,a17,a18,a20,a21] at h
theorem rawsolve (x y:F)
 (q0:val η (raw x y) qNh=0)
 (q1:val η (raw x y) qNi=0)
 (q2:val η (raw x y) qNj=0)
 (q3:val η (raw x y) qNk=0)
 (q4:val η (raw x y) qNp=0)
 (q5:val η (raw x y) qNs=0) :
 val η [1,a5 x y,a6 x y,a10 x y,a11 x y,a12 x y] hq0=a15 x y/\
 val η [1,a5 x y,a6 x y,a10 x y,a11 x y,a12 x y] hq1=a16 x y/\
 val η [1,a5 x y,a6 x y,a10 x y,a11 x y,a12 x y] hq2=a17 x y/\
 val η [1,a5 x y,a6 x y,a10 x y,a11 x y,a12 x y] hq3=a18 x y/\
 val η [1,a5 x y,a6 x y,a10 x y,a11 x y,a12 x y] hq4=a20 x y/\
 val η [1,a5 x y,a6 x y,a10 x y,a11 x y,a12 x y] hq5=a21 x y:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·have h:val η (raw x y) [(elt 0x1276f75588696468),(elt 0xe997a41c5658eb38),(elt 0x3c626a20e8265042),(elt 0x20e619e1f358a87c),(elt 0xac79774280c2dd95),(elt 0xbc89dc387d9d4f6b),1,0,0,0,0,0]=0:=by
   rw[show [(elt 0x1276f75588696468),(elt 0xe997a41c5658eb38),(elt 0x3c626a20e8265042),(elt 0x20e619e1f358a87c),(elt 0xac79774280c2dd95),(elt 0xbc89dc387d9d4f6b),1,0,0,0,0,0]=(plus (plus (plus (sc (elt 0xdc8f8f2486dd9d33) qNh) (sc (elt 0x243720a3834972d9) qNi)) (sc (elt 0x2bdc7278ea99e00f) qNj)) (sc (elt 0xa09c5df75045517f) qNk)) by decide +kernel]
   simp only [vplus,vsc,q0,q1,q2,q3,q4,q5,mul_zero,add_zero]
  simp only [raw,val,map_zero,map_one,one_mul,zero_mul,zero_add,add_zero,←add_assoc] at h
  simp only [hq0,val,add_zero,←add_assoc]
  exact CharTwo.add_eq_zero.mp h
 ·have h:val η (raw x y) [(elt 0x6b5292b9ad29f9f6),(elt 0xde37d563a432d95),(elt 0x91ab16239a963d8a),(elt 0x11e83c2c71e21f1b),(elt 0x57417a619744c0ba),(elt 0xa4450808e4662f33),0,1,0,0,0,0]=0:=by
   rw[show [(elt 0x6b5292b9ad29f9f6),(elt 0xde37d563a432d95),(elt 0x91ab16239a963d8a),(elt 0x11e83c2c71e21f1b),(elt 0x57417a619744c0ba),(elt 0xa4450808e4662f33),0,1,0,0,0,0]=(plus (plus (plus (sc (elt 0x6cebc7a5b4fb1f9a) qNh) (sc (elt 0xfbfa9d9add0e0e0b) qNi)) (sc (elt 0xb782405f2d6586fe) qNj)) (sc (elt 0xdddd094dc1f0c9e2) qNk)) by decide +kernel]
   simp only [vplus,vsc,q0,q1,q2,q3,q4,q5,mul_zero,add_zero]
  simp only [raw,val,map_zero,map_one,one_mul,zero_mul,zero_add,add_zero,←add_assoc] at h
  simp only [hq1,val,add_zero,←add_assoc]
  exact CharTwo.add_eq_zero.mp h
 ·have h:val η (raw x y) [(elt 0x866da60c15edca9a),(elt 0x97041a81768f3b35),(elt 0xb18e7ce46610e235),(elt 0x2447bb80af707b66),(elt 0x9f7de0fcb8eae2b2),(elt 0x4279c1a5071f2ffa),0,0,1,0,0,0]=0:=by
   rw[show [(elt 0x866da60c15edca9a),(elt 0x97041a81768f3b35),(elt 0xb18e7ce46610e235),(elt 0x2447bb80af707b66),(elt 0x9f7de0fcb8eae2b2),(elt 0x4279c1a5071f2ffa),0,0,1,0,0,0]=(plus (plus (plus (sc (elt 0xa20dfbabfe8b80c6) qNh) (sc (elt 0xa75ebe00eae1086d) qNi)) (sc (elt 0x1151a3a4991da605) qNj)) (sc (elt 0x7518abddd73c2a72) qNk)) by decide +kernel]
   simp only [vplus,vsc,q0,q1,q2,q3,q4,q5,mul_zero,add_zero]
  simp only [raw,val,map_zero,map_one,one_mul,zero_mul,zero_add,add_zero,←add_assoc] at h
  simp only [hq2,val,add_zero,←add_assoc]
  exact CharTwo.add_eq_zero.mp h
 ·have h:val η (raw x y) [(elt 0xaf87e1babf349d09),(elt 0x851ece729af24b20),(elt 0xcb83e6344b9780a6),(elt 0x16cc7be07a8d8e91),(elt 0x9689493c2a5b5481),(elt 0x84d96a5cce84ae92),0,0,0,1,0,0]=0:=by
   rw[show [(elt 0xaf87e1babf349d09),(elt 0x851ece729af24b20),(elt 0xcb83e6344b9780a6),(elt 0x16cc7be07a8d8e91),(elt 0x9689493c2a5b5481),(elt 0x84d96a5cce84ae92),0,0,0,1,0,0]=(plus (plus (plus (sc (elt 0xa36195622cc129ed) qNh) (sc (elt 0x75f3e1617d98a24c) qNi)) (sc (elt 0xb8f1e5ff735fd09b) qNj)) (sc (elt 0x9ce47239a79b9c50) qNk)) by decide +kernel]
   simp only [vplus,vsc,q0,q1,q2,q3,q4,q5,mul_zero,add_zero]
  simp only [raw,val,map_zero,map_one,one_mul,zero_mul,zero_add,add_zero,←add_assoc] at h
  simp only [hq3,val,add_zero,←add_assoc]
  exact CharTwo.add_eq_zero.mp h
 ·have h:val η (raw x y) [(elt 0x1ea63799a406cfa0),(elt 0x630a8a421af0bcd5),(elt 0x9a210ba820db660a),(elt 0x97e1e7a3db8e81ca),(elt 0x7d9121a69f6ea404),(elt 0x4a079f1af6353344),0,0,0,0,1,0]=0:=by
   rw[show [(elt 0x1ea63799a406cfa0),(elt 0x630a8a421af0bcd5),(elt 0x9a210ba820db660a),(elt 0x97e1e7a3db8e81ca),(elt 0x7d9121a69f6ea404),(elt 0x4a079f1af6353344),0,0,0,0,1,0]=(plus (plus (plus (plus (sc (elt 0xe07b125930a5fd1a) qNh) (sc (elt 0x73f7135c7cd7b6e2) qNi)) (sc (elt 0x759326ea4164c298) qNj)) (sc (elt 0xb8849064267908ef) qNk)) (sc (elt 0xe6851eac7195ceb1) qNp)) by decide +kernel]
   simp only [vplus,vsc,q0,q1,q2,q3,q4,q5,mul_zero,add_zero]
  simp only [raw,val,map_zero,map_one,one_mul,zero_mul,zero_add,add_zero,←add_assoc] at h
  simp only [hq4,val,add_zero,←add_assoc]
  exact CharTwo.add_eq_zero.mp h
 ·have h:val η (raw x y) [(elt 0x41d0be7f269e24e0),(elt 0xe70c43a0062c08b6),(elt 0xa0805250e1a46a74),(elt 0x2e3ff217141f772e),(elt 0x75b27f9b5f5af87e),(elt 0x5e0303ee9b984197),0,0,0,0,0,1]=0:=by
   rw[show [(elt 0x41d0be7f269e24e0),(elt 0xe70c43a0062c08b6),(elt 0xa0805250e1a46a74),(elt 0x2e3ff217141f772e),(elt 0x75b27f9b5f5af87e),(elt 0x5e0303ee9b984197),0,0,0,0,0,1]=(plus (plus (plus (plus (plus (sc (elt 0x7ae345c64361e646) qNh) (sc (elt 0x750e5a86a70d1aa3) qNi)) (sc (elt 0xfc694d5274ed63bc) qNj)) (sc (elt 0x23e983833f200021) qNk)) (sc (elt 0x17abf2b0bd3e3a6a) qNp)) (sc (elt 0x8db80ba4c4eee30) qNs)) by decide +kernel]
   simp only [vplus,vsc,q0,q1,q2,q3,q4,q5,mul_zero,add_zero]
  simp only [raw,val,map_zero,map_one,one_mul,zero_mul,zero_add,add_zero,←add_assoc] at h
  simp only [hq5,val,add_zero,←add_assoc]
  exact CharTwo.add_eq_zero.mp h
def tr0:V:=[(elt 0xfe08148c759164b7),(elt 0xf3fea237779dffbc),(elt 0x39cce10d844899e5),(elt 0x6481961542a726ba),(elt 0xf2e9d53fa8260060),(elt 0xe93ea16935be8d31)]
theorem qOY: tr0=hq0.map (fun x=>fpow x 5):=by decide +kernel
def tr1:V:=[(elt 0x24d48de77a231398),(elt 0x3065f854146bc87),(elt 0x23e93447ced02d83),(elt 0xbb64a49ec3a16cf3),(elt 0x5eed9dd41c3a4436),(elt 0xb8584decfc367e19)]
theorem qOZ: tr1=hq1.map (fun x=>fpow x 5):=by decide +kernel
def qNe:V:=[(elt 0x150d47c10ea68224),(elt 0x1265414bf93933d6),(elt 0x31cc67375d5a537a),(elt 0xcdb28408dec85ff4),(elt 0x432b1ec86aab6446),(elt 0x1fca354eec4bdf9b)]
theorem qOB: qNe=tr0.map (fun x=>fpow x 1):=by decide +kernel
theorem make_good (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (d:F) (ht:[v0,v1,v2,v3,v4,v5]=([u0,u1,u2,u3,u4,u5].map (·^(2^5))).map (d*·))
 (l1:u1=v0) (l2:u2=v0^2) (l3:u3=v1) (l4:u5=v2^2) (l5:u4=v2+v1^2)
 (q0:(val η [u0,u1,u2,u3,u4,u5] hq0)=v3) (q1:(val η [u0,u1,u2,u3,u4,u5] hq1)=v4+v3^2)
 (q2:(val η [u0,u1,u2,u3,u4,u5] hq2)=v5+v4^2) (q3:(val η [u0,u1,u2,u3,u4,u5] hq3)=v5^2)
 (q4:(val η [u0,u1,u2,u3,u4,u5] hq4)=d*(val η [u0,u1,u2,u3,u4,u5] hq0)^32)
 (q5:(val η [u0,u1,u2,u3,u4,u5] hq5)=d*(val η [u0,u1,u2,u3,u4,u5] hq1)^32+(d*(val η [u0,u1,u2,u3,u4,u5] hq0)^32)^2) :
 Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:=by
 have t0:(val η [v0,v1,v2,v3,v4,v5] tr0)=d*(val η [u0,u1,u2,u3,u4,u5] hq0)^32:=by
  rw[qOY,ht,scale_vars,vpow]
  try rfl
 have t1:(val η [v0,v1,v2,v3,v4,v5] tr1)=d*(val η [u0,u1,u2,u3,u4,u5] hq1)^32:=by
  rw[qOZ,ht,scale_vars,vpow]
  try rfl
 have ts:(val η [v0^2,v1^2,v2^2,v3^2,v4^2,v5^2] qNe)=(val η [v0,v1,v2,v3,v4,v5] tr0)^2:=by
  rw[qOB]
  exact vpow η [v0,v1,v2,v3,v4,v5] 1 tr0
 rw[←t0] at q4
 rw[←t1,←t0,←ts] at q5
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·rw[←CharTwo.add_eq_zero] at l1
  simp only [uuF,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at l1 ⊢
  exact l1
 ·rw[←CharTwo.add_eq_zero] at l2
  simp only [uvM,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at l2 ⊢
  exact l2
 ·rw[←CharTwo.add_eq_zero] at l3
  simp only [uvN,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at l3 ⊢
  exact l3
 ·rw[←CharTwo.add_eq_zero] at l4
  simp only [uvO,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at l4 ⊢
  exact l4
 ·rw[←CharTwo.add_eq_zero] at l5
  simp only [uvP,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at l5 ⊢
  exact l5
 ·rw[←CharTwo.add_eq_zero] at q0
  simp only [uvQ,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at q0 ⊢
  exact q0
 ·rw[←CharTwo.add_eq_zero] at q1
  simp only [uvR,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at q1 ⊢
  exact q1
 ·rw[←CharTwo.add_eq_zero] at q2
  simp only [uvS,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at q2 ⊢
  exact q2
 ·rw[←CharTwo.add_eq_zero] at q3
  simp only [uvT,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at q3 ⊢
  exact q3
 ·rw[←CharTwo.add_eq_zero] at q4
  simp only [uvU,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at q4 ⊢
  exact q4
 ·rw[←CharTwo.add_eq_zero] at q5
  simp only [uvL,packet,val,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,←add_assoc,hq0,hq1,hq2,hq3,hq4,hq5,tr0,tr1,qNe] at q5 ⊢
  exact q5
theorem qOC (U:F[X]) (x y:F) (eq:linear η YKR=U+C x*U^32+C y*U^64)
 (bound:U.natDegree<65536) :
 ∃ u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 d:F,u0≠0/\d≠0/\Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5/\[v0,v1,v2,v3,v4,v5]=([u0,u1,u2,u3,u4,u5].map (·^(2^5))).map (d*·):=by
 obtain ⟨yn,q0,q1,q2,q3,q4,q5⟩:=rawn η U x y eq bound
 have xn:=nonzero η x y q0 q1 q2 q3 q4 q5
 obtain ⟨h0,h1,h2,h3,h4,h5⟩:=rawsolve η x y q0 q1 q2 q3 q4 q5
 let z:=y/x^2
 have zn:z≠0:=div_ne_zero yn (pow_ne_zero 2 xn)
 let d:=z*x/z^32
 have dn:d≠0:=div_ne_zero (mul_ne_zero zn xn) (pow_ne_zero 32 zn)
 have step (t:F):z*(x*t^32)=d*(z*t)^32:=by
  unfold d
  rw[mul_pow]
  field_simp
 have dub (t:F):z*(y*t^64)=(d*(z*t)^32)^2:=by
  rw[←step]
  unfold z
  field_simp
 let u0:F:=z*1
 let v0:F:=d*u0^32
 let u1:F:=z*a5 x y
 let v1:F:=d*u1^32
 let u2:F:=z*a6 x y
 let v2:F:=d*u2^32
 let u3:F:=z*a10 x y
 let v3:F:=d*u3^32
 let u4:F:=z*a11 x y
 let v4:F:=d*u4^32
 let u5:F:=z*a12 x y
 let v5:F:=d*u5^32
 have f0:(val η [u0,u1,u2,u3,u4,u5] hq0)=z*a15 x y:=by
  rw[←h0,←scale_vars]
  rfl
 have f1:(val η [u0,u1,u2,u3,u4,u5] hq1)=z*a16 x y:=by
  rw[←h1,←scale_vars]
  rfl
 have f2:(val η [u0,u1,u2,u3,u4,u5] hq2)=z*a17 x y:=by
  rw[←h2,←scale_vars]
  rfl
 have f3:(val η [u0,u1,u2,u3,u4,u5] hq3)=z*a18 x y:=by
  rw[←h3,←scale_vars]
  rfl
 have f4:(val η [u0,u1,u2,u3,u4,u5] hq4)=z*a20 x y:=by
  rw[←h4,←scale_vars]
  rfl
 have f5:(val η [u0,u1,u2,u3,u4,u5] hq5)=z*a21 x y:=by
  rw[←h5,←scale_vars]
  rfl
 refine ⟨u0,u1,u2,u3,u4,u5,v0,v1,v2,v3,v4,v5,d,mul_ne_zero zn one_ne_zero,dn,?_,rfl⟩
 apply make_good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 d rfl
 ·exact step 1
 ·exact dub 1
 ·exact step (a5 x y)
 ·exact dub (a6 x y)
 ·show z*a11 x y=_
  rw[a11,mul_add,step,dub]
  try rfl
 ·rw[f0,a15,step]
  try rfl
 ·rw[f1,a16,mul_add,step,dub]
  try rfl
 ·rw[f2,a17,mul_add,step,dub]
  try rfl
 ·rw[f3,a18,dub]
  try rfl
 ·rw[f4,f0,a20,step]
 ·rw[f5,f1,f0,a21,mul_add,step,dub]
def rho0:V:=[0,0,0,0,0,0,(elt 0x58683841817e081b),(elt 0x17ccdd4f6d0c2392),(elt 0x61b5b99c0cff8978),(elt 0xb2a6787f255ee8c1),(elt 0x7387cdb6d6f254d6),(elt 0xe3c7809dd9ccdcc1),0,0,0,0,0,0]
def rho1:V:=[0,0,0,0,0,0,(elt 0x792a28f06d10552d),(elt 0xd4e941311d61aac2),(elt 0xf13bc181488fad8b),(elt 0xe79409cba442d243),(elt 0x49248cceb9e1c97b),(elt 0xc830c35a4c3df46b),0,0,0,0,0,0]
def rho2:V:=[0,0,0,0,0,0,(elt 0xd458a51e009e089c),(elt 0xe50eea76c08623c8),(elt 0x3e5ecdb82864f6a4),(elt 0x481cb7c591c7be8f),(elt 0xb235320e8496c438),(elt 0x2414f5af1b900ecc),0,0,0,0,0,0]
def rho3:V:=[0,0,0,0,0,0,(elt 0xbc9c7fbccd70fb36),(elt 0x757bbcdd33841d7c),(elt 0xf3b9e76662a093a0),(elt 0x2862f738a860b403),(elt 0xd859f251837947b5),(elt 0x59651d116a39e3f2),0,0,0,0,0,0]
def rho4:V:=[0,0,0,0,0,0,(elt 0xfdb53ce33030bf34),(elt 0xa081154c9a368985),(elt 0xd43aee4aae5d9fef),(elt 0x3573ff6953b08588),(elt 0xd2638fad26f36929),(elt 0xbf3d784722c155c3),0,0,0,0,0,0]
def rho5:V:=[0,0,0,0,0,0,(elt 0xc64ab440ae3f373f),(elt 0xb086a07d24bf59b5),(elt 0x8a67d5200befa92a),(elt 0xbc6b2ee162ec1c81),(elt 0x324839c19b3bda9a),(elt 0xea36637dd9387a3d),0,0,0,0,0,0]
def qNm:V:=[(elt 0xd5022d346e19e304),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem parameter (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aK:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) :
 ∃ t:F,val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32/\
 val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64:=by
 obtain ⟨al,aA,ap,aB,ao,aC,aq,av,aw,am,ak⟩:=aK
 have aH:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0x792a28f06d10552d),(elt 0xd4e941311d61aac2),(elt 0xf13bc181488fad8b),(elt 0xe79409cba442d243),(elt 0x49248cceb9e1c97b),(elt 0xc830c35a4c3df46b),(elt 0xedc0cf947181b145),(elt 0xe917727686ff603),(elt 0xdc4de3f8f19cc92b),(elt 0xb37bbc899581905c),(elt 0x966594c4667de7d3),(elt 0x4d31219191568c2b)]=0:=by
  rw[show [0,0,0,0,0,0,(elt 0x792a28f06d10552d),(elt 0xd4e941311d61aac2),(elt 0xf13bc181488fad8b),(elt 0xe79409cba442d243),(elt 0x49248cceb9e1c97b),(elt 0xc830c35a4c3df46b),(elt 0xedc0cf947181b145),(elt 0xe917727686ff603),(elt 0xdc4de3f8f19cc92b),(elt 0xb37bbc899581905c),(elt 0x966594c4667de7d3),(elt 0x4d31219191568c2b)]=(plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0x3bff97693cff3e86) uuF) (sc (elt 0xe57ecb1ab19037e4) uvM)) (sc (elt 0xc93a3e645658eded) uvN)) (sc (elt 0x87b6e8f52dd8cbd9) uvO)) (sc (elt 0x34014dbfd5566e2c) uvP)) (sc (elt 0x784decb422f5f865) uvQ)) (sc (elt 0x3bd0139aa6c95906) uvR)) (sc (elt 0x801f817fd1286710) uvS)) (sc (elt 0x263a9f1d642e2f07) uvT)) (sc (elt 0xf44bde64729875f0) uvU)) (sc (elt 0xe81b1f84c8bb2f40) uvL)) by decide +kernel]
  simp only [vplus,vsc,al,aA,ap,aB,ao,aC,aq,av,aw,am,ak,mul_zero,add_zero]
 have aM:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0)^2:=by
  rw[←CharTwo.add_eq_zero,←show val η ((packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5).map (·^(2^1))) (rho0.map (fun x=>fpow x 1))=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0)^2 from vpow η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) 1 rho0]
  rw[show rho0.map (fun x=>fpow x 1)=[0,0,0,0,0,0,(elt 0xedc0cf947181b145),(elt 0xe917727686ff603),(elt 0xdc4de3f8f19cc92b),(elt 0xb37bbc899581905c),(elt 0x966594c4667de7d3),(elt 0x4d31219191568c2b),0,0,0,0,0,0] by decide +kernel]
  simp only [packet,rho1,val,List.map_cons,List.map_nil,map_zero,zero_mul,add_zero,zero_add,←add_assoc] at aH ⊢
  exact aH
 have aF:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0xd458a51e009e089c),(elt 0xe50eea76c08623c8),(elt 0x3e5ecdb82864f6a4),(elt 0x481cb7c591c7be8f),(elt 0xb235320e8496c438),(elt 0x2414f5af1b900ecc),(elt 0xd58a6bac7bd6034a),(elt 0x6be60edbf45f275e),(elt 0x175b31e5344c801f),(elt 0x59d1cab457d866f3),(elt 0xf39a39b797366242),(elt 0x669072562566b9a8)]=0:=by
  rw[show [0,0,0,0,0,0,(elt 0xd458a51e009e089c),(elt 0xe50eea76c08623c8),(elt 0x3e5ecdb82864f6a4),(elt 0x481cb7c591c7be8f),(elt 0xb235320e8496c438),(elt 0x2414f5af1b900ecc),(elt 0xd58a6bac7bd6034a),(elt 0x6be60edbf45f275e),(elt 0x175b31e5344c801f),(elt 0x59d1cab457d866f3),(elt 0xf39a39b797366242),(elt 0x669072562566b9a8)]=(plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0xd1478cd23d7abc56) uuF) (sc (elt 0x18d82c62f7609bf1) uvM)) (sc (elt 0xfb76e5936c6270e8) uvN)) (sc (elt 0x8fd6384005088e5) uvO)) (sc (elt 0xdd8e80b61b2c033f) uvP)) (sc (elt 0xe6db066f96af9b0e) uvQ)) (sc (elt 0xe4973035b12b36bf) uvR)) (sc (elt 0xf42b338d4c6c1f7e) uvS)) (sc (elt 0x30578b2f2a597ca8) uvT)) (sc (elt 0xf940f0dacfd9be8c) uvU)) (sc (elt 0x246ec8a51afca411) uvL)) by decide +kernel]
  simp only [vplus,vsc,al,aA,ap,aB,ao,aC,aq,av,aw,am,ak,mul_zero,add_zero]
 have aQ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1)^2:=by
  rw[←CharTwo.add_eq_zero,←show val η ((packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5).map (·^(2^1))) (rho1.map (fun x=>fpow x 1))=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1)^2 from vpow η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) 1 rho1]
  rw[show rho1.map (fun x=>fpow x 1)=[0,0,0,0,0,0,(elt 0xd58a6bac7bd6034a),(elt 0x6be60edbf45f275e),(elt 0x175b31e5344c801f),(elt 0x59d1cab457d866f3),(elt 0xf39a39b797366242),(elt 0x669072562566b9a8),0,0,0,0,0,0] by decide +kernel]
  simp only [packet,rho2,val,List.map_cons,List.map_nil,map_zero,zero_mul,add_zero,zero_add,←add_assoc] at aF ⊢
  exact aF
 have aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0xbc9c7fbccd70fb36),(elt 0x757bbcdd33841d7c),(elt 0xf3b9e76662a093a0),(elt 0x2862f738a860b403),(elt 0xd859f251837947b5),(elt 0x59651d116a39e3f2),(elt 0x6ab1ec92adeb5d0d),(elt 0x4dab470f1ea896dd),(elt 0x745db80b2279f5d0),(elt 0xf7c14c63f39431e5),(elt 0xf77c37bf277c0206),(elt 0x6cf55bb706f9fb57)]=0:=by
  rw[show [0,0,0,0,0,0,(elt 0xbc9c7fbccd70fb36),(elt 0x757bbcdd33841d7c),(elt 0xf3b9e76662a093a0),(elt 0x2862f738a860b403),(elt 0xd859f251837947b5),(elt 0x59651d116a39e3f2),(elt 0x6ab1ec92adeb5d0d),(elt 0x4dab470f1ea896dd),(elt 0x745db80b2279f5d0),(elt 0xf7c14c63f39431e5),(elt 0xf77c37bf277c0206),(elt 0x6cf55bb706f9fb57)]=(plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0x9f8b36604e84cd4) uuF) (sc (elt 0xce98f9ae605968c8) uvM)) (sc (elt 0x490f3526f8261cf6) uvN)) (sc (elt 0x11575e1e2df400b9) uvO)) (sc (elt 0xa5c16a13cfcabca0) uvP)) (sc (elt 0xbb1654a8b8c02c15) uvQ)) (sc (elt 0xeed1716ac7683b34) uvR)) (sc (elt 0x79e4c0dde560158e) uvS)) (sc (elt 0x1e05ac9890537884) uvT)) (sc (elt 0x128438a47322fa75) uvU)) (sc (elt 0xc4c8c770d7b74e3d) uvL)) by decide +kernel]
  simp only [vplus,vsc,al,aA,ap,aB,ao,aC,aq,av,aw,am,ak,mul_zero,add_zero]
 have aP:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2)^2:=by
  rw[←CharTwo.add_eq_zero,←show val η ((packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5).map (·^(2^1))) (rho2.map (fun x=>fpow x 1))=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2)^2 from vpow η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) 1 rho2]
  rw[show rho2.map (fun x=>fpow x 1)=[0,0,0,0,0,0,(elt 0x6ab1ec92adeb5d0d),(elt 0x4dab470f1ea896dd),(elt 0x745db80b2279f5d0),(elt 0xf7c14c63f39431e5),(elt 0xf77c37bf277c0206),(elt 0x6cf55bb706f9fb57),0,0,0,0,0,0] by decide +kernel]
  simp only [packet,rho3,val,List.map_cons,List.map_nil,map_zero,zero_mul,add_zero,zero_add,←add_assoc] at aJ ⊢
  exact aJ
 have aG:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0xfdb53ce33030bf34),(elt 0xa081154c9a368985),(elt 0xd43aee4aae5d9fef),(elt 0x3573ff6953b08588),(elt 0xd2638fad26f36929),(elt 0xbf3d784722c155c3),(elt 0xe027c9719544b53e),(elt 0xc3af81a1b1267920),(elt 0x1375f5dc5cc3999d),(elt 0x2e81c86b43d771c5),(elt 0x2dc4b89d1778ee4b),(elt 0xb99ed8ea486e4e04)]=0:=by
  rw[show [0,0,0,0,0,0,(elt 0xfdb53ce33030bf34),(elt 0xa081154c9a368985),(elt 0xd43aee4aae5d9fef),(elt 0x3573ff6953b08588),(elt 0xd2638fad26f36929),(elt 0xbf3d784722c155c3),(elt 0xe027c9719544b53e),(elt 0xc3af81a1b1267920),(elt 0x1375f5dc5cc3999d),(elt 0x2e81c86b43d771c5),(elt 0x2dc4b89d1778ee4b),(elt 0xb99ed8ea486e4e04)]=(plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0xa9454f2d5576d15) uuF) (sc (elt 0x6cefe02060f3cb13) uvM)) (sc (elt 0x6097e293ff3fdcea) uvN)) (sc (elt 0x789199950c7539a8) uvO)) (sc (elt 0x6b4b2b204ae5c0f8) uvP)) (sc (elt 0xe2730add63430326) uvQ)) (sc (elt 0x10fc0e27d6f271bf) uvR)) (sc (elt 0x5e803584aa11d59c) uvS)) (sc (elt 0xdac33a480e3bc89c) uvT)) (sc (elt 0xc129c5080477a8c0) uvU)) (sc (elt 0xae9eaff0e67aaa5e) uvL)) by decide +kernel]
  simp only [vplus,vsc,al,aA,ap,aB,ao,aC,aq,av,aw,am,ak,mul_zero,add_zero]
 have aO:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3)^2:=by
  rw[←CharTwo.add_eq_zero,←show val η ((packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5).map (·^(2^1))) (rho3.map (fun x=>fpow x 1))=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3)^2 from vpow η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) 1 rho3]
  rw[show rho3.map (fun x=>fpow x 1)=[0,0,0,0,0,0,(elt 0xe027c9719544b53e),(elt 0xc3af81a1b1267920),(elt 0x1375f5dc5cc3999d),(elt 0x2e81c86b43d771c5),(elt 0x2dc4b89d1778ee4b),(elt 0xb99ed8ea486e4e04),0,0,0,0,0,0] by decide +kernel]
  simp only [packet,rho4,val,List.map_cons,List.map_nil,map_zero,zero_mul,add_zero,zero_add,←add_assoc] at aG ⊢
  exact aG
 have aD:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0xc64ab440ae3f373f),(elt 0xb086a07d24bf59b5),(elt 0x8a67d5200befa92a),(elt 0xbc6b2ee162ec1c81),(elt 0x324839c19b3bda9a),(elt 0xea36637dd9387a3d),(elt 0x56db3ab35221926),(elt 0xed42c50f5aebf73b),(elt 0x2ee460fa5a48e2b8),(elt 0x67af827040179a9b),(elt 0x6f798974d340af6b),(elt 0xb403206bd0d0e198)]=0:=by
  rw[show [0,0,0,0,0,0,(elt 0xc64ab440ae3f373f),(elt 0xb086a07d24bf59b5),(elt 0x8a67d5200befa92a),(elt 0xbc6b2ee162ec1c81),(elt 0x324839c19b3bda9a),(elt 0xea36637dd9387a3d),(elt 0x56db3ab35221926),(elt 0xed42c50f5aebf73b),(elt 0x2ee460fa5a48e2b8),(elt 0x67af827040179a9b),(elt 0x6f798974d340af6b),(elt 0xb403206bd0d0e198)]=(plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0xa4dd54fa4200acd4) uuF) (sc (elt 0xe476ceb2893afcce) uvM)) (sc (elt 0x56ae88819ab63fb3) uvN)) (sc (elt 0x50d902280a80e662) uvO)) (sc (elt 0x1248039b8c613960) uvP)) (sc (elt 0xe2c89c6142738b9e) uvQ)) (sc (elt 0x1352b0a6403a1776) uvR)) (sc (elt 0x530ebba89e1a0c9f) uvS)) (sc (elt 0xc0b1dc4ce8321640) uvT)) (sc (elt 0x499406aca2a28cc8) uvU)) (sc (elt 0x40e8d169cc70340a) uvL)) by decide +kernel]
  simp only [vplus,vsc,al,aA,ap,aB,ao,aC,aq,av,aw,am,ak,mul_zero,add_zero]
 have aL:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4)^2:=by
  rw[←CharTwo.add_eq_zero,←show val η ((packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5).map (·^(2^1))) (rho4.map (fun x=>fpow x 1))=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4)^2 from vpow η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) 1 rho4]
  rw[show rho4.map (fun x=>fpow x 1)=[0,0,0,0,0,0,(elt 0x56db3ab35221926),(elt 0xed42c50f5aebf73b),(elt 0x2ee460fa5a48e2b8),(elt 0x67af827040179a9b),(elt 0x6f798974d340af6b),(elt 0xb403206bd0d0e198),0,0,0,0,0,0] by decide +kernel]
  simp only [packet,rho5,val,List.map_cons,List.map_nil,map_zero,zero_mul,add_zero,zero_add,←add_assoc] at aD ⊢
  exact aD
 have aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [(elt 0xd5022d346e19e304),0,0,0,0,0,0,0,0,0,0,0,(elt 0x3589b3ffb3a4b514),(elt 0xb316848fbd408520),(elt 0xc6e889952eea681e),(elt 0xa4758ee76a4b5c40),(elt 0x3628b3852098315f),(elt 0x4bed739dc932c57b)]=0:=by
  rw[show [(elt 0xd5022d346e19e304),0,0,0,0,0,0,0,0,0,0,0,(elt 0x3589b3ffb3a4b514),(elt 0xb316848fbd408520),(elt 0xc6e889952eea681e),(elt 0xa4758ee76a4b5c40),(elt 0x3628b3852098315f),(elt 0x4bed739dc932c57b)]=(plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0x3ad274a2faaf3357) uuF) (sc (elt 0x74eed27495830815) uvM)) (sc (elt 0x7c6d4525a2378c60) uvN)) (sc (elt 0xab7b905f066287c1) uvO)) (sc (elt 0xab2d06415555abe4) uvP)) (sc (elt 0x9cd0c857f47daf96) uvQ)) (sc (elt 0x531a04252fd73204) uvR)) (sc (elt 0xfa09c2e4eb5c0dc1) uvS)) (sc (elt 0x6cf8ed2fec1c304b) uvT)) (sc (elt 0xb5193c45ba7188f9) uvU)) (sc (elt 0xf5899411ebb7e04) uvL)) by decide +kernel]
  simp only [vplus,vsc,al,aA,ap,aB,ao,aC,aq,av,aw,am,ak,mul_zero,add_zero]
 have aN:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5)^2:=by
  rw[←CharTwo.add_eq_zero,←show val η ((packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5).map (·^(2^1))) (rho5.map (fun x=>fpow x 1))=(val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5)^2 from vpow η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) 1 rho5]
  rw[show rho5.map (fun x=>fpow x 1)=[0,0,0,0,0,0,(elt 0x3589b3ffb3a4b514),(elt 0xb316848fbd408520),(elt 0xc6e889952eea681e),(elt 0xa4758ee76a4b5c40),(elt 0x3628b3852098315f),(elt 0x4bed739dc932c57b),0,0,0,0,0,0] by decide +kernel]
  simp only [packet,qNm,val,List.map_cons,List.map_nil,map_zero,zero_mul,add_zero,zero_add,←add_assoc] at aI ⊢
  exact aI
 refine ⟨val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0,by rw[pow_one],?_,?_,?_,?_,?_,?_⟩
 all_goals simp only [aN,aL,aO,aP,aQ,aM,←pow_mul] <;> rfl
def co0a:V:=[0,0,1,0,0,0]
def co0b:V:=[0,1,0,0,0,0]
def qNL:V:=[0,0,1,0,0,0]
theorem qPa: qNL=co0a.map (fun x=>fpow x 5):=by decide +kernel
def qNM:V:=[0,1,0,0,0,0]
theorem qPb: qNM=co0b.map (fun x=>fpow x 5):=by decide +kernel
theorem qOD (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aL:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (t:F)
 (aD:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (av:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (ao:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aF:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64) :
 val η [u0,u1,u2,u3,u4,u5] co0a=η (elt 0xf7e5900ab27d38e6)*t^2 + η (elt 0x3b8544203b424de9)*t^4 + η (elt 0xab9bde865f55ad77)*t^8 + η (elt 0x1b4ee30a37e4f1a1)*t^16 + η (elt 0x6b5192e7c151d061)*t^32 + η (elt 0x38646b8f5034a0d2)*t^64/\
 val η [u0,u1,u2,u3,u4,u5] co0b=η (elt 0x4b814dda9ec435fd)*t^1 + η (elt 0xd7fc2f1adbaccbc2)*t^2 + η (elt 0xa968efa21929ae19)*t^4 + η (elt 0xeeb134440ee59f8c)*t^8 + η (elt 0xd074807c0ced1c4c)*t^16 + η (elt 0x23d6fc47e61ecb57)*t^32:=by
 obtain ⟨al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak⟩:=aL
 constructor
 ·have eq:val η [u0,u1,u2,u3,u4,u5] co0a=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:=by
   simp only [co0a,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (plus (sc (elt 0xf7e5900ab27d38e6) rho1) (sc (elt 0x3b8544203b424de9) rho2)) (sc (elt 0xab9bde865f55ad77) rho3)) (sc (elt 0x1b4ee30a37e4f1a1) rho4)) (sc (elt 0x6b5192e7c151d061) rho5)) (sc (elt 0x38646b8f5034a0d2) qNm)) (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0x91ad304908fa8704) uuF) (sc (elt 0x1c4c7cd512503bd9) uvM)) (sc (elt 0xb18908cd497257a4) uvN)) (sc (elt 0x78ad9da93ecdb152) uvO)) (sc (elt 0x7ef5681e6cefe539) uvP)) (sc (elt 0x41b07c8af71c7d41) uvQ)) (sc (elt 0xabea1fbcd2d7596c) uvR)) (sc (elt 0x165ac75f77dfab2b) uvS)) (sc (elt 0x10fa171341519dd8) uvT)) (sc (elt 0x27cb9412823541e9) uvU)) (sc (elt 0xf96c2b9522880154) uvL))) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
 ·have eq:val η [u0,u1,u2,u3,u4,u5] co0b=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:=by
   simp only [co0b,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (plus (sc (elt 0x4b814dda9ec435fd) rho0) (sc (elt 0xd7fc2f1adbaccbc2) rho1)) (sc (elt 0xa968efa21929ae19) rho2)) (sc (elt 0xeeb134440ee59f8c) rho3)) (sc (elt 0xd074807c0ced1c4c) rho4)) (sc (elt 0x23d6fc47e61ecb57) rho5)) uuF) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
theorem qOE (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aL:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (t:F)
 (aD:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (av:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (ao:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aF:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64) :
 val η [v0,v1,v2,v3,v4,v5] qNL=η (elt 0x2ea3c7819a3a1dab)*t^1 + η (elt 0xe0538f93bb4ea660)*t^2 + η (elt 0x3f15fcebfd3eccb3)*t^4 + η (elt 0x6151439926145bf9)*t^8 + η (elt 0x8bb6c67ae7fa39f7)*t^16 + η 1*t^32/\
 val η [v0,v1,v2,v3,v4,v5] qNM=η (elt 0xc053f98466d79493)*t^1 + η (elt 0x6e72d7fdca9efbb)*t^2 + η (elt 0xc63b11f203ec8350)*t^4 + η (elt 0xb05084943dbfb572)*t^8 + η (elt 0x8c6fab3a814f5932)*t^16 + η (elt 0xfb73aefbb4bc1db1)*t^32:=by
 obtain ⟨al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak⟩:=aL
 constructor
 ·have eq:val η [v0,v1,v2,v3,v4,v5] qNL=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]:=by
   simp only [qNL,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (sc (elt 0x2ea3c7819a3a1dab) rho0) (sc (elt 0xe0538f93bb4ea660) rho1)) (sc (elt 0x3f15fcebfd3eccb3) rho2)) (sc (elt 0x6151439926145bf9) rho3)) (sc (elt 0x8bb6c67ae7fa39f7) rho4)) rho5) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
 ·have eq:val η [v0,v1,v2,v3,v4,v5] qNM=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]:=by
   simp only [qNM,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (sc (elt 0xc053f98466d79493) rho0) (sc (elt 0x6e72d7fdca9efbb) rho1)) (sc (elt 0xc63b11f203ec8350) rho2)) (sc (elt 0xb05084943dbfb572) rho3)) (sc (elt 0x8c6fab3a814f5932) rho4)) (sc (elt 0xfb73aefbb4bc1db1) rho5)) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
def co1a:V:=[(elt 0x9621122f08766cf5),(elt 0x8ddb7aca5c415627),(elt 0xee63c6eff23a823d),(elt 0x766d3f704669dece),(elt 0xb9c33dfb095aaa07),(elt 0x6f9bf78ecdc943ea)]
def co1b:V:=[(elt 0xad15f2946dfae4ad),0,(elt 0x2cd4af504b156f6c),1,0,0]
def qNN:V:=[(elt 0x2f7b0cda9f4539eb),(elt 0x8ad1416a1fc5b758),(elt 0x4e91d267d9b0d6a1),(elt 0x2124a965e5824b89),(elt 0x7cd9c2b68559d10),(elt 0x83c65c606f5eff91)]
theorem qPc: qNN=co1a.map (fun x=>fpow x 5):=by decide +kernel
def qNO:V:=[(elt 0xab58d7e3ea760528),0,(elt 0x950ef1d6ed70653b),1,0,0]
theorem qPd: qNO=co1b.map (fun x=>fpow x 5):=by decide +kernel
theorem qOF (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aL:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (t:F)
 (aD:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (av:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (ao:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aF:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64) :
 val η [u0,u1,u2,u3,u4,u5] co1a=η (elt 0x6415fa6540cd80f4)*t^2 + η (elt 0x5ae84e41c4346f22)*t^4 + η (elt 0xd3b9bd611fba2835)*t^8 + η (elt 0x1b730c5a7f5a45a2)*t^16 + η (elt 0x313270b7d04ddd1)*t^32 + η (elt 0x3346082b0a77ae31)*t^64/\
 val η [u0,u1,u2,u3,u4,u5] co1b=η (elt 0xc053f98466d79493)*t^1 + η (elt 0x15ef83d38af82a2f)*t^2 + η (elt 0x75a3eadd765535ab)*t^4 + η (elt 0xece12efb024969ae)*t^8 + η (elt 0xf0cedf9826c4530c)*t^16 + η (elt 0x30e2ecaca9685139)*t^32:=by
 obtain ⟨al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak⟩:=aL
 constructor
 ·have eq:val η [u0,u1,u2,u3,u4,u5] co1a=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [(elt 0x9621122f08766cf5),(elt 0x8ddb7aca5c415627),(elt 0xee63c6eff23a823d),(elt 0x766d3f704669dece),(elt 0xb9c33dfb095aaa07),(elt 0x6f9bf78ecdc943ea),0,0,0,0,0,0,0,0,0,0,0,0]:=by
   simp only [co1a,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [(elt 0x9621122f08766cf5),(elt 0x8ddb7aca5c415627),(elt 0xee63c6eff23a823d),(elt 0x766d3f704669dece),(elt 0xb9c33dfb095aaa07),(elt 0x6f9bf78ecdc943ea),0,0,0,0,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (plus (sc (elt 0x6415fa6540cd80f4) rho1) (sc (elt 0x5ae84e41c4346f22) rho2)) (sc (elt 0xd3b9bd611fba2835) rho3)) (sc (elt 0x1b730c5a7f5a45a2) rho4)) (sc (elt 0x313270b7d04ddd1) rho5)) (sc (elt 0x3346082b0a77ae31) qNm)) (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0xd5f43b1ebf83c90d) uuF) (sc (elt 0x43bb443ece424024) uvM)) (sc (elt 0xac564d6dd6eb14e1) uvN)) (sc (elt 0xd94b9494efb9bc63) uvO)) (sc (elt 0x6b730a685d3ee63c) uvP)) (sc (elt 0x425ac0c55ee1c080) uvQ)) (sc (elt 0xc76076e60d6e4e9) uvR)) (sc (elt 0xba2f0e8d6defeab6) uvS)) (sc (elt 0xd8b6898127150c9) uvT)) (sc (elt 0x8db2232ec2754803) uvU)) (sc (elt 0x576575d6db5f8dfc) uvL))) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
 ·have eq:val η [u0,u1,u2,u3,u4,u5] co1b=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [(elt 0xad15f2946dfae4ad),0,(elt 0x2cd4af504b156f6c),1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:=by
   simp only [co1b,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [(elt 0xad15f2946dfae4ad),0,(elt 0x2cd4af504b156f6c),1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (plus (sc (elt 0xc053f98466d79493) rho0) (sc (elt 0x15ef83d38af82a2f) rho1)) (sc (elt 0x75a3eadd765535ab) rho2)) (sc (elt 0xece12efb024969ae) rho3)) (sc (elt 0xf0cedf9826c4530c) rho4)) (sc (elt 0x30e2ecaca9685139) rho5)) (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0xadcc589035c8a397) uuF) (sc (elt 0xbc4f841e9db4f07b) uvM)) (sc (elt 0xa6ba20bd0a8976b0) uvN)) (sc (elt 0xad8052a9f020213) uvO)) (sc (elt 0x4e598ed5c6611ba7) uvP)) (sc (elt 0x59551253205936c5) uvQ)) (sc (elt 0x782a67dbeb8ed5a0) uvR)) (sc (elt 0xcc4aa1c3a7f727a6) uvS)) (sc (elt 0x79ab3d3cc7c8ee3e) uvT)) (sc (elt 0x397e6778dfe5907b) uvU)) (sc (elt 0x7e780ebc67806419) uvL))) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
theorem qOG (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aL:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (t:F)
 (aD:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (av:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (ao:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aF:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64) :
 val η [v0,v1,v2,v3,v4,v5] qNN=η (elt 0x3ff93823cc8590a8)*t^1 + η (elt 83446254490209500)*t^2 + η (elt 0xa47edf3f3a5118d7)*t^4 + η (elt 0x2664adf8ebbe816e)*t^8 + η (elt 0xb29ae31b9128096)*t^16 + η (elt 0xd3d9c82da1427e9c)*t^32/\
 val η [v0,v1,v2,v3,v4,v5] qNO=η (elt 0xb6ff9a275ddbd35d)*t^1 + η (elt 0x281786fb938d2b)*t^2 + η (elt 0x94d8265da33496af)*t^4 + η (elt 0x3f3ded8fff88ceb3)*t^8 + η (elt 0xa0794805c7f79fa1)*t^16 + η (elt 0xaf0e1049f63cc35a)*t^32:=by
 obtain ⟨al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak⟩:=aL
 constructor
 ·have eq:val η [v0,v1,v2,v3,v4,v5] qNN=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0x2f7b0cda9f4539eb),(elt 0x8ad1416a1fc5b758),(elt 0x4e91d267d9b0d6a1),(elt 0x2124a965e5824b89),(elt 0x7cd9c2b68559d10),(elt 0x83c65c606f5eff91),0,0,0,0,0,0]:=by
   simp only [qNN,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [0,0,0,0,0,0,(elt 0x2f7b0cda9f4539eb),(elt 0x8ad1416a1fc5b758),(elt 0x4e91d267d9b0d6a1),(elt 0x2124a965e5824b89),(elt 0x7cd9c2b68559d10),(elt 0x83c65c606f5eff91),0,0,0,0,0,0]=(plus (plus (plus (plus (plus (sc (elt 0x3ff93823cc8590a8) rho0) (sc (elt 83446254490209500) rho1)) (sc (elt 0xa47edf3f3a5118d7) rho2)) (sc (elt 0x2664adf8ebbe816e) rho3)) (sc (elt 0xb29ae31b9128096) rho4)) (sc (elt 0xd3d9c82da1427e9c) rho5)) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
 ·have eq:val η [v0,v1,v2,v3,v4,v5] qNO=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0xab58d7e3ea760528),0,(elt 0x950ef1d6ed70653b),1,0,0,0,0,0,0,0,0]:=by
   simp only [qNO,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [0,0,0,0,0,0,(elt 0xab58d7e3ea760528),0,(elt 0x950ef1d6ed70653b),1,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (sc (elt 0xb6ff9a275ddbd35d) rho0) (sc (elt 0x281786fb938d2b) rho1)) (sc (elt 0x94d8265da33496af) rho2)) (sc (elt 0x3f3ded8fff88ceb3) rho3)) (sc (elt 0xa0794805c7f79fa1) rho4)) (sc (elt 0xaf0e1049f63cc35a) rho5)) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
def co2a:V:=[(elt 0x2b2784af2ab86d27),(elt 0x614d853693dbf7a4),(elt 0xd3375f8f7c5604a0),(elt 0xcf7a4722e8eecf0b),(elt 0xcb23808cc7af375),(elt 0x8526b858d2ed289)]
def co2b:V:=[(elt 0xc20c62c3a6efd755),0,(elt 0x99a02401f92d7385),0,1,0]
def qNP:V:=[(elt 0x39ab2a1d5ee32ba1),(elt 0x2a957ab27ab55047),(elt 0xdb40fa625c8a0169),(elt 0x8a2502dc3df5a1c1),(elt 0x570c1a94f77a4a20),(elt 0x14fd73caba289e8d)]
theorem qPe: qNP=co2a.map (fun x=>fpow x 5):=by decide +kernel
def qNQ:V:=[(elt 0xcc792df8ca3803c5),0,(elt 0x2ae8bc21729145df),0,1,0]
theorem qPf: qNQ=co2b.map (fun x=>fpow x 5):=by decide +kernel
theorem qOH (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aL:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (t:F)
 (aD:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (av:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (ao:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aF:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64) :
 val η [u0,u1,u2,u3,u4,u5] co2a=η (elt 0x2a5ea9347090845e)*t^2 + η (elt 0x123d25f92ac62c47)*t^4 + η (elt 0x20eb09fb63f19f84)*t^8 + η (elt 0xcce3d5df4d6cf58c)*t^16 + η (elt 0x3acaded6e559795d)*t^32 + η (elt 0xe9374741a90ccc34)*t^64/\
 val η [u0,u1,u2,u3,u4,u5] co2b=η (elt 0x2ea3c7819a3a1dab)*t^1 + η (elt 0xf23a28df7def8181)*t^2 + η (elt 0x3ae53468d86c78ba)*t^4 + η (elt 0x6486e2475f62d1ac)*t^8 + η (elt 0xd69741dec424fb70)*t^16 + η (elt 0xa30fa19db8883543)*t^32:=by
 obtain ⟨al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak⟩:=aL
 constructor
 ·have eq:val η [u0,u1,u2,u3,u4,u5] co2a=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [(elt 0x2b2784af2ab86d27),(elt 0x614d853693dbf7a4),(elt 0xd3375f8f7c5604a0),(elt 0xcf7a4722e8eecf0b),(elt 0xcb23808cc7af375),(elt 0x8526b858d2ed289),0,0,0,0,0,0,0,0,0,0,0,0]:=by
   simp only [co2a,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [(elt 0x2b2784af2ab86d27),(elt 0x614d853693dbf7a4),(elt 0xd3375f8f7c5604a0),(elt 0xcf7a4722e8eecf0b),(elt 0xcb23808cc7af375),(elt 0x8526b858d2ed289),0,0,0,0,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (plus (sc (elt 0x2a5ea9347090845e) rho1) (sc (elt 0x123d25f92ac62c47) rho2)) (sc (elt 0x20eb09fb63f19f84) rho3)) (sc (elt 0xcce3d5df4d6cf58c) rho4)) (sc (elt 0x3acaded6e559795d) rho5)) (sc (elt 0xe9374741a90ccc34) qNm)) (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 0x7fb69e3e86d15295) uuF) (sc (elt 0xed5e56c8f1f32d9a) uvM)) (sc (elt 0xb8bcd5d8ed7efa9e) uvN)) (sc (elt 0x8e0f2823de7197f7) uvO)) (sc (elt 0xc95229ab57211e64) uvP)) (sc (elt 0xa9b2ed62f4c3d9bc) uvQ)) (sc (elt 0x4c05087448c522ec) uvR)) (sc (elt 0xaa5b452d7b67f66a) uvS)) (sc (elt 0x9fc3806d81835599) uvT)) (sc (elt 0x7756c456968a70d4) uvU)) (sc (elt 0x3049e292fe394ea6) uvL))) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
 ·have eq:val η [u0,u1,u2,u3,u4,u5] co2b=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [(elt 0xc20c62c3a6efd755),0,(elt 0x99a02401f92d7385),0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]:=by
   simp only [co2b,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [(elt 0xc20c62c3a6efd755),0,(elt 0x99a02401f92d7385),0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (plus (sc (elt 0x2ea3c7819a3a1dab) rho0) (sc (elt 0xf23a28df7def8181) rho1)) (sc (elt 0x3ae53468d86c78ba) rho2)) (sc (elt 0x6486e2475f62d1ac) rho3)) (sc (elt 0xd69741dec424fb70) rho4)) (sc (elt 0xa30fa19db8883543) rho5)) (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (sc (elt 99715508338565464) uuF) (sc (elt 0x1140378c9db522e7) uvM)) (sc (elt 0x1d24e44482b09d57) uvN)) (sc (elt 0xa11f634da5f2fb3d) uvO)) (sc (elt 0xd762ec6caef3f8f) uvP)) (sc (elt 0x1331eaa330c35c21) uvQ)) (sc (elt 0x3b923f9986128a74) uvR)) (sc (elt 0xdcba17e41ad9358f) uvS)) (sc (elt 0x959f8ed601c19bba) uvT)) (sc (elt 0x84317a208b068c5b) uvU)) (sc (elt 0x5da4c00742e80289) uvL))) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
theorem qOI (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aL:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (t:F)
 (aD:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (av:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (ao:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aF:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64) :
 val η [v0,v1,v2,v3,v4,v5] qNP=η (elt 0xf5ed9b1daa4829e8)*t^1 + η (elt 0xa0921deea5dc6590)*t^2 + η (elt 0xf12893fca729ef45)*t^4 + η (elt 0x689cf39e98d17415)*t^8 + η (elt 0xac6a33436defedbb)*t^16 + η (elt 0xc4c4754c0530f0a7)*t^32/\
 val η [v0,v1,v2,v3,v4,v5] qNQ=η (elt 0x2eb9cab055abddcb)*t^1 + η (elt 0x53b259f7dc0ebaf1)*t^2 + η (elt 0x9bda2fffd913ee0f)*t^4 + η (elt 0x16f1d336f050da26)*t^8 + η (elt 0x70e55cf861af6922)*t^16 + η (elt 0xb0421e6a54c239b2)*t^32:=by
 obtain ⟨al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak⟩:=aL
 constructor
 ·have eq:val η [v0,v1,v2,v3,v4,v5] qNP=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0x39ab2a1d5ee32ba1),(elt 0x2a957ab27ab55047),(elt 0xdb40fa625c8a0169),(elt 0x8a2502dc3df5a1c1),(elt 0x570c1a94f77a4a20),(elt 0x14fd73caba289e8d),0,0,0,0,0,0]:=by
   simp only [qNP,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [0,0,0,0,0,0,(elt 0x39ab2a1d5ee32ba1),(elt 0x2a957ab27ab55047),(elt 0xdb40fa625c8a0169),(elt 0x8a2502dc3df5a1c1),(elt 0x570c1a94f77a4a20),(elt 0x14fd73caba289e8d),0,0,0,0,0,0]=(plus (plus (plus (plus (plus (sc (elt 0xf5ed9b1daa4829e8) rho0) (sc (elt 0xa0921deea5dc6590) rho1)) (sc (elt 0xf12893fca729ef45) rho2)) (sc (elt 0x689cf39e98d17415) rho3)) (sc (elt 0xac6a33436defedbb) rho4)) (sc (elt 0xc4c4754c0530f0a7) rho5)) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
 ·have eq:val η [v0,v1,v2,v3,v4,v5] qNQ=val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) [0,0,0,0,0,0,(elt 0xcc792df8ca3803c5),0,(elt 0x2ae8bc21729145df),0,1,0,0,0,0,0,0,0]:=by
   simp only [qNQ,val,packet,map_zero,zero_mul,zero_add,add_zero]
  rw[eq,show [0,0,0,0,0,0,(elt 0xcc792df8ca3803c5),0,(elt 0x2ae8bc21729145df),0,1,0,0,0,0,0,0,0]=(plus (plus (plus (plus (plus (sc (elt 0x2eb9cab055abddcb) rho0) (sc (elt 0x53b259f7dc0ebaf1) rho1)) (sc (elt 0x9bda2fffd913ee0f) rho2)) (sc (elt 0x16f1d336f050da26) rho3)) (sc (elt 0x70e55cf861af6922) rho4)) (sc (elt 0xb0421e6a54c239b2) rho5)) by decide +kernel]
  simp only [vplus,vsc,map_one,one_mul,aD,aK,av,ao,aJ,aI,aF,mul_zero,add_zero,al,aC,aq,aG,ap,aH,aw,aA,aB,am,ak]
private theorem move (u v:List F) (d:F) (dn:d≠0)
 (ht:v=(u.map (·^(2^5))).map (d*·)) (a b c e:V)
 (ca:c=a.map (fun x=>fpow x 5))
 (eb:e=b.map (fun x=>fpow x 5))
 (h:val η u a=(val η u b)^2) :
 val η v c=d⁻¹*(val η v e)^2:=by
 rw[ht,ca,eb,scale_vars,scale_vars,vpow,vpow,h]
 field_simp
 ring
private theorem ab (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aF:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (d:F) (dn:d≠0) (ht:[v0,v1,v2,v3,v4,v5]=([u0,u1,u2,u3,u4,u5].map (·^(2^5))).map (d*·)) (t:F)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aM:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (aH:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (aG:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aL:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64):ev η t f0=d⁻¹*ev η t g0:=by
 obtain ⟨ra,rb⟩:=qOD η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 aF t aI aM aH aG aL aK aJ
 obtain ⟨rc,rd⟩:=qOE η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 aF t aI aM aH aG aL aK aJ
 have av:η (elt 0x4b814dda9ec435fd) ^ 2=η (elt 0xf7e5900ab27d38e6):=by
  rw[←map_pow,show (elt 0x4b814dda9ec435fd)^2=(elt 0xf7e5900ab27d38e6) by decide +kernel]
 have am:η (elt 0xd7fc2f1adbaccbc2) ^ 2=η (elt 0x3b8544203b424de9):=by
  rw[←map_pow,show (elt 0xd7fc2f1adbaccbc2)^2=(elt 0x3b8544203b424de9) by decide +kernel]
 have aA:η (elt 0xa968efa21929ae19) ^ 2=η (elt 0xab9bde865f55ad77):=by
  rw[←map_pow,show (elt 0xa968efa21929ae19)^2=(elt 0xab9bde865f55ad77) by decide +kernel]
 have ak:η (elt 0xeeb134440ee59f8c) ^ 2=η (elt 0x1b4ee30a37e4f1a1):=by
  rw[←map_pow,show (elt 0xeeb134440ee59f8c)^2=(elt 0x1b4ee30a37e4f1a1) by decide +kernel]
 have al:η (elt 0xd074807c0ced1c4c) ^ 2=η (elt 0x6b5192e7c151d061):=by
  rw[←map_pow,show (elt 0xd074807c0ced1c4c)^2=(elt 0x6b5192e7c151d061) by decide +kernel]
 have aB:η (elt 0x23d6fc47e61ecb57) ^ 2=η (elt 0x38646b8f5034a0d2):=by
  rw[←map_pow,show (elt 0x23d6fc47e61ecb57)^2=(elt 0x38646b8f5034a0d2) by decide +kernel]
 have aC:η (elt 0xc053f98466d79493) ^ 2=η (elt 0x6415fa6540cd80f4):=by
  rw[←map_pow,show (elt 0xc053f98466d79493)^2=(elt 0x6415fa6540cd80f4) by decide +kernel]
 have aq:η (elt 0x6e72d7fdca9efbb) ^ 2=η (elt 0x508b59863f3f8542):=by
  rw[←map_pow,show (elt 0x6e72d7fdca9efbb)^2=(elt 0x508b59863f3f8542) by decide +kernel]
 have ap:η (elt 0xc63b11f203ec8350) ^ 2=η (elt 0x71d925e75b19162d):=by
  rw[←map_pow,show (elt 0xc63b11f203ec8350)^2=(elt 0x71d925e75b19162d) by decide +kernel]
 have aD:η (elt 0xb05084943dbfb572) ^ 2=η (elt 0xb250ee5384a7cfee):=by
  rw[←map_pow,show (elt 0xb05084943dbfb572)^2=(elt 0xb250ee5384a7cfee) by decide +kernel]
 have aw:η (elt 0x8c6fab3a814f5932) ^ 2=η (elt 0x8770cb54bbf674f2):=by
  rw[←map_pow,show (elt 0x8c6fab3a814f5932)^2=(elt 0x8770cb54bbf674f2) by decide +kernel]
 have ao:η (elt 0xfb73aefbb4bc1db1) ^ 2=η (elt 0x44a68221aa4a44f7):=by
  rw[←map_pow,show (elt 0xfb73aefbb4bc1db1)^2=(elt 0x44a68221aa4a44f7) by decide +kernel]
 have r:val η [u0,u1,u2,u3,u4,u5] co0a=(val η [u0,u1,u2,u3,u4,u5] co0b)^2:=by
  rw[ra,rb]
  simp only [qNz,mul_pow,av,am,aA,ak,al,aB,aC,aq,ap,aD,aw,ao,←pow_mul]
 have z:=move η [u0,u1,u2,u3,u4,u5] [v0,v1,v2,v3,v4,v5] d dn ht co0a co0b qNL qNM qPa qPb r
 have e:ev η t f0=val η [v0,v1,v2,v3,v4,v5] qNL:=by
  rw[rc]
  simp only [f0,ev,map_zero,zero_add,mul_zero,add_zero]
  ring
 have g:ev η t g0=(val η [v0,v1,v2,v3,v4,v5] qNM)^2:=by
  rw[rd]
  simp only [g0,ev,map_zero,zero_add,mul_zero,add_zero,qNz,mul_pow,av,am,aA,ak,al,aB,aC,aq,ap,aD,aw,ao]
  ring
 rw[e,g,z]
private theorem ai (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aF:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (d:F) (dn:d≠0) (ht:[v0,v1,v2,v3,v4,v5]=([u0,u1,u2,u3,u4,u5].map (·^(2^5))).map (d*·)) (t:F)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aM:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (aH:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (aG:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aL:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64):ev η t f1=d⁻¹*ev η t g1:=by
 obtain ⟨ra,rb⟩:=qOF η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 aF t aI aM aH aG aL aK aJ
 obtain ⟨rc,rd⟩:=qOG η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 aF t aI aM aH aG aL aK aJ
 have av:η (elt 0xc053f98466d79493) ^ 2=η (elt 0x6415fa6540cd80f4):=by
  rw[←map_pow,show (elt 0xc053f98466d79493)^2=(elt 0x6415fa6540cd80f4) by decide +kernel]
 have am:η (elt 0x15ef83d38af82a2f) ^ 2=η (elt 0x5ae84e41c4346f22):=by
  rw[←map_pow,show (elt 0x15ef83d38af82a2f)^2=(elt 0x5ae84e41c4346f22) by decide +kernel]
 have aA:η (elt 0x75a3eadd765535ab) ^ 2=η (elt 0xd3b9bd611fba2835):=by
  rw[←map_pow,show (elt 0x75a3eadd765535ab)^2=(elt 0xd3b9bd611fba2835) by decide +kernel]
 have ak:η (elt 0xece12efb024969ae) ^ 2=η (elt 0x1b730c5a7f5a45a2):=by
  rw[←map_pow,show (elt 0xece12efb024969ae)^2=(elt 0x1b730c5a7f5a45a2) by decide +kernel]
 have al:η (elt 0xf0cedf9826c4530c) ^ 2=η (elt 0x313270b7d04ddd1):=by
  rw[←map_pow,show (elt 0xf0cedf9826c4530c)^2=(elt 0x313270b7d04ddd1) by decide +kernel]
 have aB:η (elt 0x30e2ecaca9685139) ^ 2=η (elt 0x3346082b0a77ae31):=by
  rw[←map_pow,show (elt 0x30e2ecaca9685139)^2=(elt 0x3346082b0a77ae31) by decide +kernel]
 have aC:η (elt 0xb6ff9a275ddbd35d) ^ 2=η (elt 0xa78a51448ca97ccc):=by
  rw[←map_pow,show (elt 0xb6ff9a275ddbd35d)^2=(elt 0xa78a51448ca97ccc) by decide +kernel]
 have aq:η (elt 0x281786fb938d2b) ^ 2=η (elt 0x55452bc55a90c599):=by
  rw[←map_pow,show (elt 0x281786fb938d2b)^2=(elt 0x55452bc55a90c599) by decide +kernel]
 have ap:η (elt 0x94d8265da33496af) ^ 2=η (elt 0x9eb268d02cc9e864):=by
  rw[←map_pow,show (elt 0x94d8265da33496af)^2=(elt 0x9eb268d02cc9e864) by decide +kernel]
 have aD:η (elt 0x3f3ded8fff88ceb3) ^ 2=η (elt 0x2552302c4b398202):=by
  rw[←map_pow,show (elt 0x3f3ded8fff88ceb3)^2=(elt 0x2552302c4b398202) by decide +kernel]
 have aw:η (elt 0xa0794805c7f79fa1) ^ 2=η (elt 0xfc1494cff79545f0):=by
  rw[←map_pow,show (elt 0xa0794805c7f79fa1)^2=(elt 0xfc1494cff79545f0) by decide +kernel]
 have ao:η (elt 0xaf0e1049f63cc35a) ^ 2=η (elt 0xfe13024c4b04a7c5):=by
  rw[←map_pow,show (elt 0xaf0e1049f63cc35a)^2=(elt 0xfe13024c4b04a7c5) by decide +kernel]
 have r:val η [u0,u1,u2,u3,u4,u5] co1a=(val η [u0,u1,u2,u3,u4,u5] co1b)^2:=by
  rw[ra,rb]
  simp only [qNz,mul_pow,av,am,aA,ak,al,aB,aC,aq,ap,aD,aw,ao,←pow_mul]
 have z:=move η [u0,u1,u2,u3,u4,u5] [v0,v1,v2,v3,v4,v5] d dn ht co1a co1b qNN qNO qPc qPd r
 have e:ev η t f1=val η [v0,v1,v2,v3,v4,v5] qNN:=by
  rw[rc]
  simp only [f1,ev,map_zero,zero_add,mul_zero,add_zero]
  ring
 have g:ev η t g1=(val η [v0,v1,v2,v3,v4,v5] qNO)^2:=by
  rw[rd]
  simp only [g1,ev,map_zero,zero_add,mul_zero,add_zero,qNz,mul_pow,av,am,aA,ak,al,aB,aC,aq,ap,aD,aw,ao]
  ring
 rw[e,g,z]
private theorem aj (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5:F) (aF:Good η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) (d:F) (dn:d≠0) (ht:[v0,v1,v2,v3,v4,v5]=([u0,u1,u2,u3,u4,u5].map (·^(2^5))).map (d*·)) (t:F)
 (aI:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho0=t^1)
 (aM:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho1=t^2)
 (aH:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho2=t^4)
 (aG:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho3=t^8)
 (aL:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho4=t^16)
 (aK:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) rho5=t^32)
 (aJ:val η (packet u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5) qNm=t^64):ev η t f2=d⁻¹*ev η t g2:=by
 obtain ⟨ra,rb⟩:=qOH η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 aF t aI aM aH aG aL aK aJ
 obtain ⟨rc,rd⟩:=qOI η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 aF t aI aM aH aG aL aK aJ
 have av:η (elt 0x2ea3c7819a3a1dab) ^ 2=η (elt 0x2a5ea9347090845e):=by
  rw[←map_pow,show (elt 0x2ea3c7819a3a1dab)^2=(elt 0x2a5ea9347090845e) by decide +kernel]
 have am:η (elt 0xf23a28df7def8181) ^ 2=η (elt 0x123d25f92ac62c47):=by
  rw[←map_pow,show (elt 0xf23a28df7def8181)^2=(elt 0x123d25f92ac62c47) by decide +kernel]
 have aA:η (elt 0x3ae53468d86c78ba) ^ 2=η (elt 0x20eb09fb63f19f84):=by
  rw[←map_pow,show (elt 0x3ae53468d86c78ba)^2=(elt 0x20eb09fb63f19f84) by decide +kernel]
 have ak:η (elt 0x6486e2475f62d1ac) ^ 2=η (elt 0xcce3d5df4d6cf58c):=by
  rw[←map_pow,show (elt 0x6486e2475f62d1ac)^2=(elt 0xcce3d5df4d6cf58c) by decide +kernel]
 have al:η (elt 0xd69741dec424fb70) ^ 2=η (elt 0x3acaded6e559795d):=by
  rw[←map_pow,show (elt 0xd69741dec424fb70)^2=(elt 0x3acaded6e559795d) by decide +kernel]
 have aB:η (elt 0xa30fa19db8883543) ^ 2=η (elt 0xe9374741a90ccc34):=by
  rw[←map_pow,show (elt 0xa30fa19db8883543)^2=(elt 0xe9374741a90ccc34) by decide +kernel]
 have aC:η (elt 0x2eb9cab055abddcb) ^ 2=η (elt 0x7a0bf59927fbe745):=by
  rw[←map_pow,show (elt 0x2eb9cab055abddcb)^2=(elt 0x7a0bf59927fbe745) by decide +kernel]
 have aq:η (elt 0x53b259f7dc0ebaf1) ^ 2=η (elt 0xfa21b739e89853dd):=by
  rw[←map_pow,show (elt 0x53b259f7dc0ebaf1)^2=(elt 0xfa21b739e89853dd) by decide +kernel]
 have ap:η (elt 0x9bda2fffd913ee0f) ^ 2=η (elt 0x8cf16ca93f540008):=by
  rw[←map_pow,show (elt 0x9bda2fffd913ee0f)^2=(elt 0x8cf16ca93f540008) by decide +kernel]
 have aD:η (elt 0x16f1d336f050da26) ^ 2=η (elt 0x4fdb161c3a3372c8):=by
  rw[←map_pow,show (elt 0x16f1d336f050da26)^2=(elt 0x4fdb161c3a3372c8) by decide +kernel]
 have aw:η (elt 0x70e55cf861af6922) ^ 2=η (elt 0xd30659ffb83605df):=by
  rw[←map_pow,show (elt 0x70e55cf861af6922)^2=(elt 0xd30659ffb83605df) by decide +kernel]
 have ao:η (elt 0xb0421e6a54c239b2) ^ 2=η (elt 0xa611e068195c9ff2):=by
  rw[←map_pow,show (elt 0xb0421e6a54c239b2)^2=(elt 0xa611e068195c9ff2) by decide +kernel]
 have r:val η [u0,u1,u2,u3,u4,u5] co2a=(val η [u0,u1,u2,u3,u4,u5] co2b)^2:=by
  rw[ra,rb]
  simp only [qNz,mul_pow,av,am,aA,ak,al,aB,aC,aq,ap,aD,aw,ao,←pow_mul]
 have z:=move η [u0,u1,u2,u3,u4,u5] [v0,v1,v2,v3,v4,v5] d dn ht co2a co2b qNP qNQ qPe qPf r
 have e:ev η t f2=val η [v0,v1,v2,v3,v4,v5] qNP:=by
  rw[rc]
  simp only [f2,ev,map_zero,zero_add,mul_zero,add_zero]
  ring
 have g:ev η t g2=(val η [v0,v1,v2,v3,v4,v5] qNQ)^2:=by
  rw[rd]
  simp only [g2,ev,map_zero,zero_add,mul_zero,add_zero,qNz,mul_pow,av,am,aA,ak,al,aB,aC,aq,ap,aD,aw,ao]
  ring
 rw[e,g,z]
theorem YRN (U:F[X]) (x y:F)
 (eq:linear η YKR=U+C x*U^32+C y*U^64) (bound:U.natDegree<65536):False:=by
 obtain ⟨u0,u1,u2,u3,u4,u5,v0,v1,v2,v3,v4,v5,d,un,dn,al,ht⟩:=qOC η U x y eq bound
 obtain ⟨t,ap,aq,aw,am,ao,av,ak⟩:=parameter η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 al
 have tz:=qNR η t d⁻¹
  (ab η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 al d dn ht t ap aq aw am ao av ak)
  (ai η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 al d dn ht t ap aq aw am ao av ak)
  (aj η u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 al d dn ht t ap aq aw am ao av ak)
 have nz:η (elt 0xd5022d346e19e304) ≠ 0:=(map_ne_zero_iff η η.injective).mpr (by decide +kernel)
 simp only [qNm,packet,val,map_zero,zero_mul,zero_add,add_zero,tz,zero_pow (by decide:64≠0)] at ak
 exact mul_ne_zero nz un ak
