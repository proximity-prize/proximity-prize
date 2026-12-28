import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.Z43Native
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low5:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9]
theorem unQ:low5.length<=6+1/\YKN low5 6 ≠ 0:=by decide +kernel
def high5:List BF64:=[elt 0xc82075be007ffdae,elt 0x415ef51567df0905,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1,elt 0xe8a5f06766cde030,elt 0xd887bba4c1f98b35,elt 0x8d7639a4ad3a94a8,elt 0xa0afa16bdc1f4f20,elt 0x99cb903d54cae202,elt 0x8f25b1eccb9238e,elt 0x42f5ae8b514a0712,1]
theorem uhw:high5.length<=14+1/\YKN high5 14 ≠ 0:=by decide +kernel
private theorem aH:YKR=plus low5 (shift 7 high5):=by decide +kernel
theorem kl0:Ndom=linear emb low5+(linear emb high5)^(2^7):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,aH,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
private theorem aI:YKR=plus low6 (shift 8 high6):=by decide +kernel
theorem kl1:Ndom=linear emb low6+(linear emb high6)^(2^8):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,aI,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
def kl9:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b,elt 92055202510182831]
def kl5:List BF64:=[elt 0x267f6aa6ce996f7a,elt 0x6f75f36a7873e231,elt 0x16941a265c10468b,elt 0x6061cb072f7aa142,elt 0x8957049b12f4a7be,elt 0xeaf4a4d5bc58ac8a,elt 0x7f7730a41d864a39,elt 0xe1026c0546bf7e3e,elt 0xfa80863af55b38b0,1]
private theorem aJ:YKR=plus kl9 (shift 12 kl5):=by decide +kernel
theorem klh:Ndom=linear emb kl9+(linear emb kl5)^(2^12):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,aJ,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def ao:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0xa0a089326d982acb,elt 0x1d41666faac3b9a7,elt 0x9ebc9db0b6ff5c02,elt 0xd3fe82ec20d48c0b,elt 0x758825d9b55bb2c6,elt 0xa76aced7c6890f21,elt 0x762e9450c2a76566,elt 0x4e363e46821d98e5,elt 0xac41d96a4b136667]
private theorem aK:combine 2 (elt 1) (elt 92055202510182831) kl9 kl5=ao ++ List.replicate 1 0:=by decide +kernel
private def ap:List BF64:=[elt 0xd1a5130963a5418d,elt 0x62e063853104df04,elt 0x2ce3c19d3420fa9f,elt 0x82e8efeb41baec2d,elt 0x3c06f207eb47d258,elt 0xbff6799b9619e161,elt 0x895acf046c602c56,elt 0x7a5d4a3b04230da2,elt 0xa5691cffca0264d0,elt 0xf6df185bdc98f35]
private theorem aL:combine 1 (elt 1) (elt 0xac41d96a4b136667) ao kl5=ap ++ List.replicate 1 0:=by decide +kernel
private def a7:List BF64:=[elt 0xa0b29102821fa657,elt 0xf0ed48bf12663be1,elt 0x34b334a395e11d40,elt 0xbb2c989092410107,elt 0x61ea7caf572cbf28,elt 0x7ddf47ddc3da138b,elt 0xf33983a61cb70683,elt 0xa452e147ae18ab5e,elt 0xb3e0323788030e80]
private theorem aM:combine 0 (elt 1) (elt 0xf6df185bdc98f35) ap kl5=a7 ++ List.replicate 1 0:=by decide +kernel
private def aq:List BF64:=[elt 0xced1e3bad438a50a,elt 0xbf794ab4978d5ef4,elt 0x449f9c50ae771fa8,elt 0x1bdc53c94cd46815,elt 0xbc27c1407cdd5806,elt 0xa33043948cc9c3c3,elt 0x9c9a1afceba748a0,elt 0x363e07a4d1e02572,elt 0x6bc8ace607d0dbd0]
private theorem aN:combine 1 (elt 0xf7301c057738369d) (elt 1) kl5 a7=aq ++ List.replicate 1 0:=by decide +kernel
private def a8:List BF64:=[elt 0x93d87c0d763da938,elt 0xf2411ac73ea76cd7,elt 0xdbce27b9ce3c0a30,elt 0x99ccc26b4311812,elt 0x1b78f1b3f17bee62,elt 0x992cc8544bc31a49,elt 0x92720574d7cee20d,elt 0x9e56f03d536d3e8b]
private theorem aO:combine 0 (elt 0xb3e0323788030e80) (elt 0x6bc8ace607d0dbd0) aq a7=a8 ++ List.replicate 1 0:=by decide +kernel
private def av:List BF64:=[elt 0x89c041d221fff953,elt 0xfb0d99faa61dea23,elt 0x67954b6d0853926,elt 0xc703f0587efecc6b,elt 0x9543731ff800c60e,elt 0x3cd76296415e648b,elt 0x300e46fb7c099893,elt 0xe5a85620f4e71aa9]
private theorem aP:combine 1 (elt 0xcd18be8a02543074) (elt 0xb3e0323788030e80) a7 a8=av ++ List.replicate 1 0:=by decide +kernel
private def a9:List BF64:=[elt 0x9b664bb0bc947f7b,elt 0x1f054cfc79db7706,elt 0x5562ab685f6d174b,elt 0x409649a5d46fd1e,elt 0xd3f016825bee4a7e,elt 0xe0f44ed4b507ef5b,elt 0x98a8ce59997f668c]
private theorem aQ:combine 0 (elt 0x9e56f03d536d3e8b) (elt 0xe5a85620f4e71aa9) av a8=a9 ++ List.replicate 1 0:=by decide +kernel
private def aw:List BF64:=[elt 0x10e8fff73b5768ef,elt 0x917f71b62e986534,elt 0x61adcb82ed05003f,elt 0xfdb3d95b3316ac1b,elt 0xed11612767f239e2,elt 0xca4cdde13a02d309,elt 0x87dadc3af38fc7c2]
private theorem aR:combine 1 (elt 0x9c87bf926309edd1) (elt 0x9e56f03d536d3e8b) a8 a9=aw ++ List.replicate 1 0:=by decide +kernel
private def ab:List BF64:=[elt 0x85e741c800b1df31,elt 0x5b0a1756731ff71f,elt 0xa18317f70dfa910c,elt 0xfec1f1e8938e3799,elt 0xeda9a5aaaffd5771,elt 0xf9a46dae62e903d9]
private theorem aS:combine 0 (elt 0x98a8ce59997f668c) (elt 0x87dadc3af38fc7c2) aw a9=ab ++ List.replicate 1 0:=by decide +kernel
private def aA:List BF64:=[elt 0x27bc0e840e047a2f,elt 0x86f615931dae3d56,elt 0xad308e006630581d,elt 0x25093e41294ea87e,elt 0x3b560b8ade18b8d1,elt 0x362176498501fa7b]
private theorem aT:combine 1 (elt 0x15d9f9f0db68fa1c) (elt 0x98a8ce59997f668c) a9 ab=aA ++ List.replicate 1 0:=by decide +kernel
private def ai:List BF64:=[elt 0x7e68465c0b205c08,elt 0x6958ea75d7584ec,elt 0xab294b0538a2614d,elt 0x41c7783f321589f0,elt 0x282aa78feb434ce7]
private theorem aU:combine 0 (elt 0xf9a46dae62e903d9) (elt 0x362176498501fa7b) aA ab=ai ++ List.replicate 1 0:=by decide +kernel
private def aB:List BF64:=[elt 0xcd0b11cb8a1614e7,elt 0xa541d6b47336a493,elt 0x4e85b55eceb575a0,elt 0xb4d5a4e1fdf376f0,elt 0x2a2cf60e7b5694d8]
private theorem aV:combine 1 (elt 0x3e857aafbd919312) (elt 0xf9a46dae62e903d9) ab ai=aB ++ List.replicate 1 0:=by decide +kernel
private def aj:List BF64:=[elt 0xfbe0ae331e0d3c61,elt 0xeedb39e57ad110cb,elt 0x3985b79cea2a3ea2,elt 0x1d2272596e29373a]
private theorem aW:combine 0 (elt 0x282aa78feb434ce7) (elt 0x2a2cf60e7b5694d8) aB ai=aj ++ List.replicate 1 0:=by decide +kernel
private def aC:List BF64:=[elt 0xd98f01ac4d1aa605,elt 0xb416676dda81cec6,elt 0x3307f93bd87043b9,elt 0x39b6c4450b16907c]
private theorem aX:combine 1 (elt 0x83f682cc278a89f) (elt 0x282aa78feb434ce7) ai aj=aC ++ List.replicate 1 0:=by decide +kernel
private def ak:List BF64:=[elt 0x6ca355a978bc3d64,elt 0xdb465320927a2f29,elt 0xf746bc4860e11c3]
private theorem aY:combine 0 (elt 0x1d2272596e29373a) (elt 0x39b6c4450b16907c) aC aj=ak ++ List.replicate 1 0:=by decide +kernel
private def aD:List BF64:=[elt 0x94ed56a9239ae054,elt 0x12c602da212721ce,elt 0xc30318935a85bab3]
private theorem aZ:combine 1 (elt 0x4712c6e5dbb121b5) (elt 0x1d2272596e29373a) aj ak=aD ++ List.replicate 1 0:=by decide +kernel
private def al:List BF64:=[elt 0x43509d8484d91d13,elt 0x31e93c0b84de6bf4]
private theorem a_:combine 0 (elt 0xf746bc4860e11c3) (elt 0xc30318935a85bab3) aD ak=al ++ List.replicate 1 0:=by decide +kernel
private def aF:List BF64:=[elt 0x2e0aabf11c7e4c66,elt 0xa70ecb170a909817]
private theorem b7:combine 1 (elt 0x370c4b8f643553a7) (elt 0xf746bc4860e11c3) ak al=aF ++ List.replicate 1 0:=by decide +kernel
private def aG:List BF64:=[elt 0x24760ad4d083996d]
private theorem b9:combine 0 (elt 0x31e93c0b84de6bf4) (elt 0xa70ecb170a909817) aF al=aG ++ List.replicate 1 0:=by decide +kernel
theorem klk {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (bJ:leval ι kl9 x=0) (bj:leval ι kl5 x=0):x=0:=by
 have bI:=lcombine ι 2 1 (elt 1) (elt 92055202510182831) ao aK bJ bj
 have bE:=lcombine ι 1 1 (elt 1) (elt 0xac41d96a4b136667) ap aL bI bj
 have bq:=lcombine ι 0 1 (elt 1) (elt 0xf6df185bdc98f35) a7 aM bE bj
 have bD:=lcombine ι 1 1 (elt 0xf7301c057738369d) (elt 1) aq aN bj bq
 have bo:=lcombine ι 0 1 (elt 0xb3e0323788030e80) (elt 0x6bc8ace607d0dbd0) a8 aO bD bq
 have bF:=lcombine ι 1 1 (elt 0xcd18be8a02543074) (elt 0xb3e0323788030e80) av aP bq bo
 have bl:=lcombine ι 0 1 (elt 0x9e56f03d536d3e8b) (elt 0xe5a85620f4e71aa9) a9 aQ bF bo
 have bG:=lcombine ι 1 1 (elt 0x9c87bf926309edd1) (elt 0x9e56f03d536d3e8b) aw aR bo bl
 have bm:=lcombine ι 0 1 (elt 0x98a8ce59997f668c) (elt 0x87dadc3af38fc7c2) ab aS bG bl
 have bH:=lcombine ι 1 1 (elt 0x15d9f9f0db68fa1c) (elt 0x98a8ce59997f668c) aA aT bl bm
 have be:=lcombine ι 0 1 (elt 0xf9a46dae62e903d9) (elt 0x362176498501fa7b) ai aU bH bm
 have bB:=lcombine ι 1 1 (elt 0x3e857aafbd919312) (elt 0xf9a46dae62e903d9) aB aV bm be
 have ba:=lcombine ι 0 1 (elt 0x282aa78feb434ce7) (elt 0x2a2cf60e7b5694d8) aj aW bB be
 have bx:=lcombine ι 1 1 (elt 0x83f682cc278a89f) (elt 0x282aa78feb434ce7) aC aX be ba
 have bf:=lcombine ι 0 1 (elt 0x1d2272596e29373a) (elt 0x39b6c4450b16907c) ak aY bx ba
 have bC:=lcombine ι 1 1 (elt 0x4712c6e5dbb121b5) (elt 0x1d2272596e29373a) aD aZ ba bf
 have bu:=lcombine ι 0 1 (elt 0xf746bc4860e11c3) (elt 0xc30318935a85bab3) al a_ bC bf
 have bA:=lcombine ι 1 1 (elt 0x370c4b8f643553a7) (elt 0xf746bc4860e11c3) aF b7 bf bu
 have bt:=lcombine ι 0 1 (elt 0x31e93c0b84de6bf4) (elt 0xa70ecb170a909817) aG b9 bA bu
 have nz:ι (elt 0x24760ad4d083996d)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0x24760ad4d083996d)*x+0=0 at bt
 exact (mul_eq_zero.mp (by simpa using bt:ι (elt 0x24760ad4d083996d)*x=0)).resolve_left nz
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
theorem klb {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (i:I) :
  let A:=((D.gj 2).map ι).rootMultiplicity (ufu i)
  let f:=(D.ResY.map ι).rootMultiplicity (ufu i)
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (ufu i)
  (A+11+u1M D i<=f+(if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0))/\
  (D.k i=1->f=A+4-> ∀ m,2*A+10+m=5*w+8->kAs A m):=by
 dsimp only
 have be:∀ p:K[X],p≠0->p.map ι≠0:=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨bj,ba,h1,hform⟩:=hu
 have bf:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[bf]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
  u8D (D.upQ i 2).1
 have bl:=kzg S mid (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have bq:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have bu:=u2U D mid i
  have bB:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[← map_pow];ring
  rw[bB] at bu
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) bu
  rw[bf]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have bA:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0:=
  be _ (uoi S mid (D.y i)).2.2.2.1
 have bo:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff bA).mpr bq
 have hcap:=cap i
 let exc (i:I):=D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 have bt:D.k i=0\/D.k i=1\/D.k i=2\/D.k i=3:=by omega
 rcases bt with hk|hk|hk|hk
 ·simp[u1M,hk]
  have ha:=kzu _ _ _ ba
  rw[hk] at bl
  omega
 ·simp[u1M,hk]
  rw[hk] at bl bo
  have ha:=kzv _ _ _ (by omega) ba bj h1
  refine ⟨by omega,?_⟩
  intro hf m hm
  exact kAE _ _ _ _ _ bj ba h1 hform (by omega) (by omega) hf (by simpa using hm)
 ·simp[u1M,hk]
  rw[hk] at bl bo
  by_cases he:exc i
  ·rw[ite_eq_left he.2]
   have bx:((D.gj 2).map ι).IsRoot (ufu i):=by
    rw[IsRoot,bf,eval_map_apply,kzq D mid i he.2,map_zero]
   have bm:1<=((D.gj 2).map ι).rootMultiplicity (ufu i):=
    (rootMultiplicity_pos (be _ D.ucc)).mpr bx
   have ha:=kzx _ _ _ bm (by omega) ba bj
   omega
  ·rw[ite_eq_right (show D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 from fun z => he ⟨hk,z⟩)]
   have ha:=kzw _ _ _ (by omega) ba bj
   omega
 ·simp[u1M,hk]
  rw[hk] at bl bo
  have bx:((D.gj 2).map ι).IsRoot (ufu i):=by
   rw[IsRoot,bf,eval_map_apply,kzs D mid i hk,map_zero]
  have bm:1<=((D.gj 2).map ι).rootMultiplicity (ufu i):=
   (rootMultiplicity_pos (be _ D.ucc)).mpr bx
  have ha:=kzy _ _ _ bm (by omega) ba bj
  omega
end
section
theorem u5y {x:L} (away:∀ i,ufu i≠x) (D:ubN) (k:ℕ) :
  x ∉ ufV D k:=by
 intro hx
 obtain ⟨i,_,e⟩:=Finset.mem_map.mp hx
 exact away i e
theorem uxS (D:ubN) (k:ℕ) (i:I) :
  (uhp (ufV D k)).rootMultiplicity (ufu i)=if D.k i=k then 1 else 0:=by
 simp only[uqa,utL]
noncomputable abbrev uof (D:ubN):=(D.gj 2).map ι*(Ndom.map ι)^11
noncomputable abbrev uog (D:ubN):=(D.ResY.map ι) *
 (uhp (ufV D 0))^12*(uhp (ufV D 1))^7
theorem kl2 (D:ubN):(D.gj 2).map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.ucc
theorem kkZ:Ndom.map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr kzd
theorem kl7 (D:ubN):D.ResY.map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero
theorem zzv (D:ubN):uof D≠0:=
 mul_ne_zero (kl2 D) (pow_ne_zero _ kkZ)
theorem zzw (D:ubN):uog D≠0:=
 mul_ne_zero (mul_ne_zero (kl7 D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _))
theorem zzx (D:ubN) (x:L) :
  (uof D).rootMultiplicity x=((D.gj 2).map ι).rootMultiplicity x +
   11*(Ndom.map ι).rootMultiplicity x:=by
 unfold uof
 rw[rootMultiplicity_mul (zzv D),uiK _ kkZ]
theorem zzy (D:ubN) (x:L) :
  (uog D).rootMultiplicity x=(D.ResY.map ι).rootMultiplicity x +
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0):=by
 unfold uog
 rw[rootMultiplicity_mul (zzw D),rootMultiplicity_mul (mul_ne_zero (kl7 D)
  (pow_ne_zero _ (ulM _))),uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa]
 split_ifs<;>omega
theorem kli {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  : ∃ H:L[X],H≠0/\uog D=uof D*H:=by
 have dv:uof D∣uog D:=by
  apply kAx (zzv D) (zzw D)
  intro x
  rw[zzx,zzy]
  by_cases h:∃ i,ufu i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[show (Ndom.map ι).rootMultiplicity (ufu i)=1 from uup i,
    mul_one]
   simp only[utL]
   have h:=(klb S mid cap R T normal i).1
   omega
  ·push Not at h
   rw[u5P x h,ite_eq_right (u5y h D 0),
    ite_eq_right (u5y h D 1),mul_zero,add_zero,add_zero,add_zero]
   exact (kAB S mid R T normal x h).1
 obtain ⟨H,eq⟩:=dv
 exact ⟨H,fun hn => zzw D (by rw[eq,hn,mul_zero]),eq⟩
theorem u5z (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) :
  H.natDegree+2097176<=8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 have hh:=congrArg natDegree eq
 unfold uog uof at hh
 rw[natDegree_mul (mul_ne_zero (kl7 D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _)),
  natDegree_mul (kl7 D) (pow_ne_zero _ (ulM _)),
  natDegree_mul (zzv D) hn,natDegree_mul (kl2 D) (pow_ne_zero _ kkZ),
  natDegree_pow,natDegree_pow,natDegree_pow,kAo,urI,urI,u3S,utz,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective ι.injective] at hh
 have ba:=D.uAGZ
 have be:=D.hWF_lo
 change 5*1048575<=D.W_F+1 at be
 change D.ResY.natDegree<=8*D.W_F-20*1048575+4+(D.gj 2).natDegree at ba
 omega
theorem klg (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) (x:L) :
  (D.ResY.map ι).rootMultiplicity x +
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0) =
  ((D.gj 2).map ι).rootMultiplicity x+11*(Ndom.map ι).rootMultiplicity x +
   H.rootMultiplicity x:=by
 rw[←zzy,←zzx,eq,rootMultiplicity_mul (mul_ne_zero (zzv D) hn)]
theorem klc (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) (i:I) :
  (D.ResY.map ι).rootMultiplicity (ufu i) +
   (if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0) =
  ((D.gj 2).map ι).rootMultiplicity (ufu i)+11+H.rootMultiplicity (ufu i):=by
 have h:=klg D hn eq (ufu i)
 simpa only [utL,show (Ndom.map ι).rootMultiplicity (ufu i)=1 from
   uup i,mul_one] using h
noncomputable abbrev kl4 (D:ubN) (H:L[X]):=
 (Ndom.map ι*(H*uhp (ufV D 1))).derivative
noncomputable abbrev kl8 (D:ubN):=
 (D.gj 2*D.gj 0).derivative.map ι
theorem uzj {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) {H:L[X]} (fac:uog D=uof D*H) :
  (kl4 D H≠0)/\(∀ x:L,
   2*((D.gj 2).map ι).rootMultiplicity x+10*(Ndom.map ι).rootMultiplicity x +
   (kl4 D H).rootMultiplicity x =
   5*(kl8 D).rootMultiplicity x+(if x∈ufV D 0 then 12 else 0) +
    (if x∈ufV D 1 then 8 else 0)):=by
 obtain ⟨_,hg,wn,_,_,fr⟩:=uoi S mid 0
 let V:=(D.gj 2*(D.A0sh 0 0).comp (X^2) +
  (D.gj 0+D.gj 2*C ((0:K)^4))*(D.A0sh 0 2).comp (X^2))
 have g:((D.gj 2).map ι*(D.gj 0+D.gj 2*C ((0:K)^4)).map ι).derivative=kl8 D:=by
  rw[←Polynomial.map_mul,derivative_map,hg]
 have fr':D.ResY.map ι =
   (D.gj 2).map ι*(V.map ι)^4+(D.gj 0+D.gj 2*C ((0:K)^4)).map ι*(kl8 D)^4:=by
  rw[fr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow]
 have w:kl8 D≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr wn
 have eq:=u9K _ _ (Ndom.map ι) _ _ _ (uhp (ufV D 0))
  (uhp (ufV D 1)) H fr' g fac
 have n:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 w)
  (pow_ne_zero 12 (ulM (ufV D 0)))) (pow_ne_zero 8 (ulM (ufV D 1)))
 have jn:kl4 D H≠0:=by
  intro z
  apply n
  unfold kl4 at z
  rw[←eq,z,mul_zero]
 refine ⟨jn,?_⟩
 intro x
 have he:=congrArg (fun p:L[X] => p.rootMultiplicity x) eq
 have am:=mul_ne_zero (pow_ne_zero 2 (kl2 D)) (pow_ne_zero 10 kkZ)
 rw[rootMultiplicity_mul (mul_ne_zero am jn),rootMultiplicity_mul am,
  uiK _ (kl2 D),uiK _ kkZ,
  rootMultiplicity_mul n,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 w) (pow_ne_zero 12 (ulM _))),
  uiK _ w,uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa] at he
 unfold kl4
 split_ifs at he ⊢<;>omega
end
section
theorem kla (D:ubN):((D.gj 2).map ι).natDegree<=D.W_F-5242874:=by
 rw[natDegree_map_eq_of_injective ι.injective]
 have h:=D.uh3 2
 have ba:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
 rw[ba] at h
 have hsub:D.W_F+1-5242875=D.W_F-5242874:=Nat.succ_sub_succ D.W_F 5242874
 exact hsub ▸ h
theorem klj {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (x:L) (hx:x∈ufV D 1) (he:H.rootMultiplicity x=0) :
  kAs (((D.gj 2).map ι).rootMultiplicity x) ((kl4 D H).rootMultiplicity x):=by
 obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
 have hk:=(Finset.mem_filter.mp hi).2
 have r:=klc D hn eq i
 have g:=(uzj S mid eq).2 (ufu i)
 have hm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 simp only[utL,hk,one_ne_zero,↓reduceIte,hm,mul_one,add_zero] at r g
 exact (klb S mid cap R T normal i).2 hk (by omega) _ g
theorem kll {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (x:L) (hx:x ∉ ufV D 1) (he:H.rootMultiplicity x=0) :
  kAt (((D.gj 2).map ι).rootMultiplicity x) ((kl4 D H).rootMultiplicity x):=by
 by_cases hit:∃ i,ufu i=x
 ·obtain ⟨i,rfl⟩:=hit
  have hm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
  have hb:=mul_ne_zero hn (ulM (ufV D 1))
  have n:=mul_ne_zero kkZ hb
  have h1:=kzo _ (ufu i) n
   (by rw[rootMultiplicity_mul n,rootMultiplicity_mul hb,uqa,ite_eq_right hx,hm,he])
  exact Or.inl (h1.le.trans (Nat.zero_le _))
 ·push Not at hit
  have n0:=u5y hit D 0
  have g:=(uzj S mid eq).2 x
  have r:=klg D hn eq x
  simp only[u5P x hit,n0,hx,he,↓reduceIte,mul_zero,add_zero] at g r
  exact (kAB S mid R T normal x hit).2 r.symm _ g
end
end ProximityPrize.SubmissionBinaryLower.umy
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
section
open Polynomial ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
section
open ubQ (uj9 ujo)
open umy
end
section
open umy ubQ
end
end
end
section
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2]
section
omit [CharP F 2] in
theorem zzz {p:F[X]} (k:ℕ) (hk:0< k)
  (dv:p∣hasseDeriv k p):hasseDeriv k p=0:=by
 by_contra ne
 have sm:=Polynomial.natDegree_hasseDeriv_le p k
 have ge:=natDegree_le_of_dvd dv ne
 exact ne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
omit [CharP F 2] in
theorem mult_pow (p:F[X]) (pn:p≠0) (x:F) (k:ℕ) :
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero => simp
 | succ k ih =>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
omit [CharP F 2] in
theorem zzA [IsAlgClosed F] {p:F[X]} (pd:p.natDegree≠0) :
  ∃ x:F,p.IsRoot x:=by
 apply IsAlgClosed.exists_root
 intro eq
 apply pd
 simp[natDegree,eq]
end
section
private def A (i:ℕ):=YKN high5 (i+7)
private def B (i:ℕ):=(YKN low5 i)^(2^7)
private def D (i:ℕ):=(YKN high5 i)^(2^7)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
abbrev Split (S:Source F) (η:BF64 →+* F) (p:F[X]):=
 Frame S 128 16384 (linear η high5) (linear η low5) p
end
section
omit [CharP F 2] in
theorem extract [IsAlgClosed F] (p:F[X]) (k:ℕ) (kp:0< k)
  (pn:p≠0) (h:∀ x:F,k∣p.rootMultiplicity x):∃ q:F[X],p=q^k:=by
 by_cases pd:p.natDegree=0
 ·obtain ⟨z,hz⟩:=natDegree_eq_zero.mp pd
  obtain ⟨v,hv⟩:=IsAlgClosed.exists_pow_nat_eq z kp
  exact ⟨C v,by rw[←map_pow,hv,hz]⟩
 obtain ⟨x,hx⟩:=zzA pd
 have pos:=(rootMultiplicity_pos pn).mpr hx
 have le:k<=p.rootMultiplicity x:=Nat.le_of_dvd pos (h x)
 obtain ⟨r,hr⟩:=(le_rootMultiplicity_iff pn).mp le
 have rn:r≠0:=by intro z;apply pn;rw[hr,z,mul_zero]
 have xn:(Polynomial.X-C x)≠0:=X_sub_C_ne_zero _
 have red:r.natDegree< p.natDegree:=by
  rw[hr,natDegree_mul (pow_ne_zero _ xn) rn,natDegree_pow,natDegree_X_sub_C]
  omega
 have rh (y:F):k∣r.rootMultiplicity y:=by
  have hh:=h y
  rw[hr,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ xn) rn),mult_pow _ xn] at hh
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hh
 obtain ⟨s,hs⟩:=extract r k kp rn rh
 exact ⟨(Polynomial.X-C x)*s,by rw[mul_pow,←hs,hr]⟩
termination_by p.natDegree
omit [CharP F 2] in
theorem zzB (a b:F[X]) (an:a≠0) :
  ∃ (g u v:F[X]),g≠0/\u≠0/\IsCoprime u v/\a=g*u/\b=g*v:=by
 let g:=gcd b a
 let u:=a/g
 let v:=b/g
 have ng:g≠0:=ne_zero_of_dvd_ne_zero an (gcd_dvd_right _ _)
 have ea:a=g*u:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right b a)).symm
 have eb:b=g*v:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left b a)).symm
 have gn:=(mul_ne_zero_iff.mp (show g*u≠0 by rwa [←ea]))
 exact ⟨g,u,v,gn.1,gn.2,(isCoprime_div_gcd_div_gcd an).symm,ea,eb⟩
def PowerPair (a b:F[X]):Prop:=
 ∃ (g d w:F[X]),g≠0/\d≠0/\IsCoprime d w/\a=g*d^128/\b=g*w^128
omit [CharP F 2] in
theorem PowerPair.orders {a b:F[X]} (h:PowerPair a b) (bn:b≠0) (x:F) :
  a.rootMultiplicity x % 128=b.rootMultiplicity x % 128:=by
 obtain ⟨g,d,w,gn,dn,_,ha,hb⟩:=h
 have wn:w≠0:=by intro z;apply bn;rw[hb,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
 rw[ha,hb,rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ dn)),
  rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ wn)),mult_pow _ dn,mult_pow _ wn]
 omega
end
section
theorem zzC [IsAlgClosed F] (u v:F[X]) (un:u≠0) (vn:v≠0)
  (cop:IsCoprime u v) (eq:v*u.derivative+u*v.derivative=0) :
  ∃ r s:F[X],u=r^2/\v=s^2:=by
 have up:u.derivative=0:=by
  rw[←hasseDeriv_one]
  apply zzz _ (by decide)
  apply cop.dvd_of_dvd_mul_left
  refine ⟨-v.derivative,?_⟩
  rw[hasseDeriv_one]
  linear_combination eq
 have vp:v.derivative=0:=by
  rw[up,mul_zero,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left un
 have sq (p:F[X]) (pn:p≠0) (dp:p.derivative=0):∃ q,p=q^2:=by
  apply extract p _ (by decide) pn
  intro x
  refine uAV1 x p 1 pn (by simp) 1 ?_
  intro i hi
  have iz:i=0:=by omega
  rw[iz,pow_zero,hasseD,hasseDeriv_one,dp,derivative_one,mul_zero,mul_zero,add_zero]
 obtain ⟨r,hr⟩:=sq u un up
 obtain ⟨s,hs⟩:=sq v vn vp
 exact ⟨r,s,hr,hs⟩
theorem pair_frob [IsAlgClosed F] (J D:F[X]) (jn:J≠0) (dn:D≠0)
  (k:ℕ) (hz:∀ i,i<k->hasseD (2^i) J D=0) :
  ∃ g u v:F[X],g≠0/\u≠0/\v≠0/\IsCoprime u v/\
    J=g*u^(2^k)/\D=g*v^(2^k):=by
 induction k with
 | zero =>
  obtain ⟨g,u,v,gn,un,cop,hj,hd⟩:=zzB J D jn
  have vn:v≠0:=by intro n;apply dn;rw[hd,n,mul_zero]
  exact ⟨g,u,v,gn,un,vn,cop,by simpa using hj,by simpa using hd⟩
 | succ k ih =>
  obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩:=ih (fun i hi => hz i (by omega))
  have top:=hz k (by omega)
  rw[hasseD,hj,hd,mul_comm g (u^_),mul_comm g (v^_),u2a u g k _ le_rfl,
   u2a v g k _ le_rfl,ite_eq_left rfl,ite_eq_left rfl] at top
  have root:(v*u.derivative+u*v.derivative)^(2^k)=0:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 gn)
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   linear_combination top -
    u^(2^k)*v^(2^k)*g*(hasseDeriv (2^k) g)*CharTwo.two_eq_zero (R:=F[X])
  have eq:=eq_zero_of_pow_eq_zero root
  obtain ⟨r,s,hr,hs⟩:=zzC u v un vn cop eq
  have rn:r≠0:=by intro z;apply un;rw[hr,z,_root_.sq,zero_mul]
  have sn:s≠0:=by intro z;apply vn;rw[hs,z,_root_.sq,zero_mul]
  rw[hr,hs] at cop
  refine ⟨g,r,s,gn,rn,sn,(IsCoprime.pow_iff (by decide) (by decide)).mp cop,?_,?_⟩
  ·rw[hj,hr,←pow_mul,pow_succ']
  ·rw[hd,hs,←pow_mul,pow_succ']
end
section
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
structure Link (S:Source F) (a b c Zp W:F[X]):Prop where
 an:a≠0
 bn:b≠0
 cn:c≠0
 zn:Zp≠0
 wn:W≠0
 da:a.natDegree<=900
 db:b.natDegree<=900
 dc:c.natDegree<=900
 az:Zp=a*S.U+b*S.e^(2^7)
 bw:W*S.e^(2^7)=a*S.J+c*S.e
 eqZ:Zp*S.J= -(c*S.e*S.U)
 eqW:W*S.U= -(b*S.J)
 eqP:Zp*W=b*c*S.e
 large:15104<=S.U.natDegree
variable {a b c Zp W:F[X]}
end
section
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
end
section
variable {F:Type} [Field F] [CharP F 2]
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def kl3 (S:Source F) (R:Finset F):Prop:=
 ∀ x∈R,S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0
omit [CharP F 2] in
theorem vanish_on (r:F[X]) (R:Finset F)
  (small:r.natDegree<R.card) (z: ∀ x∈R,r.eval x=0):r=0:=by
 by_contra rn
 have sub:R ⊆ r.roots.toFinset:=by
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots rn).mpr (z x hx))
 have cut:=(Finset.card_le_card sub).trans
  ((Multiset.toFinset_card_le _).trans (card_roots' r))
 omega
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
omit [CharP F 2] in
theorem zzD (S:Source F) (c k M:ℕ)
  (pj:Packed S 1 0 c S.J) (pe:Packed S 1 0 c S.e)
  (pu:Packed S 0 S.ℓ 0 S.U) (pv:Packed S 0 S.ℓ 0 (S.e^S.ℓ))
  (de:S.e.natDegree<=S.J.natDegree) (dv:(S.e^S.ℓ).natDegree<=S.U.natDegree)
  (ind: ∀ (w:Bool × Bool × Fin (k+1)->F),w≠0 →
    (∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0)
  (low:3<=S.ℓ) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 let P:=square S.J S.e S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+k) (P z):=by
  have a:Packed S 1 0 c (pick S.J S.e z.1):=by unfold pick;split;exact pj;exact pe
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show c+0+z.2.2.val<=c+k by omega)
 have top (z):(P z).natDegree<=S.J.natDegree+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact de)
    (by unfold pick;split;exact le_rfl;exact dv)
  ·rw[natDegree_X_pow];omega
 have count':(c+k+1)*3<Fintype.card (Bool × Bool × Fin (k+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨p,hp,dp,cut⟩:=YKU S P 1 S.ℓ (c+k) 3 _ pk top
  ind low count'
 exact ⟨3,by decide,p,hp,dp.trans_lt high,cut⟩
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
theorem cut_card {M:ℕ} (a:Cut S M) {R:Finset F} (rt:kl3 S R):R.card<=M:=by
 obtain ⟨r,rp,q,qn,qd,eq⟩:=a
 have cut (x:F) (hx:x∈R):r<=q.rootMultiplicity x:=by
  obtain ⟨j,u,e⟩:=rt x hx
  apply (le_rootMultiplicity_iff qn).mpr
  have d:=Universal.mul S r q eq (RingHom.id F) x
   (by simpa using j) (by simpa using u) (by simpa using e)
  simpa using d
 have a:=(Finset.sum_le_sum cut).trans (uj9 q R)
 rw[Finset.sum_const,smul_eq_mul] at a
 exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a.trans_lt qd))
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
