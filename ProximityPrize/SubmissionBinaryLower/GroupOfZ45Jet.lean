import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.Z43Native
set_option linter.all false
set_option Elab.async false
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low5:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9]
theorem degreeCheck67low5 : low5.length ≤ 6+1∧atIndex low5 6 ≠ 0:=by decide +kernel
def high5:List BF64:=[elt 0xc82075be007ffdae,elt 0x415ef51567df0905,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1,elt 0xe8a5f06766cde030,elt 0xd887bba4c1f98b35,elt 0x8d7639a4ad3a94a8,elt 0xa0afa16bdc1f4f20,elt 0x99cb903d54cae202,elt 0x8f25b1eccb9238e,elt 0x42f5ae8b514a0712,1]
theorem degreeCheck67high5 : high5.length ≤ 14+1∧atIndex high5 14 ≠ 0:=by decide +kernel
private theorem row_eq5:row21=plus low5 (shift 7 high5):=by decide +kernel
theorem split5:Ndom=linear emb low5+(linear emb high5)^(2^7):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq5,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
private theorem row_eq6:row21=plus low6 (shift 8 high6):=by decide +kernel
theorem split6:Ndom=linear emb low6+(linear emb high6)^(2^8):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq6,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
def low10:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b,elt 92055202510182831]
def high10:List BF64:=[elt 0x267f6aa6ce996f7a,elt 0x6f75f36a7873e231,elt 0x16941a265c10468b,elt 0x6061cb072f7aa142,elt 0x8957049b12f4a7be,elt 0xeaf4a4d5bc58ac8a,elt 0x7f7730a41d864a39,elt 0xe1026c0546bf7e3e,elt 0xfa80863af55b38b0,1]
private theorem row_eq10:row21=plus low10 (shift 12 high10):=by decide +kernel
theorem split10:Ndom=linear emb low10+(linear emb high10)^(2^12):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq10,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def gcd10_0:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0xa0a089326d982acb,elt 0x1d41666faac3b9a7,elt 0x9ebc9db0b6ff5c02,elt 0xd3fe82ec20d48c0b,elt 0x758825d9b55bb2c6,elt 0xa76aced7c6890f21,elt 0x762e9450c2a76566,elt 0x4e363e46821d98e5,elt 0xac41d96a4b136667]
private theorem certgcd10_0:combine 2 (elt 1) (elt 92055202510182831) low10 high10=gcd10_0 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_1:List BF64:=[elt 0xd1a5130963a5418d,elt 0x62e063853104df04,elt 0x2ce3c19d3420fa9f,elt 0x82e8efeb41baec2d,elt 0x3c06f207eb47d258,elt 0xbff6799b9619e161,elt 0x895acf046c602c56,elt 0x7a5d4a3b04230da2,elt 0xa5691cffca0264d0,elt 0xf6df185bdc98f35]
private theorem certgcd10_1:combine 1 (elt 1) (elt 12412441098559120999) gcd10_0 high10=gcd10_1 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_2:List BF64:=[elt 0xa0b29102821fa657,elt 0xf0ed48bf12663be1,elt 0x34b334a395e11d40,elt 0xbb2c989092410107,elt 0x61ea7caf572cbf28,elt 0x7ddf47ddc3da138b,elt 0xf33983a61cb70683,elt 0xa452e147ae18ab5e,elt 0xb3e0323788030e80]
private theorem certgcd10_2:combine 0 (elt 1) (elt 1111810239747428149) gcd10_1 high10=gcd10_2 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_3:List BF64:=[elt 0xced1e3bad438a50a,elt 0xbf794ab4978d5ef4,elt 0x449f9c50ae771fa8,elt 0x1bdc53c94cd46815,elt 0xbc27c1407cdd5806,elt 0xa33043948cc9c3c3,elt 0x9c9a1afceba748a0,elt 0x363e07a4d1e02572,elt 0x6bc8ace607d0dbd0]
private theorem certgcd10_3:combine 1 (elt 17811767336050898589) (elt 1) high10 gcd10_2=gcd10_3 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_4:List BF64:=[elt 0x93d87c0d763da938,elt 0xf2411ac73ea76cd7,elt 0xdbce27b9ce3c0a30,elt 0x99ccc26b4311812,elt 0x1b78f1b3f17bee62,elt 0x992cc8544bc31a49,elt 0x92720574d7cee20d,elt 0x9e56f03d536d3e8b]
private theorem certgcd10_4:combine 0 (elt 12961414941658779264) (elt 7766647661374004176) gcd10_3 gcd10_2=gcd10_4 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_5:List BF64:=[elt 0x89c041d221fff953,elt 0xfb0d99faa61dea23,elt 0x67954b6d0853926,elt 0xc703f0587efecc6b,elt 0x9543731ff800c60e,elt 0x3cd76296415e648b,elt 0x300e46fb7c099893,elt 0xe5a85620f4e71aa9]
private theorem certgcd10_5:combine 1 (elt 14778771677170118772) (elt 12961414941658779264) gcd10_2 gcd10_4=gcd10_5 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_6:List BF64:=[elt 0x9b664bb0bc947f7b,elt 0x1f054cfc79db7706,elt 0x5562ab685f6d174b,elt 0x409649a5d46fd1e,elt 0xd3f016825bee4a7e,elt 0xe0f44ed4b507ef5b,elt 0x98a8ce59997f668c]
private theorem certgcd10_6:combine 0 (elt 11409570852173069963) (elt 16548571530320616105) gcd10_5 gcd10_4=gcd10_6 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_7:List BF64:=[elt 0x10e8fff73b5768ef,elt 0x917f71b62e986534,elt 0x61adcb82ed05003f,elt 0xfdb3d95b3316ac1b,elt 0xed11612767f239e2,elt 0xca4cdde13a02d309,elt 0x87dadc3af38fc7c2]
private theorem certgcd10_7:combine 1 (elt 11279194427220422097) (elt 11409570852173069963) gcd10_4 gcd10_6=gcd10_7 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_8:List BF64:=[elt 0x85e741c800b1df31,elt 0x5b0a1756731ff71f,elt 0xa18317f70dfa910c,elt 0xfec1f1e8938e3799,elt 0xeda9a5aaaffd5771,elt 0xf9a46dae62e903d9]
private theorem certgcd10_8:combine 0 (elt 11000268974075111052) (elt 9789378885795694530) gcd10_7 gcd10_6=gcd10_8 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_9:List BF64:=[elt 0x27bc0e840e047a2f,elt 0x86f615931dae3d56,elt 0xad308e006630581d,elt 0x25093e41294ea87e,elt 0x3b560b8ade18b8d1,elt 0x362176498501fa7b]
private theorem certgcd10_9:combine 1 (elt 1574564357611256348) (elt 11000268974075111052) gcd10_6 gcd10_8=gcd10_9 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_10:List BF64:=[elt 0x7e68465c0b205c08,elt 0x6958ea75d7584ec,elt 0xab294b0538a2614d,elt 0x41c7783f321589f0,elt 0x282aa78feb434ce7]
private theorem certgcd10_10:combine 0 (elt 17988623407375778777) (elt 3900528810415749755) gcd10_9 gcd10_8=gcd10_10 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_11:List BF64:=[elt 0xcd0b11cb8a1614e7,elt 0xa541d6b47336a493,elt 0x4e85b55eceb575a0,elt 0xb4d5a4e1fdf376f0,elt 0x2a2cf60e7b5694d8]
private theorem certgcd10_11:combine 1 (elt 4505141897472348946) (elt 17988623407375778777) gcd10_8 gcd10_10=gcd10_11 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_12:List BF64:=[elt 0xfbe0ae331e0d3c61,elt 0xeedb39e57ad110cb,elt 0x3985b79cea2a3ea2,elt 0x1d2272596e29373a]
private theorem certgcd10_12:combine 0 (elt 2894309947108183271) (elt 3039074390627488984) gcd10_11 gcd10_10=gcd10_12 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_13:List BF64:=[elt 0xd98f01ac4d1aa605,elt 0xb416676dda81cec6,elt 0x3307f93bd87043b9,elt 0x39b6c4450b16907c]
private theorem certgcd10_13:combine 1 (elt 594308217286731935) (elt 2894309947108183271) gcd10_10 gcd10_12=gcd10_13 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_14:List BF64:=[elt 0x6ca355a978bc3d64,elt 0xdb465320927a2f29,elt 0xf746bc4860e11c3]
private theorem certgcd10_14:combine 0 (elt 2099366104733923130) (elt 4158727106741047420) gcd10_13 gcd10_12=gcd10_14 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_15:List BF64:=[elt 0x94ed56a9239ae054,elt 0x12c602da212721ce,elt 0xc30318935a85bab3]
private theorem certgcd10_15:combine 1 (elt 5121374416809304501) (elt 2099366104733923130) gcd10_12 gcd10_14=gcd10_15 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_16:List BF64:=[elt 0x43509d8484d91d13,elt 0x31e93c0b84de6bf4]
private theorem certgcd10_16:combine 0 (elt 1113633499674186179) (elt 14052102283484052147) gcd10_15 gcd10_14=gcd10_16 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_17:List BF64:=[elt 0x2e0aabf11c7e4c66,elt 0xa70ecb170a909817]
private theorem certgcd10_17:combine 1 (elt 3966628451040187303) (elt 1113633499674186179) gcd10_14 gcd10_16=gcd10_17 ++ List.replicate 1 0:=by decide +kernel
private def gcd10_18:List BF64:=[elt 0x24760ad4d083996d]
private theorem certgcd10_18:combine 0 (elt 3596471797603527668) (elt 12037782153829849111) gcd10_17 gcd10_16=gcd10_18 ++ List.replicate 1 0:=by decide +kernel
theorem inject10 {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow10:leval ι low10 x=0) (xhigh10:leval ι high10 x=0):x=0:=by
 have xgcd10_0:=lcombine ι 2 1 (elt 1) (elt 92055202510182831) gcd10_0 certgcd10_0 xlow10 xhigh10
 have xgcd10_1:=lcombine ι 1 1 (elt 1) (elt 12412441098559120999) gcd10_1 certgcd10_1 xgcd10_0 xhigh10
 have xgcd10_2:=lcombine ι 0 1 (elt 1) (elt 1111810239747428149) gcd10_2 certgcd10_2 xgcd10_1 xhigh10
 have xgcd10_3:=lcombine ι 1 1 (elt 17811767336050898589) (elt 1) gcd10_3 certgcd10_3 xhigh10 xgcd10_2
 have xgcd10_4:=lcombine ι 0 1 (elt 12961414941658779264) (elt 7766647661374004176) gcd10_4 certgcd10_4 xgcd10_3 xgcd10_2
 have xgcd10_5:=lcombine ι 1 1 (elt 14778771677170118772) (elt 12961414941658779264) gcd10_5 certgcd10_5 xgcd10_2 xgcd10_4
 have xgcd10_6:=lcombine ι 0 1 (elt 11409570852173069963) (elt 16548571530320616105) gcd10_6 certgcd10_6 xgcd10_5 xgcd10_4
 have xgcd10_7:=lcombine ι 1 1 (elt 11279194427220422097) (elt 11409570852173069963) gcd10_7 certgcd10_7 xgcd10_4 xgcd10_6
 have xgcd10_8:=lcombine ι 0 1 (elt 11000268974075111052) (elt 9789378885795694530) gcd10_8 certgcd10_8 xgcd10_7 xgcd10_6
 have xgcd10_9:=lcombine ι 1 1 (elt 1574564357611256348) (elt 11000268974075111052) gcd10_9 certgcd10_9 xgcd10_6 xgcd10_8
 have xgcd10_10:=lcombine ι 0 1 (elt 17988623407375778777) (elt 3900528810415749755) gcd10_10 certgcd10_10 xgcd10_9 xgcd10_8
 have xgcd10_11:=lcombine ι 1 1 (elt 4505141897472348946) (elt 17988623407375778777) gcd10_11 certgcd10_11 xgcd10_8 xgcd10_10
 have xgcd10_12:=lcombine ι 0 1 (elt 2894309947108183271) (elt 3039074390627488984) gcd10_12 certgcd10_12 xgcd10_11 xgcd10_10
 have xgcd10_13:=lcombine ι 1 1 (elt 594308217286731935) (elt 2894309947108183271) gcd10_13 certgcd10_13 xgcd10_10 xgcd10_12
 have xgcd10_14:=lcombine ι 0 1 (elt 2099366104733923130) (elt 4158727106741047420) gcd10_14 certgcd10_14 xgcd10_13 xgcd10_12
 have xgcd10_15:=lcombine ι 1 1 (elt 5121374416809304501) (elt 2099366104733923130) gcd10_15 certgcd10_15 xgcd10_12 xgcd10_14
 have xgcd10_16:=lcombine ι 0 1 (elt 1113633499674186179) (elt 14052102283484052147) gcd10_16 certgcd10_16 xgcd10_15 xgcd10_14
 have xgcd10_17:=lcombine ι 1 1 (elt 3966628451040187303) (elt 1113633499674186179) gcd10_17 certgcd10_17 xgcd10_14 xgcd10_16
 have xgcd10_18:=lcombine ι 0 1 (elt 3596471797603527668) (elt 12037782153829849111) gcd10_18 certgcd10_18 xgcd10_17 xgcd10_16
 have nz:ι (elt 2627299341764893037)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 2627299341764893037)*x+0=0 at xgcd10_18
 exact (mul_eq_zero.mp (by simpa using xgcd10_18:ι (elt 2627299341764893037)*x=0)).resolve_left nz
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
theorem z43_local {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (i:I) :
  let A:=((D.gj 2).map ι).rootMultiplicity (z43_node i)
  let f:=(D.ResY.map ι).rootMultiplicity (z43_node i)
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (z43_node i)
  (A+11+z43bonus D i≤f+(if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0))∧
  (D.k i=1 → f=A+4 → ∀ m,2*A+10+m=5*w+8 → z43clean A m):=by
 dsimp only
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0:=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=z43_normal S mid R T normal (D.y i) (z43_node i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (z43_node i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[hnode]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   pow_dvd_map_comp_X_sq (D.local_shifted_ords i 0).1
 have hB:(X-C (z43_node i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι:=
  pow_dvd_map_comp_X_sq (D.local_shifted_ords i 2).1
 have hord:=ord_ResY_lower_bound S mid (D.y i) (z43_node i) (2*D.k i) (2*(D.k i-2)) hL hB
 have hC_dvd:(X-C (z43_node i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have hrec:=native_receiver_power D mid i
  have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[← map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0:=
  hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (z43_node i):=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hcap:=cap i
 let exc (i:I):=D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 have hcases:D.k i=0∨D.k i=1∨D.k i=2∨D.k i=3:=by omega
 rcases hcases with hk | hk | hk | hk
 ·simp[z43bonus,hk]
  have ha:=arith_k0 _ _ _ hm_ge
  rw[hk] at hord
  omega
 ·simp[z43bonus,hk]
  rw[hk] at hord hCge
  have ha:=arith_k1 _ _ _ (by omega) hm_ge hmod h1
  refine ⟨by omega,?_⟩
  intro hf m hm
  exact z43_in_num _ _ _ _ _ hmod hm_ge h1 hform (by omega) (by omega) hf (by simpa using hm)
 ·simp[z43bonus,hk]
  rw[hk] at hord hCge
  by_cases he:exc i
  ·rw[ite_eq_left he.2]
   have hAz:((D.gj 2).map ι).IsRoot (z43_node i):=by
    rw[IsRoot,hnode,eval_map_apply,zero_middle_leading_eval_zero_of_exc D mid i he.2,map_zero]
   have hAge:1≤((D.gj 2).map ι).rootMultiplicity (z43_node i):=
    (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr hAz
   have ha:=arith_k2_exc _ _ _ hAge (by omega) hm_ge hmod
   omega
  ·rw[ite_eq_right (show D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 from fun z => he ⟨hk,z⟩)]
   have ha:=arith_k2 _ _ _ (by omega) hm_ge hmod
   omega
 ·simp[z43bonus,hk]
  rw[hk] at hord hCge
  have hAz:((D.gj 2).map ι).IsRoot (z43_node i):=by
   rw[IsRoot,hnode,eval_map_apply,zero_middle_leading_eval_zero_of_k3 D mid i hk,map_zero]
  have hAge:1≤((D.gj 2).map ι).rootMultiplicity (z43_node i):=
   (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr hAz
  have ha:=arith_k3 _ _ _ hAge (by omega) hm_ge hmod
  omega
end
section
theorem z43_away_not_mem {x:L} (away:∀ i,z43_node i≠x) (D:KerD45Data) (k:ℕ) :
  x ∉ z43_sites D k:=by
 intro hx
 obtain ⟨i,_,e⟩:=Finset.mem_map.mp hx
 exact away i e
theorem z43_order0 (D:KerD45Data) (k:ℕ) (i:I) :
  (z43_poly (z43_sites D k)).rootMultiplicity (z43_node i)=if D.k i=k then 1 else 0:=by
 simp only[z43_poly_ord,z43_site]
noncomputable abbrev z43_lhs (D:KerD45Data):=(D.gj 2).map ι*(Ndom.map ι)^11
noncomputable abbrev z43_rhs (D:KerD45Data):=(D.ResY.map ι) *
 (z43_poly (z43_sites D 0))^12*(z43_poly (z43_sites D 1))^7
theorem z43_an (D:KerD45Data):(D.gj 2).map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
theorem z43_mn:Ndom.map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr Ndom_ne_zero
theorem z43_fn (D:KerD45Data):D.ResY.map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero
theorem z43_ln (D:KerD45Data):z43_lhs D≠0:=
 mul_ne_zero (z43_an D) (pow_ne_zero _ z43_mn)
theorem z43_rn (D:KerD45Data):z43_rhs D≠0:=
 mul_ne_zero (mul_ne_zero (z43_fn D) (pow_ne_zero _ (z43_poly_n _))) (pow_ne_zero _ (z43_poly_n _))
theorem z43_left (D:KerD45Data) (x:L) :
  (z43_lhs D).rootMultiplicity x=((D.gj 2).map ι).rootMultiplicity x +
   11*(Ndom.map ι).rootMultiplicity x:=by
 unfold z43_lhs
 rw[rootMultiplicity_mul (z43_ln D),rootMultiplicity_pow_eq _ z43_mn]
theorem z43_right (D:KerD45Data) (x:L) :
  (z43_rhs D).rootMultiplicity x=(D.ResY.map ι).rootMultiplicity x +
   (if x∈z43_sites D 0 then 12 else 0)+(if x∈z43_sites D 1 then 7 else 0):=by
 unfold z43_rhs
 rw[rootMultiplicity_mul (z43_rn D),rootMultiplicity_mul (mul_ne_zero (z43_fn D)
  (pow_ne_zero _ (z43_poly_n _))),rootMultiplicity_pow_eq _ (z43_poly_n _),
  rootMultiplicity_pow_eq _ (z43_poly_n _),z43_poly_ord,z43_poly_ord]
 split_ifs<;>omega
theorem z43_construct {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  : ∃ H:L[X],H≠0∧z43_rhs D=z43_lhs D*H:=by
 have dv:z43_lhs D∣z43_rhs D:=by
  apply z43_dvd (z43_ln D) (z43_rn D)
  intro x
  rw[z43_left,z43_right]
  by_cases h:∃ i,z43_node i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[show (Ndom.map ι).rootMultiplicity (z43_node i)=1 from rootMultiplicity_Ndom_node i,
    mul_one]
   simp only[z43_site]
   have h:=(z43_local S mid cap R T normal i).1
   omega
  ·push Not at h
   rw[rootMultiplicity_Ndom_outside x h,ite_eq_right (z43_away_not_mem h D 0),
    ite_eq_right (z43_away_not_mem h D 1),mul_zero,add_zero,add_zero,add_zero]
   exact (z43_out S mid R T normal x h).1
 obtain ⟨H,eq⟩:=dv
 exact ⟨H,fun hn => z43_rn D (by rw[eq,hn,mul_zero]),eq⟩
theorem z43_factor_deg (D:KerD45Data) {H:L[X]} (hn:H≠0)
  (eq:z43_rhs D=z43_lhs D*H) :
  H.natDegree+2097176≤8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 have hh:=congrArg natDegree eq
 unfold z43_rhs z43_lhs at hh
 rw[natDegree_mul (mul_ne_zero (z43_fn D) (pow_ne_zero _ (z43_poly_n _))) (pow_ne_zero _ (z43_poly_n _)),
  natDegree_mul (z43_fn D) (pow_ne_zero _ (z43_poly_n _)),
  natDegree_mul (z43_ln D) hn,natDegree_mul (z43_an D) (pow_ne_zero _ z43_mn),
  natDegree_pow,natDegree_pow,natDegree_pow,z43_M,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective ι.injective] at hh
 have hRes:=D.natDegree_ResY_le_col1
 have hlo:=D.hWF_lo
 change 5*1048575≤D.W_F+1 at hlo
 change D.ResY.natDegree≤8*D.W_F-20*1048575+4+(D.gj 2).natDegree at hRes
 omega
theorem z43_eqord (D:KerD45Data) {H:L[X]} (hn:H≠0)
  (eq:z43_rhs D=z43_lhs D*H) (x:L) :
  (D.ResY.map ι).rootMultiplicity x +
   (if x∈z43_sites D 0 then 12 else 0)+(if x∈z43_sites D 1 then 7 else 0) =
  ((D.gj 2).map ι).rootMultiplicity x+11*(Ndom.map ι).rootMultiplicity x +
   H.rootMultiplicity x:=by
 rw[←z43_right,←z43_left,eq,rootMultiplicity_mul (mul_ne_zero (z43_ln D) hn)]
theorem z43_eqnode (D:KerD45Data) {H:L[X]} (hn:H≠0)
  (eq:z43_rhs D=z43_lhs D*H) (i:I) :
  (D.ResY.map ι).rootMultiplicity (z43_node i) +
   (if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0) =
  ((D.gj 2).map ι).rootMultiplicity (z43_node i)+11+H.rootMultiplicity (z43_node i):=by
 have h:=z43_eqord D hn eq (z43_node i)
 simpa only [z43_site,show (Ndom.map ι).rootMultiplicity (z43_node i)=1 from
   rootMultiplicity_Ndom_node i,mul_one] using h
noncomputable abbrev z43J (D:KerD45Data) (H:L[X]):=
 (Ndom.map ι*(H*z43_poly (z43_sites D 1))).derivative
noncomputable abbrev z43W (D:KerD45Data):=
 (D.gj 2*D.gj 0).derivative.map ι
theorem z43_gradient_native {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) {H:L[X]} (fac:z43_rhs D=z43_lhs D*H) :
  (z43J D H≠0)∧(∀ x:L,
   2*((D.gj 2).map ι).rootMultiplicity x+10*(Ndom.map ι).rootMultiplicity x +
   (z43J D H).rootMultiplicity x =
   5*(z43W D).rootMultiplicity x+(if x∈z43_sites D 0 then 12 else 0) +
    (if x∈z43_sites D 1 then 8 else 0)):=by
 obtain ⟨_,hg,wn,_,_,fr⟩:=zero_middle_resultant_identity S mid 0
 let V:=(D.gj 2*(D.A0sh 0 0).comp (X^2) +
  (D.gj 0+D.gj 2*C ((0:K)^4))*(D.A0sh 0 2).comp (X^2))
 have g:((D.gj 2).map ι*(D.gj 0+D.gj 2*C ((0:K)^4)).map ι).derivative=z43W D:=by
  rw[←Polynomial.map_mul,derivative_map,hg]
 have fr':D.ResY.map ι =
   (D.gj 2).map ι*(V.map ι)^4+(D.gj 0+D.gj 2*C ((0:K)^4)).map ι*(z43W D)^4:=by
  rw[fr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow]
 have w:z43W D≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr wn
 have eq:=z43_gradient _ _ (Ndom.map ι) _ _ _ (z43_poly (z43_sites D 0))
  (z43_poly (z43_sites D 1)) H fr' g fac
 have n:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 w)
  (pow_ne_zero 12 (z43_poly_n (z43_sites D 0)))) (pow_ne_zero 8 (z43_poly_n (z43_sites D 1)))
 have jn:z43J D H≠0:=by
  intro z
  apply n
  unfold z43J at z
  rw[←eq,z,mul_zero]
 refine ⟨jn,?_⟩
 intro x
 have he:=congrArg (fun p:L[X] => p.rootMultiplicity x) eq
 have am:=mul_ne_zero (pow_ne_zero 2 (z43_an D)) (pow_ne_zero 10 z43_mn)
 rw[rootMultiplicity_mul (mul_ne_zero am jn),rootMultiplicity_mul am,
  rootMultiplicity_pow_eq _ (z43_an D),rootMultiplicity_pow_eq _ z43_mn,
  rootMultiplicity_mul n,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 w) (pow_ne_zero 12 (z43_poly_n _))),
  rootMultiplicity_pow_eq _ w,rootMultiplicity_pow_eq _ (z43_poly_n _),
  rootMultiplicity_pow_eq _ (z43_poly_n _),z43_poly_ord,z43_poly_ord] at he
 unfold z43J
 split_ifs at he ⊢<;>omega
end
section
theorem z43_t (D:KerD45Data):((D.gj 2).map ι).natDegree≤D.W_F-5242874:=by
 rw[natDegree_map_eq_of_injective ι.injective]
 have h:=D.natDegree_gj_le 2
 have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
 rw[hw5] at h
 have hsub:D.W_F+1-5242875=D.W_F-5242874:=Nat.succ_sub_succ D.W_F 5242874
 exact hsub ▸ h
theorem z43_good {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (x:L) (hx:x∈z43_sites D 1) (he:H.rootMultiplicity x=0) :
  z43clean (((D.gj 2).map ι).rootMultiplicity x) ((z43J D H).rootMultiplicity x):=by
 obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
 have hk:=(Finset.mem_filter.mp hi).2
 have r:=z43_eqnode D hn eq i
 have g:=(z43_gradient_native S mid eq).2 (z43_node i)
 have hm:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 simp only[z43_site,hk,one_ne_zero,↓reduceIte,hm,mul_one,add_zero] at r g
 exact (z43_local S mid cap R T normal i).2 hk (by omega) _ g
theorem z43_rest {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (x:L) (hx:x ∉ z43_sites D 1) (he:H.rootMultiplicity x=0) :
  z43other (((D.gj 2).map ι).rootMultiplicity x) ((z43J D H).rootMultiplicity x):=by
 by_cases hit:∃ i,z43_node i=x
 ·obtain ⟨i,rfl⟩:=hit
  have hm:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
  have hb:=mul_ne_zero hn (z43_poly_n (z43_sites D 1))
  have n:=mul_ne_zero z43_mn hb
  have h1:=rootMultiplicity_derivative_eq_zero_of_one _ (z43_node i) n
   (by rw[rootMultiplicity_mul n,rootMultiplicity_mul hb,z43_poly_ord,ite_eq_right hx,hm,he])
  exact Or.inl (h1.le.trans (Nat.zero_le _))
 ·push Not at hit
  have n0:=z43_away_not_mem hit D 0
  have g:=(z43_gradient_native S mid eq).2 x
  have r:=z43_eqord D hn eq x
  simp only[rootMultiplicity_Ndom_outside x hit,n0,hx,he,↓reduceIte,mul_zero,add_zero] at g r
  exact (z43_out S mid R T normal x hit).2 r.symm _ g
end
end ProximityPrize.SubmissionBinaryLower.B6443Zero
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
section
open Polynomial B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
section
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6443Zero
end
section
open B6443Zero B6407NativePlace
end
end
end
section
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2]
section
omit [CharP F 2] in
theorem proper_factor {p:F[X]} (k:ℕ) (hk:0< k)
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
theorem root_of_large [IsAlgClosed F] {p:F[X]} (pd:p.natDegree≠0) :
  ∃ x:F,p.IsRoot x:=by
 apply IsAlgClosed.exists_root
 intro eq
 apply pd
 simp[natDegree,eq]
end
section
private def A (i:ℕ):=atIndex high5 (i+7)
private def D (i:ℕ):=(atIndex high5 i)^(2^7)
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
 obtain ⟨x,hx⟩:=root_of_large pd
 have pos:=(rootMultiplicity_pos pn).mpr hx
 have le:k≤ p.rootMultiplicity x:=Nat.le_of_dvd pos (h x)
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
theorem reduce_pair (a b:F[X]) (an:a≠0) :
  ∃ (g u v:F[X]),g≠0∧u≠0∧IsCoprime u v∧a=g*u∧b=g*v:=by
 let g:=gcd b a
 let u:=a/g
 let v:=b/g
 have ng:g≠0:=ne_zero_of_dvd_ne_zero an (gcd_dvd_right _ _)
 have ea:a=g*u:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right b a)).symm
 have eb:b=g*v:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left b a)).symm
 have gn:=(mul_ne_zero_iff.mp (show g*u≠0 by rwa [←ea]))
 exact ⟨g,u,v,gn.1,gn.2,(isCoprime_div_gcd_div_gcd an).symm,ea,eb⟩
def PowerPair (a b:F[X]):Prop:=
 ∃ (g d w:F[X]),g≠0∧d≠0∧IsCoprime d w∧a=g*d^128∧b=g*w^128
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
theorem pair_square [IsAlgClosed F] (u v:F[X]) (un:u≠0) (vn:v≠0)
  (cop:IsCoprime u v) (eq:v*u.derivative+u*v.derivative=0) :
  ∃ r s:F[X],u=r^2∧v=s^2:=by
 have up:u.derivative=0:=by
  rw[←hasseDeriv_one]
  apply proper_factor _ (by decide)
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
  refine order43_div x p 1 pn (by simp) 1 ?_
  intro i hi
  have iz:i=0:=by omega
  rw[iz,pow_zero,hasseD,hasseDeriv_one,dp,derivative_one,mul_zero,mul_zero,add_zero]
 obtain ⟨r,hr⟩:=sq u un up
 obtain ⟨s,hs⟩:=sq v vn vp
 exact ⟨r,s,hr,hs⟩
theorem pair_frob [IsAlgClosed F] (J D:F[X]) (jn:J≠0) (dn:D≠0)
  (k:ℕ) (hz:∀ i,i<k → hasseD (2^i) J D=0) :
  ∃ g u v:F[X],g≠0∧u≠0∧v≠0∧IsCoprime u v∧
    J=g*u^(2^k)∧D=g*v^(2^k):=by
 induction k with
 | zero =>
  obtain ⟨g,u,v,gn,un,cop,hj,hd⟩:=reduce_pair J D jn
  have vn:v≠0:=by intro n;apply dn;rw[hd,n,mul_zero]
  exact ⟨g,u,v,gn,un,vn,cop,by simpa using hj,by simpa using hd⟩
 | succ k ih =>
  obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩:=ih (fun i hi => hz i (by omega))
  have top:=hz k (by omega)
  rw[hasseD,hj,hd,mul_comm g (u^_),mul_comm g (v^_),order43_frob u g k _ le_rfl,
   order43_frob v g k _ le_rfl,ite_eq_left rfl,ite_eq_left rfl] at top
  have root:(v*u.derivative+u*v.derivative)^(2^k)=0:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 gn)
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   linear_combination top -
    u^(2^k)*v^(2^k)*g*(hasseDeriv (2^k) g)*CharTwo.two_eq_zero (R:=F[X])
  have eq:=eq_zero_of_pow_eq_zero root
  obtain ⟨r,s,hr,hs⟩:=pair_square u v un vn cop eq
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
 da:a.natDegree≤900
 db:b.natDegree≤900
 dc:c.natDegree≤900
 az:Zp=a*S.U+b*S.e^(2^7)
 bw:W*S.e^(2^7)=a*S.J+c*S.e
 eqZ:Zp*S.J= -(c*S.e*S.U)
 eqW:W*S.U= -(b*S.J)
 eqP:Zp*W=b*c*S.e
 large:15104≤ S.U.natDegree
variable {a b c Zp W:F[X]}
end
section
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
end
end
section
variable {F:Type} [Field F] [CharP F 2]
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
def Joint (S:Source F) (R:Finset F):Prop:=
 ∀ x∈R,S.J.eval x=0∧S.U.eval x=0∧S.e.eval x≠0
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
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
omit [CharP F 2] in
theorem new_square_cut (S:Source F) (c k M:ℕ)
  (pj:Packed S 1 0 c S.J) (pe:Packed S 1 0 c S.e)
  (pu:Packed S 0 S.ℓ 0 S.U) (pv:Packed S 0 S.ℓ 0 (S.e^S.ℓ))
  (de:S.e.natDegree≤S.J.natDegree) (dv:(S.e^S.ℓ).natDegree≤S.U.natDegree)
  (ind: ∀ (w:Bool × Bool × Fin (k+1)→F),w≠0 →
    (∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0)
  (low:3≤ S.ℓ) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 let P:=square S.J S.e S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+k) (P z):=by
  have a:Packed S 1 0 c (pick S.J S.e z.1):=by unfold pick;split;exact pj;exact pe
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show c+0+z.2.2.val≤c+k by omega)
 have top (z):(P z).natDegree≤S.J.natDegree+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact de)
    (by unfold pick;split;exact le_rfl;exact dv)
  ·rw[natDegree_X_pow];omega
 have count':(c+k+1)*3<Fintype.card (Bool × Bool × Fin (k+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨p,hp,dp,cut⟩:=interpolateWith S P 1 S.ℓ (c+k) 3 _ pk top
  ind low count'
 exact ⟨3,by decide,p,hp,dp.trans_lt high,cut⟩
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
theorem cut_card {M:ℕ} (a:Cut S M) {R:Finset F} (rt:Joint S R):R.card≤ M:=by
 obtain ⟨r,rp,q,qn,qd,eq⟩:=a
 have cut (x:F) (hx:x∈R):r≤q.rootMultiplicity x:=by
  obtain ⟨j,u,e⟩:=rt x hx
  apply (le_rootMultiplicity_iff qn).mpr
  have d:=Universal.mul S r q eq (RingHom.id F) x
   (by simpa using j) (by simpa using u) (by simpa using e)
  simpa using d
 have a:=(Finset.sum_le_sum cut).trans (sum_multiplicities_le_degree q R)
 rw[Finset.sum_const,smul_eq_mul] at a
 exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a.trans_lt qd))
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
