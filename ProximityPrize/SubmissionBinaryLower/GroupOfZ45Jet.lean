import ProximityPrize.SubmissionBinaryLower.JointInject67
import ProximityPrize.SubmissionBinaryLower.Z43Native
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low11:List BF64:=[elt 0xd1a5130963a5418d, elt 0xe4eb500ca8e7e954, elt 0x60b3545d0fa0453e, elt 0x5b97c47763182a81, elt 0x57ae11b595aedc48, elt 0x89ac285eb45d26d2, elt 0xabe6d8e0784ce5e9, elt 0x2475e42db56f0e73, elt 0xe50fb9e2a4a1585f, elt 0x242a2b93ad08b51d, elt 0x572a9b3e30ef6c7b, elt 92055202510182831, elt 0xcae13fee7303b66b]
def high11:List BF64:=[elt 0x2c4d234c22a163f9, elt 0xf7ece0094e1d8485, elt 0xc390d2bf4440a452, elt 0x60f90bb4fc386b57, elt 0xabb85e588b764b14, elt 0xd33be712609609d6, elt 0x40dff52cd303867f, elt 0x578d4125c99cb8f0, 1]
private theorem uDJo:row21=plus low11 (shift 13 high11):=by decide +kernel
theorem uDdG:Ndom=linear emb low11+(linear emb high11)^(2^13):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJo,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def uAfK:List BF64:=[elt 0xd1a5130963a5418d, elt 0xe4eb500ca8e7e954, elt 0x60b3545d0fa0453e, elt 0x5b97c47763182a81, elt 0x63a347bae4fd0dd6, elt 0xb5c6a1d4370b957d, elt 0x62f88131aba5c651, elt 0x936b9d5162830560, elt 0x3c8988b5c3fa7749, elt 0xa4e284b9eb5ac230, elt 0x4db49ea4a294881a, elt 0x7dcbe9761c189a07]
private theorem uBZD:combine 4 (elt 1) (elt 0xcae13fee7303b66b) low11 high11=uAfK ++ List.replicate 1 0:=by decide +kernel
private def uAfL:List BF64:=[elt 0xd1a5130963a5418d, elt 0xe4eb500ca8e7e954, elt 0x60b3545d0fa0453e, elt 0xd77955ec32248a9e, elt 0xb249870797b9dae8, elt 0x2de7917f8b2b1142, elt 0xe46e41d90f835e26, elt 0xa516b1246903b1ae, elt 0x407b65cb3043220, elt 0x7a2819cb67ee99c1, elt 0x4c0d7d69511102db]
private theorem uBZE:combine 3 (elt 1) (elt 0x7dcbe9761c189a07) uAfK high11=uAfL ++ List.replicate 1 0:=by decide +kernel
private def uAfQ:List BF64:=[elt 0xd1a5130963a5418d, elt 0xe4eb500ca8e7e954, elt 0xbadcef6861f3da13, elt 0x43ffff6f7b7608e5, elt 0xaf34dd2a8af28d09, elt 0x3f91a6beec3f824b, elt 0x25689afdc48a2f8, elt 0x69debe508539753, elt 0xdd5fdbc66d0f4b0, elt 0xb99e77e308f3750]
private theorem uBZO:combine 2 (elt 1) (elt 0x4c0d7d69511102db) uAfL high11=uAfQ ++ List.replicate 1 0:=by decide +kernel
private def uAfR:List BF64:=[elt 0xd1a5130963a5418d, elt 0x26ac4c0271d6eaf2, elt 0xc196e10544d706b2, elt 0x1ea21e7eb152cda5, elt 0x9c2f87af84a83ec4, elt 0xe2f67272c0346378, elt 0x375415a746bf571e, elt 0x36b3e1e2e482102d, elt 0x72beb40e42e65416]
private theorem uBZP:combine 1 (elt 1) (elt 0xb99e77e308f3750) uAfQ high11=uAfR ++ List.replicate 1 0:=by decide +kernel
private def uAFV:List BF64:=[elt 0x9d97e97dbb7d9200, elt 0xfa5f675e90a02502, elt 0x50ec3428cd3b66aa, elt 0xdaaf3a98ccb7be02, elt 0x56a791380b2cd085, elt 0x8248c5a6d14a8d6b, elt 0x8f0941d1465b7347, elt 0xcf03ceb5efb689df]
private theorem uBZQ:combine 0 (elt 1) (elt 0x72beb40e42e65416) uAfR high11=uAFV ++ List.replicate 1 0:=by decide +kernel
private def uAfS:List BF64:=[elt 0x314153e6c20fca0a, elt 0x7dbb31a7d14a7bfd, elt 0x58d642fd98d84335, elt 0xdd9c0548f8ff169f, elt 0x66fa170d9ab66bc1, elt 0x596ec0d92c2c7028, elt 0xb2d64868bd6a3a7c, elt 0x7ab91d502b50d932]
private theorem uBZR:combine 1 (elt 0x23524564375be7bf) (elt 1) high11 uAFV=uAfS ++ List.replicate 1 0:=by decide +kernel
private def uAFW:List BF64:=[elt 0xf31455ddd50c0ed0, elt 0xd6b3669e66d388c2, elt 0x46be892f8b2d8ac5, elt 0x2217294c70850aaa, elt 0x77866a04545035ae, elt 0x67757904f9cde5dc, elt 0x5fbd9574e40bc4bf]
private theorem uBZS:combine 0 (elt 0xcf03ceb5efb689df) (elt 0x7ab91d502b50d932) uAfS uAFV=uAFW ++ List.replicate 1 0:=by decide +kernel
private def uAfT:List BF64:=[elt 0x8a2eab3a8b7067a7, elt 0x1a242efab6fd1fd3, elt 0x619da3c60f5f7e17, elt 0xbb356d0c836b7900, elt 0xb4e1e7b5561a67af, elt 0x38e27fd166ce1b4d, elt 0x8a3f237aaba948ce]
private theorem uBZT:combine 1 (elt 0xf811b0288aba83fe) (elt 0xcf03ceb5efb689df) uAFV uAFW=uAfT ++ List.replicate 1 0:=by decide +kernel
private def uAFX:List BF64:=[elt 0x709425a0e359ce29, elt 0xca6664f635c4d35b, elt 0x959826af28f51a28, elt 0x63c1141c5119b6ed, elt 0xc89916eab8fbf3a5, elt 0x706fc4c93748426a]
private theorem uBZU:combine 0 (elt 0x5fbd9574e40bc4bf) (elt 0x8a3f237aaba948ce) uAfT uAFW=uAFX ++ List.replicate 1 0:=by decide +kernel
private def uAfU:List BF64:=[elt 0xf2a326caaf39f4d5, elt 0x4066521faf21e8e0, elt 0x3a5bc953b951b9bf, elt 0xa20d6d212fcbaa3a, elt 0xfef140cdfc40c315, elt 0xd9ed1c69716ab212]
private theorem uBZV:combine 1 (elt 0xc214cb4061b36284) (elt 0x5fbd9574e40bc4bf) uAFW uAFX=uAfU ++ List.replicate 1 0:=by decide +kernel
private def uAFS:List BF64:=[elt 0x8f420cce1fbe2a3f, elt 0x9f906b366450624e, elt 0xe5b2c11ece68ab83, elt 0xd714821e9bacd56d, elt 0x90ce1648bbd062cc]
private theorem uBZF:combine 0 (elt 0x706fc4c93748426a) (elt 0xd9ed1c69716ab212) uAfU uAFX=uAFS ++ List.replicate 1 0:=by decide +kernel
private def uAfM:List BF64:=[elt 0x43fa6b5912b089b8, elt 0xe2481ad5369632c9, elt 0x959200fdd0995e55, elt 0x2f7ba1bd3e5e5f85, elt 0xcd32f61d20e53af9]
private theorem uBZG:combine 1 (elt 0x9e42261c0ed9e6ca) (elt 0x706fc4c93748426a) uAFX uAFS=uAfM ++ List.replicate 1 0:=by decide +kernel
private def uAFT:List BF64:=[elt 0x747d2698dca09ccb, elt 0x8c842005d9f79c5f, elt 0x4f6fc0a02f1bb5cf, elt 0x4ed34a1e7ec750ad]
private theorem uBZH:combine 0 (elt 0x90ce1648bbd062cc) (elt 0xcd32f61d20e53af9) uAfM uAFS=uAFT ++ List.replicate 1 0:=by decide +kernel
private def uAfN:List BF64:=[elt 0xb6b0aa8ac9e3cd16, elt 0x43699c4b95e6bd8b, elt 0x19bfeaa89191018c, elt 0xdb942a0b78da3f1a]
private theorem uBZI:combine 1 (elt 0xa24f3b63a7ac5856) (elt 0x90ce1648bbd062cc) uAFS uAFT=uAfN ++ List.replicate 1 0:=by decide +kernel
private def uAFU:List BF64:=[elt 0xfa57234aa3e7495c, elt 0x7e417e5bb7b6c085, elt 0x997f57df9bbaee85]
private theorem uBZJ:combine 0 (elt 0x4ed34a1e7ec750ad) (elt 0xdb942a0b78da3f1a) uAfN uAFT=uAFU ++ List.replicate 1 0:=by decide +kernel
private def uAfO:List BF64:=[elt 0x5be11c036b11bb82, elt 0x24849c11717c21c, elt 0xb8127208e7c42546]
private theorem uBZK:combine 1 (elt 0x9c9f8542fe942c4c) (elt 0x4ed34a1e7ec750ad) uAFT uAFU=uAfO ++ List.replicate 1 0:=by decide +kernel
private def uATi:List BF64:=[elt 0x823ad3e95f1488d0, elt 0xf1482b2b32b1f66f]
private theorem uBZL:combine 0 (elt 0x997f57df9bbaee85) (elt 0xb8127208e7c42546) uAfO uAFU=uATi ++ List.replicate 1 0:=by decide +kernel
private def uAfP:List BF64:=[elt 0x24c51608df18e4b3, elt 0xbfafaed3b5f5e214]
private theorem uBZM:combine 1 (elt 0x21ef3c13fa37ea3) (elt 0x997f57df9bbaee85) uAFU uATi=uAfP ++ List.replicate 1 0:=by decide +kernel
private def uAwF:List BF64:=[elt 0x16608e25e1318b29]
private theorem uBZN:combine 0 (elt 0xf1482b2b32b1f66f) (elt 0xbfafaed3b5f5e214) uAfP uATi=uAwF ++ List.replicate 1 0:=by decide +kernel
theorem uCOT {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow11:leval ι low11 x=0) (xhigh11:leval ι high11 x=0):x=0:=by
 have xgcd11_0:=lcombine ι 4 1 (elt 1) (elt 0xcae13fee7303b66b) uAfK uBZD xlow11 xhigh11
 have xgcd11_1:=lcombine ι 3 1 (elt 1) (elt 0x7dcbe9761c189a07) uAfL uBZE xgcd11_0 xhigh11
 have xgcd11_2:=lcombine ι 2 1 (elt 1) (elt 0x4c0d7d69511102db) uAfQ uBZO xgcd11_1 xhigh11
 have xgcd11_3:=lcombine ι 1 1 (elt 1) (elt 0xb99e77e308f3750) uAfR uBZP xgcd11_2 xhigh11
 have xgcd11_4:=lcombine ι 0 1 (elt 1) (elt 0x72beb40e42e65416) uAFV uBZQ xgcd11_3 xhigh11
 have xgcd11_5:=lcombine ι 1 1 (elt 0x23524564375be7bf) (elt 1) uAfS uBZR xhigh11 xgcd11_4
 have xgcd11_6:=lcombine ι 0 1 (elt 0xcf03ceb5efb689df) (elt 0x7ab91d502b50d932) uAFW uBZS xgcd11_5 xgcd11_4
 have xgcd11_7:=lcombine ι 1 1 (elt 0xf811b0288aba83fe) (elt 0xcf03ceb5efb689df) uAfT uBZT xgcd11_4 xgcd11_6
 have xgcd11_8:=lcombine ι 0 1 (elt 0x5fbd9574e40bc4bf) (elt 0x8a3f237aaba948ce) uAFX uBZU xgcd11_7 xgcd11_6
 have xgcd11_9:=lcombine ι 1 1 (elt 0xc214cb4061b36284) (elt 0x5fbd9574e40bc4bf) uAfU uBZV xgcd11_6 xgcd11_8
 have xgcd11_10:=lcombine ι 0 1 (elt 0x706fc4c93748426a) (elt 0xd9ed1c69716ab212) uAFS uBZF xgcd11_9 xgcd11_8
 have xgcd11_11:=lcombine ι 1 1 (elt 0x9e42261c0ed9e6ca) (elt 0x706fc4c93748426a) uAfM uBZG xgcd11_8 xgcd11_10
 have xgcd11_12:=lcombine ι 0 1 (elt 0x90ce1648bbd062cc) (elt 0xcd32f61d20e53af9) uAFT uBZH xgcd11_11 xgcd11_10
 have xgcd11_13:=lcombine ι 1 1 (elt 0xa24f3b63a7ac5856) (elt 0x90ce1648bbd062cc) uAfN uBZI xgcd11_10 xgcd11_12
 have xgcd11_14:=lcombine ι 0 1 (elt 0x4ed34a1e7ec750ad) (elt 0xdb942a0b78da3f1a) uAFU uBZJ xgcd11_13 xgcd11_12
 have xgcd11_15:=lcombine ι 1 1 (elt 0x9c9f8542fe942c4c) (elt 0x4ed34a1e7ec750ad) uAfO uBZK xgcd11_12 xgcd11_14
 have xgcd11_16:=lcombine ι 0 1 (elt 0x997f57df9bbaee85) (elt 0xb8127208e7c42546) uATi uBZL xgcd11_15 xgcd11_14
 have xgcd11_17:=lcombine ι 1 1 (elt 0x21ef3c13fa37ea3) (elt 0x997f57df9bbaee85) uAfP uBZM xgcd11_14 xgcd11_16
 have xgcd11_18:=lcombine ι 0 1 (elt 0xf1482b2b32b1f66f) (elt 0xbfafaed3b5f5e214) uAwF uBZN xgcd11_17 xgcd11_16
 have nz:ι (elt 0x16608e25e1318b29)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0x16608e25e1318b29)*x+0=0 at xgcd11_18
 exact (mul_eq_zero.mp (by simpa using xgcd11_18:ι (elt 0x16608e25e1318b29)*x=0)).resolve_left nz
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
end
end
section
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low5:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9]
theorem unQ : low5.length <= 6+1 /\ atIndex low5 6 ≠ 0 := by decide +kernel
def high5:List BF64:=[elt 0xc82075be007ffdae,elt 0x415ef51567df0905,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1,elt 0xe8a5f06766cde030,elt 0xd887bba4c1f98b35,elt 0x8d7639a4ad3a94a8,elt 0xa0afa16bdc1f4f20,elt 0x99cb903d54cae202,elt 0x8f25b1eccb9238e,elt 0x42f5ae8b514a0712,1]
theorem uhw : high5.length <= 14+1 /\ atIndex high5 14 ≠ 0 := by decide +kernel
private theorem uDJr:row21=plus low5 (shift 7 high5):=by decide +kernel
theorem split5:Ndom=linear emb low5+(linear emb high5)^(2^7):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJr,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
private theorem uDJs:row21=plus low6 (shift 8 high6):=by decide +kernel
theorem split6:Ndom=linear emb low6+(linear emb high6)^(2^8):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJs,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
def low10:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b,elt 92055202510182831]
def high10:List BF64:=[elt 0x267f6aa6ce996f7a,elt 0x6f75f36a7873e231,elt 0x16941a265c10468b,elt 0x6061cb072f7aa142,elt 0x8957049b12f4a7be,elt 0xeaf4a4d5bc58ac8a,elt 0x7f7730a41d864a39,elt 0xe1026c0546bf7e3e,elt 0xfa80863af55b38b0,1]
private theorem uDJn:row21=plus low10 (shift 12 high10):=by decide +kernel
theorem uBOD:Ndom=linear emb low10+(linear emb high10)^(2^12):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJn,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def uAfA:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0xa0a089326d982acb,elt 0x1d41666faac3b9a7,elt 0x9ebc9db0b6ff5c02,elt 0xd3fe82ec20d48c0b,elt 0x758825d9b55bb2c6,elt 0xa76aced7c6890f21,elt 0x762e9450c2a76566,elt 0x4e363e46821d98e5,elt 0xac41d96a4b136667]
private theorem uBYu:combine 2 (elt 1) (elt 92055202510182831) low10 high10=uAfA ++ List.replicate 1 0:=by decide +kernel
private def uAfB:List BF64:=[elt 0xd1a5130963a5418d,elt 0x62e063853104df04,elt 0x2ce3c19d3420fa9f,elt 0x82e8efeb41baec2d,elt 0x3c06f207eb47d258,elt 0xbff6799b9619e161,elt 0x895acf046c602c56,elt 0x7a5d4a3b04230da2,elt 0xa5691cffca0264d0,elt 0xf6df185bdc98f35]
private theorem uBYv:combine 1 (elt 1) (elt 0xac41d96a4b136667) uAfA high10=uAfB ++ List.replicate 1 0:=by decide +kernel
private def uAFO:List BF64:=[elt 0xa0b29102821fa657,elt 0xf0ed48bf12663be1,elt 0x34b334a395e11d40,elt 0xbb2c989092410107,elt 0x61ea7caf572cbf28,elt 0x7ddf47ddc3da138b,elt 0xf33983a61cb70683,elt 0xa452e147ae18ab5e,elt 0xb3e0323788030e80]
private theorem uBY5:combine 0 (elt 1) (elt 0xf6df185bdc98f35) uAfB high10=uAFO ++ List.replicate 1 0:=by decide +kernel
private def uAfG:List BF64:=[elt 0xced1e3bad438a50a,elt 0xbf794ab4978d5ef4,elt 0x449f9c50ae771fa8,elt 0x1bdc53c94cd46815,elt 0xbc27c1407cdd5806,elt 0xa33043948cc9c3c3,elt 0x9c9a1afceba748a0,elt 0x363e07a4d1e02572,elt 0x6bc8ace607d0dbd0]
private theorem uBY6:combine 1 (elt 0xf7301c057738369d) (elt 1) high10 uAFO=uAfG ++ List.replicate 1 0:=by decide +kernel
private def uAFP:List BF64:=[elt 0x93d87c0d763da938,elt 0xf2411ac73ea76cd7,elt 0xdbce27b9ce3c0a30,elt 0x99ccc26b4311812,elt 0x1b78f1b3f17bee62,elt 0x992cc8544bc31a49,elt 0x92720574d7cee20d,elt 0x9e56f03d536d3e8b]
private theorem uBY7:combine 0 (elt 0xb3e0323788030e80) (elt 0x6bc8ace607d0dbd0) uAfG uAFO=uAFP ++ List.replicate 1 0:=by decide +kernel
private def uAfH:List BF64:=[elt 0x89c041d221fff953,elt 0xfb0d99faa61dea23,elt 0x67954b6d0853926,elt 0xc703f0587efecc6b,elt 0x9543731ff800c60e,elt 0x3cd76296415e648b,elt 0x300e46fb7c099893,elt 0xe5a85620f4e71aa9]
private theorem uBY8:combine 1 (elt 0xcd18be8a02543074) (elt 0xb3e0323788030e80) uAFO uAFP=uAfH ++ List.replicate 1 0:=by decide +kernel
private def uAFQ:List BF64:=[elt 0x9b664bb0bc947f7b,elt 0x1f054cfc79db7706,elt 0x5562ab685f6d174b,elt 0x409649a5d46fd1e,elt 0xd3f016825bee4a7e,elt 0xe0f44ed4b507ef5b,elt 0x98a8ce59997f668c]
private theorem uBY9:combine 0 (elt 0x9e56f03d536d3e8b) (elt 0xe5a85620f4e71aa9) uAfH uAFP=uAFQ ++ List.replicate 1 0:=by decide +kernel
private def uAfI:List BF64:=[elt 0x10e8fff73b5768ef,elt 0x917f71b62e986534,elt 0x61adcb82ed05003f,elt 0xfdb3d95b3316ac1b,elt 0xed11612767f239e2,elt 0xca4cdde13a02d309,elt 0x87dadc3af38fc7c2]
private theorem uBZA:combine 1 (elt 0x9c87bf926309edd1) (elt 0x9e56f03d536d3e8b) uAFP uAFQ=uAfI ++ List.replicate 1 0:=by decide +kernel
private def uAFR:List BF64:=[elt 0x85e741c800b1df31,elt 0x5b0a1756731ff71f,elt 0xa18317f70dfa910c,elt 0xfec1f1e8938e3799,elt 0xeda9a5aaaffd5771,elt 0xf9a46dae62e903d9]
private theorem uBZB:combine 0 (elt 0x98a8ce59997f668c) (elt 0x87dadc3af38fc7c2) uAfI uAFQ=uAFR ++ List.replicate 1 0:=by decide +kernel
private def uAfJ:List BF64:=[elt 0x27bc0e840e047a2f,elt 0x86f615931dae3d56,elt 0xad308e006630581d,elt 0x25093e41294ea87e,elt 0x3b560b8ade18b8d1,elt 0x362176498501fa7b]
private theorem uBZC:combine 1 (elt 0x15d9f9f0db68fa1c) (elt 0x98a8ce59997f668c) uAFQ uAFR=uAfJ ++ List.replicate 1 0:=by decide +kernel
private def uAFL:List BF64:=[elt 0x7e68465c0b205c08,elt 0x6958ea75d7584ec,elt 0xab294b0538a2614d,elt 0x41c7783f321589f0,elt 0x282aa78feb434ce7]
private theorem uBYw:combine 0 (elt 0xf9a46dae62e903d9) (elt 0x362176498501fa7b) uAfJ uAFR=uAFL ++ List.replicate 1 0:=by decide +kernel
private def uAfC:List BF64:=[elt 0xcd0b11cb8a1614e7,elt 0xa541d6b47336a493,elt 0x4e85b55eceb575a0,elt 0xb4d5a4e1fdf376f0,elt 0x2a2cf60e7b5694d8]
private theorem uBYx:combine 1 (elt 0x3e857aafbd919312) (elt 0xf9a46dae62e903d9) uAFR uAFL=uAfC ++ List.replicate 1 0:=by decide +kernel
private def uAFM:List BF64:=[elt 0xfbe0ae331e0d3c61,elt 0xeedb39e57ad110cb,elt 0x3985b79cea2a3ea2,elt 0x1d2272596e29373a]
private theorem uBYy:combine 0 (elt 0x282aa78feb434ce7) (elt 0x2a2cf60e7b5694d8) uAfC uAFL=uAFM ++ List.replicate 1 0:=by decide +kernel
private def uAfD:List BF64:=[elt 0xd98f01ac4d1aa605,elt 0xb416676dda81cec6,elt 0x3307f93bd87043b9,elt 0x39b6c4450b16907c]
private theorem uBYz:combine 1 (elt 0x83f682cc278a89f) (elt 0x282aa78feb434ce7) uAFL uAFM=uAfD ++ List.replicate 1 0:=by decide +kernel
private def uAFN:List BF64:=[elt 0x6ca355a978bc3d64,elt 0xdb465320927a2f29,elt 0xf746bc4860e11c3]
private theorem uBY0:combine 0 (elt 0x1d2272596e29373a) (elt 0x39b6c4450b16907c) uAfD uAFM=uAFN ++ List.replicate 1 0:=by decide +kernel
private def uAfE:List BF64:=[elt 0x94ed56a9239ae054,elt 0x12c602da212721ce,elt 0xc30318935a85bab3]
private theorem uBY1:combine 1 (elt 0x4712c6e5dbb121b5) (elt 0x1d2272596e29373a) uAFM uAFN=uAfE ++ List.replicate 1 0:=by decide +kernel
private def uATh:List BF64:=[elt 0x43509d8484d91d13,elt 0x31e93c0b84de6bf4]
private theorem uBY2:combine 0 (elt 0xf746bc4860e11c3) (elt 0xc30318935a85bab3) uAfE uAFN=uATh ++ List.replicate 1 0:=by decide +kernel
private def uAfF:List BF64:=[elt 0x2e0aabf11c7e4c66,elt 0xa70ecb170a909817]
private theorem uBY3:combine 1 (elt 0x370c4b8f643553a7) (elt 0xf746bc4860e11c3) uAFN uATh=uAfF ++ List.replicate 1 0:=by decide +kernel
private def uAwE:List BF64:=[elt 0x24760ad4d083996d]
private theorem uBY4:combine 0 (elt 0x31e93c0b84de6bf4) (elt 0xa70ecb170a909817) uAfF uATh=uAwE ++ List.replicate 1 0:=by decide +kernel
theorem uCOS {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow10:leval ι low10 x=0) (xhigh10:leval ι high10 x=0):x=0:=by
 have xgcd10_0:=lcombine ι 2 1 (elt 1) (elt 92055202510182831) uAfA uBYu xlow10 xhigh10
 have xgcd10_1:=lcombine ι 1 1 (elt 1) (elt 0xac41d96a4b136667) uAfB uBYv xgcd10_0 xhigh10
 have xgcd10_2:=lcombine ι 0 1 (elt 1) (elt 0xf6df185bdc98f35) uAFO uBY5 xgcd10_1 xhigh10
 have xgcd10_3:=lcombine ι 1 1 (elt 0xf7301c057738369d) (elt 1) uAfG uBY6 xhigh10 xgcd10_2
 have xgcd10_4:=lcombine ι 0 1 (elt 0xb3e0323788030e80) (elt 0x6bc8ace607d0dbd0) uAFP uBY7 xgcd10_3 xgcd10_2
 have xgcd10_5:=lcombine ι 1 1 (elt 0xcd18be8a02543074) (elt 0xb3e0323788030e80) uAfH uBY8 xgcd10_2 xgcd10_4
 have xgcd10_6:=lcombine ι 0 1 (elt 0x9e56f03d536d3e8b) (elt 0xe5a85620f4e71aa9) uAFQ uBY9 xgcd10_5 xgcd10_4
 have xgcd10_7:=lcombine ι 1 1 (elt 0x9c87bf926309edd1) (elt 0x9e56f03d536d3e8b) uAfI uBZA xgcd10_4 xgcd10_6
 have xgcd10_8:=lcombine ι 0 1 (elt 0x98a8ce59997f668c) (elt 0x87dadc3af38fc7c2) uAFR uBZB xgcd10_7 xgcd10_6
 have xgcd10_9:=lcombine ι 1 1 (elt 0x15d9f9f0db68fa1c) (elt 0x98a8ce59997f668c) uAfJ uBZC xgcd10_6 xgcd10_8
 have xgcd10_10:=lcombine ι 0 1 (elt 0xf9a46dae62e903d9) (elt 0x362176498501fa7b) uAFL uBYw xgcd10_9 xgcd10_8
 have xgcd10_11:=lcombine ι 1 1 (elt 0x3e857aafbd919312) (elt 0xf9a46dae62e903d9) uAfC uBYx xgcd10_8 xgcd10_10
 have xgcd10_12:=lcombine ι 0 1 (elt 0x282aa78feb434ce7) (elt 0x2a2cf60e7b5694d8) uAFM uBYy xgcd10_11 xgcd10_10
 have xgcd10_13:=lcombine ι 1 1 (elt 0x83f682cc278a89f) (elt 0x282aa78feb434ce7) uAfD uBYz xgcd10_10 xgcd10_12
 have xgcd10_14:=lcombine ι 0 1 (elt 0x1d2272596e29373a) (elt 0x39b6c4450b16907c) uAFN uBY0 xgcd10_13 xgcd10_12
 have xgcd10_15:=lcombine ι 1 1 (elt 0x4712c6e5dbb121b5) (elt 0x1d2272596e29373a) uAfE uBY1 xgcd10_12 xgcd10_14
 have xgcd10_16:=lcombine ι 0 1 (elt 0xf746bc4860e11c3) (elt 0xc30318935a85bab3) uATh uBY2 xgcd10_15 xgcd10_14
 have xgcd10_17:=lcombine ι 1 1 (elt 0x370c4b8f643553a7) (elt 0xf746bc4860e11c3) uAfF uBY3 xgcd10_14 xgcd10_16
 have xgcd10_18:=lcombine ι 0 1 (elt 0x31e93c0b84de6bf4) (elt 0xa70ecb170a909817) uAwE uBY4 xgcd10_17 xgcd10_16
 have nz:ι (elt 0x24760ad4d083996d)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0x24760ad4d083996d)*x+0=0 at xgcd10_18
 exact (mul_eq_zero.mp (by simpa using xgcd10_18:ι (elt 0x24760ad4d083996d)*x=0)).resolve_left nz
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
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
theorem uACm {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (i:I) :
  let A:=((D.gj 2).map ι).rootMultiplicity (ufu i)
  let f:=(D.ResY.map ι).rootMultiplicity (ufu i)
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (ufu i)
  (A+11+u1M D i<=f+(if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0)) /\
  (D.k i=1 -> f=A+4 -> ∀ m,2*A+10+m=5*w+8 -> uACn A m):=by
 dsimp only
 have hmap_ne:∀ p:K[X],p≠0 -> p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[hnode]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
  u8D (D.upQ i 2).1
 have hord:=uABS S mid (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have hC_dvd:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[<- map_pow]; ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i) :=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hcap:=cap i
 let exc (i:I):=D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 have hcases:D.k i=0\/D.k i=1\/D.k i=2\/D.k i=3:=by omega
 rcases hcases with hk | hk | hk | hk
 ·simp[u1M,hk]
  have ha:=uApA _ _ _ hm_ge
  rw[hk] at hord
  omega
 ·simp[u1M,hk]
  rw[hk] at hord hCge
  have ha:=uApB _ _ _ (by omega) hm_ge hmod h1
  refine ⟨by omega,?_⟩
  intro hf m hm
  exact uD15 _ _ _ _ _ hmod hm_ge h1 hform (by omega) (by omega) hf (by simpa using hm)
 ·simp[u1M,hk]
  rw[hk] at hord hCge
  by_cases he:exc i
  ·rw[ite_eq_left he.2]
   have hAz:((D.gj 2).map ι).IsRoot (ufu i):=by
    rw[IsRoot,hnode,eval_map_apply,uAnh D mid i he.2,map_zero]
   have hAge:1<=((D.gj 2).map ι).rootMultiplicity (ufu i) :=
    (rootMultiplicity_pos (hmap_ne _ D.ucc)).mpr hAz
   have ha:=uApD _ _ _ hAge (by omega) hm_ge hmod
   omega
  ·rw[ite_eq_right (show D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 from fun z => he ⟨hk,z⟩)]
   have ha:=uApC _ _ _ (by omega) hm_ge hmod
   omega
 ·simp[u1M,hk]
  rw[hk] at hord hCge
  have hAz:((D.gj 2).map ι).IsRoot (ufu i):=by
   rw[IsRoot,hnode,eval_map_apply,uBQa D mid i hk,map_zero]
  have hAge:1<=((D.gj 2).map ι).rootMultiplicity (ufu i) :=
   (rootMultiplicity_pos (hmap_ne _ D.ucc)).mpr hAz
  have ha:=uApE _ _ _ hAge (by omega) hm_ge hmod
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
theorem z43_an (D:ubN):(D.gj 2).map ι≠0 :=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.ucc
theorem z43_mn:Ndom.map ι≠0 :=
 (Polynomial.map_ne_zero_iff ι.injective).mpr Ndom_ne_zero
theorem z43_fn (D:ubN):D.ResY.map ι≠0 :=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero
theorem z43_ln (D:ubN):uof D≠0 :=
 mul_ne_zero (z43_an D) (pow_ne_zero _ z43_mn)
theorem z43_rn (D:ubN):uog D≠0 :=
 mul_ne_zero (mul_ne_zero (z43_fn D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _))
theorem uBQV (D:ubN) (x:L) :
  (uof D).rootMultiplicity x=((D.gj 2).map ι).rootMultiplicity x +
   11*(Ndom.map ι).rootMultiplicity x:=by
 unfold uof
 rw[rootMultiplicity_mul (z43_ln D),uiK _ z43_mn]
theorem uBQY (D:ubN) (x:L) :
  (uog D).rootMultiplicity x=(D.ResY.map ι).rootMultiplicity x +
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0):=by
 unfold uog
 rw[rootMultiplicity_mul (z43_rn D),rootMultiplicity_mul (mul_ne_zero (z43_fn D)
  (pow_ne_zero _ (ulM _))),uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa]
 split_ifs<;>omega
theorem uBQT {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  : ∃ H:L[X],H≠0/\uog D=uof D*H:=by
 have dv:uof D∣uog D:=by
  apply uAX8 (z43_ln D) (z43_rn D)
  intro x
  rw[uBQV,uBQY]
  by_cases h:∃ i,ufu i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[show (Ndom.map ι).rootMultiplicity (ufu i)=1 from uup i,
    mul_one]
   simp only[utL]
   have h:=(uACm S mid cap R T normal i).1
   omega
  ·push Not at h
   rw[u5P x h,ite_eq_right (u5y h D 0),
    ite_eq_right (u5y h D 1),mul_zero,add_zero,add_zero,add_zero]
   exact (uBQX S mid R T normal x h).1
 obtain ⟨H,eq⟩:=dv
 exact ⟨H,fun hn => z43_rn D (by rw[eq,hn,mul_zero]),eq⟩
theorem u5z (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) :
  H.natDegree+2097176<=8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 have hh:=congrArg natDegree eq
 unfold uog uof at hh
 rw[natDegree_mul (mul_ne_zero (z43_fn D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _)),
  natDegree_mul (z43_fn D) (pow_ne_zero _ (ulM _)),
  natDegree_mul (z43_ln D) hn,natDegree_mul (z43_an D) (pow_ne_zero _ z43_mn),
  natDegree_pow,natDegree_pow,natDegree_pow,z43_M,urI,urI,u3S,utz,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective ι.injective] at hh
 have hRes:=D.uAGZ
 have hlo:=D.hWF_lo
 change 5*1048575<=D.W_F+1 at hlo
 change D.ResY.natDegree<=8*D.W_F-20*1048575+4+(D.gj 2).natDegree at hRes
 omega
theorem uAnc (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) (x:L) :
  (D.ResY.map ι).rootMultiplicity x +
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0) =
  ((D.gj 2).map ι).rootMultiplicity x+11*(Ndom.map ι).rootMultiplicity x +
   H.rootMultiplicity x:=by
 rw[<-uBQY,<-uBQV,eq,rootMultiplicity_mul (mul_ne_zero (z43_ln D) hn)]
theorem uACl (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) (i:I) :
  (D.ResY.map ι).rootMultiplicity (ufu i) +
   (if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0) =
  ((D.gj 2).map ι).rootMultiplicity (ufu i)+11+H.rootMultiplicity (ufu i):=by
 have h:=uAnc D hn eq (ufu i)
 simpa only [utL,show (Ndom.map ι).rootMultiplicity (ufu i)=1 from
   uup i,mul_one] using h
noncomputable abbrev z43J (D:ubN) (H:L[X]) :=
 (Ndom.map ι*(H*uhp (ufV D 1))).derivative
noncomputable abbrev z43W (D:ubN) :=
 (D.gj 2*D.gj 0).derivative.map ι
theorem uzj {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) {H:L[X]} (fac:uog D=uof D*H) :
  (z43J D H≠0)/\(∀ x:L,
   2*((D.gj 2).map ι).rootMultiplicity x+10*(Ndom.map ι).rootMultiplicity x +
   (z43J D H).rootMultiplicity x =
   5*(z43W D).rootMultiplicity x+(if x∈ufV D 0 then 12 else 0) +
    (if x∈ufV D 1 then 8 else 0)):=by
 obtain ⟨_,hg,wn,_,_,fr⟩:=uoi S mid 0
 let V:=(D.gj 2*(D.A0sh 0 0).comp (X^2) +
  (D.gj 0+D.gj 2*C ((0:K)^4))*(D.A0sh 0 2).comp (X^2))
 have g:((D.gj 2).map ι*(D.gj 0+D.gj 2*C ((0:K)^4)).map ι).derivative=z43W D:=by
  rw[<-Polynomial.map_mul,derivative_map,hg]
 have fr':D.ResY.map ι =
   (D.gj 2).map ι*(V.map ι)^4+(D.gj 0+D.gj 2*C ((0:K)^4)).map ι*(z43W D)^4:=by
  rw[fr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow]
 have w:z43W D≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr wn
 have eq:=u9K _ _ (Ndom.map ι) _ _ _ (uhp (ufV D 0))
  (uhp (ufV D 1)) H fr' g fac
 have n:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 w)
  (pow_ne_zero 12 (ulM (ufV D 0)))) (pow_ne_zero 8 (ulM (ufV D 1)))
 have jn:z43J D H≠0:=by
  intro z
  apply n
  unfold z43J at z
  rw[<-eq,z,mul_zero]
 refine ⟨jn,?_⟩
 intro x
 have he:=congrArg (fun p:L[X] => p.rootMultiplicity x) eq
 have am:=mul_ne_zero (pow_ne_zero 2 (z43_an D)) (pow_ne_zero 10 z43_mn)
 rw[rootMultiplicity_mul (mul_ne_zero am jn),rootMultiplicity_mul am,
  uiK _ (z43_an D),uiK _ z43_mn,
  rootMultiplicity_mul n,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 w) (pow_ne_zero 12 (ulM _))),
  uiK _ w,uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa] at he
 unfold z43J
 split_ifs at he ⊢<;>omega
end
section
theorem z43_t (D:ubN):((D.gj 2).map ι).natDegree<=D.W_F-5242874:=by
 rw[natDegree_map_eq_of_injective ι.injective]
 have h:=D.uh3 2
 have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
 rw[hw5] at h
 have hsub:D.W_F+1-5242875=D.W_F-5242874:=Nat.succ_sub_succ D.W_F 5242874
 exact hsub ▸ h
theorem uBQU {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (x:L) (hx:x∈ufV D 1) (he:H.rootMultiplicity x=0) :
  uACn (((D.gj 2).map ι).rootMultiplicity x) ((z43J D H).rootMultiplicity x):=by
 obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
 have hk:=(Finset.mem_filter.mp hi).2
 have r:=uACl D hn eq i
 have g:=(uzj S mid eq).2 (ufu i)
 have hm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 simp only[utL,hk,one_ne_zero,↓reduceIte,hm,mul_one,add_zero] at r g
 exact (uACm S mid cap R T normal i).2 hk (by omega) _ g
theorem uD17 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (x:L) (hx:x ∉ ufV D 1) (he:H.rootMultiplicity x=0) :
  uACo (((D.gj 2).map ι).rootMultiplicity x) ((z43J D H).rootMultiplicity x):=by
 by_cases hit:∃ i,ufu i=x
 ·obtain ⟨i,rfl⟩:=hit
  have hm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
  have hb:=mul_ne_zero hn (ulM (ufV D 1))
  have n:=mul_ne_zero z43_mn hb
  have h1:=uAlQ _ (ufu i) n
   (by rw[rootMultiplicity_mul n,rootMultiplicity_mul hb,uqa,ite_eq_right hx,hm,he])
  exact Or.inl (h1.le.trans (Nat.zero_le _))
 ·push Not at hit
  have n0:=u5y hit D 0
  have g:=(uzj S mid eq).2 x
  have r:=uAnc D hn eq x
  simp only[u5P x hit,n0,hx,he,↓reduceIte,mul_zero,add_zero] at g r
  exact (uBQX S mid R T normal x hit).2 r.symm _ g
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
theorem uDAX {p:F[X]} (k:ℕ) (hk:0< k)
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
theorem uDIN [IsAlgClosed F] {p:F[X]} (pd:p.natDegree≠0) :
  ∃ x:F,p.IsRoot x:=by
 apply IsAlgClosed.exists_root
 intro eq
 apply pd
 simp[natDegree,eq]
end
section
private def A (i:ℕ):=atIndex high5 (i+7)
private def B (i:ℕ):=(atIndex low5 i)^(2^7)
private def D (i:ℕ):=(atIndex high5 i)^(2^7)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
abbrev Split (S:Source F) (η:BF64 →+* F) (p:F[X]) :=
 Frame S 128 16384 (linear η high5) (linear η low5) p
end
section
omit [CharP F 2] in
theorem extract [IsAlgClosed F] (p:F[X]) (k:ℕ) (kp:0< k)
  (pn:p≠0) (h:∀ x:F,k∣p.rootMultiplicity x):∃ q:F[X],p=q^k:=by
 by_cases pd:p.natDegree=0
 ·obtain ⟨z,hz⟩:=natDegree_eq_zero.mp pd
  obtain ⟨v,hv⟩:=IsAlgClosed.exists_pow_nat_eq z kp
  exact ⟨C v,by rw[<-map_pow,hv,hz]⟩
 obtain ⟨x,hx⟩:=uDIN pd
 have pos:=(rootMultiplicity_pos pn).mpr hx
 have le:k<= p.rootMultiplicity x:=Nat.le_of_dvd pos (h x)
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
 exact ⟨(Polynomial.X-C x)*s,by rw[mul_pow,<-hs,hr]⟩
termination_by p.natDegree
omit [CharP F 2] in
theorem uDGt (a b:F[X]) (an:a≠0) :
  ∃ (g u v:F[X]),g≠0/\u≠0/\IsCoprime u v/\a=g*u/\b=g*v:=by
 let g:=gcd b a
 let u:=a/g
 let v:=b/g
 have ng:g≠0:=ne_zero_of_dvd_ne_zero an (gcd_dvd_right _ _)
 have ea:a=g*u:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right b a)).symm
 have eb:b=g*v:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left b a)).symm
 have gn:=(mul_ne_zero_iff.mp (show g*u≠0 by rwa [<-ea]))
 exact ⟨g,u,v,gn.1,gn.2,(isCoprime_div_gcd_div_gcd an).symm,ea,eb⟩
def PowerPair (a b:F[X]):Prop :=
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
theorem uCel [IsAlgClosed F] (u v:F[X]) (un:u≠0) (vn:v≠0)
  (cop:IsCoprime u v) (eq:v*u.derivative+u*v.derivative=0) :
  ∃ r s:F[X],u=r^2/\v=s^2:=by
 have up:u.derivative=0:=by
  rw[<-hasseDeriv_one]
  apply uDAX _ (by decide)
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
  (k:ℕ) (hz:∀ i,i<k -> hasseD (2^i) J D=0) :
  ∃ g u v:F[X],g≠0/\u≠0/\v≠0/\IsCoprime u v /\
    J=g*u^(2^k)/\D=g*v^(2^k):=by
 induction k with
 | zero =>
  obtain ⟨g,u,v,gn,un,cop,hj,hd⟩:=uDGt J D jn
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
  obtain ⟨r,s,hr,hs⟩:=uCel u v un vn cop eq
  have rn:r≠0:=by intro z;apply un;rw[hr,z,_root_.sq,zero_mul]
  have sn:s≠0:=by intro z;apply vn;rw[hs,z,_root_.sq,zero_mul]
  rw[hr,hs] at cop
  refine ⟨g,r,s,gn,rn,sn,(IsCoprime.pow_iff (by decide) (by decide)).mp cop,?_,?_⟩
  ·rw[hj,hr,<-pow_mul,pow_succ']
  ·rw[hd,hs,<-pow_mul,pow_succ']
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
 large:15104<= S.U.natDegree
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
def Joint (S:Source F) (R:Finset F):Prop:=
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
theorem uD2e (S:Source F) (c k M:ℕ)
  (pj:Packed S 1 0 c S.J) (pe:Packed S 1 0 c S.e)
  (pu:Packed S 0 S.ℓ 0 S.U) (pv:Packed S 0 S.ℓ 0 (S.e^S.ℓ))
  (de:S.e.natDegree<=S.J.natDegree) (dv:(S.e^S.ℓ).natDegree<=S.U.natDegree)
  (ind: ∀ (w:Bool × Bool × Fin (k+1)->F),w≠0 ->
    (∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0)
  (low:3<= S.ℓ) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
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
 obtain ⟨p,hp,dp,cut⟩:=interpolateWith S P 1 S.ℓ (c+k) 3 _ pk top
  ind low count'
 exact ⟨3,by decide,p,hp,dp.trans_lt high,cut⟩
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
theorem cut_card {M:ℕ} (a:Cut S M) {R:Finset F} (rt:Joint S R):R.card<= M:=by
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
end
end
end
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
end
end
