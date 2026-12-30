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
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low11:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b,elt 92055202510182831,elt 0xcae13fee7303b66b]
def high11:List BF64:=[elt 0x2c4d234c22a163f9,elt 0xf7ece0094e1d8485,elt 0xc390d2bf4440a452,elt 0x60f90bb4fc386b57,elt 0xabb85e588b764b14,elt 0xd33be712609609d6,elt 0x40dff52cd303867f,elt 0x578d4125c99cb8f0,1]
private lemma uDJo:row21=plus low11 (shift 13 high11):=by decide +kernel
lemma uDdG:Ndom=linear emb low11+(linear emb high11)^(2^13):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X]);rw[tower_row,uDJo,lplus,lshift,upX] at t;simpa only [linear,eval₂_C_X] using t.symm
private def uAfK:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x63a347bae4fd0dd6,elt 0xb5c6a1d4370b957d,elt 0x62f88131aba5c651,elt 0x936b9d5162830560,elt 0x3c8988b5c3fa7749,elt 0xa4e284b9eb5ac230,elt 0x4db49ea4a294881a,elt 0x7dcbe9761c189a07]
private lemma uBZD:combine 4 (elt 1) (elt 0xcae13fee7303b66b) low11 high11=uAfK ++ List.replicate 1 0:=by decide +kernel
private def uAfL:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0xd77955ec32248a9e,elt 0xb249870797b9dae8,elt 0x2de7917f8b2b1142,elt 0xe46e41d90f835e26,elt 0xa516b1246903b1ae,elt 0x407b65cb3043220,elt 0x7a2819cb67ee99c1,elt 0x4c0d7d69511102db]
private lemma uBZE:combine 3 (elt 1) (elt 0x7dcbe9761c189a07) uAfK high11=uAfL ++ List.replicate 1 0:=by decide +kernel
private def uAfQ:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0xbadcef6861f3da13,elt 0x43ffff6f7b7608e5,elt 0xaf34dd2a8af28d09,elt 0x3f91a6beec3f824b,elt 0x25689afdc48a2f8,elt 0x69debe508539753,elt 0xdd5fdbc66d0f4b0,elt 0xb99e77e308f3750]
private lemma uBZO:combine 2 (elt 1) (elt 0x4c0d7d69511102db) uAfL high11=uAfQ ++ List.replicate 1 0:=by decide +kernel
private def uAfR:List BF64:=[elt 0xd1a5130963a5418d,elt 0x26ac4c0271d6eaf2,elt 0xc196e10544d706b2,elt 0x1ea21e7eb152cda5,elt 0x9c2f87af84a83ec4,elt 0xe2f67272c0346378,elt 0x375415a746bf571e,elt 0x36b3e1e2e482102d,elt 0x72beb40e42e65416]
private lemma uBZP:combine 1 (elt 1) (elt 0xb99e77e308f3750) uAfQ high11=uAfR ++ List.replicate 1 0:=by decide +kernel
private def uAFV:List BF64:=[elt 0x9d97e97dbb7d9200,elt 0xfa5f675e90a02502,elt 0x50ec3428cd3b66aa,elt 0xdaaf3a98ccb7be02,elt 0x56a791380b2cd085,elt 0x8248c5a6d14a8d6b,elt 0x8f0941d1465b7347,elt 0xcf03ceb5efb689df]
private lemma uBZQ:combine 0 (elt 1) (elt 0x72beb40e42e65416) uAfR high11=uAFV ++ List.replicate 1 0:=by decide +kernel
private def uAfS:List BF64:=[elt 0x314153e6c20fca0a,elt 0x7dbb31a7d14a7bfd,elt 0x58d642fd98d84335,elt 0xdd9c0548f8ff169f,elt 0x66fa170d9ab66bc1,elt 0x596ec0d92c2c7028,elt 0xb2d64868bd6a3a7c,elt 0x7ab91d502b50d932]
private lemma uBZR:combine 1 (elt 0x23524564375be7bf) (elt 1) high11 uAFV=uAfS ++ List.replicate 1 0:=by decide +kernel
private def uAFW:List BF64:=[elt 0xf31455ddd50c0ed0,elt 0xd6b3669e66d388c2,elt 0x46be892f8b2d8ac5,elt 0x2217294c70850aaa,elt 0x77866a04545035ae,elt 0x67757904f9cde5dc,elt 0x5fbd9574e40bc4bf]
private lemma uBZS:combine 0 (elt 0xcf03ceb5efb689df) (elt 0x7ab91d502b50d932) uAfS uAFV=uAFW ++ List.replicate 1 0:=by decide +kernel
private def uAfT:List BF64:=[elt 0x8a2eab3a8b7067a7,elt 0x1a242efab6fd1fd3,elt 0x619da3c60f5f7e17,elt 0xbb356d0c836b7900,elt 0xb4e1e7b5561a67af,elt 0x38e27fd166ce1b4d,elt 0x8a3f237aaba948ce]
private lemma uBZT:combine 1 (elt 0xf811b0288aba83fe) (elt 0xcf03ceb5efb689df) uAFV uAFW=uAfT ++ List.replicate 1 0:=by decide +kernel
private def uAFX:List BF64:=[elt 0x709425a0e359ce29,elt 0xca6664f635c4d35b,elt 0x959826af28f51a28,elt 0x63c1141c5119b6ed,elt 0xc89916eab8fbf3a5,elt 0x706fc4c93748426a]
private lemma uBZU:combine 0 (elt 0x5fbd9574e40bc4bf) (elt 0x8a3f237aaba948ce) uAfT uAFW=uAFX ++ List.replicate 1 0:=by decide +kernel
private def uAfU:List BF64:=[elt 0xf2a326caaf39f4d5,elt 0x4066521faf21e8e0,elt 0x3a5bc953b951b9bf,elt 0xa20d6d212fcbaa3a,elt 0xfef140cdfc40c315,elt 0xd9ed1c69716ab212]
private lemma uBZV:combine 1 (elt 0xc214cb4061b36284) (elt 0x5fbd9574e40bc4bf) uAFW uAFX=uAfU ++ List.replicate 1 0:=by decide +kernel
private def uAFS:List BF64:=[elt 0x8f420cce1fbe2a3f,elt 0x9f906b366450624e,elt 0xe5b2c11ece68ab83,elt 0xd714821e9bacd56d,elt 0x90ce1648bbd062cc]
private lemma uBZF:combine 0 (elt 0x706fc4c93748426a) (elt 0xd9ed1c69716ab212) uAfU uAFX=uAFS ++ List.replicate 1 0:=by decide +kernel
private def uAfM:List BF64:=[elt 0x43fa6b5912b089b8,elt 0xe2481ad5369632c9,elt 0x959200fdd0995e55,elt 0x2f7ba1bd3e5e5f85,elt 0xcd32f61d20e53af9]
private lemma uBZG:combine 1 (elt 0x9e42261c0ed9e6ca) (elt 0x706fc4c93748426a) uAFX uAFS=uAfM ++ List.replicate 1 0:=by decide +kernel
private def uAFT:List BF64:=[elt 0x747d2698dca09ccb,elt 0x8c842005d9f79c5f,elt 0x4f6fc0a02f1bb5cf,elt 0x4ed34a1e7ec750ad]
private lemma uBZH:combine 0 (elt 0x90ce1648bbd062cc) (elt 0xcd32f61d20e53af9) uAfM uAFS=uAFT ++ List.replicate 1 0:=by decide +kernel
private def uAfN:List BF64:=[elt 0xb6b0aa8ac9e3cd16,elt 0x43699c4b95e6bd8b,elt 0x19bfeaa89191018c,elt 0xdb942a0b78da3f1a]
private lemma uBZI:combine 1 (elt 0xa24f3b63a7ac5856) (elt 0x90ce1648bbd062cc) uAFS uAFT=uAfN ++ List.replicate 1 0:=by decide +kernel
private def uAFU:List BF64:=[elt 0xfa57234aa3e7495c,elt 0x7e417e5bb7b6c085,elt 0x997f57df9bbaee85]
private lemma uBZJ:combine 0 (elt 0x4ed34a1e7ec750ad) (elt 0xdb942a0b78da3f1a) uAfN uAFT=uAFU ++ List.replicate 1 0:=by decide +kernel
private def uAfO:List BF64:=[elt 0x5be11c036b11bb82,elt 0x24849c11717c21c,elt 0xb8127208e7c42546]
private lemma uBZK:combine 1 (elt 0x9c9f8542fe942c4c) (elt 0x4ed34a1e7ec750ad) uAFT uAFU=uAfO ++ List.replicate 1 0:=by decide +kernel
private def uATi:List BF64:=[elt 0x823ad3e95f1488d0,elt 0xf1482b2b32b1f66f]
private lemma uBZL:combine 0 (elt 0x997f57df9bbaee85) (elt 0xb8127208e7c42546) uAfO uAFU=uATi ++ List.replicate 1 0:=by decide +kernel
private def uAfP:List BF64:=[elt 0x24c51608df18e4b3,elt 0xbfafaed3b5f5e214]
private lemma uBZM:combine 1 (elt 0x21ef3c13fa37ea3) (elt 0x997f57df9bbaee85) uAFU uATi=uAfP ++ List.replicate 1 0:=by decide +kernel
private def uAwF:List BF64:=[elt 0x16608e25e1318b29]
private lemma uBZN:combine 0 (elt 0xf1482b2b32b1f66f) (elt 0xbfafaed3b5f5e214) uAfP uATi=uAwF ++ List.replicate 1 0:=by decide +kernel
lemma uCOT {E:Type*} [Field E] [CharP E 2](ι:BF64 →+* E)(x:E)(v:leval ι low11 x=0)(a:leval ι high11 x=0):x=0:=by
 have n:=lcombine ι 4 1 (elt 1) (elt 0xcae13fee7303b66b) uAfK uBZD v a;have o:=lcombine ι 3 1 (elt 1) (elt 0x7dcbe9761c189a07) uAfL uBZE n a;have p:=lcombine ι 2 1 (elt 1) (elt 0x4c0d7d69511102db) uAfQ uBZO o a;have q:=lcombine ι 1 1 (elt 1) (elt 0xb99e77e308f3750) uAfR uBZP p a;have e:=lcombine ι 0 1 (elt 1) (elt 0x72beb40e42e65416) uAFV uBZQ q a;have r:=lcombine ι 1 1 (elt 0x23524564375be7bf) (elt 1) uAfS uBZR a e;have f:=lcombine ι 0 1 (elt 0xcf03ceb5efb689df) (elt 0x7ab91d502b50d932) uAFW uBZS r e;have s:=lcombine ι 1 1 (elt 0xf811b0288aba83fe) (elt 0xcf03ceb5efb689df) uAfT uBZT e f;have g:=lcombine ι 0 1 (elt 0x5fbd9574e40bc4bf) (elt 0x8a3f237aaba948ce) uAFX uBZU s f;have t:=lcombine ι 1 1 (elt 0xc214cb4061b36284) (elt 0x5fbd9574e40bc4bf) uAfU uBZV f g;have b:=lcombine ι 0 1 (elt 0x706fc4c93748426a) (elt 0xd9ed1c69716ab212) uAFS uBZF t g;have j:=lcombine ι 1 1 (elt 0x9e42261c0ed9e6ca) (elt 0x706fc4c93748426a) uAfM uBZG g b;have c:=lcombine ι 0 1 (elt 0x90ce1648bbd062cc) (elt 0xcd32f61d20e53af9) uAFT uBZH j b;have k:=lcombine ι 1 1 (elt 0xa24f3b63a7ac5856) (elt 0x90ce1648bbd062cc) uAfN uBZI b c;have d:=lcombine ι 0 1 (elt 0x4ed34a1e7ec750ad) (elt 0xdb942a0b78da3f1a) uAFU uBZJ k c;have l:=lcombine ι 1 1 (elt 0x9c9f8542fe942c4c) (elt 0x4ed34a1e7ec750ad) uAfO uBZK c d;have h:=lcombine ι 0 1 (elt 0x997f57df9bbaee85) (elt 0xb8127208e7c42546) uATi uBZL l d;have m:=lcombine ι 1 1 (elt 0x21ef3c13fa37ea3) (elt 0x997f57df9bbaee85) uAfP uBZM d h;have i:=lcombine ι 0 1 (elt 0xf1482b2b32b1f66f) (elt 0xbfafaed3b5f5e214) uAwF uBZN m h;have w:ι (elt 0x16608e25e1318b29)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0x16608e25e1318b29)*x+0=0 at i;exact (mul_eq_zero.mp (by simpa using i:ι (elt 0x16608e25e1318b29)*x=0)).resolve_left w
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
end
