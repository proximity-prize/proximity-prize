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
def kVA:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b,elt 92055202510182831,elt 0xcae13fee7303b66b]
def kVz:List BF64:=[elt 0x2c4d234c22a163f9,elt 0xf7ece0094e1d8485,elt 0xc390d2bf4440a452,elt 0x60f90bb4fc386b57,elt 0xabb85e588b764b14,elt 0xd33be712609609d6,elt 0x40dff52cd303867f,elt 0x578d4125c99cb8f0,1]
private theorem aG:YKR=plus kVA (shift 13 kVz):=by decide +kernel
theorem kVB:Ndom=linear emb kVA+(linear emb kVz)^(2^13):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,aG,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def al:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x63a347bae4fd0dd6,elt 0xb5c6a1d4370b957d,elt 0x62f88131aba5c651,elt 0x936b9d5162830560,elt 0x3c8988b5c3fa7749,elt 0xa4e284b9eb5ac230,elt 0x4db49ea4a294881a,elt 0x7dcbe9761c189a07]
private theorem aH:combine 4 (elt 1) (elt 0xcae13fee7303b66b) kVA kVz=al ++ List.replicate 1 0:=by decide +kernel
private def am:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0xd77955ec32248a9e,elt 0xb249870797b9dae8,elt 0x2de7917f8b2b1142,elt 0xe46e41d90f835e26,elt 0xa516b1246903b1ae,elt 0x407b65cb3043220,elt 0x7a2819cb67ee99c1,elt 0x4c0d7d69511102db]
private theorem aI:combine 3 (elt 1) (elt 0x7dcbe9761c189a07) al kVz=am ++ List.replicate 1 0:=by decide +kernel
private def ao:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0xbadcef6861f3da13,elt 0x43ffff6f7b7608e5,elt 0xaf34dd2a8af28d09,elt 0x3f91a6beec3f824b,elt 0x25689afdc48a2f8,elt 0x69debe508539753,elt 0xdd5fdbc66d0f4b0,elt 0xb99e77e308f3750]
private theorem aJ:combine 2 (elt 1) (elt 0x4c0d7d69511102db) am kVz=ao ++ List.replicate 1 0:=by decide +kernel
private def ap:List BF64:=[elt 0xd1a5130963a5418d,elt 0x26ac4c0271d6eaf2,elt 0xc196e10544d706b2,elt 0x1ea21e7eb152cda5,elt 0x9c2f87af84a83ec4,elt 0xe2f67272c0346378,elt 0x375415a746bf571e,elt 0x36b3e1e2e482102d,elt 0x72beb40e42e65416]
private theorem aK:combine 1 (elt 1) (elt 0xb99e77e308f3750) ao kVz=ap ++ List.replicate 1 0:=by decide +kernel
private def a7:List BF64:=[elt 0x9d97e97dbb7d9200,elt 0xfa5f675e90a02502,elt 0x50ec3428cd3b66aa,elt 0xdaaf3a98ccb7be02,elt 0x56a791380b2cd085,elt 0x8248c5a6d14a8d6b,elt 0x8f0941d1465b7347,elt 0xcf03ceb5efb689df]
private theorem aL:combine 0 (elt 1) (elt 0x72beb40e42e65416) ap kVz=a7 ++ List.replicate 1 0:=by decide +kernel
private def aq:List BF64:=[elt 0x314153e6c20fca0a,elt 0x7dbb31a7d14a7bfd,elt 0x58d642fd98d84335,elt 0xdd9c0548f8ff169f,elt 0x66fa170d9ab66bc1,elt 0x596ec0d92c2c7028,elt 0xb2d64868bd6a3a7c,elt 0x7ab91d502b50d932]
private theorem aM:combine 1 (elt 0x23524564375be7bf) (elt 1) kVz a7=aq ++ List.replicate 1 0:=by decide +kernel
private def a8:List BF64:=[elt 0xf31455ddd50c0ed0,elt 0xd6b3669e66d388c2,elt 0x46be892f8b2d8ac5,elt 0x2217294c70850aaa,elt 0x77866a04545035ae,elt 0x67757904f9cde5dc,elt 0x5fbd9574e40bc4bf]
private theorem aN:combine 0 (elt 0xcf03ceb5efb689df) (elt 0x7ab91d502b50d932) aq a7=a8 ++ List.replicate 1 0:=by decide +kernel
private def av:List BF64:=[elt 0x8a2eab3a8b7067a7,elt 0x1a242efab6fd1fd3,elt 0x619da3c60f5f7e17,elt 0xbb356d0c836b7900,elt 0xb4e1e7b5561a67af,elt 0x38e27fd166ce1b4d,elt 0x8a3f237aaba948ce]
private theorem aO:combine 1 (elt 0xf811b0288aba83fe) (elt 0xcf03ceb5efb689df) a7 a8=av ++ List.replicate 1 0:=by decide +kernel
private def a9:List BF64:=[elt 0x709425a0e359ce29,elt 0xca6664f635c4d35b,elt 0x959826af28f51a28,elt 0x63c1141c5119b6ed,elt 0xc89916eab8fbf3a5,elt 0x706fc4c93748426a]
private theorem aP:combine 0 (elt 0x5fbd9574e40bc4bf) (elt 0x8a3f237aaba948ce) av a8=a9 ++ List.replicate 1 0:=by decide +kernel
private def aw:List BF64:=[elt 0xf2a326caaf39f4d5,elt 0x4066521faf21e8e0,elt 0x3a5bc953b951b9bf,elt 0xa20d6d212fcbaa3a,elt 0xfef140cdfc40c315,elt 0xd9ed1c69716ab212]
private theorem aQ:combine 1 (elt 0xc214cb4061b36284) (elt 0x5fbd9574e40bc4bf) a8 a9=aw ++ List.replicate 1 0:=by decide +kernel
private def ab:List BF64:=[elt 0x8f420cce1fbe2a3f,elt 0x9f906b366450624e,elt 0xe5b2c11ece68ab83,elt 0xd714821e9bacd56d,elt 0x90ce1648bbd062cc]
private theorem aR:combine 0 (elt 0x706fc4c93748426a) (elt 0xd9ed1c69716ab212) aw a9=ab ++ List.replicate 1 0:=by decide +kernel
private def aA:List BF64:=[elt 0x43fa6b5912b089b8,elt 0xe2481ad5369632c9,elt 0x959200fdd0995e55,elt 0x2f7ba1bd3e5e5f85,elt 0xcd32f61d20e53af9]
private theorem aS:combine 1 (elt 0x9e42261c0ed9e6ca) (elt 0x706fc4c93748426a) a9 ab=aA ++ List.replicate 1 0:=by decide +kernel
private def ai:List BF64:=[elt 0x747d2698dca09ccb,elt 0x8c842005d9f79c5f,elt 0x4f6fc0a02f1bb5cf,elt 0x4ed34a1e7ec750ad]
private theorem aT:combine 0 (elt 0x90ce1648bbd062cc) (elt 0xcd32f61d20e53af9) aA ab=ai ++ List.replicate 1 0:=by decide +kernel
private def aB:List BF64:=[elt 0xb6b0aa8ac9e3cd16,elt 0x43699c4b95e6bd8b,elt 0x19bfeaa89191018c,elt 0xdb942a0b78da3f1a]
private theorem aU:combine 1 (elt 0xa24f3b63a7ac5856) (elt 0x90ce1648bbd062cc) ab ai=aB ++ List.replicate 1 0:=by decide +kernel
private def aj:List BF64:=[elt 0xfa57234aa3e7495c,elt 0x7e417e5bb7b6c085,elt 0x997f57df9bbaee85]
private theorem aV:combine 0 (elt 0x4ed34a1e7ec750ad) (elt 0xdb942a0b78da3f1a) aB ai=aj ++ List.replicate 1 0:=by decide +kernel
private def aC:List BF64:=[elt 0x5be11c036b11bb82,elt 0x24849c11717c21c,elt 0xb8127208e7c42546]
private theorem aW:combine 1 (elt 0x9c9f8542fe942c4c) (elt 0x4ed34a1e7ec750ad) ai aj=aC ++ List.replicate 1 0:=by decide +kernel
private def ak:List BF64:=[elt 0x823ad3e95f1488d0,elt 0xf1482b2b32b1f66f]
private theorem aX:combine 0 (elt 0x997f57df9bbaee85) (elt 0xb8127208e7c42546) aC aj=ak ++ List.replicate 1 0:=by decide +kernel
private def aD:List BF64:=[elt 0x24c51608df18e4b3,elt 0xbfafaed3b5f5e214]
private theorem aY:combine 1 (elt 0x21ef3c13fa37ea3) (elt 0x997f57df9bbaee85) aj ak=aD ++ List.replicate 1 0:=by decide +kernel
private def aF:List BF64:=[elt 0x16608e25e1318b29]
private theorem aZ:combine 0 (elt 0xf1482b2b32b1f66f) (elt 0xbfafaed3b5f5e214) aD ak=aF ++ List.replicate 1 0:=by decide +kernel
theorem kVC {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (bG:leval ι kVA x=0) (a_:leval ι kVz x=0):x=0:=by
 have bF:=lcombine ι 4 1 (elt 1) (elt 0xcae13fee7303b66b) al aH bG a_
 have bB:=lcombine ι 3 1 (elt 1) (elt 0x7dcbe9761c189a07) am aI bF a_
 have bE:=lcombine ι 2 1 (elt 1) (elt 0x4c0d7d69511102db) ao aJ bB a_
 have bC:=lcombine ι 1 1 (elt 1) (elt 0xb99e77e308f3750) ap aK bE a_
 have bf:=lcombine ι 0 1 (elt 1) (elt 0x72beb40e42e65416) a7 aL bC a_
 have bA:=lcombine ι 1 1 (elt 0x23524564375be7bf) (elt 1) aq aM a_ bf
 have bj:=lcombine ι 0 1 (elt 0xcf03ceb5efb689df) (elt 0x7ab91d502b50d932) a8 aN bA bf
 have bx:=lcombine ι 1 1 (elt 0xf811b0288aba83fe) (elt 0xcf03ceb5efb689df) av aO bf bj
 have be:=lcombine ι 0 1 (elt 0x5fbd9574e40bc4bf) (elt 0x8a3f237aaba948ce) a9 aP bx bj
 have bD:=lcombine ι 1 1 (elt 0xc214cb4061b36284) (elt 0x5fbd9574e40bc4bf) aw aQ bj be
 have b7:=lcombine ι 0 1 (elt 0x706fc4c93748426a) (elt 0xd9ed1c69716ab212) ab aR bD be
 have bt:=lcombine ι 1 1 (elt 0x9e42261c0ed9e6ca) (elt 0x706fc4c93748426a) aA aS be b7
 have b9:=lcombine ι 0 1 (elt 0x90ce1648bbd062cc) (elt 0xcd32f61d20e53af9) ai aT bt b7
 have bu:=lcombine ι 1 1 (elt 0xa24f3b63a7ac5856) (elt 0x90ce1648bbd062cc) aB aU b7 b9
 have ba:=lcombine ι 0 1 (elt 0x4ed34a1e7ec750ad) (elt 0xdb942a0b78da3f1a) aj aV bu b9
 have bo:=lcombine ι 1 1 (elt 0x9c9f8542fe942c4c) (elt 0x4ed34a1e7ec750ad) aC aW b9 ba
 have bm:=lcombine ι 0 1 (elt 0x997f57df9bbaee85) (elt 0xb8127208e7c42546) ak aX bo ba
 have bq:=lcombine ι 1 1 (elt 0x21ef3c13fa37ea3) (elt 0x997f57df9bbaee85) aD aY ba bm
 have bl:=lcombine ι 0 1 (elt 0xf1482b2b32b1f66f) (elt 0xbfafaed3b5f5e214) aF aZ bq bm
 have nz:ι (elt 0x16608e25e1318b29)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0x16608e25e1318b29)*x+0=0 at bl
 exact (mul_eq_zero.mp (by simpa using bl:ι (elt 0x16608e25e1318b29)*x=0)).resolve_left nz
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
end
