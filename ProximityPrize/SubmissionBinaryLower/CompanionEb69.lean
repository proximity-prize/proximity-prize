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
def low11:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f,elt 0x242a2b93ad08b51d,elt 0x572a9b3e30ef6c7b,elt 92055202510182831,elt 0xcae13fee7303b66b]
def high11:List BF64:=[elt 0x2c4d234c22a163f9,elt 0xf7ece0094e1d8485,elt 0xc390d2bf4440a452,elt 0x60f90bb4fc386b57,elt 0xabb85e588b764b14,elt 0xd33be712609609d6,elt 0x40dff52cd303867f,elt 0x578d4125c99cb8f0,1]
private theorem row_eq11:row21=plus low11 (shift 13 high11):=by decide +kernel
theorem split11:Ndom=linear emb low11+(linear emb high11)^(2^13):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq11,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def gcd11_0:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x63a347bae4fd0dd6,elt 0xb5c6a1d4370b957d,elt 0x62f88131aba5c651,elt 0x936b9d5162830560,elt 0x3c8988b5c3fa7749,elt 0xa4e284b9eb5ac230,elt 0x4db49ea4a294881a,elt 0x7dcbe9761c189a07]
private theorem certgcd11_0:combine 4 (elt 1) (elt 14619036158785730155) low11 high11=gcd11_0 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_1:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0xd77955ec32248a9e,elt 0xb249870797b9dae8,elt 0x2de7917f8b2b1142,elt 0xe46e41d90f835e26,elt 0xa516b1246903b1ae,elt 0x407b65cb3043220,elt 0x7a2819cb67ee99c1,elt 0x4c0d7d69511102db]
private theorem certgcd11_1:combine 3 (elt 1) (elt 9064595368500042247) gcd11_0 high11=gcd11_1 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_2:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0xbadcef6861f3da13,elt 0x43ffff6f7b7608e5,elt 0xaf34dd2a8af28d09,elt 0x3f91a6beec3f824b,elt 0x25689afdc48a2f8,elt 0x69debe508539753,elt 0xdd5fdbc66d0f4b0,elt 0xb99e77e308f3750]
private theorem certgcd11_2:combine 2 (elt 1) (elt 5480174212864869083) gcd11_1 high11=gcd11_2 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_3:List BF64:=[elt 0xd1a5130963a5418d,elt 0x26ac4c0271d6eaf2,elt 0xc196e10544d706b2,elt 0x1ea21e7eb152cda5,elt 0x9c2f87af84a83ec4,elt 0xe2f67272c0346378,elt 0x375415a746bf571e,elt 0x36b3e1e2e482102d,elt 0x72beb40e42e65416]
private theorem certgcd11_3:combine 1 (elt 1) (elt 835953735020525392) gcd11_2 high11=gcd11_3 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_4:List BF64:=[elt 0x9d97e97dbb7d9200,elt 0xfa5f675e90a02502,elt 0x50ec3428cd3b66aa,elt 0xdaaf3a98ccb7be02,elt 0x56a791380b2cd085,elt 0x8248c5a6d14a8d6b,elt 0x8f0941d1465b7347,elt 0xcf03ceb5efb689df]
private theorem certgcd11_4:combine 0 (elt 1) (elt 8268243939243742230) gcd11_3 high11=gcd11_4 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_5:List BF64:=[elt 0x314153e6c20fca0a,elt 0x7dbb31a7d14a7bfd,elt 0x58d642fd98d84335,elt 0xdd9c0548f8ff169f,elt 0x66fa170d9ab66bc1,elt 0x596ec0d92c2c7028,elt 0xb2d64868bd6a3a7c,elt 0x7ab91d502b50d932]
private theorem certgcd11_5:combine 1 (elt 2545173036145567679) (elt 1) high11 gcd11_4=gcd11_5 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_6:List BF64:=[elt 0xf31455ddd50c0ed0,elt 0xd6b3669e66d388c2,elt 0x46be892f8b2d8ac5,elt 0x2217294c70850aaa,elt 0x77866a04545035ae,elt 0x67757904f9cde5dc,elt 0x5fbd9574e40bc4bf]
private theorem certgcd11_6:combine 0 (elt 14916993671587334623) (elt 8843131573479987506) gcd11_5 gcd11_4=gcd11_6 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_7:List BF64:=[elt 0x8a2eab3a8b7067a7,elt 0x1a242efab6fd1fd3,elt 0x619da3c60f5f7e17,elt 0xbb356d0c836b7900,elt 0xb4e1e7b5561a67af,elt 0x38e27fd166ce1b4d,elt 0x8a3f237aaba948ce]
private theorem certgcd11_7:combine 1 (elt 17875262084182868990) (elt 14916993671587334623) gcd11_4 gcd11_6=gcd11_7 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_8:List BF64:=[elt 0x709425a0e359ce29,elt 0xca6664f635c4d35b,elt 0x959826af28f51a28,elt 0x63c1141c5119b6ed,elt 0xc89916eab8fbf3a5,elt 0x706fc4c93748426a]
private theorem certgcd11_8:combine 0 (elt 6898834533476189375) (elt 9961719910539806926) gcd11_7 gcd11_6=gcd11_8 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_9:List BF64:=[elt 0xf2a326caaf39f4d5,elt 0x4066521faf21e8e0,elt 0x3a5bc953b951b9bf,elt 0xa20d6d212fcbaa3a,elt 0xfef140cdfc40c315,elt 0xd9ed1c69716ab212]
private theorem certgcd11_9:combine 1 (elt 13985026220269724292) (elt 6898834533476189375) gcd11_6 gcd11_8=gcd11_9 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_10:List BF64:=[elt 0x8f420cce1fbe2a3f,elt 0x9f906b366450624e,elt 0xe5b2c11ece68ab83,elt 0xd714821e9bacd56d,elt 0x90ce1648bbd062cc]
private theorem certgcd11_10:combine 0 (elt 8101910623157764714) (elt 15703238714910749202) gcd11_9 gcd11_8=gcd11_10 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_11:List BF64:=[elt 0x43fa6b5912b089b8,elt 0xe2481ad5369632c9,elt 0x959200fdd0995e55,elt 0x2f7ba1bd3e5e5f85,elt 0xcd32f61d20e53af9]
private theorem certgcd11_11:combine 1 (elt 11403719108405618378) (elt 8101910623157764714) gcd11_8 gcd11_10=gcd11_11 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_12:List BF64:=[elt 0x747d2698dca09ccb,elt 0x8c842005d9f79c5f,elt 0x4f6fc0a02f1bb5cf,elt 0x4ed34a1e7ec750ad]
private theorem certgcd11_12:combine 0 (elt 10434301888308470476) (elt 14786151131577137913) gcd11_11 gcd11_10=gcd11_12 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_13:List BF64:=[elt 0xb6b0aa8ac9e3cd16,elt 0x43699c4b95e6bd8b,elt 0x19bfeaa89191018c,elt 0xdb942a0b78da3f1a]
private theorem certgcd11_13:combine 1 (elt 11695632056505358422) (elt 10434301888308470476) gcd11_10 gcd11_12=gcd11_13 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_14:List BF64:=[elt 0xfa57234aa3e7495c,elt 0x7e417e5bb7b6c085,elt 0x997f57df9bbaee85]
private theorem certgcd11_14:combine 0 (elt 5679965049880793261) (elt 15822317619619970842) gcd11_13 gcd11_12=gcd11_14 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_15:List BF64:=[elt 0x5be11c036b11bb82,elt 0x24849c11717c21c,elt 0xb8127208e7c42546]
private theorem certgcd11_15:combine 1 (elt 11285885713999211596) (elt 5679965049880793261) gcd11_12 gcd11_14=gcd11_15 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_16:List BF64:=[elt 0x823ad3e95f1488d0,elt 0xf1482b2b32b1f66f]
private theorem certgcd11_16:combine 0 (elt 11060655827747270277) (elt 13263789235133228358) gcd11_15 gcd11_14=gcd11_16 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_17:List BF64:=[elt 0x24c51608df18e4b3,elt 0xbfafaed3b5f5e214]
private theorem certgcd11_17:combine 1 (elt 152827448699092643) (elt 11060655827747270277) gcd11_14 gcd11_16=gcd11_17 ++ List.replicate 1 0:=by decide +kernel
private def gcd11_18:List BF64:=[elt 0x16608e25e1318b29]
private theorem certgcd11_18:combine 0 (elt 17386193825997911663) (elt 13812450806482723348) gcd11_17 gcd11_16=gcd11_18 ++ List.replicate 1 0:=by decide +kernel
theorem inject11 {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow11:leval ι low11 x=0) (xhigh11:leval ι high11 x=0):x=0:=by
 have xgcd11_0:=lcombine ι 4 1 (elt 1) (elt 14619036158785730155) gcd11_0 certgcd11_0 xlow11 xhigh11
 have xgcd11_1:=lcombine ι 3 1 (elt 1) (elt 9064595368500042247) gcd11_1 certgcd11_1 xgcd11_0 xhigh11
 have xgcd11_2:=lcombine ι 2 1 (elt 1) (elt 5480174212864869083) gcd11_2 certgcd11_2 xgcd11_1 xhigh11
 have xgcd11_3:=lcombine ι 1 1 (elt 1) (elt 835953735020525392) gcd11_3 certgcd11_3 xgcd11_2 xhigh11
 have xgcd11_4:=lcombine ι 0 1 (elt 1) (elt 8268243939243742230) gcd11_4 certgcd11_4 xgcd11_3 xhigh11
 have xgcd11_5:=lcombine ι 1 1 (elt 2545173036145567679) (elt 1) gcd11_5 certgcd11_5 xhigh11 xgcd11_4
 have xgcd11_6:=lcombine ι 0 1 (elt 14916993671587334623) (elt 8843131573479987506) gcd11_6 certgcd11_6 xgcd11_5 xgcd11_4
 have xgcd11_7:=lcombine ι 1 1 (elt 17875262084182868990) (elt 14916993671587334623) gcd11_7 certgcd11_7 xgcd11_4 xgcd11_6
 have xgcd11_8:=lcombine ι 0 1 (elt 6898834533476189375) (elt 9961719910539806926) gcd11_8 certgcd11_8 xgcd11_7 xgcd11_6
 have xgcd11_9:=lcombine ι 1 1 (elt 13985026220269724292) (elt 6898834533476189375) gcd11_9 certgcd11_9 xgcd11_6 xgcd11_8
 have xgcd11_10:=lcombine ι 0 1 (elt 8101910623157764714) (elt 15703238714910749202) gcd11_10 certgcd11_10 xgcd11_9 xgcd11_8
 have xgcd11_11:=lcombine ι 1 1 (elt 11403719108405618378) (elt 8101910623157764714) gcd11_11 certgcd11_11 xgcd11_8 xgcd11_10
 have xgcd11_12:=lcombine ι 0 1 (elt 10434301888308470476) (elt 14786151131577137913) gcd11_12 certgcd11_12 xgcd11_11 xgcd11_10
 have xgcd11_13:=lcombine ι 1 1 (elt 11695632056505358422) (elt 10434301888308470476) gcd11_13 certgcd11_13 xgcd11_10 xgcd11_12
 have xgcd11_14:=lcombine ι 0 1 (elt 5679965049880793261) (elt 15822317619619970842) gcd11_14 certgcd11_14 xgcd11_13 xgcd11_12
 have xgcd11_15:=lcombine ι 1 1 (elt 11285885713999211596) (elt 5679965049880793261) gcd11_15 certgcd11_15 xgcd11_12 xgcd11_14
 have xgcd11_16:=lcombine ι 0 1 (elt 11060655827747270277) (elt 13263789235133228358) gcd11_16 certgcd11_16 xgcd11_15 xgcd11_14
 have xgcd11_17:=lcombine ι 1 1 (elt 152827448699092643) (elt 11060655827747270277) gcd11_17 certgcd11_17 xgcd11_14 xgcd11_16
 have xgcd11_18:=lcombine ι 0 1 (elt 17386193825997911663) (elt 13812450806482723348) gcd11_18 certgcd11_18 xgcd11_17 xgcd11_16
 have nz:ι (elt 1612444959941692201)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 1612444959941692201)*x+0=0 at xgcd11_18
 exact (mul_eq_zero.mp (by simpa using xgcd11_18:ι (elt 1612444959941692201)*x=0)).resolve_left nz
end
end ProximityPrize.SubmissionBinaryLower.B6444Field
end
end
