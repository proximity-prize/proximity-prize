import ProximityPrize.SubmissionBinaryLower.BoostArithmeticQ62
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
open B6444Field Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
private def c0:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private theorem eqc0:labels 4 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private theorem eqc1:labels 4 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private theorem eqc2:labels 4 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89,elt 0x5fdc687806160cd8]
private theorem eqc3:labels 4 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0,0,0,0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9,elt 0x77004cad7d459aab,elt 0xac146d65da91909b]
private theorem eqc4:labels 4 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private theorem eqc5:labels 4 2 low7 high7 (Sum.inr 0)=c5:=by decide +kernel
private def c6:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
private theorem eqc6:labels 4 2 low7 high7 (Sum.inr 1)=c6:=by decide +kernel
private def c7:List BF64:=[0,0,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1,elt 0xe8a5f06766cde030,elt 0xd887bba4c1f98b35,elt 0x8d7639a4ad3a94a8,elt 0xa0afa16bdc1f4f20,elt 0x99cb903d54cae202,elt 0x8f25b1eccb9238e,elt 0x42f5ae8b514a0712,1]
private theorem eqc7:labels 4 2 low7 high7 (Sum.inr 2)=c7:=by decide +kernel
def d0:List BF64:=[elt 0x6832297f7d60019a,elt 0x9faab48ce769bd11,elt 0x7b8c6269b1fadabe,elt 0x1ba3a6eab7e94b23,elt 0xad1ef344b12cc854]
theorem const0_0: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
theorem const0_1: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const0_2: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const0_3: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const0_4: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const0_5: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 1074522060908590840:=by rw[eqc5];decide +kernel
theorem const0_6: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 387041488522666014:=by rw[eqc6];decide +kernel
theorem const0_7: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 5045339243370053203:=by rw[eqc7];decide +kernel
def d1:List BF64:=[elt 0x60d6a3b8be991c01,elt 0xa26a1dfe22d68d31,elt 0x58a5a73b58c49962,elt 0x8fc9a4c6b1229f6e,elt 0xd0c3071a8beb4053]
theorem const1_0: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const1_1: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
theorem const1_2: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const1_3: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const1_4: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const1_5: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 9171667138452022502:=by rw[eqc5];decide +kernel
theorem const1_6: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 8337153309588274670:=by rw[eqc6];decide +kernel
theorem const1_7: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 8339226412449236583:=by rw[eqc7];decide +kernel
def d2:List BF64:=[elt 0x86711028afc37da,elt 0x9dde023456f361e2,elt 0xa0a7c0c7a055a37,elt 0x912bd56e0e7f4b89,elt 0xc43948407f47c065]
theorem const2_0: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const2_1: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const2_2: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
theorem const2_3: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const2_4: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const2_5: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 7881991909562764362:=by rw[eqc5];decide +kernel
theorem const2_6: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 622622259724323154:=by rw[eqc6];decide +kernel
theorem const2_7: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 12458551827283060433:=by rw[eqc7];decide +kernel
def d3:List BF64:=[elt 0xe6291d01d7f07400,elt 0x40827364d0400059,elt 0xe7e67e992582eeb1,elt 0xfc70333c63a5cda6,elt 0xc5eac63bc43723d1]
theorem const3_0: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const3_1: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const3_2: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const3_3: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
theorem const3_4: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const3_5: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 17853402738240792278:=by rw[eqc5];decide +kernel
theorem const3_6: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 7174997710184244808:=by rw[eqc6];decide +kernel
theorem const3_7: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 2434451355739278868:=by rw[eqc7];decide +kernel
def d4:List BF64:=[elt 0x3d11d6a20be56478,elt 0x9893d4b8a1aebec1,elt 0xdf533043ce293268,elt 0xe8e7607bde8f07ba,elt 0xd126ff51c2ada2c0]
theorem const4_0: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const4_1: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const4_2: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const4_3: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const4_4: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
theorem const4_5: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 12691879768217242245:=by rw[eqc5];decide +kernel
theorem const4_6: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 15050033436942468185:=by rw[eqc6];decide +kernel
theorem const4_7: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 2548378003630840658:=by rw[eqc7];decide +kernel
def d5:List BF64:=[elt 0xb5a72d4efd27031b,elt 0x58ec376f2305a8ae,elt 0x56e728c76f0bbe6a,elt 0x301daad8120ef3be,elt 0x1aa4c72b5e6781ca]
theorem const5_0: fixTerm 0 d5 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const5_1: fixTerm 0 d5 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const5_2: fixTerm 0 d5 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const5_3: fixTerm 0 d5 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const5_4: fixTerm 0 d5 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const5_5: fixTerm 0 d5 (Sum.inr 0) = elt 4276081777483313158:=by rw[fixTerm,eqc5];decide +kernel
theorem const5_6: fixTerm 0 d5 (Sum.inr 1) = elt 11631685921788281887:=by rw[fixTerm,eqc6];decide +kernel
theorem const5_7: fixTerm 0 d5 (Sum.inr 2) = elt 6749146947720827536:=by rw[fixTerm,eqc7];decide +kernel
def d6:List BF64:=[elt 0x84378b500bea262e,elt 0xc79721a9aa6b2867,elt 0xb1cbe58d2c04a6b4,elt 0x2de50c49361445f7,elt 0xee7c036a0ba18d6e]
theorem const6_0: fixTerm 1 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const6_1: fixTerm 1 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const6_2: fixTerm 1 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const6_3: fixTerm 1 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const6_4: fixTerm 1 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const6_5: fixTerm 1 d6 (Sum.inr 0) = elt 13765756526496780116:=by rw[fixTerm,eqc5];decide +kernel
theorem const6_6: fixTerm 1 d6 (Sum.inr 1) = elt 6141881015745780695:=by rw[fixTerm,eqc6];decide +kernel
theorem const6_7: fixTerm 1 d6 (Sum.inr 2) = elt 8237651819292886876:=by rw[fixTerm,eqc7];decide +kernel
def d7:List BF64:=[elt 0x1de54302898fe187,elt 0xf56d098ba6a0087c,elt 0x923051ee07f79602,elt 0x8fe591b13cd31dd,elt 0x31e8108bad71d7a2]
theorem const7_0: fixTerm 2 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const7_1: fixTerm 2 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const7_2: fixTerm 2 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const7_3: fixTerm 2 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const7_4: fixTerm 2 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const7_5: fixTerm 2 d7 (Sum.inr 0) = elt 278913601479106957:=by rw[fixTerm,eqc5];decide +kernel
theorem const7_6: fixTerm 2 d7 (Sum.inr 1) = elt 10703953886579992834:=by rw[fixTerm,eqc6];decide +kernel
theorem const7_7: fixTerm 2 d7 (Sum.inr 2) = elt 13711180820464102358:=by rw[fixTerm,eqc7];decide +kernel
def d8:List BF64:=[elt 0x8d0c4287c98e44f7,elt 0x9e053d19ed6072db,elt 0xd03084a9ddc757a0,elt 0xb0b6d795f64f7d41,elt 0x792b2bc850eb3b8]
theorem const8_0: fixTerm 3 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const8_1: fixTerm 3 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const8_2: fixTerm 3 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const8_3: fixTerm 3 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const8_4: fixTerm 3 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const8_5: fixTerm 3 d8 (Sum.inr 0) = elt 2767132655175459316:=by rw[fixTerm,eqc5];decide +kernel
theorem const8_6: fixTerm 3 d8 (Sum.inr 1) = elt 335114514466586329:=by rw[fixTerm,eqc6];decide +kernel
theorem const8_7: fixTerm 3 d8 (Sum.inr 2) = elt 2275674601716742599:=by rw[fixTerm,eqc7];decide +kernel
def d9:List BF64:=[0,0,0,0,0]
theorem const9_0: fixTerm 4 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const9_1: fixTerm 4 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const9_2: fixTerm 4 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const9_3: fixTerm 4 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const9_4: fixTerm 4 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const9_5: fixTerm 4 d9 (Sum.inr 0) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const9_6: fixTerm 4 d9 (Sum.inr 1) = 1:=by rw[fixTerm,eqc6];decide +kernel
theorem const9_7: fixTerm 4 d9 (Sum.inr 2) = elt 4824954489184847634:=by rw[fixTerm,eqc7];decide +kernel
def d10:List BF64:=[0,0,0,0,0]
theorem const10_0: fixTerm 5 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const10_1: fixTerm 5 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const10_2: fixTerm 5 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const10_3: fixTerm 5 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const10_4: fixTerm 5 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const10_5: fixTerm 5 d10 (Sum.inr 0) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const10_6: fixTerm 5 d10 (Sum.inr 1) = 0:=by rw[fixTerm,eqc6];decide +kernel
theorem const10_7: fixTerm 5 d10 (Sum.inr 2) = 1:=by rw[fixTerm,eqc7];decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
