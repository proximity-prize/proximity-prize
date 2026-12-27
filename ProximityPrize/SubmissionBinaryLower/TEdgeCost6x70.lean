import ProximityPrize.SubmissionBinaryLower.CompanionHaX70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointTiny73
open B6444Field Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
private def c0:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73,elt 0xe50fb9e2a4a1585f]
private theorem eqc0:labels 5 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78]
private theorem eqc1:labels 5 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b]
private theorem eqc2:labels 5 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89,elt 0x5fdc687806160cd8]
private theorem eqc3:labels 5 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0,0,0,0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9,elt 0x77004cad7d459aab,elt 0xac146d65da91909b]
private theorem eqc4:labels 5 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[0,0,0,0,0,elt 0x6b9d10bc0849a491,elt 0xb8164c322bb86b07,elt 0x2b090f0d9f704d9b,elt 0xb4b4c37e46962c2f,elt 0xbca12b0be5be4884,elt 0xd9aafdbe1a31aa45,elt 0x586495bd4905f400,elt 0xd3961010f632ef35,elt 0xfa345bb09a6a9cb4]
private theorem eqc5:labels 5 2 low7 high7 (Sum.inl 5)=c5:=by decide +kernel
private def c6:List BF64:=[elt 0x6b8b66eef6d71cca,elt 0x1bb4f7e6b9742755,elt 0xf1ab938f6a638137,elt 0x2c1160998e7186d5,elt 0xd89819d6f9e22c48,elt 0x159a480695640ab6,elt 0xcfd220e94e51fc6d,elt 0xcc1d7b1b6e954c12,elt 0x95f00abaa9ed28,elt 0x9da14644b4fe64b4,elt 0xefc628f505675bd7,elt 0x15fead9f53171910,1]
private theorem eqc6:labels 5 2 low7 high7 (Sum.inr 0)=c6:=by decide +kernel
private def c7:List BF64:=[0,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
private theorem eqc7:labels 5 2 low7 high7 (Sum.inr 1)=c7:=by decide +kernel
private def c8:List BF64:=[0,0,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1,elt 0xe8a5f06766cde030,elt 0xd887bba4c1f98b35,elt 0x8d7639a4ad3a94a8,elt 0xa0afa16bdc1f4f20,elt 0x99cb903d54cae202,elt 0x8f25b1eccb9238e,elt 0x42f5ae8b514a0712,1]
private theorem eqc8:labels 5 2 low7 high7 (Sum.inr 2)=c8:=by decide +kernel
def d0:List BF64:=[elt 0x2718369acf3cdc44,elt 0xf5f1b228861d2da8,elt 0x9932c18491918b35,elt 0xf8355e8d001a7a12,elt 0xdc7dc25d3d55827,elt 0x225cae1e5e1e0daf]
theorem const0_0: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
theorem const0_1: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const0_2: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const0_3: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const0_4: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const0_5: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const0_6: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 5284873151058028868:=by rw[eqc6];decide +kernel
theorem const0_7: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 9661241923344332626:=by rw[eqc7];decide +kernel
theorem const0_8: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 3111936117581452816:=by rw[eqc8];decide +kernel
def d1:List BF64:=[elt 0x9f89dac2d4f1911b,elt 0x289c1dea5bc508f0,elt 0x8502b2e0f37be9c3,elt 0x51b36a7f24f2b1ab,elt 0xa7ce398d17f52f5,elt 0xeeeb56026a350830]
theorem const1_0: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const1_1: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
theorem const1_2: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const1_3: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const1_4: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const1_5: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const1_6: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 4525450624038210117:=by rw[eqc6];decide +kernel
theorem const1_7: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 11295569835831173907:=by rw[eqc7];decide +kernel
theorem const1_8: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 16286818541440127772:=by rw[eqc8];decide +kernel
def d2:List BF64:=[elt 0xfb1ca7cbd5ab74b3,elt 0xdeca8e81ad8a7ef6,elt 0x66d975e1145f8aeb,elt 0xc6052544fa7516a,elt 0xe6e804b3030d5bf1,elt 0x4353023eed1c27cc]
theorem const2_0: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const2_1: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const2_2: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
theorem const2_3: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const2_4: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const2_5: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const2_6: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 3075520479859117194:=by rw[eqc6];decide +kernel
theorem const2_7: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 9116415853257201863:=by rw[eqc7];decide +kernel
theorem const2_8: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 4826219093100286082:=by rw[eqc8];decide +kernel
def d3:List BF64:=[elt 0x24f72c46b3ae3310,elt 0x2c49c79540115b10,elt 0x6f140733dcb6f366,elt 0x5a3210902c983afe,elt 0xa0f5343b98dc3e61,elt 0x8495e5df2c2ba767]
theorem const3_0: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const3_1: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const3_2: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const3_3: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
theorem const3_4: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const3_5: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const3_6: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 17722049729336737113:=by rw[eqc6];decide +kernel
theorem const3_7: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 4149211038770109193:=by rw[eqc7];decide +kernel
theorem const3_8: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 4679455265279132497:=by rw[eqc8];decide +kernel
def d4:List BF64:=[elt 0xffd033c34d54351f,elt 0x67a07c53760a0ed3,elt 0x6be239c732abee2c,elt 0xc264b92037838399,elt 0xf2694f398e03147,elt 0xde8de4e756932bfc]
theorem const4_0: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const4_1: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const4_2: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const4_3: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const4_4: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
theorem const4_5: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const4_6: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 9152781441111352397:=by rw[eqc6];decide +kernel
theorem const4_7: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 5843246549007903139:=by rw[eqc7];decide +kernel
theorem const4_8: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 5183357211619902678:=by rw[eqc8];decide +kernel
def d5:List BF64:=[elt 0x6358249561662ec5,elt 0xba5a1f004d712ec8,elt 0xfc487f176d1650b3,elt 0x17d48b7de99f5f1,elt 0x8033b00bbce221e0,elt 0xf81e48e803e9da9e]
theorem const5_0: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const5_1: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const5_2: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const5_3: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const5_4: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const5_5: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 5)) = 1:=by rw[eqc5];decide +kernel
theorem const5_6: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 15160021135821277531:=by rw[eqc6];decide +kernel
theorem const5_7: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 861329631678935818:=by rw[eqc7];decide +kernel
theorem const5_8: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 13094298359622854814:=by rw[eqc8];decide +kernel
def d6:List BF64:=[elt 0x3bce3d4611dd2917,elt 0x9427863e0fa7b1c8,elt 0x32b06582305d6e96,elt 0xde607acbf8966ca,elt 0xde5361fec058907c,elt 0x22034393e4d06243]
theorem const6_0: fixTerm 0 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const6_1: fixTerm 0 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const6_2: fixTerm 0 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const6_3: fixTerm 0 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const6_4: fixTerm 0 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const6_5: fixTerm 0 d6 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const6_6: fixTerm 0 d6 (Sum.inr 0) = elt 4800830744747395550:=by rw[fixTerm,eqc6];decide +kernel
theorem const6_7: fixTerm 0 d6 (Sum.inr 1) = elt 17791334446332098663:=by rw[fixTerm,eqc7];decide +kernel
theorem const6_8: fixTerm 0 d6 (Sum.inr 2) = elt 17519912406079907498:=by rw[fixTerm,eqc8];decide +kernel
def d7:List BF64:=[elt 0x685ee1df5989010,elt 0x86ac1b04ea82b307,elt 0x10c7b2ff797b7dd2,elt 0x75c43da96d4a7618,elt 0x7a054f3beb9ee554,elt 0x9e851bbec6bc545]
theorem const7_0: fixTerm 1 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const7_1: fixTerm 1 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const7_2: fixTerm 1 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const7_3: fixTerm 1 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const7_4: fixTerm 1 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const7_5: fixTerm 1 d7 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const7_6: fixTerm 1 d7 (Sum.inr 0) = elt 10614108507646113532:=by rw[fixTerm,eqc6];decide +kernel
theorem const7_7: fixTerm 1 d7 (Sum.inr 1) = elt 257664181066501583:=by rw[fixTerm,eqc7];decide +kernel
theorem const7_8: fixTerm 1 d7 (Sum.inr 2) = elt 12353974386161777738:=by rw[fixTerm,eqc8];decide +kernel
def d8:List BF64:=[elt 0xdbc18fe0f78aea3e,elt 0x482ec6d99b1dbd3d,elt 0xc1f61193ec427ae,elt 0x860a803520786815,elt 0x6f8f02a6a58b7a6,elt 0xd18e457110cc0a67]
theorem const8_0: fixTerm 2 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const8_1: fixTerm 2 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const8_2: fixTerm 2 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const8_3: fixTerm 2 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const8_4: fixTerm 2 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const8_5: fixTerm 2 d8 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const8_6: fixTerm 2 d8 (Sum.inr 0) = elt 13581380411741142073:=by rw[fixTerm,eqc6];decide +kernel
theorem const8_7: fixTerm 2 d8 (Sum.inr 1) = elt 12713593476838091707:=by rw[fixTerm,eqc7];decide +kernel
theorem const8_8: fixTerm 2 d8 (Sum.inr 2) = elt 10466590573335080916:=by rw[fixTerm,eqc8];decide +kernel
def d9:List BF64:=[elt 0xee66cdee688459b7,elt 0xadbc7bced4dcba2e,elt 0xe7305e7c6be87ed0,elt 0x25d7aa4ab81470fd,elt 0x73db04b4126ec5c3,elt 0xb0113a5eb9a2bca6]
theorem const9_0: fixTerm 3 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const9_1: fixTerm 3 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const9_2: fixTerm 3 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const9_3: fixTerm 3 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const9_4: fixTerm 3 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const9_5: fixTerm 3 d9 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const9_6: fixTerm 3 d9 (Sum.inr 0) = elt 3473336957705789380:=by rw[fixTerm,eqc6];decide +kernel
theorem const9_7: fixTerm 3 d9 (Sum.inr 1) = elt 4116110844096889555:=by rw[fixTerm,eqc7];decide +kernel
theorem const9_8: fixTerm 3 d9 (Sum.inr 2) = elt 16275509821378468936:=by rw[fixTerm,eqc8];decide +kernel
def d10:List BF64:=[elt 0x7cea5ff535288481,elt 0xfb20551141ae228c,elt 0x33c4b8c899a97d62,elt 0x1769d3ac2f4a3046,elt 0x4ebe753ad51d402,elt 0x29543a9aee6205]
theorem const10_0: fixTerm 4 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const10_1: fixTerm 4 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const10_2: fixTerm 4 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const10_3: fixTerm 4 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const10_4: fixTerm 4 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const10_5: fixTerm 4 d10 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const10_6: fixTerm 4 d10 (Sum.inr 0) = elt 7998894775474008379:=by rw[fixTerm,eqc6];decide +kernel
theorem const10_7: fixTerm 4 d10 (Sum.inr 1) = elt 17557531421723745544:=by rw[fixTerm,eqc7];decide +kernel
theorem const10_8: fixTerm 4 d10 (Sum.inr 2) = elt 16799278633626733949:=by rw[fixTerm,eqc8];decide +kernel
def d11:List BF64:=[0,0,0,0,0,0]
theorem const11_0: fixTerm 5 d11 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const11_1: fixTerm 5 d11 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const11_2: fixTerm 5 d11 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const11_3: fixTerm 5 d11 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const11_4: fixTerm 5 d11 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const11_5: fixTerm 5 d11 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const11_6: fixTerm 5 d11 (Sum.inr 0) = 0:=by rw[fixTerm,eqc6];decide +kernel
theorem const11_7: fixTerm 5 d11 (Sum.inr 1) = 0:=by rw[fixTerm,eqc7];decide +kernel
theorem const11_8: fixTerm 5 d11 (Sum.inr 2) = 1:=by rw[fixTerm,eqc8];decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointTiny73
