import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
set_option Elab.async false
set_option linter.all false
private abbrev _zz4 {a b c d:Prop} (x:a) (y:b) (z:c) (w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionPb70
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGAgy,jGAgz,jGLL,jGAg0,jGAg1,jGAg2,jGAg3,jGAg4,jGAg5,jGjV].getD i jGAgy) (fun i=>[(wA0),(wWg),(wKD),(wB1),((fun t=>jD (t%268435456) (t >>> 28))),(wIp),(wU2),(wNw),(wBI),(wVC),(wFg),(wIc),(wKF),(wAt),(wSq),(wGA),(wAc),(wEr),(wLe),(wTq),(wBu),(wOR),(wIY),(wHt),(wBx),(wSw),(wUj),(wBz),(wDf),(wGa),(wFx),(wZU),(wMC),(wLU),(wLQ),(wPM)].getD i (wA0)) (wA0) 6 4 6
set_option maxHeartbeats 14000000 in
private theorem uDwH {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0<= i)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZH0 a i m π₀)
 (b9:bZm l i m)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (f4:bZKZ k l s a o z i b v)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (b2:bZAY a z)
 (f9:bZDa k l o)
 (a2:bZGp a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (upU:bZn s)
 (ugo:bZAA a z)
 (pluspbc129:bZGK o)
 (pluspbc31:bZMM T a o)
 (pluspbc78:bZOM R)
 (pluspbc8:bZIn a R i k T v o d)
 (pluspolar62:bZM o g m i a R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebV k l s a d o z i b yy R H T v g e m π₀ xr yr rA)
   jFF7
  (jP 36 (bKA 0x6cd292c58eb368c13273c44c341314e5830e12e274ecff944f09c079b702de191fed2c5951e04fd3dafd21c00da9c29cb6ca1cc3d4d9afe84ce97e5aa788fca7808f0f0076d602dc461be66738d713a44c098dd086278058971821ece67db41e08c93a3b22560d91e499b8d1c5e2681a0a83e21f80c247190366733ee41f81ac86e83f26ac1ca1cf013edbb5fd6a0067b4039730d419786ad2506dd4b594ce978271fc6dc0476ac073ca02dc49179269b1c21049e22980c413c2a715c0c03804b61b857b3a5f638d06463a14e06b41f9be92c58eb368c13273c44c341314e5830e12e274ecff944f05c079b702de191fd62c884fced75d285123c5f4b85d730399d6f1c9cb67e5016e161dea3c09fa7b5fa43801b1a01a16d943987a61b260394b61d5e6911f94f011e0e00ecc605b88c37c0c804ffcc01248eea169890c4943b885aa8d8428b9cc283a3d1cf38bcf98ac9e42f8eb016e02d27262809e02fcbd54408e88ba2514b010a234a73f93d2b08e0378bcc02dc038ce483a13b809fa7b5fa43826690858a1c63c43d17c34d2040f6684eb78fca7808f070ccc605b80819ca8962734d8e10824f114c06209e1538ae0601c025b0dc2bd9d6fa0c8c7422c0d0d8f60fcdf4b2135aa5099c81381e718468388e2990031cef0f711cc14f80a2a4706a2758b1adf5fc102b3800107e0223f060969d0fd475a7b5c05bc2d338ae2bb80049dccbe3b02b1d02d201d0fd475476980b78585f968a770002278d805612b01280c101d0fe911a4737d60b0af6a52ad2a2c58b013ebcd1f64cd3f16c21824f98568f9863adf1753f86bda305e013d39fa016e2013ee22b9c3aff018924e2c0811c958b0d9fcd7992491ecb192ee13d9d5eb88e6011cf880b70a47e4ac5951e04fd3dafd21c00da9c29cb6ca1cc3d4d9afe84ce97e5aa788fca7808f0710f6d602dc461b9be027db76bfad400cf68072e61a832f0d5a4a0dba96b299d2f04e3f8db808ecd86ade5016e248bc9699265e141ac65c278104ba5b39bf20f14e28c92d93035e018291a1509e2153b8020ae19c39833209e2248661dece6fe2217c6d11381b83f1ded0701f184f131707903e24b1a8838e77c89c18f09198ccc4fb0b02f32f0a0aa0044e32b3f8a61b0ae6737ed64f0d14562b57d0500f69b1c2083385480311382a712e0300b00da0ae15ece97d8e341918e845814fa0fc0e55) (bKA 0x29116ab092f8c406700814822d090b80e668001d7f90a781278611f8cd22564b2526013e6135a4c1ec00203246514cea79d712aec39dc4d81af014448f0f04f5265c58b05faed9e1c09c234d0e0e5c9d1e8b6c4603bf3202dc2a8ba2bfb3639190141130449042aa9d1f67c08c077d37016e1643d2c1023a9e1609e09bc1283a2c9598c0d80498d178d3b8011012a04af8ca39d2a0e599d5fcef04b316240ab309cb3c5fd00b02c90a22758b04977a603c6581130c06b3abfc08c8bb5582273ca2604b7081d71a405228b5e757fa0694bb6e02de13bfe64358962ca7f10846461dded20c8dbb3a9e671a9917c4fe253e406bc337bcd85954711823a280d01b3d2f0946800a70352753d471a851471434117874ef8932d2c5824bbdb01e32c0098b19d2fe1c62015db2c1139ea5cc575cfc1a010b8241602e25c3438ce77d733023163cac15b7ef0960047381058b04a44521253579cefa3851408a4671478b060d7b025d426b0cf24703e07a4e07a2e8eada73b938dd238804f1ef016e1ab3c802de083b5127742e8212d9ce77f61b40b851e4ab21009bc04192383713973828ea7c062473cb024c7949ac2017e8e02bd01f647823947dc674b979472d69193822e01c671c1a09ee5f974c19a140458f0a5c4821405d613a3c883ed180efc06b860bfc256c6161e6e2e1638ce8fb070be31940b024f0996eb16400973b9b5303631857831701dd759d9d6f2b455277013dcc4e05b80821c887a27b550f014e0e53e55c15c4ac18c24e73dc2bb0ec02c96e84e3a7dfbaa4a117ab0e800023abb73c02dc4d57ca2614ab3dc1739c170af86c1357d9d2f8f36b2b91587675f035e19a9c4c29567b82e7382e15f0d826afb3aded65722b0ecebe71e05bc3353cc8472b01b2a95e62d8f6d06da31ac0358a1f748844db00de374ae75bdee72668c54af0db4068fb9b6e06bc534fc494aa0097ecc700be48f649f0ca32620ec749b8b8ec3b06408b80831c706c27331a5d8c8cbb0a8c611044430763adfce9b0540e022f0b12e43))
  (_zz8 (_zz6 a6 I w A b5 h4) (_zz7 h8 b0 b3 x V c7 h) (_zz6 Q f0 M h6 y b7) (_zz7 e7 rowX63 b9 e1 N f1 B) (_zz6 d6 p j e4 f4 a4) (_zz7 L a9 b2 f9 a2 G a0) (_zz7 old62 ubn ubd ueY ucO ucf upU) (_zz7 ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62))
  (by decide +kernel)
private def bKB:=tree85 jP (fun i=>[jGAg6,jGAg7].getD i jGAg6) (fun i=>[(wbu),(wWe),(wId),(wWg),((fun t=>jD (t%268435456) (t >>> 28))),(wA),(wDg),(wIX),(wGB),(wPg),(wKO),(wLe),(wOG),(wLk),(wVU),(wJn),(wFY),(wNZ),(wRk)].getD i (wbu)) (wbu) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDwI {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0<= i)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (P:0<= a)
 (h4:0<= a-z)
 (r:0<= z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZEV i e m π₀)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:bZ9 xr yr)
 (p:0<= -xr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (b2:bZAY a z)
 (f9:bZDa k l o)
 (a2:bZGp a o R rA)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (upU:bZn s)
 (pluspbc129:bZGK o)
 (pluspbc31:bZMM T a o)
 (pluspbc8:bZIn a R i k T v o d)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebV k l s a d o z i b yy R H T v g e m π₀ xr yr rA)
   jFF8
  (bKB 0x11a709007eab809e08e8c0d80415c4570138f039ec808ecf90d88e08f80921c88784f0a834240438c1dec8a902502268913d8c12ca06e7e75ff5455ebff22c0d70de5d62c4c023dd3a4704728300e07407661bc11c63c1e46a5be0ebd9d7f07c57bab1f479b880b711e3c50047beeb50d49073f0521386a113835c15653062eb0aef33afe93179d69f1aec8902dc4787c047afa6062b1b070b061d0b15051a5efacebf608fa8fb4d6c0b70d5fe60379ceb0d8100278439c3139e8261090cebf1bc2aece7047c0488e4439278963fa80784a9e159a01960cd6066a33345825688bd6841ce9ff7823eeb3a9e1311e087c072d23c4b2769489e898451723e42668fb496130903098cab3a7f4853c357e6a2e2376c9c06bc3e77801bcee8224f73170b85df2e277235548e8ea74945caad9dca0c10f0ddbc9a22453c8e32008695c921b84bf02fe32f3a7f5255e6a7810043b2406bc3b67321a4d888bbb0a8c611004630763b1fce7b0540e021f0b17e7524803f5372602006063810e478c4310d0792107679de6b169811f012638f0ec9ed09cea6ed3c04c03c1bc15c6ac26026118c26eea26e0c474fc47ce9861ace7811f8829f33a9b69c04807018f6602c1c8f80c71376848711d3f1ce62dc60b9ce047e1e2bd4a0b160a5c29e1ac31c1dc6ec24b604b70a0244de34c2a4440e75be61c65bc143cc53f0c240b788e9e848c632103be3c01e11e1c3003675bf3c35c08e05ec15a3c1642a00c5f6162cee25c133846db8975a46b3a7ec70119f61016f098fcee25c1338122a2e3a0e15d69020bce9fb1c0467d8405bc2e3782c854018bd0043881dc0edf005f23a359334099f9d3f266d0ab04fc0410e343427a56a456a5a11609d0022eb6ce97c43c138a324b24c0d78060a468544e7ab80010e0bc5380f74e33dcb0144da74bc295f2445002bc4f035e1b0bc8ad4b44f0049c6566f14c261dcce97dac5e1228ac52afa0a07cf3300024c8a81572a2ac85a1600496ce97a3276488ac03385606bc3617a04143312892bb070f0b180259d6fe08f08702304fe1487c03f80a71268bea64ca94f33abfc5a88a09f8480e3d)
  (_zz8 (_zz5 a6 I w A b5) (_zz6 P h4 r h8 b0 x) (_zz6 V c7 h Q f0 M) (_zz6 h6 y b7 e7 rowX63 e1) (_zz6 N f1 B d6 p j) (_zz6 e4 a4 L a9 b2 f9) (_zz6 a2 a0 old62 ubn ubd ueY) (_zz6 ucO upU pluspbc129 pluspbc31 pluspbc8 bad62))
  (by decide +kernel)
private def bKC:=tree85 jP (fun i=>[jGAg8,jGAg9,jGHL,jGAhA,jGAhB].getD i jGAg8) (fun i=>[(wWq),((fun t=>jD (t%268435456) (t >>> 28))),(wGA),(wI6),(wHY),(wSH),(wDN),(wVx),(wKl),(wLY),(wLe),(wKt),(wCM),(wBI),(waZ),(wPg),(wBE),(wBk),(wCA)].getD i (wWq)) (wWq) 6 3 5
set_option maxHeartbeats 14000000 in
private theorem uDwJ {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (P:0<= a)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZEV i e m π₀)
 (b9:bZm l i m)
 (e1:bZBd s yy π₀ d o T)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:0<= xr-yr)
 (p:0<= -yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (f4:bZKZ k l s a o z i b v)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (b2:bZAY a z)
 (f9:bZDa k l o)
 (a2:bZGp a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ubd:0<= -b)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (upU:bZn s)
 (ugo:bZAA a z)
 (pluspbc129:bZGK o)
 (pluspbc31:bZMM T a o)
 (pluspbc78:bZOM R)
 (pluspbc8:bZIn a R i k T v o d)
 (pluspolar62:bZM o g m i a R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebV k l s a d o z i b yy R H T v g e m π₀ xr yr rA)
   jFF9
  (bKC 0x2656b12183011550f8d78de05c0b8a60cc071c3f02e1bc15849f626d2ff3a7fd813764beef018f10e5d455e78fb89ae1a835120e3f02904e0d411381ae0558a6062d5854bccea7d26cd3d912063c498f1aa3f17c740c061586c0e0b030741615028a97a759d4f6323dad818f0e21e84712232a3a0c1b1d049e11b507799a8b4145a2acbf42657aa2d1d0f60634ef3028b791540d388c12780f62480aa1e3753ad83c31ab9a010d386906933478691ad13403444139cef6482df13571191049e223fa700ae55f09ed3261e00a2260120122080485248582605234a08a439fa90b3abe416235326409b89cee4e957739cf066020027421c706239d013043219d4f1bd0e704de02449221d87cab938b5983010243a7fc58e71803dbeed0e9ff1639c600e674d8c515571e2103bca782fad924682cb39de7692ebe04de152f914abb041d8087c635c108c415ece77924ec13815f80832460621f2325eb4c18548f9702c2535c210ac5c1dc8114b9d2fb9c6c200c7856af523e1780b8d1c130901380b917813917a1040d09d2f2f76c8031e1aa7a5ba2d6abfd504053c386aa9657509095a538bcae5be424450f1bf85af80712888761ec182a23e5c06f1d8c8020862798ae81010329397f3097cae1d9f6c180c78706ea88f9701bc76320004781e62fa04040cc4e5fcc25f2b86e7db06031e1c1ba46248733a7e07937609fc143f60c05238c65e49b0f3480a39cdf3ed93093b4063c03092382c0f148e319764488798b01e49002196737cfb64c24ed018f0b51d3a18303520e82127821c48664010bb17069b418081dc9cbf99cdedf07d64018f0e8dcd483a0849e087121990b306c571a6d0602077272fe6737b7c1f590063c3a3748c490e674fc3f464c1278287e6a41c31c42127822c1a029818e4f15395c180e025b2b8ef6747d8eec704de1e9bd8c6a5c683b3ab1c5103580ccf6621435fa2104063a58c75be25eaac70333825f018748f1183e717346d08ad5dc82ef3130b79e86413b29260b5ee5be7608beee11be01c6a1c1b87f6ad9d1d18867059e0f4c2f488cc003a0074533831f22d680ec00e8e6f9e874cc91db0e8c167812f8a05f7b03d4ffc31e23803027e0b389665420d7221c3631e27fce7fdfe0b3c31e53811f87e4f69830551f178171a2834ecdc0b820af422ae74bd7bb63018f0b07caa3e2f02e22c84862c47cd7837082bd1061be74bd7becc063c32176de9bdf857dc7680f0b681b01b0857d115f494711da357de0afb39de44b9284e09c289896cafb829bf9651818f01a74951843c23e2485e138b8418063a6c22b6263a3ed3cd70f80958a97047e028a91e1c878954662ce280b031ed7a8bf366a48e7fdbd95e9e70b3831c12f8660e53)
  (_zz8 (_zz6 a6 u I w A b5) (_zz7 P h4 h8 b0 b3 x V) (_zz7 c7 h Q f0 M h6 y) (_zz7 b7 e7 rowX63 b9 e1 f1 B) (_zz6 d6 p j e4 f4 a4) (_zz7 L a9 U b2 f9 a2 G) (_zz7 a0 old62 ubd ueY ucO ucf upU) (_zz7 ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62))
  (by decide +kernel)
private def bKD:=tree85 jP (fun i=>[jGAhC,jGAhD,jGHL,jGAhE,jGAhF,jGAhG,jGAg8,jGAhA].getD i jGAhC) (fun i=>[(wAX),(wIm),(wZa),(wKq),(wPg),(wZk),(wJu),((fun t=>jD (t%268435456) (t >>> 28))),(wF7),(wGQ),(wMO),(wCO),(wBj),(waa),(wDH),(wWq),(wKt)].getD i (wAX)) (wAX) 6 3 5
set_option maxHeartbeats 14000000 in
private theorem uDwK {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (r:0<= z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZEV i e m π₀)
 (b9:bZm l i m)
 (e1:bZBd s yy π₀ d o T)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:0<= xr)
 (p:0<= -yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (f4:bZKZ k l s a o z i b v)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (b2:bZAY a z)
 (f9:bZDa k l o)
 (a2:bZGp a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ubd:0<= -b)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (upU:bZn s)
 (ugo:bZAA a z)
 (pluspbc129:bZGK o)
 (pluspbc31:bZMM T a o)
 (pluspbc78:bZOM R)
 (pluspbc8:bZIn a R i k T v o d)
 (pluspolar62:bZM o g m i a R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebV k l s a d o z i b yy R H T v g e m π₀ xr yr rA)
   jFGA
  (bKD 0xc2616e62b115571e2103bca782fad964482cb39de7692ebe04de1543ce10a96808e400601f8785d0c1f117cd9a903a3e69f5827f0b9fed3012a3b1780b8684834e3e137070002bc842ee74bebe8d80b5de382f564688c72b01dd4159e61d855f3f8660966fe160372df2cd42bace11be0248a1c1d1fcac8c2a47cb81bc76320082f89e679020207c4e5fcc2be3b05d3b60c063c36672a23e5c06f1d8c8000ae1781e6b90202060272fe612f8dc174ed83018f0e97c94a449c203c53c00a024384f853d53e21d3c250a006737d42e15201afca03c4cb6093c06212444d3f1f1526e0918231d3b0c5ac66731f794d3e6b87e092b1a9708df014550e0e8fd2948938a038cf0050121c188e2623216081d01d40e9e2500e8488e72fc62242430783cd01c4cb6093c061d250593f8c56aaa3e02680202701740d1f045f8917de8ce03c1da4142fce9f917dcaee08bf047e2237cad0c2a47cb81bc76320082f89e679020207c4e5fcc7b1afb6c1758c063c36672a23e5c06f1d8c8000ae1781e6b90202060272fe63b8cbedb05d63018f0e97ce4612200a0ac9d68e6fa257cd61c3387e08fc25576cabdd2c52a4d110034063e18e163420071cca32858299b39de62053f0a10a6f82df0168490114ff35a83080c01ceafdc4e297980493cad400ceafd898a3c6012479a957c20f2380ef847704fe08ec09f891d0481221ee51dc851a8d70491579d4f752530c507826f0145495154fec114abb041d8087c635c3088415ece77924ec13815f80832460627ec0c25042c40ed7d93cc601347c17ab6a3384ea5470754a80b3c059c42cc8e2f642271b026ee268a71d1fc4a22e730e09fc0599244463f912a2aaa3188081d8278539c18a7890a020a1339de2419538c09c0d4093c38378ce572615641f0ad840c502f0b065a21e03851539de39a55812405e103047e1e17e632a1a2588e0528490a192c8082d865d830e7fa908d0a23d8b84b017a8b09823f1009eb50dc8416bf25a0073fd38880d16c1b87824093c281f8c72bc77a0b384fc53efef04fa3a3854339de3b031c5dd4613f047e1a8bca452aec107604f8ce747927d9f2082c59cef24118d8ed382d024f0d03da7948bd60c02fe0e60b90d408e4028e0e616b00a388bb90780a0185273be7c0fe1a74d430240386e2661424f)
  (_zz8 (_zz6 a6 u I w A b5) (_zz7 h4 r h8 b0 b3 x V) (_zz7 c7 h Q f0 M h6 y) (_zz7 b7 e7 rowX63 b9 e1 f1 B) (_zz6 d6 p j e4 f4 a4) (_zz7 L a9 U b2 f9 a2 G) (_zz7 a0 old62 ubd ueY ucO ucf upU) (_zz7 ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwL {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (P:0<= a)
 (h4:0<= a-z)
 (r:0<= z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZEV i e m π₀)
 (b9:bZm l i m)
 (e1:bZBd s yy π₀ d o T)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:bZ9 xr yr)
 (p:0<= -yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (f4:bZKZ k l s a o z i b v)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (b2:bZAY a z)
 (f9:bZDa k l o)
 (a2:bZGp a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ubd:0<= -b)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (upU:bZn s)
 (ugo:bZAA a z)
 (pluspbc129:bZGK o)
 (pluspbc31:bZMM T a o)
 (pluspbc78:bZOM R)
 (pluspbc8:bZIn a R i k T v o d)
 (pluspolar62:bZM o g m i a R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 obtain d6|d6:=d6
 .exact uDwJ a6 u I w A b5 P h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 .exact uDwK a6 u I w A b5 h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
set_option maxHeartbeats 14000000 in
private theorem uDwM {k l s a d o z i b R H T v g e m π₀ yr:ℤ}
 (I:0<= -i+e)
 (e0:0<= 1-e)
 (w:0<= H)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZEV i e m π₀)
 (B:bZl l a o R g yr)
 (p:0<= -yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (f4:bZKZ k l s a o z i b v)
 (a4:bZIF k a z i b H v)
 (old62:bZJu k a d o i T v)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (pluspbc8:bZIn a R i k T v o d)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebS k l s a d o z i b R H T v g e m π₀ yr)
   jFGB
  (jP 22 (jP 24 (jD 1196944 0x24e430abb303bd000004e6407b0627399111e7e3991bc0b7) (jD 1323667 0x2d007d1318080cc018e0139c30003c32ca0d413a479f106063)) (jP 23 (jD 262534 0x4d67a3b02d) (jD 1339790 0x260079fe54a26040018708b807fb2291428282041ea91702f)))
  (_zz4 (_zz6 I e0 w h4 h8 b0) (_zz7 x V h Q y b7 rowX63) (_zz6 B p j e4 f4 a4) (_zz7 old62 ubn ubd ueY ucO pluspbc8 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwN {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (e0:0<= 1-e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (P:0<= a)
 (h4:0<= a-z)
 (r:0<= z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZEV i e m π₀)
 (b9:bZm l i m)
 (e1:bZBd s yy π₀ d o T)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:bZ9 xr yr)
 (p:0<= -yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (f4:bZKZ k l s a o z i b v)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (b2:bZAY a z)
 (f9:bZDa k l o)
 (a2:bZGp a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (upU:bZn s)
 (ugo:bZAA a z)
 (pluspbc129:bZGK o)
 (pluspbc31:bZMM T a o)
 (pluspbc78:bZOM R)
 (pluspbc8:bZIn a R i k T v o d)
 (pluspolar62:bZM o g m i a R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 obtain ubd|ubd:=ubd
 .exact uDwL a6 u I w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 .exact uDwM I e0 w h4 h8 b0 x V h Q y b7 rowX63 B p j e4 f4 a4 old62 ubn ubd ueY ucO pluspbc8 bad62
set_option maxHeartbeats 14000000 in
private theorem uDwO {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (e0:0<= 1-e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (P:0<= a)
 (h4:0<= a-z)
 (r:0<= z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZEV i e m π₀)
 (b9:bZm l i m)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (f4:bZKZ k l s a o z i b v)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (b2:bZAY a z)
 (f9:bZDa k l o)
 (a2:bZGp a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (upU:bZn s)
 (ugo:bZAA a z)
 (pluspbc129:bZGK o)
 (pluspbc31:bZMM T a o)
 (pluspbc78:bZOM R)
 (pluspbc8:bZIn a R i k T v o d)
 (pluspolar62:bZM o g m i a R)
 (bad62:14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v<0) : False:=by
 rcases p with p|p
 .exact uDwI a6 I w A b5 P h4 r h8 b0 x V c7 h Q f0 M h6 y b7 e7 rowX63 e1 N f1 B d6 p j e4 a4 L a9 b2 f9 a2 a0 old62 ubn ubd ueY ucO upU pluspbc129 pluspbc31 pluspbc8 bad62
 .exact uDwN a6 u I e0 w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubn ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
set_option maxHeartbeats 140000000 in
private theorem uDwG {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (e0:0<= 1-e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (P:0<= a)
 (h4:0<= a-z)
 (r:0<= z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (f4:bZKZ k l s a o z i b v)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (b2:bZAY a z)
 (f9:bZDa k l o)
 (a2:bZGp a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (upU:bZn s)
 (ugo:bZAA a z)
 (pluspbc129:bZGK o)
 (pluspbc31:bZMM T a o)
 (pluspbc78:bZOM R)
 (pluspbc8:bZIn a R i k T v o d)
 (pluspolar62:0<= 2*o+4*g-3*m\/0<= o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R):
 0<=14*k-8*s+6*a-12*d+10*o-12*z+74*i-18*b+1*H-10*T+12*v:=by
 by_contra! bad62
 obtain rowX63|rowX63:=rowX63
 .exact uDwH a6 I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 N f1 B d6 p j e4 f4 a4 L a9 b2 f9 a2 G a0 old62 ubn ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 .exact uDwO a6 u I e0 w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 N f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubn ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=14*k-8*s+6*a-12*d+10*o-12*(a%2)+74*i-18*b+1*H-10*T+12*v:=by
 have old62:=row_b r pr
 simp only[grade] at old62
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine uDwG (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r18 r25 r43;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - tx;omega
 .clear * - tz;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pb;omega
 .clear * - pe;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r18 r30 r32;omega
 .clear * - eu na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - old62;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r11;omega
 .clear * - r32 r30 r18 na;omega
 .clear * - r32 r30 r18 na;omega
 .clear * - r32 r30 r18 na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu na;omega
 .clear * - ;omega
 .exact Or.inr (r64pb r pr)
 .clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPb70
section ProofsCompanionHaX70
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKE:=tree85 jP (fun i=>[jGAhI,jGjW].getD i jGAhI) (fun i=>[(wa3),(wJO),(wT2),((fun t=>jD (t%268435456) (t >>> 28))),(wMB),(wE),(wIe),(wOh),(wUg),(wW1),(wAe),(wEh),(wA6),(wAv),(waT),(wYM),(wVs),(wFb),(wI2),(wVQ),(wHJ),(wYz),(wKz),(wAV),(wS3),(wMh),(wIJ),(wQV),(wXc),(wIH),(wN7),(wAS),(wGX),(wDX)].getD i (wa3)) (wa3) 7 1 6
private def bKF:=tree85 jP (fun i=>[jGjX,jGAhJ].getD i jGjX) (fun i=>[(wCc),(wHJ),(wAr),((fun t=>jD (t%268435456) (t >>> 28))),(wa5),(wAH),(waO),(wPd),(wRe),(wOO),(wAS),(wAV),(wN),(wEe),(wD5),(wCt),(wAY),(wAK),(wE),(wAv),(wAP),(wBA),(wS),(wA),(wGD),(wA4),(wPC),(wKi),(wOr),(wNL),(wZR),(wV)].getD i (wCc)) (wCc) 7 1 5
private def bKG:=tree85 jP (fun _=>jGEE) (fun i=>[(wFb),(wJR),(wLE),((fun t=>jD (t%268435456) (t >>> 28))),(wKa),(wPx),(wAI),(wCc),(wUh),(wQx),(wQj),(wHr),(wAV),(wE9),(wZC),(wPX),(wTK),(wOD),(wPe),(wW3),(wC),(wA),(wWz),(wT0),(wL0),(wB8),(wHH),(wa1),(wBM),(wAU),(wC4),(wIs),(wHQ),(wED),(wAO),(wL6),(wA6),(wAl),(wFK),(wGl),(wE0),(wFH),(wBW),(wJV),(wLD),(wHJ),(wYO),(wTx),(wJS)].getD i (wFb)) (wFb) 7 1 6
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX70
