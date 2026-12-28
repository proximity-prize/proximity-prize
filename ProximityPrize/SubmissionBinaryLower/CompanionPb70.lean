import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionPb70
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
  ⟨⟨⟨⟨⟨a6,⟨I,w⟩⟩,⟨A,⟨b5,h4⟩⟩⟩,⟨⟨h8,⟨b0,b3⟩⟩,⟨⟨x,V⟩,⟨c7,h⟩⟩⟩⟩,⟨⟨⟨Q,⟨f0,M⟩⟩,⟨h6,⟨y,b7⟩⟩⟩,⟨⟨e7,⟨rowX63,b9⟩⟩,⟨⟨e1,N⟩,⟨f1,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,⟨p,j⟩⟩,⟨e4,⟨f4,a4⟩⟩⟩,⟨⟨L,⟨a9,b2⟩⟩,⟨⟨f9,a2⟩,⟨G,a0⟩⟩⟩⟩,⟨⟨⟨old62,⟨ubn,ubd⟩⟩,⟨⟨ueY,ucO⟩,⟨ucf,upU⟩⟩⟩,⟨⟨ugo,⟨pluspbc129,pluspbc31⟩⟩,⟨⟨pluspbc78,pluspbc8⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨a6,I⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨P,⟨h4,r⟩⟩,⟨h8,⟨b0,x⟩⟩⟩⟩,⟨⟨⟨V,⟨c7,h⟩⟩,⟨Q,⟨f0,M⟩⟩⟩,⟨⟨h6,⟨y,b7⟩⟩,⟨e7,⟨rowX63,e1⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,⟨f1,B⟩⟩,⟨d6,⟨p,j⟩⟩⟩,⟨⟨e4,⟨a4,L⟩⟩,⟨a9,⟨b2,f9⟩⟩⟩⟩,⟨⟨⟨a2,⟨a0,old62⟩⟩,⟨ubn,⟨ubd,ueY⟩⟩⟩,⟨⟨ucO,⟨upU,pluspbc129⟩⟩,⟨pluspbc31,⟨pluspbc8,bad62⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨P,⟨h4,h8⟩⟩,⟨⟨b0,b3⟩,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,⟨h,Q⟩⟩,⟨⟨f0,M⟩,⟨h6,y⟩⟩⟩,⟨⟨b7,⟨e7,rowX63⟩⟩,⟨⟨b9,e1⟩,⟨f1,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,⟨p,j⟩⟩,⟨e4,⟨f4,a4⟩⟩⟩,⟨⟨L,⟨a9,U⟩⟩,⟨⟨b2,f9⟩,⟨a2,G⟩⟩⟩⟩,⟨⟨⟨a0,⟨old62,ubd⟩⟩,⟨⟨ueY,ucO⟩,⟨ucf,upU⟩⟩⟩,⟨⟨ugo,⟨pluspbc129,pluspbc31⟩⟩,⟨⟨pluspbc78,pluspbc8⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨h4,⟨r,h8⟩⟩,⟨⟨b0,b3⟩,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,⟨h,Q⟩⟩,⟨⟨f0,M⟩,⟨h6,y⟩⟩⟩,⟨⟨b7,⟨e7,rowX63⟩⟩,⟨⟨b9,e1⟩,⟨f1,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,⟨p,j⟩⟩,⟨e4,⟨f4,a4⟩⟩⟩,⟨⟨L,⟨a9,U⟩⟩,⟨⟨b2,f9⟩,⟨a2,G⟩⟩⟩⟩,⟨⟨⟨a0,⟨old62,ubd⟩⟩,⟨⟨ueY,ucO⟩,⟨ucf,upU⟩⟩⟩,⟨⟨ugo,⟨pluspbc129,pluspbc31⟩⟩,⟨⟨pluspbc78,pluspbc8⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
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
 ·exact uDwJ a6 u I w A b5 P h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 ·exact uDwK a6 u I w A b5 h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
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
  ⟨⟨⟨⟨I,⟨e0,w⟩⟩,⟨h4,⟨h8,b0⟩⟩⟩,⟨⟨x,⟨V,h⟩⟩,⟨⟨Q,y⟩,⟨b7,rowX63⟩⟩⟩⟩,⟨⟨⟨B,⟨p,j⟩⟩,⟨e4,⟨f4,a4⟩⟩⟩,⟨⟨old62,⟨ubn,ubd⟩⟩,⟨⟨ueY,ucO⟩,⟨pluspbc8,bad62⟩⟩⟩⟩⟩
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
 ·exact uDwL a6 u I w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 ·exact uDwM I e0 w h4 h8 b0 x V h Q y b7 rowX63 B p j e4 f4 a4 old62 ubn ubd ueY ucO pluspbc8 bad62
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
 ·exact uDwI a6 I w A b5 P h4 r h8 b0 x V c7 h Q f0 M h6 y b7 e7 rowX63 e1 N f1 B d6 p j e4 a4 L a9 b2 f9 a2 a0 old62 ubn ubd ueY ucO upU pluspbc129 pluspbc31 pluspbc8 bad62
 ·exact uDwN a6 u I e0 w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubn ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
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
 ·exact uDwH a6 I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 N f1 B d6 p j e4 f4 a4 L a9 b2 f9 a2 G a0 old62 ubn ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
 ·exact uDwO a6 u I e0 w A b5 P h4 r h8 b0 b3 x V c7 h Q f0 M h6 y b7 e7 rowX63 b9 e1 N f1 B d6 p j e4 f4 a4 L a9 U b2 f9 a2 G a0 old62 ubn ubd ueY ucO ucf upU ugo pluspbc129 pluspbc31 pluspbc78 pluspbc8 pluspolar62 bad62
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
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·exact Or.inr (r64pb r pr)
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPb70
section ProofsCompanionHaX70
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem uDvM {k l s a d o z i b yy R H T v w g m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (B:0<= H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (c0:bZq k a R H xr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:0<= -xr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (b6:bZAB d)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (r3:bZKJ R T xr rE)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE)
 (u2:bZIP yy R T g zz rA)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ud9:0<= 1+o)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v w g m xr yr uu zz rA rE)
   jFGC
  (jP 41 (jP 24 (jP 48 (jP 49 (jP 38 (jP 22 (jP 39 (jP 43 jGAhH (jP 40 (wIy 0x12260c7f867804fa4c29362459b703d3c220e36518cbc5cce1b71bc0562585f392484381cff33fc36cb6f00fe7a79365c0b7) (wFh 0x5052238f00aea0a2532636acaf07d1e2c71010b56ca02f08b3b1d6e03fabc8fc0b7))) (wT2 0x74880c613ba4607a54163378c4f4028808259d82f8809bb1c108870bd99c421f14caa01717c0e3753a1f46f39b47e0e3340c66fbcb85f6)) (jP 39 (jP 43 jGAhH (jD 1073815 0x140749b019ea53e0175522a70c71de4670e1631e801f006d01e8a39d5d33a8086c762e05b)) (jD 1885077 0x50303d325dde033c020b1d76b5e340e52349d42111e2c23c445b2a49d1bba8d987e784a473aff8fc58e831d780feea1c0b7))) (jD 2282647 0x140fc1c3e440580102120f99db60a97b9354f02a60c06520f6901d82f03396c20fe14639f0620138bc62acf39dfed20562fec233141fda9aa7818f)) (jD 2286997 0x21e200aef1070724b8501b972b0910d22b30139be081440593407298c056b7884001d7880231500ef0703b89e73be42e9824e3b320228245678)) (jP 22 (jP 37 (jD 2012308 0x5ec4f6ecc4aa814223fb8054fda279ffb83fb80a984ea3c2005485535490dc49d6c4a9fce87ba31b2a719170e7f7018f) (jD 1328276 0x126771c2c1e99049e4c8bc117810d16ae04fcc31a9af1216121ce87fe3a26b88bc50d816f)) (wAD 0x240ee300a00e57a3921521a2e045c198313809f1b035c064038e743f3e9bd41170a2f6))) (jP 39 (jD 2155158 0xa3f07cdaa03c8216015cc425ba7005cc1f005dde6ef79a131039db887845775d7324188a73f839fc1235d6b5e3afbe6e46e900edde6e063) (jP 48 (jD 1860503 0x89d8233f019f809f38237b53a0827bc5bcb8df04654c5b70ebbc711f27ecd26dd29b74898b4899c390b39ff2ebe467e4900efc5bc0c7) (jD 1192855 0x24bb8cf009fc0c75d0ac3e51702d953c13e20f24482ec9964cb42e965ce87b8f1764807787c0c7)))) (jP 48 (wOV 0x1c8037217ac9cd54c092236353b0c782bdcba8ed403906d835fce7ff69b139829f) (jP 36 (wQd 0x243aac8e017c93a6812469d3c9b7560522e8ba50094e743d578938d8127) (wRr 0x4875591c02fe2a6812445d245706dd3ca08bc3d8e87abf628d8127))))
  ⟨⟨⟨⟨⟨d3,⟨B,b5⟩⟩,⟨I,⟨d0,b0⟩⟩⟩,⟨⟨e4,⟨d5,C⟩⟩,⟨⟨g5,p⟩,⟨a2,E⟩⟩⟩⟩,⟨⟨⟨t,⟨q,L⟩⟩,⟨e5,⟨c0,h⟩⟩⟩,⟨⟨Q,⟨F,c4⟩⟩,⟨⟨d4,c1⟩,⟨y,J⟩⟩⟩⟩⟩,⟨⟨⟨⟨b9,⟨g7,g0⟩⟩,⟨a6,⟨s2,S⟩⟩⟩,⟨⟨V,⟨j3,a3⟩⟩,⟨⟨r,b6⟩,⟨h6,c3⟩⟩⟩⟩,⟨⟨⟨B8,⟨j5,r3⟩⟩,⟨l0,⟨u2,old62⟩⟩⟩,⟨⟨score61,⟨ud9,ubn⟩⟩,⟨⟨ubd,pluspolar62⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKE:=tree85 jP (fun i=>[jGAhI,jGjW].getD i jGAhI) (fun i=>[(wa3),(wJO),(wT2),((fun t=>jD (t%268435456) (t >>> 28))),(wMB),(wE),(wIe),(wOh),(wUg),(wW1),(wAe),(wEh),(wA6),(wAv),(waT),(wYM),(wVs),(wFb),(wI2),(wVQ),(wHJ),(wYz),(wKz),(wAV),(wS3),(wMh),(wIJ),(wQV),(wXc),(wIH),(wN7),(wAS),(wGX),(wDX)].getD i (wa3)) (wa3) 7 1 6
set_option maxHeartbeats 14000000 in
private theorem uDvN {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:0<= -yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (g4:bZHN R)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (j4:bZH e)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (C8:bZJ2 k z)
 (k1:bZAi rE)
 (r3:0<= -4+R-T-xr+rE)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE)
 (D4:bZHu yy R T g zz rA)
 (u2:0<= 4*yy-R+T-4*g+2*zz+4*rA)
 (C6:bZKm k z)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE)
   jFGD
  (jP 47 (jP 31 (wa3 0x17b897daa1ff60784ede01bd01c11338b321bbc205f6edf18b9e1377a6952859e22ec13428442008e14e160e4c89ce9fd2b00ff173c0ff) (wJO 0x3f133ab7d884912009fbb0cbb1fc90a531e531d374a9e09b0fef30b0898abd957b20f467f3a7d5001fea6c0ff)) (jP 45 (bKE 0x7500ac436f822fbe2c803f8c5a3c7232b2164fc0455703713c5327f23713c109f30c9875c0bf9bea7ddf00f6b3c4861e385faff7781b89826e27e1c72834afaffa04e0b2a4187e20aa0a0a0923d8e6ac4dc9d40a7cd989b85778aa0bf2fd0273154e198dbc7f471a2a0ade108387bfdf3f0a84d27b87f86697cb7862f393473d426de69ac9e1cd9e49eb30e3df9e5c34e526b272b66db84c0f1ce208c9ca965cf7fbb7cf90a03988501c11fccd9863367e31f9d1dae1a783af8137a8b1201f24eac4dc8cc094c14faf70aef15417e362a4f409cc55386636f1fd1c66382b78420e1efedcfc2a1389f48f4ebf91303e07ceaf1542a735192a04c2bf6f9fa322d09837e181bae7a7a83e239097c22d7cb029fcc3a79ee9da5c1b80940fa327f0ca3f51c1b0ca0701c3f7055abf0b75c2561c65827cdf7ca071a08d7021e940c2940fc62fd015f8127a4a8fc1f5684be085af920e9e3ae9d90947e0413b81281e2193f93281e10e0d85c3f602ad5f521af81f48e15827851645cdffe053fc0940c14a07e14e1437777dd02505951fc3ec1187d0523dbff801f3e070fcaa2176b6c32694697190506493a922b40c050f813edcff1c5083607ff4161d7d94e0157c030d4604b0f92e5280e4181760a424698d104640498a9c310a4c931b9fe6a7407fef29fb466b815f1106f0c1119899844060be8fcb067005ac3e7b09229d2cb3e02fff245783cce397ff88cb3c4d7ee06787546d87e6fe2398737ffaa3f7d1ef897ffc3c2c6affff46b13c0099c83d769b18ca71d4fe90d2240739e0125bf2a2d122ecb8517d4230f1e076b0e335c411aa300d51857a70070dc1301d7385fa0b7b0496e0a4b7f790d4be8127acb1081f74882c614747e4748c0f4a80c66f209e80510104b3b15f102376382110e17b338843e2995402e2f89c6ea70be8de7863341c66fbcb85fd1b82e1f) (bKE 0xc87d0024bdc67ce5dc7018e3ca4b0f8a2e42d929e04f841e2448176265899642e9b2e70bee3021e403fe1f03fe024692e2d87d13b1233f20cfdd19fc4e046f63394413af16f171be44654a2db83aef0e23e27ecc936e8a6dd113168899c9c859bffcbae043c900ffe2de07fc071925c790fc01d2b499ee38cf4130133917811795ab809f885037053053085d813b8a71c2ff87a10d5a2f0a07e8950f8878787882828231bff01e70260f267dc79c3e7b33c44e0b5bf6f20a2f97322dd5867e282c137abade35d9bc7d6a35c418f8ebb021fd617bc86af60ebe02d2a2c3287d8189b89cbb1bd628350de65c8a718c4b8af0f62382c586b8c64de7d227415538ca43d50604fd06077c4c7f93a2468ee242b429ee8c61c2eca4538ca60785238270b6dbe7f099884a443cdbec38f283af807028b8a21f4535716c208413ae8e3a82b2ca1cc5207b1d046f1466f9fd8c901ffc41ef2a7eea07df119ee75081d186223d42cf92567391440e8272f01cbc55909c360f986ae1a6005a825f39c1fc96c0f8579ebe072f09cbfa2ebbeac91577201c7819f4222f44c9156ea4144882196a465a9a67ae345bd7d18e2f440efb303ffbc1d7807020c0ac1f56b066fc5de6f1c8f8f6b6e9b5b73ceb8f4ebe29adb165b3826efc5146179c857862f427b7cfd3af911bc398eb84ac2b73affa01cb6141b43ebe3fbf8e1604446b0f4d879e763d978b861623835a1c5c1fe854117c3c19937afd97912ec79942d06f2ff42b39cf3cfcc4046d4e9e4c870219304420d701c999043032f9bef109b6c0a7e2d0e07fc426fac1267b8e3f424091e4645e045e221a26ae027e25003794d7848b8a439c2ffd79935622f0a1be80a22ca0a41f2f62fb76665540a10ca9d1fdc02a7ed13cffdc1fdc454c4751e1002a42a9aa486e24eb6654fe70bdd18c09f9170e7f701ff01eb4941a83e74acc3040f2415002818a92085012f3b43034308540948e05b8a1700ce428bc28119bffbb3e88017a1835eba2a35e21a2318189ba1a19cadceb0a5561702b4217317c8a70a3c44a11ac2ef10ec93708a475b16bcdffcee64f067f983f44b5bbc3c3c60c43c4436010182f392fd376d8f04cb25bc6ac1be284249f9539bd476609f76f5f3ee29e2cf1cfb97b12d47b7e545fb561907075f1659f3438e06bf5e596f2eb3cb865c52ae126e15fe36e2891d19c579b76fb321339e37bd78ab9c25fd24015be028ea2a2d87e4da604d226099626e8b25e8320f8a6aa824e3f376f93a3c72728925a7e329181fff81d7c4863a122b8ad205b0aae21af077288b0c71cb04716dca8379eae4c603fca26fdaf1a80ef888bfb73ac295585c0ad085cc5f229c28f112846b0bbc43b358475b16bcde7e6e23ba27e54f4e0fd12d6ed53888a3b120b413da31d20ec889611c64618701c2b6450dffb1a2eedf7488303be208dd0087a3b120b413da31d20ec889611c64618701c2b6450dffb1822275dbee9106077c441bf97b3c19e1e142b874c341e6fdfe810681241fc53dbdf05aaf8686234851ba85d0ecb8b86a3ae81403a6a54ad9b055525948529cc0f7d82f14fec1c2bf37fec16c9c9d80ff4db64bc5ab66c4c7d81df1a54e242c3b8ed6225bc54c0a370408c12965d82ff4bc62a0d85d81c16d1bc9f866f3cd9e569301fe8df25eb5976289703be2f99de1e1e17171609d05c91598062091441de29d05764424ab4818f30f838a0e9e89fb29166f3c1daf393c516c8c714729d154e077c5f4fb11a5e46237f86cdefde5e1b1202bf83c97231876538ee79940f9bcef11d271955529e6515c22c861b9cae7eac331b7afcc62acca3b9e63bb66586c6566eab075f01405181983e213d58e5e74a4be5292f6101c047da894971aaec0d71381c0be46628172334c6239d93cdffa099e5445b9a00ce043ce361057e045c9243687d8915953ceb0b7cac2dec0bf01a8d4585b88aaee0e1db80f27e43dd048dcde751dbade080339bef924bc9e86734019c087a18ca0afc08b524c710f9858203923c89cd84867a5807228a02e20c8e3946a2300c4e7f81be5039bedd86c4bd19b9fe2965d16e4e6f87923546be8c28f2de4058cddf5af8503b44fa5bb8c8d85c794d79c11868f949d8f39a45f844597ffb7cfe734397bb5f6c8718c2b91b1e03075f01605181b03e72ac14aaa4a7242372d1ba06a6186e0741ea81c864abbe27498832574237618149d82e0d818934e6546f737ffa257025f1bb6a0f5449d42077c7243ac1f411878a4431a70853183bc79d90c5c9e76472ef14a412ce412777835c084a418e668774c910de89e36743d482d4c1171d82c0ff8ce7f883a828282ea197c5b08ac6e9040f4f5db21d2d7b08b19e5ac0ad905540e8b9582698814b72df7b7cfe619b30fae2e97e703fffeb075f18cee2390c90b590ae92b4d2ade38ba6869a90e96ad150e70a34a1434754bd342f8d0f175537cfa21e6443fa873acd0febc160ebe0354a2a3587cea12f8ac27040e9eb6c8696bb08730c233cab02e770550345c982631012dcafbce0fb1bf38ba3f3ee618e4c077c5b37deb6831cd8415e852fb7215e43412e449ea6857a0c392c0cebb145f40952e06659c0ac8522d88c9dc902a8804d60737df7f1d1484bca1c9618a7dd020e5961f03ef4f524c4cae44d1519d1a466fa0bb7a4d0cc2c18e64960e941aa7073acadb44c01a58dffe94cfeba41ba8ed930b03fe2d99cf85e57a3eb1fd3abf89e16807f0a1c0ff321c44245c56247cdf7b0cffd17e87f80a60b3c482f98e135b2cb3918cf5651e24a22246585d2c13b4a102c409db089d023b374745172651de79bcf62364dd251a68b5d2c0ff8c25716a6807f9e6b6a6422336a3008e1fdf5fdd0269e7fbb7f724a4456c710ed14262146e9926e99123bb24c6f652573a1c52568fe92c224167020b3961d83e5f)))
  ⟨⟨⟨⟨⟨⟨d3,x⟩,⟨b1,B⟩⟩,⟨⟨N,d8⟩,⟨b5,⟨I,d0⟩⟩⟩⟩,⟨⟨⟨b0,e4⟩,⟨d5,C⟩⟩,⟨⟨g5,p⟩,⟨a2,⟨E,t⟩⟩⟩⟩⟩,⟨⟨⟨⟨q,L⟩,⟨e5,W⟩⟩,⟨⟨c0,M⟩,⟨c2,⟨h,Q⟩⟩⟩⟩,⟨⟨⟨F,c4⟩,⟨d4,c1⟩⟩,⟨⟨y,J⟩,⟨b9,⟨g7,g0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨G,a6⟩,⟨s2,S⟩⟩,⟨⟨V,a3⟩,⟨r,⟨g4,h6⟩⟩⟩⟩,⟨⟨⟨c3,j4⟩,⟨B8,j5⟩⟩,⟨⟨C8,k1⟩,⟨r3,⟨w6,n9⟩⟩⟩⟩⟩,⟨⟨⟨⟨l0,D4⟩,⟨u2,C6⟩⟩,⟨⟨old62,score61⟩,⟨ubc,⟨ucr,ub3⟩⟩⟩⟩,⟨⟨⟨ubn,ubd⟩,⟨plusboost63,plush1⟩⟩,⟨⟨uce,pluspolar62⟩,⟨udJ,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKF:=tree85 jP (fun i=>[jGjX,jGAhJ].getD i jGjX) (fun i=>[(wCc),(wHJ),(wAr),((fun t=>jD (t%268435456) (t >>> 28))),(wa5),(wAH),(waO),(wPd),(wRe),(wOO),(wAS),(wAV),(wN),(wEe),(wD5),(wCt),(wAY),(wAK),(wE),(wAv),(wAP),(wBA),(wS),(wA),(wGD),(wA4),(wPC),(wKi),(wOr),(wNL),(wZR),(wV)].getD i (wCc)) (wCc) 7 1 5
set_option maxHeartbeats 14000000 in
private theorem uDvO {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:0<= -yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (g4:bZHN R)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (j4:bZH e)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (k1:bZAi rE)
 (r3:0<= -4+R-T-xr+rE)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE)
 (q1:bZK1 yy g rA)
 (D4:bZHu yy R T g zz rA)
 (E7:bZH5 yy R T g zz rA)
 (u2:0<= -4-4*yy+R-T+4*g-2*zz-4*rA)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubc:bZC a e i m k z)
 (ulW:bZAx a e i m o)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (ub0:bZLX d R)
 (uhI:bZMq R)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE)
   jFGE
  (jP 28 (jP 26 (bKF 0xac52a00f91df013d42829a639401b5787d7d31c810b6c017502f91675f5b80ed5e8fc0d6020852c268fbc2742134b340680b0027b9de077ad3e04778263c484e4c4f0cb013e00b154663b11517ce37f1cc087cfc6555a4778a13c0d78c22e2a7270eda07d0158015373fb03fb221332a7015302a721527076fa0a9c16d09ffc3fec7fdc71bd9e9810fa9e3f80a2a6039e32078913131ff0cf09b6ea4c1499091336e03d3c11071d94519785cce0db82f00ac4a65f3892450e070fe67f021fb7b8f4f1365c0d78ce0e07) (bKF 0x4c90bce47679ae7980ae07faf813e0bf158a2e1704fc0201902155913cee7d129f15b81af11ffd5a11e1e9e9e899049592c6699d9027e091a7a15dc3a0ba0d5c3a17c04e457f0f4df3fa72a641458450ed9ac984bf71344a75903c0906c7d0ab8682907c191680b0afb80fe12a106a1a86b36a600a361610c7d2730283a4604605e0e1eadc48c1d3c1f812987b065167380fd6e51fe3979362e57d044ef5426505e7e10f9d02cd05a3c6624510308670fe2290762d876d1481af0bf9c99f96783111306302e1c29c338492c01229ce1fd053049aeb8c25e837df1111d91e120b401dc5076244b08e3130a380e15b38bec40a60b66f7145381af0ff5c9125f5d67ea07e26626e0e2a0bbc3505aaa7d0273154e198dbe7f814c7056f1e41abd78a86c937098041585c581f4112f52023844410d2c34a0770e05729e03428f38bf63023c16c166d284d4cc731073c41169147480b60d82ae7583460770c42c30e38702b80e056e717ec60a231368c3b6844c7c7687a01afdb9b9b9c1c1c1509941041d768c35960fc8894a7040c0d71144c18d8e361102762244e1f9667582b721f681895606bc4cb7885844304a00dfffd82a0c1fa1305ebcc4afaf07c2d1ab8600d0702a20f68d0298bd8640cedebf03377e30c837d700d0d098028d8604b1f25910e06fde1d8ee0d8d0e39908f89c5c94e00c74f8980fd387eef3e008f767033ee6454ad63027e27c3b31002fe0d02c11c3fc444b4c08186b08513063638ac21023b1481c3fb235605635280ed40c6a80d789f4e7211480f7dfc1a50a3d91cc97f0c5782788afc502e03e04098a8ca59051c4da671bf3685f9dc60bfb62bc532035e2e4fc42a13283208223eea01fe8f5891617d835c48e55b19b89644a3d00fa56712808270fd666529d2bfb7d8acc0d78a10ebd050582d0dd105804064b925807faad18190c961860bc6052c5b8c860f5c600a37deb51399015c9ee18e80d7886eeb8b0ccf8200a7daec09e925b04583b8a8aac7dc70bc051257271383e5e2c70aa3fb8b163035e2247a112c07fad6c601224990d883b8e05a23563f2b8151779c4f6858e0aa8bbb11f00d7888bef8c5829fb5bb509f4874df1df0af19a2b73931a238b0bc2fb1946f3f0621ac4e72895e3471377be0e3e01c0a302b0f88021ff72424fa3f878077030d2232b338cc03d81c8af383e63131a1cb9134231957e0a740d78990ea4fc21ece11091c9a1b030e029c503dcb88bb15e713f49493bbb30d0d8bbf2b035e1fbfaac04dceee6117482a66c68e12319ca44c6443693841fcdc07da44703870938c7629b57fba3838f808028b8ac3e6ec51e34a3418fc7379fa20415aa75705ba0e3e0080a26170f925807faa8c269b0c305e302962dc6424350212ae24051c3f4e64b5669ee18c80d7886ee224406fa38aa252235e1dcc4b0ce39c2b83856ea8387d8c06728455bc05faf3f01ae223790c985e634014ce49581afc618d3587906e0847e92b24a0c09c03b377fbb88e64c7136f0e1ef90e26a809be2423d5e109101af4816c2a16f7886bc1dc622c31c71c15c0e0adca8387ec785245b5e3501af1117d0938097a2724097a9c3d83b0c02579b016067012652f160000e1fe23610f9076f61c406bc4957224743810fc48224583630c7ac06293d812561836125e126e74e593380fa3f62c73a3fcc1b4e24d607500d3e2ba7a81ff909097ce5ea13d8d8a3e6667ef11f89ee49f22f1a6fdf587773f89cc0bfe3e6009fc6c1c78081a0b0aa3ea9104ca04497b8538ba890ad08f98b1b40bb1912c41e31985ab3db09c1b16f5f38c62939d6f7683700d3e01c0a302a0f884dd72ba90de9ac3602ee120fc2682c03576c2b77fd38a258c695bca18ffeec0f05b6026f8948f4e314a5835f8e17c268e1796384330cb2d21203e8c15aa7b42a8c36f5f5587a55c97b8471834f806028c8a63e48743a1120448583618623144c9024ac1836092f049b86b01a7164ce03f53262c7251faf06c9c45c81e82a1faf0e3815fc59f7c1d609378d9fea74e30a2eb075836be116308c98d04e25a63266f5f6e760bfa4b4ef1de90cbb47834f8c06ea084767bad86a12c28873e0f07202dc02038c3715a1c4703f25a1c8b267f81e978a34237c53bc8582ea33c0415ec259eedec0474f66efe2415e3cac474ee0efc082be13f4158ca0e46841e75fe0afd2892ce99c0d78d24e5d)) (jD 2020503 0xd3a14dd9f6764065846da69ca9cdb60d3881b6ea8a171450b14e50921fc2d220c0f7088780a021ba502e9412fe8438a2bd78f37be2f81cf))
  ⟨⟨⟨⟨⟨⟨d3,x⟩,⟨b1,B⟩⟩,⟨⟨N,d8⟩,⟨b5,I⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨e4,C⟩⟩,⟨⟨g5,p⟩,⟨a2,⟨t,q⟩⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨W,c0⟩⟩,⟨⟨M,h⟩,⟨Q,⟨F,c4⟩⟩⟩⟩,⟨⟨⟨d4,c1⟩,⟨y,J⟩⟩,⟨⟨b9,g7⟩,⟨g0,⟨s2,S⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨V,a3⟩,⟨r,g4⟩⟩,⟨⟨h6,c3⟩,⟨j4,B8⟩⟩⟩,⟨⟨⟨j5,k1⟩,⟨r3,w6⟩⟩,⟨⟨n9,l0⟩,⟨q1,⟨D4,E7⟩⟩⟩⟩⟩,⟨⟨⟨⟨u2,old62⟩,⟨score61,ubc⟩⟩,⟨⟨ulW,ud9⟩,⟨ub3,⟨ubn,ubd⟩⟩⟩⟩,⟨⟨⟨plusboost63,ub0⟩,⟨uhI,plush1⟩⟩,⟨⟨uce,pluspolar62⟩,⟨udJ,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDvP {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:0<= -yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (g4:bZHN R)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (j4:bZH e)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (C8:bZJ2 k z)
 (k1:bZAi rE)
 (r3:0<= -4+R-T-xr+rE)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE)
 (q1:bZK1 yy g rA)
 (D4:bZHu yy R T g zz rA)
 (E7:bZH5 yy R T g zz rA)
 (u2:bZIP yy R T g zz rA)
 (C6:bZKm k z)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubc:bZC a e i m k z)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (ub0:bZLX d R)
 (uhI:bZMq R)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 obtain u2|u2:=u2
 ·exact uDvN d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V a3 r g4 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 D4 u2 C6 old62 score61 ubc ucr ub3 ubn ubd plusboost63 plush1 uce pluspolar62 udJ plusred bad62
 ·exact uDvO d3 x b1 B N d8 b5 I d0 b0 e4 C g5 p a2 t q L e5 W c0 M h Q F c4 d4 c1 y J b9 g7 g0 s2 S V a3 r g4 h6 c3 j4 B8 j5 k1 r3 w6 n9 l0 q1 D4 E7 u2 old62 score61 ubc ulW ud9 ub3 ubn ubd plusboost63 ub0 uhI plush1 uce pluspolar62 udJ plusred bad62
set_option maxHeartbeats 14000000 in
private theorem uDvQ {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (c1:0<= -yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (g4:bZHN R)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (k1:bZAi rE)
 (r3:0<= -R+T+xr-rE)
 (w6:bZGc yy g xr rA rE)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ucr:bZR e g o d)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE)
   jFGF
  (jP 42 (jP 47 (jP 43 (jD 1610642 0x16a578590580a496ac443a97179a110e968f9617534479bbd124abf18e97b59928415f) (jP 55 (wD9 0x62277e279b19e78018f181df59e2260dbd0096081e8b6f154ce47d2ef03a1802af) (jP 56 jGaw (jP 56 (wTq 0x4bc24ac501e0012222c5bb13c6e03107d8812b159fc4280283bab841ef89e57393f1bb8376ee8b182ff) (jP 56 (jD 1877140 0x2cf117e2707e20b8103172e6b5d8521c0bf1f6a05ac446947fb0d7e44a851a5ce77b29b0e3af68f7c1e902af) (wEJ 0x224511cbdb8808010484dbe4f864f9044758c09f87f69809a981e62d8e727efc173de1382ff)))))) (jP 55 (jP 29 (jP 49 (jP 46 (wJR 0x35d1c53008d095af35fe2932125e1a7ae229bc26c80bf8481036d58b8d0f08274f7391fd3dca7d78bebf814dfd) (jD 1311639 0x54553808f1c807e6dbb3d8c20a949f8a9cb1e027436bf4c59e882c4e03196165c6391e8da36a45c08763c0ef)) (jP 44 (jP 59 (jP 20 (wLF 0x8a64d2c023c7b6229e9ddfb0f62fcd1a5945318a64db8215850839e4c4a4c9f2600fea779c4ebeddc5c7bddd3bbf817f0dfc0a7) (jD 2290840 0x2a56bcb26654ae2f19e3205e11de63b96627676008de183c623b9e156e7c97d386b339d65bf33be6389f6c479a967ea78cc365bc4f19f8a1ea63b3b4596f014f)) (jP 20 (wGs 0x548df011e6c2b8db7d4df55139202e09f923d16674221db8af6713ebed37a6bcd7c0bf67c0a7) (wDJ 0x58a1a1f98b9c691b82185380185988a06293594a80a83e8178ba8e27ebe76cbac33c5aff2743e014f))) (wE0 0x96818be0851ec680c6651bff73cb3012d325c7e10a3c5ce782e313fb1eb2f0d01e3208033cc2a805b4c95a39caf50a75a03f9ce781df))) (jD 2552981 0x5e91cabbf9057781c5b88846bd858abe29718d8a75c515c3c47dc86c558997b062a37c14183c4979bc326f884c72674597ce47ebd9fe0c9b62830781df)) (jP 29 (jP 20 (wDs 0x709fc4fe59f30fa3872e07f0bf8083c2c0cf9182521170b1cefcbe5fd09f4) (jP 53 (wC 0x86a86ec02) (jP 53 (wPq 0x15ab9b440e9a30f835b05d5de25d9c0380c61225626e09958a8d109cd0af9cd2393fb0f2cf5d42bc08fece011d9a00a7) (wA4 0x384fe27f2cf9bc870e5c0fe17f0082e13033e6a0fc070c9ce4fe5c26bbfa254)))) (wGL 0xe2213946ec8bcf8ac4500ce8eb26a745906717b87be06f72d70c30a60442c650855f397f2da01fd5c0479bdc0ef)))) (jP 45 (jP 29 (wPr 0xbf13be107c023a66f843a4f3f07b943f083e30178c5e210cffd82cf09e7ca9b0176a5fc6258baf1d5f3cc8bb006780bc0ef) (wNl 0x30e2da4027b0f6082446aca6131a60b34951898a733e041021acd1030cd112a3c34785878ad119423abd66920400ce629c0ef)) (jP 55 (jP 29 (wLw 0x318a7a08bd863d6c88a8fb827867827871922fcaf04512884e050d44e478ebe0b3e4f01df) (wGc 0x11081f1689b44a802251e8872c2ca16824658658728cdc12f54717391ec17936ccb01df)) (jD 2012054 0x6df212e74f65e49598dbfe8be21dc517a393145e425ce9178a6b45eff486c127b7ab0285f23bc72fcf9b809e22c84a84157))))
  ⟨⟨⟨⟨⟨d3,⟨x,B⟩⟩,⟨⟨N,d8⟩,⟨b5,I⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨e4,d5⟩⟩,⟨⟨C,g5⟩,⟨p,a2⟩⟩⟩⟩,⟨⟨⟨E,⟨t,q⟩⟩,⟨⟨L,e5⟩,⟨W,c0⟩⟩⟩,⟨⟨⟨M,c2⟩,⟨h,Q⟩⟩,⟨⟨F,c4⟩,⟨c1,y⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,⟨b9,g7⟩⟩,⟨⟨g0,G⟩,⟨a6,s2⟩⟩⟩,⟨⟨⟨S,V⟩,⟨j3,a3⟩⟩,⟨⟨r,g4⟩,⟨h6,c3⟩⟩⟩⟩,⟨⟨⟨⟨B8,j5⟩,⟨k1,r3⟩⟩,⟨⟨w6,l0⟩,⟨old62,score61⟩⟩⟩,⟨⟨⟨ucr,ubn⟩,⟨ubd,plusboost63⟩⟩,⟨⟨plush1,udJ⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDvR {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:0<= -yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (g4:bZHN R)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (j4:bZH e)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (C8:bZJ2 k z)
 (k1:bZAi rE)
 (r3:bZKJ R T xr rE)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE)
 (q1:bZK1 yy g rA)
 (D4:bZHu yy R T g zz rA)
 (E7:bZH5 yy R T g zz rA)
 (u2:bZIP yy R T g zz rA)
 (C6:bZKm k z)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubc:bZC a e i m k z)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (ub0:bZLX d R)
 (uhI:bZMq R)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 obtain r3|r3:=r3
 ·exact uDvP d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V a3 r g4 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 q1 D4 E7 u2 C6 old62 score61 ubc ulW ucr ud9 ub3 ubn ubd plusboost63 ub0 uhI plush1 uce pluspolar62 udJ plusred bad62
 ·exact uDvQ d3 x B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 c1 y J b9 g7 g0 G a6 s2 S V j3 a3 r g4 h6 c3 B8 j5 k1 r3 w6 l0 old62 score61 ucr ubn ubd plusboost63 plush1 udJ plusred bad62
set_option maxHeartbeats 14000000 in
private theorem uDvS {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:bZAC xr yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (g4:bZHN R)
 (b6:bZAB d)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (j4:bZH e)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (C8:bZJ2 k z)
 (k1:bZAi rE)
 (r3:bZKJ R T xr rE)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE)
 (q1:bZK1 yy g rA)
 (D4:bZHu yy R T g zz rA)
 (E7:bZH5 yy R T g zz rA)
 (u2:bZIP yy R T g zz rA)
 (C6:bZKm k z)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubc:bZC a e i m k z)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (ub0:bZLX d R)
 (uhI:bZMq R)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 obtain c1|c1:=c1
 ·exact uDvM d3 B b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 c0 h Q F c4 d4 c1 y J b9 g7 g0 a6 s2 S V j3 a3 r b6 h6 c3 B8 j5 r3 l0 u2 old62 score61 ud9 ubn ubd pluspolar62 udJ bad62
 ·exact uDvR d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V j3 a3 r g4 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 q1 D4 E7 u2 C6 old62 score61 ubc ulW ucr ud9 ub3 ubn ubd plusboost63 ub0 uhI plush1 uce pluspolar62 udJ plusred bad62
private def bKG:=tree85 jP (fun _=>jGEE) (fun i=>[(wFb),(wJR),(wLE),((fun t=>jD (t%268435456) (t >>> 28))),(wKa),(wPx),(wAI),(wCc),(wUh),(wQx),(wQj),(wHr),(wAV),(wE9),(wZC),(wPX),(wTK),(wOD),(wPe),(wW3),(wC),(wA),(wWz),(wT0),(wL0),(wB8),(wHH),(wa1),(wBM),(wAU),(wC4),(wIs),(wHQ),(wED),(wAO),(wL6),(wA6),(wAl),(wFK),(wGl),(wE0),(wFH),(wBW),(wJV),(wLD),(wHJ),(wYO),(wTx),(wJS)].getD i (wFb)) (wFb) 7 1 6
set_option maxHeartbeats 14000000 in
private theorem uDvT {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:bZAC xr yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (g4:bZHN R)
 (b6:bZAB d)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (j4:bZH e)
 (j5:bZEo yy g rA)
 (k1:bZAi rE)
 (r3:bZKJ R T xr rE)
 (n9:bZJY yy g rA)
 (l0:0<= -8+4*yy-4*g+xr+4*rA-rE)
 (q1:bZK1 yy g rA)
 (r6:bZJJ yy g xr rA rE)
 (A0:bZPI k z)
 (D4:bZHu yy R T g zz rA)
 (C6:bZKm k z)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ubW:bZBY o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE)
   jFGG
  (jP 41 (jP 28 (jP 63 (wFb 0x3cb04c5286b18862486f07601436016200b2054214363436110de23cbc1a05888635516e14bece07ef63ae52623dbc) (jP 69 (wJR 0x1728fa9b9097410b010b149b00932085097f04d200b9703b0e43c419e00b0453bdcde7d5df2e1a754f0cbfdc) (wLE 0xa437a87686b9b834f063383e03c019d013405310e08b8309c00290e0fcfc9611d44651f26f3ce0fabf2302bf5130a8b81cf))) (jP 48 (bKG 0x36563a2de8443e54f87406298e82a45472e838024832a580c124b7e871c228a889ab0c2cba1425ae4bfce8fa9e5a046829fb5dbf43ac501bf1ad7f144d0cbcececc3516c5f5cc79b8f8faf47b144d18ae7706150ac26f848328bedd7f81886f81b7727c13fc8b78de09be0248a2e2d07edbd37b9e732dc29397cf089691fdaab94372c361bdd2dd9c1b4c9e16fdbbff4f11bf0e7eab1b4b6dbeef37c137c050145c620fb0d45b17d731e6e3e3ebd1ec513462b9dc1824db5856158ca11b77fe0621be053dc9f04ff22de37826f809228b8b41f5a8080809062858c2a5eb4c9ca1e30add1510a981200ca1c312881cc2aedbe7f471a470ee0e30e11bc99e8a6010661715c3e3c6860de5b893a449cd2a34d76c7a8f04899731132931d95bfdc286f6706b4eb6fdbcfea3c226833134181ffa8df8560bce3ec1ff1b6acde0dbe03d8a2c3d87dd9d9c9bba4f9bc79f8444bc7b86810a0c671d421ea6b0496989bafe3e2e0c6f491f67303ff408ccafe0137c535b8955190daa1bd28951a831161329a88bc250abb43060862490acc7059899db6b7cfd8ac19928e4ceadd5384b829fe30f15a1f1f66ceeae7b15930106b0a8f61f85a8760195f8f9100032bdfa16a1fb0080953ae3736090c11537da534c769d6d050e17495116561081451499da61ac183b78faa42ddeb83e9bb811fd0e391bd5026f8b29f68412458890640c39c65950e442bb0714389164b491c04e0140e394375fe5b855c4312a4ecb0a069a3da3eba615d2eb10908925d7474d31e52f11e915de528534d9c9d5e753871056ede3f6b1722b1e229b4813ff6ef6009be2723d24bae8e9a63ca5e23d22bbca50a69b391ba5a9c3882b76f1fb5895e563c45369027feddec0137c4e47ba3a3a3c3135332498dd3534c7acbac78c39685de5285aad5d079154e1c415bb78fb0431ee58f4811fe5a344bd8026f8a2871276943e90a582e91b082a50a940f223c41bf0acc82640c7ede3f18211f4e4819607331f8a7be3c626148fe224fba7d366cf8abcb63668edc7e051b7afeb8542a74ca8ffc360fa3ae7c4c1f1de9a9260882de2728fc0419809e8671584be091bafb785dc121185a0bb89053fa43f04337b1084880c7a45554435e0ee511618e3c381c15b8d0703d8cb07888a15b26feaf1a80df888671e8623d8d81711027c33a171d6174defc91262248409115e15443b9b09fb0f0be94f40c7e672acc6e53577ab8ad1fca75df5d8e7956f1f6b266ab1e682e5698cdda08ff6e03fe804de020a82e2c07e50705ecb0ad42cb12979fb81ace4eb0bbf8eb43abede3f53c29215e89eec59cc1963d2f2622b2c98502b91065c10ff4e151898e3d383be24b85fa3e056f1fcb04dc8aac4b0a2f7028c7eb02c0831c294560130a257d24bdd36398d8659613f54bc5a70f0071b2cd0d25e0a482b2e741375fe878bcc88b3c093e30783c10fc99dfe604df1749e89f3be4ccdf839a0af2eaa7e0d58ae051b7afd04273e87981fe0b9f9a1a0f44c2011c46d6da3e4378e8db821ef874132324511b45452c1a3ec9128c71004322c458914114ddff46dc2084194ee91b60a2960a36f2924678498069985c740f8d7ce90fa01e631fe7fb1e3fe18a8e43415207f45fb012070fbdd0c0f3adc84878646377f8ff8ee0025f219a5e6153f0c8809f8cc3f7821c57e5d324f811c2a7c01c46e363089849b82d895c8ee0931bafc5f4f6306354f3aff31246e4df018e7d51c80dad0c14e0205371ad190422c93affc2a1f208c56011dfb81fafd93a0786685448037609412377f8009f4287ce6954a6f7571d28226049eb2a3e87c43d8e971e408f431dc055271af0942be0159b8bc34260e704073930ac329312a93cde7dc47e8786e68cc2c57c13abf39017cc65178e81e18b029a4c4f317aa43fcaf71962048417b9af7110fe4cdf8284e65f0d5f959a1ce8fa4f6845d8fbed2f7c0df8ba272ffe74d4bd0197317ce98cfc0641395f3e01a74281d8af9f35f3e2f9a447cbb828d1e42ed805931a116597f5ce8f932eed56437bff01bf022e4951d43e41) (bKG 0x5e7854268a3a29fc8b038a94f5963672a7f8ec6cf01ef8406d987eb092ca185a047a2814ff015837002b88b74737df4573c193ff96e89199b0147ab77cc1013a2dd1013f022e49820c3fd584cf62b7188bc6b8aba4eae38abf313896dc6183380346148c8883c1445b8232849ee0c5c820e237bf157f0849f77bf02b6c047e0ce0a3ba18b8027e03da9324087cac097167aa56c94c21455608e03ecc4f8521628e1651bbfd6f4307595b299b695b4564c47ab9d3f24090f15a9a05cc4f498473f50bc23108c05840bbcb23a2f21c8fd392792e425d9b27e09ea10dc09f8a34f28585af8893fb8bf324f50f71127f34c6082e707220f612dc083e091ded1310cb7ce07c05f2287f77dcb51d849fc08cbc0d7013f1a28efc8e29a8b5c2e0108090fc12391fc112e4a6c702a2e6154fd982ac286f2a4564010033890d87d80782281faadd80f71c0fb3e291d6e395eb67b01e90b9cc4b1b9d4e21758fa01d8fe013c1e7ff303b7fc94a0672380b0c89ce1bbeaa4bc71d2e4f05fa4b3c2b402fffc0d6e0738b13744f0bd531c45f07c1100422049c5a0378a02303c753e4e59767805fc0e25e7420c80f145d74b4c1c6a5f040a5b8e31b0a747070289c38609eb81b1d4f63338e37975f0665202dbce0b87039e2cc9df9d9d893568f9b4403a806b142e93d9c00e00c610895826e026560a8d04270b0af87348e0ffb0f1b3d6a461c0857c7b381bc4866898c51f12c2558579641b4134dab0c0c04008bbc245e47c0213408007208ce387fe651b7ba896c06692a909ff314e2f0ed0fd80404a9c9a28584b3ba4292c8e43cc4a5b3862e009852a22286f649a10c001d03463750dd7c87add5d710344a135c5c149434404fc5e87de5931ce380a0021ea8794af33e39c1d25a8763e1ab344ac1818a1e09cb8ab3b0d84e681179befd5e9ab581fa1daa0811756b017a4b50712ac2045c09f810724b9021f8a767623113e38ac74e14e060b090868b7c0888e703f1c65d4de49c09d0fe61bbbdd1d1d321ff34f18fc9f89f850d114b304584271302b9baf1f54f41794f06023e7e06f0be04fc46839c05708c3e151430a310c3849f82704a0882869132099384f16219c0f97b1b11031149b3913f00cb41df98aaff20960164043c286508ca6c6e160f01a4a251e04a541895b0894a1907cc7fa381f34914ce40c83e1eb64e92c190728f49763702fb981cf1b57e3c44fe07e5f1d3e14f8241f091a11796fe08223e703f1f158160592df927c0b7433e622bdc6227c7158e9c29c0c161210d16f81111cdd7cb963b9bc93813a1fcc3777ab3f404040224488e2f6e4010010ff91b0c688e58c04fc1fda30116980f30b639c1fdf8173dc84c109e5f2e09ae759e217e1383f202e02067dae697e1f6a02d6111a50ff60d7e22540c69738df65360e3aeee5c447be17a4c290fc169be97844ac4e0f00049fd88d1b80620a958967f08500283b4dc207be13cae707f1bb81bb7711620458e5d8b82ab5f1f22000657b111dfc631a7800c577cb3c22606de40224101e85b78553381fa5dd3c081ca60cc6e088cf2d43bc2c80b00527910c89705e659683e581753111e49bd0492a3f18e8fd6a05ac3250b8887c1318e39))) (bKG 0x303f1f87c493f90a8cba8454f8544d8539804fa73e2291c54e79c04b1539e62a32e94e78aef346e2ff49d4db639817e7f9981e387ebfd9c0771f87fc2b47a0a781379cb1061f2fa711de21189ddfd98e5a41cbf3e5e3064bc0b383978c46272e5e1e5e45397cb5682c49432470227ed20ddb381ed157f0be9ec1f1c829f022b4961d83efcac6ce4c778de419c680498043201e2b1c17940201e6201e140031c9e047de35ac41e415c46240c70bf8a1e74b024075a706f630e1dc98ef1bc80ce3100927ce00f28500e11638500e340384a241393808fbc62d62650835d2132a7385fc50f38aa047e8dc276c63bfc53dd4ee11b525e29c1fe468b67c1ff1137985a4a74583a2c236401c1fc1731633c2b247d0d1708b8e2569237bfc1ff029e3c2342b138e0e814f8e577218679c9721cf41218090c6586412110bb00430e05b8f12a10e320030ee1154b1c871bcf93d795f65e7dfc1120053f01eb5931943f0d14f0da57caf5d331c04ac47afc00a852ba53184e688e18281810b3a537190309b374a00e6ebcf5f8d4b1c08fe0766b2c053e315bccb184c8087b120e84ac924c4121616e808718378a86f9323079622d847ce7375ebeb894c27c9bf42e65a00a7c59b3c51c0c112d51569b0f52d3a04bd130f792f8a4d3821de29e60266b83a4a895e8935098ac0686272c69baf61ef19e61fba9f52e81878d15f28af884ad48c3010f59f81dfe6567a0b3e20ef867a402a8fc18b1323e9984d8f05498b4f61b7d1cdd796a2e33d21df23fc3bf030f022d4941c03e13))
  ⟨⟨⟨⟨⟨⟨d3,x⟩,⟨B,N⟩⟩,⟨⟨d8,b5⟩,⟨I,d0⟩⟩⟩,⟨⟨⟨b0,d5⟩,⟨C,g5⟩⟩,⟨⟨p,a2⟩,⟨E,⟨t,q⟩⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨W,c0⟩⟩,⟨⟨M,c2⟩,⟨h,⟨Q,F⟩⟩⟩⟩,⟨⟨⟨c4,d4⟩,⟨c1,y⟩⟩,⟨⟨J,b9⟩,⟨g7,⟨g0,G⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a6,S⟩,⟨V,j3⟩⟩,⟨⟨a3,r⟩,⟨g4,⟨b6,h6⟩⟩⟩⟩,⟨⟨⟨c3,j4⟩,⟨j5,k1⟩⟩,⟨⟨r3,n9⟩,⟨l0,⟨q1,r6⟩⟩⟩⟩⟩,⟨⟨⟨⟨A0,D4⟩,⟨C6,old62⟩⟩,⟨⟨score61,ubc⟩,⟨ucr,⟨ubW,ub3⟩⟩⟩⟩,⟨⟨⟨ubn,ubd⟩,⟨plusboost63,plush1⟩⟩,⟨⟨uce,pluspolar62⟩,⟨udJ,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDvU {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:bZAC xr yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr+rE)
 (g4:bZHN R)
 (b6:bZAB d)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (j4:bZH e)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (C8:bZJ2 k z)
 (k1:bZAi rE)
 (r3:bZKJ R T xr rE)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:bZEG yy g xr rA rE)
 (q1:bZK1 yy g rA)
 (r6:bZJJ yy g xr rA rE)
 (A0:bZPI k z)
 (D4:bZHu yy R T g zz rA)
 (E7:bZH5 yy R T g zz rA)
 (u2:bZIP yy R T g zz rA)
 (C6:bZKm k z)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubc:bZC a e i m k z)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:bZBY o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (ub0:bZLX d R)
 (uhI:bZMq R)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 obtain l0|l0:=l0
 ·exact uDvS d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V j3 a3 r g4 b6 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 q1 D4 E7 u2 C6 old62 score61 ubc ulW ucr ud9 ub3 ubn ubd plusboost63 ub0 uhI plush1 uce pluspolar62 udJ plusred bad62
 ·exact uDvT d3 x B N d8 b5 I d0 b0 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 S V j3 a3 r g4 b6 h6 c3 j4 j5 k1 r3 n9 l0 q1 r6 A0 D4 C6 old62 score61 ubc ucr ubW ub3 ubn ubd plusboost63 plush1 uce pluspolar62 udJ plusred bad62
set_option maxHeartbeats 14000000 in
private theorem uDvV {k l s a d o z i b yy R H T v w g m xr yr uu zz rA rE:ℤ}
 (d3:0<= i)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:bZAC xr yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:0<= 2*w+yr-zz+rA)
 (g4:bZHN R)
 (b6:bZAB d)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (B8:bZF7 yy g xr rA rE)
 (k1:bZAi rE)
 (r3:bZKJ R T xr rE)
 (w6:bZGc yy g xr rA rE)
 (l0:bZEG yy g xr rA rE)
 (u2:bZIP yy R T g zz rA)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubW:bZBY o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:bZAC g yy)
 (bad62:16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w<0) : False:=by
 obtain r3|r3:=r3;obtain l0|l0:=l0;obtain u2|u2:=u2;obtain B8|B8:=B8;rcases y with y|y;linarith only[B,B8,C,L,Q,V,a3,a6,b5,bad62,c0,c4,d0,e4,h,ubn,udJ,q,r,r3,score61,t,u2,y];linarith only[B,B8,C,F,J,L,V,a2,a3,bad62,c0,d0,e4,h,p,ubn,udJ,q,r,r3,score61,t,y];obtain d4|d4:=d4;obtain ubd|ubd:=ubd;rcases y with y|y;linarith only[B,F,I,L,Q,S,a2,b5,bad62,c0,d3,d4,g7,h,ubd,udJ,q,r,score61,t,y];linarith only[B,C,F,L,a2,a3,b9,bad62,c0,d0,d3,e4,g7,h,ubd,udJ,q,r3,score61,t,y];rcases y with y|y;obtain b6|b6:=b6;obtain h6|h6:=h6;linarith only[C,I,a2,b6,e4,h6,p,ub3];linarith only[B,B8,F,L,Q,S,b5,b6,bad62,c0,d0,d4,h,h6,old62,ubn,ubd,q,r,r3,score61,u2,y];linarith only[B,F,I,L,Q,S,a2,b6,bad62,c0,d4,g5,g7,h,ubn,ubd,q,r,score61,t,y];linarith only[B,C,F,I,L,S,a2,a3,bad62,c0,e4,h,p,ubn,ubd,udJ,q,r,r3,score61,t,y];obtain w6|w6:=w6;rcases y with y|y;obtain ubd|ubd:=ubd;linarith only[B,F,L,Q,S,a2,a3,b5,bad62,c0,d3,d4,h,old62,ubd,plush1,udJ,q,r,r3,t,w6,y];linarith only[B,F,I,L,Q,S,a2,a3,b5,bad62,c0,d4,h,old62,ubn,ubd,plush1,q,r,r3,t,w6,y];obtain h6|h6:=h6;linarith only[B,B8,C,F,L,S,a2,a3,b0,bad62,c0,d4,e4,h,h6,ubn,udJ,q,r,r3,score61,t,y]
 linarith only[B,C,F,J,L,V,a2,a3,bad62,c0,d0,d4,e4,h,h6,udJ,q,r,r3,score61,t,w6,y];obtain ubd|ubd:=ubd;linarith only[B,F,J,L,S,a3,b5,bad62,c0,d3,d4,g0,g5,h,old62,ubd,udJ,q,r,r3,score61,w6];rcases plusred with plusred|plusred;linarith only[B,C,F,I,L,a3,b5,bad62,c0,d4,e4,g0,g5,h,l0,ubn,ubd,plusred,q,r,r3,score61,t];linarith only[B,F,L,S,a3,a6,b5,bad62,c0,d0,d4,g0,g5,h,old62,ubn,ubd,plusred,q,r,r3,w6];rcases y with y|y;obtain d4|d4:=d4;obtain ubd|ubd:=ubd;linarith only[B,F,I,L,Q,S,a2,b5,bad62,c0,d3,d4,g7,h,ubd,udJ,q,r,score61,t,y];obtain h6|h6:=h6;obtain b6|b6:=b6;linarith only[C,I,a2,b6,e4,h6,p,ub3];linarith only[B,F,I,L,S,a2,b0,b6,bad62,g7,h,h6,ubn,ubd,q,r,score61,t];linarith only[B,F,L,Q,S,a2,b5,bad62,c0,d0,d4,h,h6,old62,ubn,ubd,q,r,score61,t,y];linarith only[B,F,I,L,Q,V,a2,a3,b5,bad62,c0,d4,h,p,ubn,plush1,udJ,q,r,r3,t,u2,y];linarith only[B,C,F,L,V,a2,a3,bad62,c0,d0,d5,e4,h,old62,p,ubn,udJ,q,r,r3,t,u2,y];obtain ubd|ubd:=ubd;obtain d4|d4:=d4;rcases plusred with plusred|plusred;linarith only[B,F,I,L,S,a2,b5,bad62,c0,d3,d4,d5,e5,g7,h,j3,l0,ubd,plusred,q,r,r3,score61];linarith only[B,E,F,L,S,b5,bad62,c0,d0,d4,g0,g5,h,j3,l0,ubd,udJ,plusred,q,r,r3,score61]
 linarith only[B,F,J,L,S,a3,b5,bad62,c0,d0,d4,g0,g5,h,l0,old62,ubd,udJ,q,r,r3,score61];obtain d4|d4:=d4;obtain h6|h6:=h6;linarith only[B,F,I,L,M,S,a2,b0,bad62,d5,e4,g7,h,h6,j3,l0,old62,ubn,ubd,q,r,r3,score61];linarith only[B,F,J,L,S,b5,bad62,c0,d0,d4,g0,h,h6,j3,l0,old62,ubn,ubd,q,r,r3,score61];linarith only[B,F,I,J,L,S,a3,b5,bad62,c0,d4,g0,g5,h,l0,old62,ubn,ubd,q,r,r3,score61];obtain k1|k1:=k1;obtain c3|c3:=c3;obtain g4|g4:=g4;linarith only[B,C,I,L,b5,bad62,c0,c3,c4,e4,g0,g4,g5,g7,h,k1,ubn,plush1,udJ,q,r,t];linarith only[C,F,M,a2,a6,b5,bad62,c3,d0,e4,g4,g5,g7,h,j3,ubn,plush1,udJ,q,r,r3,t];obtain d4|d4:=d4;obtain l0|l0:=l0;rcases y with y|y;linarith only[B,I,L,Q,a2,b5,b9,bad62,c0,c3,c4,h,k1,l0,p,ubn,plush1,udJ,q,r3,score61,t,y];obtain ubd|ubd:=ubd;obtain g4|g4:=g4;linarith only[B,G,I,L,S,b9,bad62,c0,c4,g0,g4,g5,g7,h,k1,ubd,plush1,udJ,q,r,t];linarith only[F,I,L,S,a2,b5,bad62,c0,d3,g4,g7,h,k1,ubd,plush1,udJ,q,r,score61,t,y];obtain h6|h6:=h6;obtain b6|b6:=b6;linarith only[C,I,a2,b6,e4,h6,p,ub3];linarith only[B,I,L,M,a2,b0,b6,b9,bad62,g7,h6,j3,ubn,ubd,q,r3,score61];linarith only[B,F,L,S,b5,bad62,c0,d0,g0,g7,h,h6,k1,p,ubn,ubd,plush1,q,r,t,y]
 obtain g4|g4:=g4;obtain ubd|ubd:=ubd;linarith only[B,G,I,L,S,b9,bad62,c0,c4,d4,g0,g4,g5,g7,h,k1,l0,ubd,plush1,udJ,q,r];rcases plusred with plusred|plusred;linarith only[B,I,L,a2,b9,bad62,c0,d4,d5,e5,g4,g5,g7,h,ubn,ubd,plusred,q,score61];obtain h6|h6:=h6;linarith only[B,I,L,S,a2,b0,b9,bad62,c0,c4,d5,e4,g7,h6,k1,l0,ubn,ubd,plush1,plusred,q,score61];linarith only[B,L,S,b5,bad62,c0,c4,d0,d4,g0,h,h6,k1,l0,old62,ubn,ubd,plush1,plusred,q,r,score61];obtain ubd|ubd:=ubd;linarith only[I,L,M,S,a2,b5,bad62,c4,d3,d4,g4,g7,h,j3,l0,ubd,plush1,udJ,q,r,r3,score61];linarith only[F,I,J,M,N,S,a2,b5,bad62,d4,g4,g7,h,j3,l0,ubn,ubd,udJ,q,r,r3,score61];obtain h6|h6:=h6;obtain b6|b6:=b6;linarith only[C,I,a2,b6,e4,h6,p,ub3];linarith only[B,C,I,L,M,a2,b0,b6,b9,bad62,e4,g7,h6,j3,ubn,q,r3,score61];obtain ubW|ubW:=ubW;obtain ubd|ubd:=ubd;obtain g4|g4:=g4;linarith only[B,I,L,S,b9,bad62,c0,c4,g0,g4,g5,g7,h,h6,k1,ubd,plush1,udJ,q,r,t];rcases y with y|y;linarith only[F,I,L,M,Q,S,a2,b5,bad62,d3,d4,g4,g7,h,j3,ubW,ubd,q,r,r3,score61,t,y];linarith only[B,F,I,L,S,a2,b5,bad62,d3,g4,g7,h,ubW,ubd,q,r,score61,t,y];obtain plusboost63|plusboost63|plusboost63|plusboost63:=plusboost63
 linarith only[ubn,plusboost63];linarith only[B,C,I,L,S,b5,bad62,c0,c4,e5,g7,h,k1,ubW,ubd,plusboost63,plush1,q,r,r3,score61,t];linarith only[B,L,S,b5,b9,bad62,c4,d0,e5,h,h6,ubW,ubn,ubd,plusboost63,plush1,q,r,r3,score61,t];linarith only[B,I,L,S,b5,bad62,c0,c4,e5,g0,h,k1,old62,ubW,ubn,ubd,plusboost63,plush1,q,r,r3,t];obtain plusboost63|plusboost63|plusboost63|plusboost63:=plusboost63;linarith only[ubn,plusboost63];linarith only[B,C,L,S,b5,bad62,c0,c4,d0,e5,g7,h,k1,ubW,plusboost63,plush1,udJ,q,r,r3,score61,t];linarith only[L,S,a6,b9,bad62,c0,c4,d0,e5,g0,h,h6,k1,ubW,plusboost63,plush1,udJ,q,r,r3,score61,t];linarith only[B,L,S,b5,bad62,c0,c4,d0,e5,g0,h,k1,old62,ubW,ubn,plusboost63,plush1,udJ,q,r,r3,t];obtain l0|l0:=l0;obtain w6|w6:=w6;obtain g4|g4:=g4;obtain c1|c1:=c1;linarith only[B,C,a2,a6,b9,bad62,c0,c1,d0,e4,g4,g5,g7,k1,ubn,q,r3,score61];rcases y with y|y;linarith only[M,Q,a2,a6,bad62,c1,c2,c4,d0,d5,e5,g4,g5,g7,k1,ubn,plush1,udJ,q,r,r3,t,w6,y];linarith only[F,M,a2,a6,bad62,c1,d0,d5,e5,g4,g7,h,k1,p,ubn,udJ,q,r,r3,score61,t,w6,y];obtain c1|c1:=c1;linarith only[C,F,M,S,a2,a6,b5,bad62,c1,d0,e4,g4,g5,g7,h,k1,ubn,udJ,q,r,r3,t];linarith only[F,M,S,a2,a6,b5,bad62,c1,d0,g4,g5,g7,h,k1,ubn,plush1,udJ,q,r,r3,t,w6]
 obtain g4|g4:=g4;obtain c1|c1:=c1;linarith only[B,C,a2,a6,b9,bad62,c0,c1,d0,e4,g4,g5,g7,k1,ubn,q,r3,score61];obtain c3|c3:=c3;linarith only[F,L,M,V,a6,bad62,c1,c2,c3,d0,d5,e5,g0,g5,g7,k1,ubn,plush1,udJ,q,r,r3,w6];rcases y with y|y;linarith only[M,Q,a2,b5,bad62,c1,c3,c4,d0,d5,e5,g7,h,k1,l0,p,ubn,plush1,udJ,q,r,r3,t,y];linarith only[F,M,a2,a6,bad62,c1,c3,d0,g4,g7,h,k1,l0,p,ubn,udJ,q,r,r3,score61,t,y];obtain c1|c1:=c1;linarith only[C,F,M,S,a2,a6,b5,bad62,c1,d0,e4,g4,g5,g7,h,k1,ubn,udJ,q,r,r3,t];linarith only[F,M,N,S,a2,a6,b5,bad62,c1,d0,d3,g4,g7,h,k1,l0,ubn,udJ,q,r,r3,t];obtain c1|c1:=c1;linarith only[B,C,E,F,S,a2,a6,bad62,c0,c1,d0,d5,e4,g5,g7,h,k1,l0,ubn,udJ,q,r,r3];rcases y with y|y;obtain ubd|ubd:=ubd;linarith only[G,I,M,Q,S,a6,bad62,c1,c2,c4,d3,d5,e5,g0,g7,k1,ubd,plush1,udJ,q,r,r3,t,y];linarith only[M,N,Q,S,a6,b0,bad62,c1,c2,c4,d5,e5,g0,k1,p,ubn,ubd,plush1,udJ,q,r,r3,t,y];obtain ubd|ubd:=ubd;linarith only[F,L,M,S,a2,a6,bad62,c1,d3,d5,e5,g7,k1,l0,old62,ubd,plush1,q,r,r3,score61,y];linarith only[C,F,L,M,N,S,b0,bad62,c1,d5,e5,g7,k1,l0,p,ubn,ubd,plush1,q,r,r3,score61,y]
set_option maxHeartbeats 140000000 in
private theorem uDvL {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:bZAT o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (c1:bZAC xr yr)
 (y:bZ2 yr uu zz)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:bZJc w yr rE zz rA)
 (g4:bZHN R)
 (b6:bZAB d)
 (h6:bZFO k z)
 (c3:bZAi rA)
 (j4:bZH e)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (C8:bZJ2 k z)
 (k1:bZAi rE)
 (r3:bZKJ R T xr rE)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:bZEG yy g xr rA rE)
 (q1:bZK1 yy g rA)
 (r6:bZJJ yy g xr rA rE)
 (A0:bZPI k z)
 (D4:bZHu yy R T g zz rA)
 (E7:bZH5 yy R T g zz rA)
 (u2:bZIP yy R T g zz rA)
 (C6:bZKm k z)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (ubc:bZC a e i m k z)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:bZBY o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusboost63:bZo b m k i)
 (ub0:bZLX d R)
 (uhI:bZMq R)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (pluspolar62:bZM o g m i a R)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusred:0<= -g\/0<= -yy):
 0<=16*k-12*l+6*a+10*d-7*o-3*z+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w:=by
 by_contra! bad62
 rcases r with r|r
 ·exact uDvU d3 x b1 B N d8 b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 W c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 s2 S V j3 a3 r g4 b6 h6 c3 j4 B8 j5 C8 k1 r3 w6 n9 l0 q1 r6 A0 D4 E7 u2 C6 old62 score61 ubc ulW ucr ud9 ubW ub3 ubn ubd plusboost63 ub0 uhI plush1 uce pluspolar62 udJ plusred bad62
 ·exact uDvV d3 B N b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 c0 M c2 h Q F c4 d4 c1 y J b9 g7 g0 G a6 S V j3 a3 r g4 b6 h6 c3 B8 k1 r3 w6 l0 u2 old62 score61 ubW ub3 ubn ubd plusboost63 plush1 udJ plusred bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=16*k-12*l+6*a+10*d-7*o-3*(a%2)+63*i-10*b+16*yy-2*R+4*H+2*T+8*v+4*w:=by
 have old62:=row_i r pr
 simp only[grade] at old62
 have score61:=uAHr r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine uDvL (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex nc;omega
 ·clear * - old62;omega
 ·simp only[ue7] at score61;linarith only[score61]
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
 ·clear * - prev67;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX70
