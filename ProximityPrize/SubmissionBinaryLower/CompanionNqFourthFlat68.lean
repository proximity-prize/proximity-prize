import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthFlat68Part1
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section UnitCompanionNqFourthFlat68Part2
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGABg,jGABh].getD i jGABg) (fun i=>[(wVJ),(wNM),(wHe),(wDY),((fun t=>jD (t%268435456) (t >>> 28))),(wEB),(wB6),(wA),(wF2),(wGq),(wEb),(wOE),(wH9),(wPr),(wAT),(wX1),(wL1)].getD i (wVJ)) (wVJ) 6 1 5
set_option maxHeartbeats 14000000 in
theorem uDmC {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (C:0<= yr-zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:0<= -xr+uu-rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:0<= k-4*d+2*o+2*T+2*rA)
 (m7:0<= yy+g-rC)
 (R4:0<= d-2*g₁+P)
 (U4:bZCq k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (plusintA2:bZIa a)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 rcases D with D|D
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB1
    (bKA 0x60c0b600185cb5ad7d1078dc46e21ad05c0b581adc03f4f83d02e25dd21c021f943f2bb18ab3d5fba031c5117adcb952b86ccdf21d402fbb694984ba32e8a5c27684bbd992688836612e87a2d2ea28bce4f76c02bbb64f08bb0021fd1018e2dc3f0e1c3870a21343c8c7022411300af679d5e1f18fc62f883e234475442b3e1f1820ad441b46ce5790420f009ff1a2fe021d05018e2fbf910770340c81475258dccb20901083a04e119caca188e47d9411a94bab980eddff4616ca3315c6015d7af6e5c17af2bd79bd617ac74cf02e07a932f5f5848e993b6bc9711c8f0fc0ff804f5ebd2771e8e053c646f870c6c018fc4873c24881eb55410a9831031fc9080f00a30c879c9f9536adf0e2423fe03c67d19bc080092e127020c283090547702dc083025407c09f0aed1234e4fed4d01c92b81117e95c98780779743f0fd1fd17e14b0c2ed00c6c0bc3f41bdb084849599c9eea015e5c864758043b780c713d1f870e1c38591c5c6007ca6778dce57c04c9029f0755cc3943800c7f508c5419cfce358cc63a82860e01a050c3d1cafbcd738b1e02f4f525991f04909300ff06cc1b2834248e6f59ad06ecb8e68908a7b395d7980f009f264d214e09e414f1411e1c31b0063f19d3f95a12005018a904012c2a020150727e496afc34422b80c4ded2c60c3565843c14a614a61942a7c0d00129819591d005905641bb078429ae74bf64a32bc0905f4a67809ffc3d1f45e293b68d2e7d5bc12e2407c611a475faacd4053c360f440579065c47f00fc9f88009cc700fc1f33c849cf2e2421f5799d5d20b6ad4660a701452911289ed50f3026f03c83ef011fc8871286fbc9f74fbc03f69afc8f9174e21a986a4fa953e9239d2e0d1f780ff42c0c71587c758140f20f2804f7973c31138e0c7063b42f28047fa060d6c80d1e5a3cf5452fd3439d2ee14f2807f8ef031c5817a499e027ff0f47d178a4eda34b9f56f04b8901f184691d9f5008755818e1c87a2ac8305c08fe793e220931cf07c19e4049c1e5c09010f85799d5fa411a3385abc0840e33)
    ⟨⟨⟨⟨⟨L,⟨V,F⟩⟩,⟨⟨j,c3⟩,⟨d9,h3⟩⟩⟩,⟨⟨e2,⟨a9,h⟩⟩,⟨⟨p,e7⟩,⟨I,a5⟩⟩⟩⟩,⟨⟨⟨A,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,d3⟩⟩⟩,⟨⟨⟨a8,t⟩,⟨c1,c⟩⟩,⟨⟨c0,D⟩,⟨b1,a7⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,⟨b4,E⟩⟩,⟨⟨b9,C⟩,⟨M,Xh⟩⟩⟩,⟨⟨⟨d2,c6⟩,⟨e5,W⟩⟩,⟨⟨v,K1⟩,⟨f7,L5⟩⟩⟩⟩,⟨⟨⟨h0,⟨l8,j6⟩⟩,⟨⟨U3,m7⟩,⟨R4,U4⟩⟩⟩,⟨⟨⟨old62,score62⟩,⟨ubT,ubU⟩⟩,⟨⟨ubk,ub1⟩,⟨ubb,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmB L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b4 E d8 b9 C M Xh k4 d2 c6 e5 W v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 plusintA2 ub1 ubb bad62
set_option maxHeartbeats 14000000 in
theorem uDmD {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:0<= -xr+uu-rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:0<= k-4*d+2*o+2*T+2*rA)
 (m7:0<= yy+g-rC)
 (R4:0<= d-2*g₁+P)
 (U4:bZCq k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (plusintA2:bZIa a)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 rcases C with C|C
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB2
    (jP 29 (jP 39 (jP 65 (wZ3 0x4cc09803943c6578c7e38de3014a112d4fca16b004a0278062053f392e6fbee7e67b4a6fd) (jP 47 (wAI 0xa20f04183a4069c2b89c5c3742da1ed0368290964d2c433604508a8e1fd7b8ade7924b67d) (wJG 0x73070b606d031e01082469c1b49f42ef8f3021e2a53a40a18a716d0ed0ad61b43b43fc71bc3808fbbef7530781df))) (wW5 0x3c0790291d03ae47c3a847a3188fb47847914c1b444850808ebf06e2372813c1dc6027c6c0ef)) (jP 29 (jP 53 (wMZ 0xa3da88b3011cfe2ced661668b2caa974aba507b97585854f7673bdc05faac0ef) (jP 39 (wAj 0x1673606a0d6650d35828f11e1c627a27a03c9ce16bc6771d61d619e45dce38c98e57d26b7f33b81df) (jP 51 (jP 63 (jP 54 (wTM 0x7957b29d4c649b35398a51a0a7f2ab887443a2bf093800c0b4087393e3f8af814c4eb6fb9ab81df) (wDa 0x19017e022cfe12fda5f825fd148d461edd45d9223097e088ca6f88a203036b6886713e780474bf0f02f202be2ec0ef)) (wGa 0xc8f9a969feea1202a5e4aba960b826817056391f67cd2da52ab81df)) (wPZ 0x6d83900140a0050441e45451410bfcea33544151201e0d917ac64b51a51a1397c8ef39be7ada8332581df)))) (jP 39 (jP 65 (jD 1749908 0xf6c1ec0c198f746b7eadfee7f77a2c1208903516c8bebddc65a9c51217bf3626385d607033deef013f7180ef) (jP 47 (wHG 0x2e30420c3005ae0ed4236ac8ddb2422c6b780b7825294178e92b22ea193e189e0326cdf7ed346bb1e0869acdd) (jP 53 (wDc 0x2393e1b812904001d4fc35e7) (jP 48 (wHE 0x1b306c38f05440aee15c22b99a2c0c7e913e2d1e395076c2924a77827f8a2c5730dccbab004c71bc36021e190347bbdfcb9b81df) (jD 1705114 0x43b00cc4d08031102c98182511fa6b030684901bc51fa309722c088b26568a4b0326848b4241922a86338de087b0c523bf4212eee9199f781df))))) (jP 53 (wA6 0x1e43f9097e3ad228ed882e3ff051dcd4760a3b12989da1bc1146ad0062a18781ee4ed8e67f99ab8b92af81df) (jP 65 (jP 48 (jP 31 (wCJ 0x6ccd81f017501c3a11f5a2eb0c1ecfad2d1a2476e0acc1f5c2236fe761ce7797bd666ff5c6db81df) (jP 51 (jP 63 (wEl 0x49648d743c29fd8fc456e0ec656b6280607e17f0148668ce27e793a0146a28d726b7d) (wCA 0x647c6008879043984ff750499d2f51c6a869090eb38e079de3dbcd2da52ab81df)) (jD 1836182 0x1d760f3c0233036600d39109b910db46cc42ef7386dcd0db0436c4290b8be6c5330594cd80b23efcdffc83ba8be5abfb2df781df))) (wMq 0x36c86fe30dc3fe5906e41f96108f05d981f979fe583f2c2904240b0f4dabdec3ef6266863e221e0b00a19205c703f39f810f7bdf0c68e63d381df)) (wX1 0x36c0d8d641cb8a56e3b68acb2eff3a3876e6ed83b626e005f07cc0f103c1b6f1bf349d27ce6fbffe033f95009fcd80ef))))))
    ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,b2⟩⟩⟩,⟨⟨⟨d9,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨e7,⟨I,a5⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,c8⟩,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,d3⟩⟩⟩,⟨⟨⟨b8,a8⟩,⟨t,c1⟩⟩,⟨⟨c,c0⟩,⟨D,⟨b1,a7⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c4,n⟩,⟨b3,b4⟩⟩,⟨⟨E,d8⟩,⟨C,M⟩⟩⟩,⟨⟨⟨Xh,d2⟩,⟨c6,W⟩⟩,⟨⟨U,v⟩,⟨f7,⟨l0,h0⟩⟩⟩⟩⟩,⟨⟨⟨⟨l8,j6⟩,⟨s1,t7⟩⟩,⟨⟨U3,m7⟩,⟨R4,U4⟩⟩⟩,⟨⟨⟨old62,score62⟩,⟨ubT,ubU⟩⟩,⟨⟨ubW,ubZ⟩,⟨ub0,⟨plusintA2,bad62⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmC L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b4 E d8 b9 C M Xh k4 d2 c6 e5 W v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 plusintA2 ub1 ubb bad62
set_option maxHeartbeats 14000000 in
theorem uDmE {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:0<= -xr+uu-rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:0<= d-2*g₁+P)
 (U4:bZCq k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ucd:bZZ m)
 (plusboost63:bZo b m k i)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (pluseq67b22:bZFd P d)
 (plusintA2:bZIa a)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain U3|U3:=U3
 ·exact uDl8 F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 C M Xh k4 c6 e5 W U v K1 f7 h0 j6 s1 U3 m7 R4 U4 old62 score62 ubc ubT ubU ubW ubk ucI ucd plusboost63 ubZ ub0 pluseq67b22 plusintA2 ub1 ubb bad62
 ·exact uDmD L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 plusintA2 ub1 ubb bad62
private def bKB:=tree85 jP (fun i=>[jGai,jGABi,jGABj,jGaj,jGOf,jGABk].getD i jGai) (fun i=>[(wBu),(wAC),(wL5),(wFI),((fun t=>jD (t%268435456) (t >>> 28))),(wFK),(wAT),(wC5),(wEu),(wAZ),(wUq),(wIG),(wJX),(wK4),(wH5),(wBp),(wGX),(wK9),(wGe),(wIu),(wGh),(wKB),(wVy),(wER),(wCL),(wD1),(wR5),(wAI),(wNi),(wHf),(wAE),(wBM),(wIH),(wRv),(wYG),(wLr),(wAz),(wA1),(wPl),(wAP),(wIk),(wFJ),(wII),(wTw),(wBN),(wS),(wA2),(wBR),(wAR)].getD i (wBu)) (wBu) 7 3 6
set_option maxHeartbeats 14000000 in
theorem uDmF {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:0<= d-2*g₁+P)
 (U4:bZCq k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ucd:bZZ m)
 (plusboost63:bZo b m k i)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (plusintA2:bZIa a)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain h0|h0:=h0
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB3
    (jP 51 (bKB 0x8683b9eb3812160608393fc7973064cec078789b380ec119e1681c233d0a81c007f013079681c25030482c1182013b49a5b0696c2df20140c04b50a67c27430905c6fbf053e4a5be2b6dfc0398b303b89e9a0ba00a1c8ab715d84ab7037814ff2aadc455b090823f10148cfa770a78c29e313c3c055b05404a4711e9c48637df55bca78f1d3bf86c2f8b00d00d91c44362b900382fcae223821725ec2f62ac01c01604ba05f0b29c1fb8bc8c55f1f1f09a5768368e6c7c4de12b0a173ef090828c51037507a839c843c5646ebe043de637e15604d08fa821b1149f2120787820900bfc6673622f209e06be0600b216edef8193c0a314a46903de768fa28fa693ef34c8de7893e26cdbaf46033d7df02fdccd81ee039872c3889c805ff39157357c6bdd264555e59911113147946f3c311de8067ae80053b303dc4023a4f0f0412017f8cce6c45e413c0d7c0c01642ddbdf032781462948d207bced1f451f4d27d9893f1a646f3cd9b95e8c067afbe05fb99b03dc0730e587113d00bf79b63ea4eb38c3ece49a28aa32b32489222816190b2e12379dbf2700cef702fd6607b8943f284988962f85ae74b108120a5058d13e190cb0aa375f531a5bbe0228a2e856c3c1bc748481e1e3b005f169e619787578612c175babc345e12f82a6ad8cdac645c0163265225e1ca655f11b9ee9f15d57e35049e4e207b8c02f8b407f1d2ca0971923ac9180b9c6e4f59234648910490c4163eb3610947d4a3ea559100de8324726328825373e22515fab648c127b0840f701c03981dc4e93c3c92802f9704cfbcdb415da0808601cd0eed049b4024c524092b939be4e023f0393845d106d00a4e1cb0d1262c6e7b7f2c94dd049d79640f701ed3971d84ef80be7f80790d24e3885d42ce5750b44290e116169d3719538a9c953042987e096871373efc885824f7181ee02807302f89ca13c3c6b1f51cac8dae52cf17f29cac85062402914e059a6b56263188e5450cf38375e7d53441f1b5c0ba24ba3023f5629c01bf1843ed63ea39591b5ca59e2fe539590a0c4805229c0b34caacac6311ca8a19e706ebcfaa672be36b817449746047eac538037e3087d1ac8718b7b8552b8017811fc5438c42f042321adf0230344366187000ea01198e17e6187644edee065c099738dab785e0bc716b5e09a10a096132e8746a2c4e84dba9d1163164182e3b6238262d2639651baf48665dca2c1a789c0f1a0d9225d9e22b0e641911d36099edcdefa79b5db0105b030f0c80e31) (jP 39 (bKB 0xa05407c027e04a1cf0f06e0c3b02b258c9b64931779edc290a1c5442ac56e1b72c0380431f8108e80e67e6adb843e20e07bc503fb70c2b05c8b195c2b11ae6ad88c0438d12f017e0ad820e0d31c0705c227bd0e733cbda56c10f841c0f78a6773dc785c0724b1e5c89df8bbf3ade27810f88a7979635bcb90f215fe07a42d024523fef75ce678e7aade10fe20f81ef178de07) (jP 30 (jD 1836183 0x7af834914614230b450b4a30b114e4b1b1550b413991285903cc3438c58d32049d154b02d991d610109d4aef39be659dce6718df81ef) (jP 30 (wK9 0xbc043bec3ee8a92fb8bbd91f8241d5482a44a89223548c679f1fb1706d14a314976a6ee01ce67467017ea6011fc7c0f7) (jP 67 (wGe 0x4e86145c484c2e187f093c05f8b89017e0b104518b3fe2c98beb0b160b2c319849f0293cde7fd0deb92bbf9185fe) (jP 27 (wIu 0x5805f5f05d3aa057f3ec955afb15ff7ec3ec5f450911bb6733313314f61f4acb4fb2851beeb7c0df7de023c0748dc0df) (jP 32 (bKB 0x1414879d1fd9007800c73c6351ce220b400b8fa415ac49448ac5549620afedea1a9e29e0071b9f8f42d19158348d7f8547f094df7e7e8882828211d91f00c464881e1ba4548fea57c179992043cc664f5319af318506f7c17967a181a057caf8c87664e382c8f301bf179af262b9e0410d49c2e28deffc5eb1aebb61033d0505f00c053df4483f974002b4c650722801a8a84f22d46180ab22569856a26f7e570883e176ed7400c994cf230d8ac4a06c6463c5a9a6687179fc1e332006d2eb81beff1df975f87d60037e16afdbb02c38809e70bfc9b60a7c175ba10fc5397100d398b9cb9089bbfc712fd2702734f20d858af79d1fda1e00294e15) (bKB 0x5239c02ff3f47b20b5fe1e32f66478c5cffb891e4f18260f23c5a280caaf25d7c448f571c6e38b6a767b3e9e7f06794dff36fe067c48f2f1d914399bdea2800df01cb39c2184f08c114c4fcfcececed0505046381e83be04a1f59f22a2d31551530ff2d30530a9374012f25614c79026e4dd792f16c230bc6f8e1a4dcc94f82ae5d006fc55c389d064016d4f9224ff95a3c0d1e39511e41eef7f206d1e1531bffb14809fc33ae33854cf8ed1e168f3314875bc4f2d8bd7f8c426ee078c248d814533a46e48cdca903812071803643341f9c79599704c3c1157cde7c19f0a4d6275dc705dc52070a40e649ac30bf88cd0d80e02cb8ec27caf05b227cf051dcef9ea5a16aaf282bca63b0a0ec203fee41585348a1f377e3f6013589a699ac4b29c23abca2af2c4f5a43b081bf01c04961c44f5102fc273e00316ca6deaa6de3b14eaada60ada62536e2239e8873403fdd7dda5580570fcddff0358a81d9f1639fe4dc89c1b81b18d521c473f921cd01bf02004972084e5b70b6043c1aba0d5f4453d6eb05d632c88591d820b04126fccb7f52b5cdf7fd05aeff4a7f028f5aeb0dd66860257b9164037e335ddd9d9d8dc180801160d1d17432d68050a315660cc2ed0418c5e6ffca326dcff49e7a034183093607bc4bb7a2e0887120331d89d10dd6620988c2a46e1dda176963ed6f21473379e2008041db148e9b5d811f98866284a326e00df8bf67a899b86f404ea04e22d158a71454561785eb5d20ae90a8a9a9fcf7f21bf92a56b844f1bbf7690a95537dfe74ffe5d880bf9d82f42a8ae138b953f80df8f15f7e7e828282763e02c8418feaa60a709403fc88480d4c0acdff8703b05a0afe8e3a98a9b3b0d592501bf1269f1ad1f202a5bcc4158af30a3fd6f305e615e4d8f87f300ff98c089d1bcc4d90de7fd417738d89475f72d885e7b2d8160b963e037e3455dd9d9da3221e1ca1063faa9829c0a0eb80ff2035303e37de1c2ec03e2be645238ea62a6cec35642806fc49a7b4e27ac7f2a9814d0281d77818d4c07c6f3e7222b049807c2be33f8a9854cd261ab10a6c46a3e021ebc104f7c9fcb4c14d10827db17ad303226f7ce89b80f86f8da79567a61a666e155ca100df89d3f46802a2de6105615e60a3fcb79817982bc8d8f83f99f318089d0de61364379ffa81773851f075f0ec4aa5b085e7996c0582e2c7db1a66e35f7197c04f7379dcbe770d54faf9dc1e770bcec20a326f4821bb6b2ffb518c8dffc6efe61dc52afce42bcf185e9736879df65cd859c7cb7a4037e03da9303e89e2770700b00f2c711f14709af5c60c614611e47c1ce931e7fcc464dffc71f5fe3aec6c255d8eb897f27c037e2b4bd59e4bc041d7e9f96905280032355c2b9612d21c99bcf38598b33aa9e90d260c2ab20006fc4993be0a017d7ace466acc57fbf43e8996ae2c9d8e31d72a95083cdefad4aa63df794053c9158f57e60355c06f8a91f2c0439903da229329228affbf61f6244d1a2ebec78c7ae5ab7835337be0b943e357b5f014f6a2a0f46f301d4680df1753eaf00ee2bc4afaf37257e5cdc549fd2ebe0baf97362aed31f09f47a23c4478a9af657ff151137ff7785daf023d777e8ee2973f2c7f2b57d63e01be3ac5df9f9d9d9da32220a0a08c703d077c0943bec7f05e24a7529c5ff529c14f114d926182c4abd43c1f341e8ddfa163a7894e1f789ae05fe9f62ac6af24980df8b70f10505f00c053df4483f974002b4c650722801a8abd18602ac895a615a89bdf95c13c88083e176ed7400c995162b1281b1820f16f2cfc07463b2019d9d6593fc6a70ce0686ea4e229c1f91bbfa2b161814e144870e9a9f42aff096ff193672f14114f80da709ca7e190500bdf9ccc95f8cd2ab21a556f4096c381548e1197147346f7f0cf0192bf1520fe39e00e792bfa3409b11a557b022d5951f04f4b5e029243062fe6fa45605c70cc37280ae8be82246fbf3d83e844438766fb9a603018ab362537fd7fc90d043d1ffb29f835a351c1f83399b899850faa9f09426fff4f836f6afe04fe9fb670d5f235a06fc5407e59b81609baa3ac9be69219110902bfc5a8e9c1050bb1648703f9813c2dba05fd25b35052c91200df8a2f7e9c1d00e005300fe8ea66454332a8aa093420e860a6c3c98337e6fbe27015414dfdeaa44dde12dde4d))))))))
    ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,⟨b2,d9⟩⟩⟩⟩,⟨⟨⟨a0,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨e7,⟨I,a5⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,c8⟩,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,⟨d3,b8⟩⟩⟩⟩,⟨⟨⟨a8,t⟩,⟨c1,⟨c,c0⟩⟩⟩,⟨⟨D,a7⟩,⟨c4,⟨n,b3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b4,E⟩,⟨b9,b7⟩⟩,⟨⟨C,M⟩,⟨Xh,⟨d2,c6⟩⟩⟩⟩,⟨⟨⟨e5,W⟩,⟨f7,l0⟩⟩,⟨⟨h0,l8⟩,⟨j6,⟨s1,t7⟩⟩⟩⟩⟩,⟨⟨⟨⟨R4,U4⟩,⟨old62,score62⟩⟩,⟨⟨ubc,ubT⟩,⟨ubU,⟨ubW,ubk⟩⟩⟩⟩,⟨⟨⟨ucI,plusboost63⟩,⟨ubZ,⟨ub0,ubp⟩⟩⟩,⟨⟨pluseq67b22,pluseq67b26⟩,⟨plusintA2,⟨ubb,bad62⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmE L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubc ubT ubU ubW ubk ucI ucd plusboost63 ubZ ub0 pluseq67b22 plusintA2 ub1 ubb bad62
set_option maxHeartbeats 14000000 in
theorem uDmH {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:0<= d-2*g₁+P)
 (U4:bZCq k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ucd:bZZ m)
 (plusboost63:bZo b m k i)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (plusintA2:bZIa a)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain c0|c0:=c0
 ·exact uDl7 L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ucd plusboost63 ubZ ub0 ubp pluseq67b22 pluseq67b26 plusintA2 ub1 ubb bad62
 ·exact uDmF L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubc ubT ubU ubW ubk ucI ucd plusboost63 ubZ ub0 ubp pluseq67b22 pluseq67b26 plusintA2 ub1 ubb bad62
set_option maxHeartbeats 14000000 in
theorem uDmI {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZCq k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ucd:bZZ m)
 (plusboost63:bZo b m k i)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (plusintA2:bZIa a)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain R4|R4:=R4
 ·exact uDmc L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I A c8 a1 G q x r d3 b8 a8 t c1 c D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI plusboost63 ubZ ub0 ubp pluseq67b22 pluseq67b26 ubb bad62
 ·exact uDmH L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubc ubT ubU ubW ubk ucI ucd plusboost63 ubZ ub0 ubp pluseq67b22 pluseq67b26 plusintA2 ub1 ubb bad62
private def bKC:=tree85 jP (fun _=>(wAX 0)) (fun i=>[(wAX),((fun t=>jD (t%268435456) (t >>> 28))),(wBH),(wAZ),(wBM),(wT),(wRx),(wCy),(wB8),(wBZ),(wA),(wNI),(wAI),(wFG),(wEB),(wKy),(wPt),(wTx),(wF5),(wKa),(wAf),(wAj),(wAv),(wPZ),(wK4),(wDQ),(wE),(wTY),(wGz),(wI1),(wAM),(wCv),(wZ2),(wPW)].getD i (wAX)) (wAX) 7 1 6
set_option maxHeartbeats 14000000 in
theorem uDmJ {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZKc a d o R g g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (pluseq67b22:bZFd P d)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB4
  (bKC 0x1b1b4431271d4326715f9fcc645c9cc253c8db8cf807c097c5cc2e80f407e86280f8129e0be10a1bbfd7025f8f329b747f06afd8af0f6a4ab517cc16b5fc42d24fd97f04fc4fb1050af7566c97f250c543134d0cb016c4a737fe6b838fa9f9aff43b83c330181bf17e0f052bc68319a4ae30793f954292a4150544e015d9668430684205f9bef080f23f301fe7fb99dd62ab037e293fd9856e71560a5e014d7b968f129af9968f24daf226614ce3e7c0e7c0636f2968f25db715db765b170489f1670f02b7937de13c4417fb543e32d1f499d073ee33c3e06fc07ad26c8b07a812031f3f0a61da73e0c07168862623dba99c539f23318998c6c235488df6884f377e97b0304893d6c071c42a73e50579d680df8ccf76416b5b03112800533f0237ff6f606961687d08ddee4cce08c72ad262d78dc2a240d3c24412c35898b1f533b4f34e0e6efc19883f9e7b0d3db1a1a00c60c6e863bc981f9ea6037e31b9c738385c57de1e3128f6ef029848c252648024035c25e0ef343733f01f8f686fbc1c1be9a333183bd2a61533a47141e06fc626fc2742662c435018d74cf2ff18b5bdf12e41e47be4a7e37037025393df23e13e04e240e487c17854f8481bef57e12fc08fbdfa2bf05bc6af81bf1819ecc44e880c00cd1807666e6019215224bc83902375496292c440a23f042e2c3c0ad9bef44085407fa63180749a0e78c07037e3131cdb83602b80de34bd9bf34b8316242b84c725ae964c588e84df81be2cd9bff06c2fb01ff4b8d2f2c5db1606fc585fb670d80ae037854bedbe952f0c5850a7130d25c0c646972c584e82df81be1cd8dff86c04bd4be7169bef1c580df8b6b75010a9c61569f88b4c9e1543a0954ab782f63279490420490a8a9505a065c6efdb0097a7f0c41556d681bf1515e854e30ab4fc45a64f0aa1d04aa55bc17b193ca482102485454a82d032e377ed804bd3f862043edad037e2a2bd3a18ea0963d806023769af615f22bf13802e402e44a3b8f217f015709e7025d37dfb01858763bd5fcd8b8573ec05116585907a83a74db4e968e0a9c69c929d56c097c5a393405a02f4d21c1781a71d25377eae23f00ffff4347054f6abc0df8aea74c7658f60500547085c25549b6ca20d360485fc022c272c6fecddffc85da9546942e043ea527b01445931401e2e9b85b618c1c37da160c8ae3da40e290382786abd015b317dc6ffc1f0481e20895d9d9bfd3f683f5579a037e2ca7d3c927ff31b8068f88730515f1cf804f801d4e53d413d414f5c854f8251050bf01dda28d6cddfd9f017bf0cfe7a7fe88dc139c84f9c2d6fec704b8b31c2cc01d101624c65f2f20c12771113788808449c67365058202b3f02d3c1b1f0d4dc6efe1de922e74e4193271c388ed8c68f2cc716601d102c49997cb641c29dc489bc4808c6ca0e080967f02d3e158fc74dc6efe3bc0938e3173a59075b11fb1710e8d9d8e05c80c88f48d3ccde545f7045f71207b486ef64713145f72117d1117d1794f4234702fcd12baf38701377f1b012f40f7945f7b454f037e03d292e3d83db1407381c0067b850e511c968b01b80e51b7444200b422d09fc4991e0cddfdaad3835cac6eec483f8f1c3c00d3dc3a9cb8394b9101638afc16ee35b010809e07fc24ce3c1e6effbbdbc26b976377d89a27228f0df76fde1afc4fccbbc45039622be0aac0af85d70dd00f0284097c2a46fff54d57f555b12cced8a0b2030f59620f15298a50b9f034004a60656574016415906ec2e10e6b9c9fd91a94d8caf6241de208983890b618cb823fe4311192c6098e56ad631832b02024664bccdffe3028fb5606fc45378f1c3c00d3dc3a9cb8394b91016385bb82fc55b010809e07fc24ce3c1e6efedddbc26b976377d89a27228f0df76fde1afc4fccbbc450396155055f03fe057c2eb86e807814204be15239bf57f555b12cced8c4cd55bb8885c0225dc4bb6ddc5270c9c0370d943650aec1270bec663393f0165c377af8f62317da21a20d8062ba8411a9f325e037a5f9fd0a7aa68ad897929e94840f0a47a88a01430c12d9a6385ddd818e53c0672ae06f8a24f4a6c7f214f15304a13ac056029e666042061030c0522e066fbe7ca7e6a9e2524aafb1088ed6a59550d19530944afe2a7b21e15c35c30cd579bef3ea5424e152853c94a557037e220fe21284ca04be7f283059fc49f847543d60ab033f889f093e190c89d018b006644ecddfdeb94feb3ad394ec511b8ce18d8f29adde3c810e2a23907ac53366c180b01fccc7377e1807fc1c1b62ef8e454812f8922f8218a3e1cb9a97c8fe35380a62158d2e2c0f13a826801a028602070a98dffe9c281f8a732adb1284e95b1fca53c14c1284b702f84fc58401902e030c0522e066efea788f94fcd53c4a4955f62287ee70a8ed2cb4a2d215a30cf84fa966f847f0aa01300f687026a9f377eaee40f52d096942d193ed2cae06fc550b8f14218fbb8e15081f721f7990c4071d63c038611c308fa80fbc253e381f393f1887df550bd80b2ac98a40f18a7c37dedfbe1afe2fe64871290c97915f8357815f85818490809030c0c2e1a639bf57fa2afb1340e53)
  ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨b2,d9⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,h⟩⟩,⟨⟨p,e7⟩,⟨I,⟨a5,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨c8,a1⟩,⟨G,q⟩⟩,⟨⟨x,r⟩,⟨b8,⟨a8,t⟩⟩⟩⟩,⟨⟨⟨c1,c⟩,⟨c0,D⟩⟩,⟨⟨b1,a7⟩,⟨c4,⟨n,b3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b4,E⟩,⟨d8,b9⟩⟩,⟨⟨b7,C⟩,⟨M,⟨Xh,k4⟩⟩⟩⟩,⟨⟨⟨d2,c6⟩,⟨e5,W⟩⟩,⟨⟨U,v⟩,⟨K1,⟨f7,L5⟩⟩⟩⟩⟩,⟨⟨⟨⟨h0,l8⟩,⟨s1,t7⟩⟩,⟨⟨U3,m7⟩,⟨R4,⟨U4,old62⟩⟩⟩⟩,⟨⟨⟨score62,ubT⟩,⟨ubU,ubW⟩⟩,⟨⟨ucI,ubZ⟩,⟨ub0,⟨pluseq67b22,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKD:=tree85 jP (fun _=>(wAX 0)) (fun i=>[(wAX),((fun t=>jD (t%268435456) (t >>> 28))),(wBH),(wAZ),(wBM),(wT),(wNG),(wCy),(wB8),(wAb),(wA),(wAI),(wEJ),(wRj),(wJx),(wW7),(wBr),(wMi),(wNy),(wE),(wKX),(wJK),(wQc),(wBp),(wTz),(wJi),(wAz),(wCe)].getD i (wAX)) (wAX) 7 1 5
set_option maxHeartbeats 14000000 in
theorem uDmK {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZKc a d o R g g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (pluseq67b22:bZFd P d)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain a8|a8:=a8
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB5
    (bKD 0x686908c095e47f196abac2b6444e9d6253e8d9ce5812c040e12fc7ac47413a0cb304b6687c94f95b8defd7808ff5a9b3d55f035e2f6fa73f243c6aabf0d69539528680d052e2a725015b050378351c2094348e07aa2c5dfa1362ac0d7893af8034fc41cd32530400802709634c8a05d0282bc109a100e2a4e079521fcfe09e55035e2367a6332408e847fcfd642270fd602262bce226a4c16697809782fb605a60fd646c826c82de212f2698e421e703dfbf844c9fae8f8c1d8e705c0d780c024d0e81e70c437931bc822b00474a25eaf0fd1628e9735bc647e8a37aa50b707d503ea86fd164e3fa2e3fa2ecc46f3f056f7184f0217d9bff379010fb8590ade3b2f57742fb17d57035e4463bf121e35429a2b0d69fc298294340682eb1ac75b25986a384080691c0f0448dda41fa1362ac0d78997edc340427bc0c2349fe251814e34320080c56231ace7111003eaf226f7c62f9cdd36ec4fb03fe25f283e557035e2c5b9908015d44086045026df0a8824820a68104085a88c08e309391040e6ec27a1c0f0611b9d00b3c0df428882d29640d78bf5e7b31ec19307bc2b5fd0f7e4c732d7e068388b4646321586bbbab90e48778c1047bf80f7e28939c0f3db98e25afe4b779b5fc4d07035e3653c2642562b4330193e41f9fbcc09151093080207c251cc8c0580c1700534094381e5011f7e0904eea035e21cba40b88586232b3cb23a417f85e097fc645e022f0b35a21bc08be32f307e097b889fcdefc49e2bfebf49797d0ab1f2c8a896db721f4844384f61443c668501a14339b46adc0d0b1a46c0580512e14981fa1bdfd0d197fadee4de3f42d43b4277603801b9c30e52395a2c0dc0e536e910805a22d13f9264b066f7daba70c72e3740d788affe60f006b9c3d3970e55c8816395f85bb9ad810813c1ff12672c1e6f7f77ef0b1cbe377035e2533910786fbb3ef0d7e27e65de2281cb115f0556057c2eb86e807814204be152381faa6abf9aad096bed09cb3863965907952994a2e7c1a004a60cad5d00b21590dd8b84535ce5fd93129e32b035e233bc20d07e057bfc07f298a0a030818159ab9a1a149893b43a539c0e5f04feae06b87cdfe60f006b9c3d3970e55c881638b770bf2ad810813c1ff12672c1e6f7dbbef0b1cbe377035e2533910786fbb3ef0d7e27e65de2281cb0aa82af81ff02be175c37403c0a1025f0a91cefabf9aad096bed0c0c5404fbbc5704013bbcbb01bdde93b2706ed95b2abb24ebee319cbc2cb97702bf8c0d6020652a2587b243241a00cae9cfcc253047c397312f91fc4a7094c42b1a5c1a70e0789d410a00281430103854c70ff03ef4e655b426a7a435bf90a78a982509d602b014f33302103081860291303381f3e53f314f1292557d0848ed4a57550d19530944afe2a7b21e15c35c30cb579c0f3ea5424e052853c94a557035e221fc2243401e7f50457f23f12762802818817f21f11f17305133e04604b38837bf46047dfed3e6840d78986e3306363c26b778f20438a88e41eb14cd9b0602c07f2b1cdef8601ff0706d83be39152049e2497bf0c41f0e5cc4be47f1a9c05310ac697160789d413400d01430103854c703f4e140fbd39956d0944e91adfca53c14c1284b702f84fc58401902e030c05226066f7ea788f94fcc53c4a4955f4228fdcc151da576945a42b4619f09f52cdf08fe15402601ed0e04b53e6f7d5dc81ea5a0ed285a327da595c0d78aa2e3c40863eed3854207dc87de643101c758f00e18470c23ea03ef094f8a07ce5fc619f7d542f402cab2629078c43e1bef67df0d7f17f3243894864bc8afc1abc0afc2c0c248404818606170d31cefabfc957d09a0e3f)
    ⟨⟨⟨⟨⟨⟨L,V⟩,⟨c2,j⟩⟩,⟨⟨c3,b2⟩,⟨d9,h3⟩⟩⟩,⟨⟨⟨e2,a9⟩,⟨h,p⟩⟩,⟨⟨e7,I⟩,⟨a5,⟨A,c8⟩⟩⟩⟩⟩,⟨⟨⟨⟨a1,G⟩,⟨q,x⟩⟩,⟨⟨r,b8⟩,⟨a8,t⟩⟩⟩,⟨⟨⟨c1,c⟩,⟨c0,D⟩⟩,⟨⟨b1,a7⟩,⟨c4,⟨n,b3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b4,E⟩,⟨d8,b9⟩⟩,⟨⟨b7,C⟩,⟨M,Xh⟩⟩⟩,⟨⟨⟨k4,d2⟩,⟨c6,e5⟩⟩,⟨⟨W,U⟩,⟨v,⟨f7,L5⟩⟩⟩⟩⟩,⟨⟨⟨⟨h0,l8⟩,⟨s1,t7⟩⟩,⟨⟨U3,m7⟩,⟨R4,U4⟩⟩⟩,⟨⟨⟨old62,score62⟩,⟨ubT,ubU⟩⟩,⟨⟨ubW,ucI⟩,⟨ubZ,⟨ub0,bad62⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmJ L V F c2 j c3 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 L5 h0 l8 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ucI ubZ ub0 pluseq67b22 bad62
private def bKE:=tree85 jP (fun _=>jGOg) (fun i=>[(wMl),(wYJ),(wBH),(wBq),(wL7),(wK),(wT),(wA),((fun t=>jD (t%268435456) (t >>> 28))),(wEl),(wAf),(wCy),(wAS),(wB8),(wAb),(wEC),(wKR),(wAN),(wEB),(wHi),(wEW),(wKy),(wUq),(wMq),(wFL),(wVL),(wVa),(wBL),(wZF),(wLg)].getD i (wMl)) (wMl) 7 1 5
set_option maxHeartbeats 14000000 in
theorem uDmL {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZH0 a i m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZFm a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= -xr+yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (s1:bZCg k l T rA)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB6
  (bKE 0x19194226383e05bbfca74a6c260d01a0d625cd39241060903482b686d4c049bfe5606fd380cf56067893debcc04415aeee6e0e5048011285e11d1f79704de00c29221523a339141e03fdfdbf23e2605522e05c4801f88510a0e4191213722a8779bdfcb0aa0483fb633540cf899ce72018d357fe19b18497fc4fe852029064f8ff84fc27e0e70528df41102a71390def83a13dcff80afa87033e2befa53158661b1847cc1e84a5a56c4f9a9a36f2d2b05d081c939133204cc816fdc9a56c59e4c59e4ccbe61573f0c6a8f24e027f8df78b0c043edc3c24580a36fbe84a6a81c0cf80f6a4d91a8edcd0fcd8793f8da847ff7ad23ff40ff8c7223023096cd099ec21f22af8c71bff1e2aabb890404048be5e4027b01ffc117c90bf255f033e336b9e820276e510a293fe24cc0a28d26440886218a225ee518c87b72337be38bf39b126c6478c0401ff892e502e557819f17b3e9effce9408c77e408f081686b982f46b57364f50d9e8c87a21be324f4827a4518e34ff0cf7b07ef1a088a81c37c637fe07eaf50324381e8d6f4698f3019f1c2fc96a4bfca7e8bcef027bc321833d83588962016202cd303c6073bc39b039b017cb05ae147e039a17660d62072637df543ca5fe94f7853de9ac7e4062966c7b47c83e329915994c0a632722501282de0271d9857c0da34301a094c04e17237bf2b929a14d9579132dda9307301c0067b850e511c968b01b80e5137424200b422d09fc699160cdefdaac3839cac6ee448af6c78c3c01a7b87ba2f01bb1b77090b05b06d827fc699c583cdefe91af901b9b6ef91069cf107e1ab86dae1c336389fe5acde227840530e5e19056120ac0bf788a950a1c025fc4a70166f37ffab989b1eeaec8b93ed498b1c30f59620f15298a50b9f034004a60656374016415906ec3e10a6b9cafd91c94d8caf2244bb642627d2538caf0500a015e08182a0d5c0a054024c150d0e3538a9e6f7e5f594f957c8851e3c60f0034f70f745e0dd05bb8e1405b056c1ff0d338b079bdfea96e403736ddf220c39220f0d3bdb3be18af13f2d3bc446e0281cb0aa803be11df02a7888e4284025f129013bce67d15f7559149fda931f9883e1cb9a97c8fe25384a61c08014334805a0538992146028604b84a60358e17e73e29ccab644c77466bff214f15304a13ac056029e466042061030c0522e06703e7c97e729e2524aaf9109bd798a43c6db7702a3a48a72a46da54e308610c81408c20f45481b0d9ce579434bd29f156067c47676a52caa868ca984a257f153d10f0ae1ae1866abce079f4aa1a70a9429e4a52ab819f1117c49c50052ec1424b292094a50d817012595386580661330d4829cb59ce07a7a580aa684964a694be067c53576c84465117a5f43824c019880c4138e623e0c61e50278242c719cdefe496f92206940791053d798846330d9a14e4029cff9c18c33908c2182bf71c60650712e15c3029c819dfb160c616c3a8b61d4d3900a0de41ff2e69c801fe51bef118c043e15522fdc788194570ca5d236067c083926c944766866832018fccc18d8f29adde3c810e2a23907ac53266c180b01fccc737be1ba0e2db177c722a408fc463729178e039e85fae006011881884a2840291f0443ca0242242c6006f69bdf92b7c6207640e501819f140bd184c8c2d800cc7a207352e0e97014b815e84d2800da1a898280b189073810c24deffec966c00da0752e08b18a504de45d277e710fd2ff056ca8102049fd00c458d0500040061c22bf383f253156fa2500184481d255f91207d7ae60a8ed2cb4a2d215a30cf84fa966f647f0aa01300f687026a9f37beaee40f4ad0b6942d193ed2cae067c5517db3067803f40806efdb6a01a566382048d00f8f4c9372c0807d70179bdfb01102fa17a0040858075c03a56df819f1703c8c41f0d66edb378681e27f2d66e226280a43970c8d61235817ee22ba850c030b894c059b9ccfa81f756c8a80e49)
  ⟨⟨⟨⟨⟨⟨L,V⟩,⟨c2,j⟩⟩,⟨⟨c3,d4⟩,⟨b2,d9⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,h⟩⟩,⟨⟨p,I⟩,⟨a5,⟨A,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨G,q⟩,⟨x,r⟩⟩,⟨⟨b8,a8⟩,⟨t,c1⟩⟩⟩,⟨⟨⟨c,c0⟩,⟨D,b1⟩⟩,⟨⟨a7,c4⟩,⟨n,⟨b3,b4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨E,d8⟩,⟨b9,b7⟩⟩,⟨⟨C,M⟩,⟨Xh,k4⟩⟩⟩,⟨⟨⟨d2,c6⟩,⟨e5,W⟩⟩,⟨⟨U,v⟩,⟨K1,⟨f7,l0⟩⟩⟩⟩⟩,⟨⟨⟨⟨L5,h0⟩,⟨l8,s1⟩⟩,⟨⟨U3,m7⟩,⟨R4,U4⟩⟩⟩,⟨⟨⟨old62,score62⟩,⟨ubT,ubU⟩⟩,⟨⟨ubW,ucI⟩,⟨ubZ,⟨ub0,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDmM {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZH0 a i m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= -xr+yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (s1:bZCg k l T rA)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 rcases D with D|D;rcases v with v|v;obtain l8|l8:=l8;linarith only[D,F,U4,a9,b2,c0,d2,e2,e5,l8,p];rcases c with c|c|c;linarith only[D,L,U4,Xh,a5,b2,bad62,c,c6,d9,e2,h,j,l8,n,old62,p,q,v,x];linarith only[D,L,U4,V,Xh,a1,a5,b1,b2,b9,bad62,c,c6,d9,j,l8,n,old62,q,v,x];obtain h0|h0:=h0;linarith only[D,L,M,U4,a5,a7,a8,a9,b2,b3,b8,b9,bad62,c,d2,d9,h,h0,l8,n,q,score62,v,x];linarith only[D,U4,Xh,a5,b1,b2,b4,bad62,c,c6,d9,e5,h0,j,k4,n,old62,q,r,score62,v,x];rcases c with c|c|c;linarith only[D,E,L,U4,Xh,a5,a9,bad62,c,c1,d9,e2,e5,h,j,m7,n,p,ubU,v,x];linarith only[D,E,L,U4,Xh,a1,a5,a9,bad62,c,c1,d9,e2,e5,h,j,m7,n,p,ubU,v,x];obtain h0|h0:=h0;linarith only[D,E,L,U4,a5,a7,a8,a9,b3,b8,b9,bad62,c,c1,d2,d9,e5,h0,m7,n,p,q,r,score62,v,x];linarith only[D,E,U4,a5,a9,b1,b2,b4,bad62,c,c6,d9,e2,e5,h0,j,k4,m7,n,old62,p,r,score62,v,x];exact uDmL L V c2 j c3 d4 b2 d9 h3 e2 a9 h p I a5 A a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 s1 U3 m7 R4 U4 old62 score62 ubT ubU ubW ucI ubZ ub0 bad62
private def bKF:=tree85 jP (fun i=>[jGak,jGal,jGABl,jGABm].getD i jGak) (fun i=>[(wBq),(wL7),(wOb),(wEB),(wAE),(wAZ),(wB8),(wHG),(wC7),(wFb),(wIX),(wGL),(wMB),(wBr),(wM),(wJx),(wAg),(wHl),(wPh),(wEW),(wAa),(wAF),((fun t=>jD (t%268435456) (t >>> 28)))].getD i (wBq)) (wBq) 7 2 5
set_option maxHeartbeats 14000000 in
theorem uDmN {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZH0 a i m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain b9|b9:=b9
 ·exact uDmM L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p I a5 A a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 s1 U3 m7 R4 U4 old62 score62 ubT ubU ubW ucI ubZ ub0 bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB7
    (bKF 0x1c351c41302878452843f815bccff8f018980902a8cad00ad092f8701890305030115812f8c878ca784559c0fabb81b13e035aafe00b02cb8c96e810015c02135f87f0ff03f23803809c6580851e0718f20060be1c2fc48003fe5c0782257a60835d45fa1f1a80280b203e12021200518f20160102240899a6fbf121f13f9301e0854e835d45f87f19f1a80280b203e12021200518f201605024a79befc487c4fe4c07820d3b73c51e00d35c3dd1780dd91bb848582d836c13fe34ce3c1e6fbf48d3c81dcc377e0833ea0c154bf0854493e249ec5f0104093e3d5069444f0df4253028c723ed40e508563c9f5eab8230fb21218ca0ca10401b29a60044e433735007a21c179befc41664111286b53337e07d2e36e191e67dd9cff0208cb051e0cc7b014339ffa48086740230ea0b3063565907912994a327c1a004a60cad1d00b21590dd8f84735ce57d93129db2b039e233fb7280a7afe438a91d20a50200409261f8117178d2301232ec2411f672a9c8f64245e52b78c0e7896efb05270e0c078dc5c73996e700bfe1db801f31640ac852a7810e1f8c1f18073b25dc3fb8365055966fbf0ff492dcc67f99e3f82bb7bf0c7fc357135d71386209c4ffe6e320168c24bf891a60c6980d0e6443f00c71c4a7e02e399cbfaaf8272a6468d4571cc357ee0cccead8731f9f1802fffc504e9fe013d8ca5502a94bd36a10e71b505f82acd0e06bf478739bf1a04138a7013f5701ce2c2f99778b5c120a510301052b6140d9cef4c081af84cae2c0783c31fc344ed713b858f713fe6e9c038824be155e0e160e1602876443c0285c4a78089d9cdf98f648e5144ec357b82e27b82896197c32a4ad52614038afe6c905e3844070e0c0a938306047c09206cb0120e27d8e77c80647da6407e0a68ed4a0fc3c14e411fc397cb4bf91ff0e7309391020080a125f06730e1de1704443c047d894f04411c2fbf9ed399757b82c1fa6353f8ea78a98250ad602b014f2b302103081860291b03381f3e4bf314f0a92557e0846fa9fc5520a9e2a60942b580ac053cacc0840c206180a46c0ce07cf92fcc53c2a4955f82297b741303c6fe021ef1cc6c3ee3f707ba2d816c297e98a1c502ff05b6687c106929f3962723fc4cc5dfdd757c0e78a84e982c35f517fa35467801e02cb03ec62303c43cb0132825b8a5b8ac89befbc787d92d5d301f8248f8b0d7d42ff09ab9b5467801e02cb03ec62303c43cb00994296e4a4937df3c787d926ae9407e0960e98264a2d80199a881d6970e970297057a2a9400da1d930502c62a39c10c24df7fd949b00ed0652e0de94a09b039e2d0bcc945b003335103a96313a5c0a5c15e8aa500368764c140b18a8e70430937dff6526c03b4194b837a52826c0e78b42fac1052783e18ff0d191ae323859a389ff9b5c0081424bf136183b0c05246443e01ae7129f011919cdf99a325754519186afb82e87b828a865e19bdadbdc2ab62bf35f05e3108bc1bde022f04780f81b280e6627d1cef95691f53203e0960e49)
    ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,b2⟩⟩⟩,⟨⟨⟨d9,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨I,a5⟩⟩⟩⟩,⟨⟨⟨⟨A,c8⟩,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,d3⟩⟩⟩,⟨⟨⟨b8,a8⟩,⟨t,c1⟩⟩,⟨⟨c,c0⟩,⟨D,⟨b1,a7⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c4,n⟩,⟨b3,b4⟩⟩,⟨⟨E,d8⟩,⟨b9,C⟩⟩⟩,⟨⟨⟨M,Xh⟩,⟨k4,d2⟩⟩,⟨⟨c6,e5⟩,⟨v,⟨K1,f7⟩⟩⟩⟩⟩,⟨⟨⟨⟨l0,L5⟩,⟨h0,l8⟩⟩,⟨⟨j6,s1⟩,⟨t7,m7⟩⟩⟩,⟨⟨⟨U4,old62⟩,⟨score62,ubT⟩⟩,⟨⟨ubU,ubW⟩,⟨ucI,⟨ub0,bad62⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDmO {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZFm a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= -xr+yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (s1:bZPr k l T rA)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (plusintA2:bZIa a)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain R4|R4:=R4
 ·obtain ub0|ub0:=ub0
  ·rcases c with c|c|c
   ·rcases C with C|C
    ·linarith only[C,L,M,R4,U4,a9,b1,b2,b3,b9,bad62,c,d9,e2,e5,j,n,p,ubU,ub0,x]
    ·linarith only[A,C,E,G,I,L,M,R4,U4,b2,bad62,c,c6,d9,e5,j,n,p,ubU,ub0,s1,x]
   ·linarith only[L,M,R4,U4,a1,b2,bad62,c,c1,c6,d9,e5,h,j,p,ubU,ub0,s1,x]
   ·linarith only[L,M,R4,U4,Xh,b2,bad62,c,c1,c6,d9,e5,h,j,p,ub0,s1,x]
  ·rcases v with v|v
   ·obtain d8|d8:=d8
    ·obtain b7|b7:=b7
     ·obtain ubZ|ubZ:=ubZ
      ·rcases c with c|c|c
       ·linarith only[A,D,E,G,I,L,M,U4,W,Xh,a8,b1,b2,b4,b7,b8,b9,bad62,c,c2,d9,j,n,ubZ,ub0,r,v]
       ·linarith only[A,D,E,G,I,M,U4,Xh,a1,a8,b1,b2,b4,b7,b8,b9,bad62,c,c2,d9,j,n,ubU,ucI,ubZ,ub0,r,v]
       ·linarith only[A,E,G,I,M,R4,U4,b1,b2,b4,b7,b9,bad62,c,d9,e5,e7,j,n,ubZ,ub0,r,score62,v]
      ·rcases c with c|c|c
       ·linarith only[A,D,I,L,R4,U4,V,Xh,a7,a8,b2,b8,bad62,c,c2,c3,c6,d8,d9,ubZ,ub0,s1,t,v]
       ·linarith only[A,D,I,L,M,R4,U4,Xh,a1,a7,a8,b2,b8,bad62,c,c2,c6,d8,d9,j,ubZ,ub0,r,s1,v]
       ·rcases C with C|C
        ·linarith only[A,C,D,E,G,I,M,R4,U4,a7,a8,b4,b7,b8,bad62,c,c2,d8,d9,e5,j,n,ubU,ubZ,ub0,r,score62]
        ·linarith only[A,C,D,E,G,I,M,R4,a7,a8,b4,b7,b8,bad62,c,c2,d8,d9,h3,j,n,ubU,ubZ,ub0,r,score62]
     ·obtain ubZ|ubZ:=ubZ
      ·rcases c with c|c|c
       ·linarith only[D,R4,U4,V,W,Xh,a8,a9,b2,b4,b7,b8,bad62,c,d9,j,n,old62,ubZ,ub0,q,v,x]
       ·linarith only[D,F,R4,U4,Xh,a1,a8,b1,b2,b4,b7,b8,b9,bad62,c,c0,d9,e7,j,n,ubZ,ub0,q,r,v]
       ·linarith only[D,R4,U4,Xh,a8,b1,b2,b4,b7,b8,b9,bad62,c,c2,d9,e7,j,k4,n,old62,ubZ,ub0,q,s1,v]
      ·rcases c with c|c|c
       ·linarith only[A,D,I,L,R4,U4,V,Xh,a7,a8,b2,b8,bad62,c,c2,c3,c6,d8,d9,ubZ,ub0,s1,t,v]
       ·linarith only[A,D,I,L,M,R4,U4,Xh,a1,a7,a8,b2,b8,bad62,c,c2,c6,d8,d9,j,ubZ,ub0,r,s1,v]
       ·rcases C with C|C
        ·linarith only[A,C,D,I,M,R4,U4,a8,b1,b2,b3,b8,b9,bad62,c,c2,d9,e5,e7,j,n,ubU,ubZ,ub0,v]
        ·linarith only[A,C,D,E,G,I,M,R4,a7,a8,b4,b7,b8,bad62,c,c2,d8,d9,h3,j,n,ubU,ubZ,ub0,r,score62]
    ·obtain ubZ|ubZ:=ubZ
     ·rcases c with c|c|c
      ·linarith only[F,L,W,Xh,a7,a8,a9,b2,b8,bad62,c,d8,d9,e7,j,n,ubU,ubZ,ub0,r,v]
      ·linarith only[D,M,U4,W,Xh,a1,a8,a9,b1,b2,b8,b9,bad62,c,c0,d9,j,n,ubU,ubZ,ub0,q,r,v]
      ·linarith only[F,L,M,R4,U4,a8,a9,b1,b2,b8,b9,bad62,c,d9,e7,j,n,ubU,ubZ,ub0,r,v]
     ·rcases c with c|c|c
      ·linarith only[A,D,I,L,M,R4,V,Xh,a7,a8,b2,b8,bad62,c,c2,c3,c6,d8,d9,ubZ,ub0,s1]
      ·linarith only[A,D,I,L,M,R4,Xh,a1,a7,a8,b2,b8,bad62,c,c2,c6,d8,d9,j,ubZ,ub0,r,s1]
      ·rcases C with C|C
       ·linarith only[A,C,D,I,M,R4,U4,a8,b1,b2,b3,b8,b9,bad62,c,c2,d9,e5,e7,j,n,ubU,ubZ,ub0,v]
       ·linarith only[A,C,D,E,G,I,M,R4,a7,a8,b8,bad62,c,c2,d8,d9,e7,j,n,ubU,ubZ,ub0,r]
   ·rcases c with c|c|c
    ·linarith only[A,E,G,I,L,R4,U,U4,Xh,b2,bad62,c,d9,e5,j,n,p,ubU,ub0,r,v,x]
    ·linarith only[A,D,E,G,I,U,U4,Xh,a1,bad62,c,c1,c2,d9,e5,h,j,n,p,ubU,ucI,ub0,r,v,x]
    ·obtain ubZ|ubZ:=ubZ
     ·linarith only[A,D,E,I,L,R4,U4,a8,a9,b1,b2,b8,b9,bad62,c,d9,e5,e7,j,m7,n,ubU,ubZ,ub0,v,x]
     ·linarith only[A,D,E,G,I,R4,U,U4,Xh,a8,b2,b8,bad62,c,c2,d9,e5,e7,j,n,ubU,ubZ,ub0,v,x]
 ·obtain l8|l8:=l8
  ·rcases c with c|c|c
   ·linarith only[A,D,I,M,R4,U4,a8,b2,b8,bad62,c,c0,d2,d3,d9,e5,j,l8,p,ubU,s1,x]
   ·linarith only[A,D,I,M,R4,U4,a1,a8,b2,b8,bad62,c,c0,c1,d2,d3,d9,e5,j,l8,p,ubU,s1]
   ·linarith only[A,D,I,M,R4,U4,a8,b2,b8,bad62,c,c1,c2,d2,d3,d9,e5,j,l8,p,ubU,s1]
  ·obtain l0|l0:=l0
   ·obtain ub0|ub0:=ub0
    ·rcases c with c|c|c
     ·obtain d8|d8:=d8
      ·obtain f7|f7:=f7
       ·obtain h0|h0:=h0
        ·linarith only[L,M,a7,a9,b3,b9,bad62,c,d2,d9,e2,h,h0,l8,n,p,ub0,q,score62,x]
        ·rcases C with C|C
         ·linarith only[C,L,a7,a9,b3,bad62,c,c6,d8,d9,e2,h,h0,n,old62,p,ub0,score62,x]
         ·obtain ubW|ubW:=ubW
          ·linarith only[C,E,G,L,a7,b4,bad62,c,c4,c6,d8,d9,e2,f7,h,h0,p,ubW,ub0,s1,x]
          ·linarith only[D,U4,a7,a9,b2,bad62,c,c2,c3,c4,c6,d8,d9,e2,e5,l8,p,ubU,ubW,ub0,q,s1,x]
       ·linarith only[A,D,I,L,M,U4,a7,a9,b2,bad62,c,c2,c3,c4,c6,d8,d9,e2,e5,f7,l0,ubU,ub0,s1]
      ·obtain ubW|ubW:=ubW
       ·linarith only[L,a7,b2,bad62,c,c6,d8,d9,e2,h,l8,p,ubW,ub0,q,s1,x]
       ·linarith only[a7,b2,bad62,c,c3,c6,d8,d9,k4,l8,ubU,ubW,ub0,q,s1,score62,x]
     ·linarith only[L,a1,bad62,c,c6,d9,e2,h,j,l8,old62,p,ub0,q,s1,score62,x]
     ·linarith only[L,a5,bad62,c,c6,d9,e2,h,j,l8,old62,p,ub0,q,s1,score62,x]
    ·rcases v with v|v
     ·obtain d8|d8:=d8
      ·rcases c with c|c|c
       ·linarith only[D,L,R4,W,Xh,a7,a8,b2,b8,bad62,c,c2,c3,c6,d8,d9,p,ub0,q,r,s1,t,v]
       ·linarith only[D,L,M,R4,W,Xh,a1,a7,a8,b8,bad62,c,c2,c6,d8,d9,h3,j,p,ub0,q,r,s1,v]
       ·obtain ubZ|ubZ:=ubZ
        ·linarith only[D,M,U4,W,a8,a9,b1,b2,b8,b9,bad62,c,c2,d9,j,n,p,ubU,ubZ,ub0,q,r,v]
        ·rcases C with C|C
         ·obtain ubk|ubk|ubk:=ubk
          ·linarith only[C,D,L,M,U4,W,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,p,ubU,ubk,ubZ,ub0,r,v]
          ·linarith only[C,D,L,M,W,a7,a8,b3,b8,bad62,c,c2,d8,d9,h3,j,n,p,ubk,ubZ,ub0,r,score62,v]
          ·linarith only[C,D,L,M,U4,W,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,j,n,ubU,ubk,ubZ,ub0,r,v]
         ·linarith only[A,C,D,E,G,I,L,M,U4,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,ubU,ubZ,ub0,r,v]
      ·rcases c with c|c|c
       ·linarith only[D,L,M,R4,a7,a8,b2,b8,bad62,c,c2,c6,d4,d8,d9,p,ubU,ub0,q,r,s1]
       ·linarith only[D,L,M,R4,Xh,a1,a7,a8,b8,bad62,c,c2,c6,d8,d9,h3,j,p,ub0,q,r,s1]
       ·obtain pluseq67b22|pluseq67b22:=pluseq67b22
        ·rcases C with C|C
         ·obtain ubZ|ubZ:=ubZ
          ·linarith only[D,M,U4,W,a8,a9,b1,b2,b8,b9,bad62,c,c2,d9,j,n,ubU,ubZ,ub0,pluseq67b22,q,r,v]
          ·linarith only[A,C,D,I,L,M,R4,U4,a7,a8,b3,b8,bad62,c,c2,d8,d9,h3,n,ubU,ubZ,ub0,pluseq67b22,r,v]
         ·linarith only[C,D,E,G,L,M,R4,U4,a7,a8,b8,bad62,c,c2,d8,e5,h3,j,n,p,ubU,ub0,q,r]
        ·rcases C with C|C
         ·obtain h0|h0:=h0
          ·obtain b7|b7:=b7
           ·linarith only[A,D,E,G,I,M,U4,a8,b7,b8,b9,bad62,c,c2,d2,d9,e5,h0,h3,j,l0,n,p,ubU,ub0,pluseq67b22,r]
           ·linarith only[b7,b9,d2,h0]
          ·obtain ubp|ubp:=ubp
           ·obtain ubW|ubW:=ubW
            ·linarith only[C,D,L,M,a8,b1,b3,b8,bad62,c,c2,c6,d8,d9,h0,h3,j,n,p,ubW,ubp,pluseq67b22,q,r]
            ·linarith only[C,D,M,a8,b1,b3,b8,bad62,c,c2,c6,d8,d9,h0,h3,j,n,p,ubU,ubW,ubp,pluseq67b22,q,r]
           ·obtain ubZ|ubZ:=ubZ
            ·linarith only[F,W,a8,b1,b2,b4,b8,b9,bad62,c,c0,c6,d8,d9,e7,h0,j,n,ubT,ubU,ubZ,ubp,r,v]
            ·linarith only[C,D,L,M,U4,a8,b1,b3,b8,bad62,c,c2,c6,d8,d9,h0,h3,j,n,p,ubU,ubZ,ubp,r,v]
         ·linarith only[A,C,D,E,G,I,M,U4,a8,b8,bad62,c,c2,d9,e5,h3,j,l0,n,p,ubU,ub0,pluseq67b22,r]
     ·obtain b7|b7:=b7
      ·obtain d8|d8:=d8
       ·rcases C with C|C<;>linarith only[A,C,D,E,G,I,U4,a7,a8,b2,b4,b7,b8,c2,c3,d8,e5,l0,p,ub0,r]
       ·rcases c with c|c|c
        ·linarith only[D,E,G,L,R4,U,Xh,a7,a8,b2,b8,bad62,c,c2,c3,d8,d9,n,p,ubU,ub0,q,r,v]
        ·linarith only[D,E,G,L,R4,U,Xh,a1,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,ubU,ub0,q,r,v]
        ·linarith only[D,E,G,L,R4,U,V,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,ub0,q,r,score62,v]
      ·obtain d8|d8:=d8
       ·rcases c with c|c|c
        ·obtain K1|K1:=K1
         ·obtain f7|f7:=f7
          ·rcases C with C|C
           ·linarith only[C,E,G,L,U,a7,b3,bad62,c,d8,d9,e2,f7,h,m7,n,p,ub0,r,score62,v,x]
           ·linarith only[A,C,D,E,G,I,L,R4,U,a7,a8,b4,b7,b8,bad62,c,c2,c3,d8,d9,n,p,ubU,ub0,q,r,v]
          ·linarith only[A,D,E,G,I,K1,U,U4,V,Xh,a7,b2,bad62,c,c2,d8,d9,e2,e5,f7,k4,m7,n,ub0,s1,score62,v]
         ·linarith only[A,D,E,G,I,K1,R4,U,V,Xh,bad62,c,c2,d9,j,k4,n,p,ub0,r,s1,t,v,x]
        ·linarith only[A,D,E,G,I,R4,U,Xh,a1,a8,b8,bad62,c,c2,d9,h3,j,n,p,ubU,ub0,q,r,v,x]
        ·obtain ubZ|ubZ:=ubZ
         ·obtain f7|f7:=f7
          ·linarith only[E,a5,a7,b4,b7,bad62,c,d8,d9,f7,j,k4,m7,n,old62,p,ubZ,ub0,s1,score62,v,x]
          ·linarith only[A,D,E,I,U4,a8,b1,b2,b8,b9,bad62,c,c2,d9,e5,f7,j,k4,m7,n,p,ubZ,ub0,r,s1,score62,v]
         ·obtain plusintA2|plusintA2:=plusintA2
          ·obtain f7|f7:=f7
           ·obtain U3|U3:=U3
            ·linarith only[D,E,G,U,U3,U4,a8,b8,bad62,c,c2,d9,e5,f7,h3,j,k4,n,old62,p,ubZ,ub0,r,score62,v]
            ·rcases C with C|C
             ·obtain h0|h0:=h0
              ·linarith only[b7,b9,d2,h0]
              ·obtain ubW|ubW:=ubW
               ·linarith only[C,E,G,L,U,U3,a5,a7,b3,bad62,c,d8,d9,f7,h0,j,m7,n,ubW,ub0,score62,v,x]
               ·linarith only[C,D,E,U3,U4,a5,a7,a8,b3,b8,bad62,c,c2,c3,d8,d9,e5,f7,h0,m7,n,ubU,ubW,ub0,v,x]
             ·linarith only[A,C,D,E,G,I,L,U,U3,a7,a8,b4,b7,b8,bad62,c,c2,d2,d4,d8,f7,h3,n,ubU,ubZ,ub0,plusintA2,v]
           ·linarith only[A,D,E,G,I,R4,U,U4,a8,b2,b8,bad62,c,c2,d9,e5,f7,j,n,old62,p,ub0,r,score62,v]
          ·linarith only[A,D,E,G,I,L,U,U4,a8,b8,bad62,c,c2,e5,h3,j,n,old62,p,ubZ,ub0,plusintA2,q,score62,v]
       ·rcases c with c|c|c
        ·linarith only[D,E,G,L,R4,U,Xh,a7,a8,b2,b8,bad62,c,c2,c3,d8,d9,n,p,ubU,ub0,q,r,v]
        ·linarith only[D,E,G,L,R4,U,Xh,a1,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,ubU,ub0,q,r,v]
        ·linarith only[D,E,G,L,R4,U,V,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,ub0,q,r,score62,v]
   ·obtain ub0|ub0:=ub0
    ·rcases c with c|c|c
     ·obtain d8|d8:=d8
      ·rcases v with v|v
       ·linarith only[L,M,U4,a5,a7,b2,bad62,c,c6,d8,d9,j,l0,l8,p,ubU,q,s1,v,x]
       ·linarith only[A,E,I,L,M,a7,a9,b2,bad62,c,c3,c4,c6,d8,d9,e2,l0,m7,p,ubU,s1,v,x]
      ·linarith only[L,M,a7,b2,bad62,c,c6,d8,d9,j,l0,l8,p,ubU,q,s1,x]
     ·linarith only[A,D,I,L,R4,Xh,a1,bad62,c,c0,c1,c6,d9,j,l0,l8,p,ub0,q,s1,t]
     ·linarith only[A,D,I,L,Xh,a5,bad62,c,c0,c6,d9,j,l0,l8,p,ub0,q,s1,t,x]
    ·rcases v with v|v
     ·obtain d8|d8:=d8
      ·rcases c with c|c|c
       ·linarith only[D,L,M,R4,W,a7,bad62,c,c2,c6,d8,d9,h3,j,l0,p,ubU,ub0,q,s1,t,v]
       ·linarith only[D,L,M,R4,Xh,a1,bad62,c,c0,c6,d9,h3,j,l0,p,ub0,q,r,s1,t]
       ·rcases C with C|C
        ·linarith only[A,C,D,I,L,M,R4,U4,a8,b1,b3,b8,b9,bad62,c,c0,e5,h3,j,l0,n,p,ubU,ub0,q]
        ·linarith only[A,C,D,E,G,I,L,M,R4,U4,a8,b8,bad62,c,c0,e5,h3,j,l0,n,p,ubU,ub0,q]
      ·rcases c with c|c|c
       ·linarith only[D,L,M,R4,a7,bad62,c,c2,c6,d8,d9,h3,j,l0,p,ubU,ub0,q,s1,t]
       ·linarith only[D,L,M,R4,Xh,a1,bad62,c,c0,c6,d9,h3,j,l0,p,ub0,q,r,s1,t]
       ·rcases C with C|C
        ·linarith only[A,C,D,I,L,M,R4,U4,a8,b1,b3,b8,b9,bad62,c,c0,e5,h3,j,l0,n,p,ubU,ub0,q]
        ·linarith only[A,C,D,E,G,I,L,M,R4,U4,a8,b8,bad62,c,c0,e5,h3,j,l0,n,p,ubU,ub0,q]
     ·rcases c with c|c|c
      ·linarith only[A,D,E,G,I,L,R4,U,a8,b8,bad62,c,c2,d9,j,l0,n,p,ubU,ub0,q,t,v,x]
      ·linarith only[A,D,E,G,I,L,R4,U,Xh,a1,a8,b8,bad62,c,c0,c2,h3,j,l0,n,p,ubU,ub0,r,v]
      ·linarith only[A,D,E,G,I,L,R4,U,a8,b8,bad62,c,c0,c2,h3,j,l0,n,old62,p,ub0,q,score62,v]
set_option maxHeartbeats 14000000 in
theorem uDmP {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZFm a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= -xr+yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (s1:bZCg k l T rA)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (plusintA2:bZIa a)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain s1|s1:=s1
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB8
    (jP 41 (jP 21 (jD 1876629 0x2689f488fc03f11fd713f4fe011a23fbbd0688ae85742f7003c597a2cbc4bff2a60f3bad182ea6763389e04fd6c057) (jP 21 (jD 1340054 0x143d32700fe4f68fcfc02364f70050380e04b5547d3f43879084bea9090cec6a3c09f54057) (jD 2011798 0x13a27e914ae6b6009c52bae52f4ff008d221e104f27f868c1a30bde007f273c9c2803ca9c17bfad1c1db59d8cca4c09fadc057))) (jP 31 (wSa 0x12239a4a110067fae5cf1f80ff) (jP 21 (jP 29 (jP 38 (wAv 0x2252f230220b9119c63202f23f60338119caf61d3813804e02320bd80023a973adec012f4c8ce2bd3ad5815f) (jP 40 (jP 49 (wCy 0x67526aa768c6980a217f153d10f0ae0ae0865abce779f3aa0270a9329e2a4eab815f) (wAR 0x311f1570a9295f0aa734634c05035cd9c0bc053d0878d70430571571d0f97eea84a4c53c549cab815f)) (wAS 0x88f1367dc0a8e91a9c691368538c21843201021083d0d206c3673ade5012f0a7955815f))) (jP 44 (wBK 0x88f1205e060a8e91a9c694e6c54e2484905e2841171a45f33a7f032292a7955815f) (jP 49 (wD9 0x6efe753c6980a235815814f4660840840860524c0ce779f3bf4a9e2a4eab815f) (jP 39 (wK 0x52903a1017f20e4da16c08412061403021b4c4017404b408d8901d0fb2af7c298fb4242dcf1815f) (wT0 0x1baeddf843ee018192246c512348bf2017e085f84891b182b860ae059a725dc808c6191a8564e3a9f7e713b6c2886af12373f41015f))))) (jP 21 (wJx 0x590312b2c83c894c65133e0d0025306566e805902c82ec5c229ae75bec9294e595815f) (wDk 0x151e0a5fc83926b8a6b61829e0f609ae478c5982981602e8be894f9d6f363335e4f1815f)))))
    ⟨⟨⟨⟨⟨L,⟨V,c2⟩⟩,⟨j,⟨c3,b2⟩⟩⟩,⟨⟨d9,⟨e2,h⟩⟩,⟨⟨p,I⟩,⟨a5,A⟩⟩⟩⟩,⟨⟨⟨a1,⟨G,q⟩⟩,⟨x,⟨d3,a8⟩⟩⟩,⟨⟨t,⟨c1,c⟩⟩,⟨⟨c0,D⟩,⟨b1,a7⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,⟨b3,E⟩⟩,⟨d8,⟨b9,C⟩⟩⟩,⟨⟨M,⟨Xh,k4⟩⟩,⟨⟨d2,c6⟩,⟨e5,v⟩⟩⟩⟩,⟨⟨⟨K1,⟨f7,l8⟩⟩,⟨s1,⟨m7,R4⟩⟩⟩,⟨⟨U4,⟨old62,ubT⟩⟩,⟨⟨ubU,ubW⟩,⟨ucI,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmO L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 h0 l8 s1 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 plusintA2 bad62
set_option maxHeartbeats 14000000 in
theorem uDmQ {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= -xr+yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (s1:bZCg k l T rA)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (plusintA2:bZIa a)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 rcases D with D|D
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB9
    (jP 34 (wDo 0x91c5ebc0786051863bff022f) (jP 16 (jP 32 (jD 1479572 0xa48b817a5c790ddaf42bd6ee20c2aaf5c42803a21d052317ae15bd63f9ddec715eb01fe37c087) (jD 1332115 0x1e0137df0e5437de8fb9f7ee20c74e1dd81e625783ea54fa85e7778c5f780ff42c087)) (jP 16 (jP 32 (jD 1471381 0x545c0064eae9a7c436ec9bc6d04df6bc210cc14864f8a6e193c45c9421166777974932701fe0a4087) (wU2 0x1443b3298fd41b7294943297ac0683e63860522521483405533bbcfc65203ff98087)) (jP 25 (jP 26 (wW5 0x3903803670edd86a93916ab458370dd96e82101691683f94cac19dde7000fdca376023b74087) (wW5 0x3903803670edd86a93916ab458370dd96e82101691683f94cac19dde7000fdca1aa023b74087)) (jP 33 (wA5 0x10fb7cf9) (jP 32 (jD 2020246 0x1f3103381d5c26248f9f0c3c9083c85163f53148d83608286fd8fbc1437d6c07cf5d83cab8a0bf3c3f0f21685636c8047fdd8087) (jD 1733529 0xf63ec0327017385afd8b9ebd9cb05afc181e45a30942b8f55817776c53843bc84124f7f02e783cdcf077a2b5fe303c047341c087)))))))
    ⟨⟨⟨⟨⟨L,V⟩,⟨F,⟨j,b2⟩⟩⟩,⟨⟨d9,e2⟩,⟨a9,⟨h,p⟩⟩⟩⟩,⟨⟨⟨a5,a1⟩,⟨G,⟨q,x⟩⟩⟩,⟨⟨t,c⟩,⟨c0,⟨D,b1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,b3⟩,⟨b4,⟨E,b9⟩⟩⟩,⟨⟨b7,C⟩,⟨Xh,⟨k4,d2⟩⟩⟩⟩,⟨⟨⟨c6,e5⟩,⟨v,⟨h0,l8⟩⟩⟩,⟨⟨m7,⟨U4,old62⟩⟩,⟨score62,⟨ubU,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmP L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 h0 l8 s1 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 plusintA2 bad62
set_option maxHeartbeats 14000000 in
theorem uDmS {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= yr)
 (b7:0<= -yr+uu)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (v:0<= w+yr+rB)
 (K1:0<= -2+l-o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (h0:bZFF xr uu rA)
 (s1:bZCg k l T rA)
 (U3:bZD1 k d o T rA)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZK2 R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFCA
  (jP 25 (jP 38 (wIZ 0x33907a04160594865816a94253000015cd005c94338ecfad95019f) (wEg 0x234b8be23d4d1ff244c91349704b8c4c5f03e1bc7081f1523bbf13c55819f)) (jP 25 (wHa 0x4478ca1c48530c65c11ff08088c96304c72b56718c195923304225e62847a3ed5819f) (jP 27 (jP 51 (jD 2020246 0xdd9893d837604590f3d803f56a731a31fd9ac38d3c369321248122de9dca289f98777e14baeb76e2990e73bbf6405fdbd39f8f80cf) (jD 2286487 0x98e632fb1506003b805f3437db52e2b9b782d5bd2e6deaf7f330ccc30c00c309146f013c8d870424f86dd04fdd956ef874de399f437017f146f930cfc0cf)) (jP 62 (jP 49 (wHg 0x82343cc2080b806487649c230c2851230c636242e321404280a73ca8341f8574cbf70a5ace1fb4c7227017f42b819f) (jP 51 (jD 2020757 0x6561852461958081d013bacf3bae35a872a28c4578f26ae427c315dd9067b40b2bf83883c4c97e16ae7387fa6fb55a841468aedfdf9) (wYO 0x2638d97cd50600775b437cc6a5e3736f05ab795cdbc8bdfe7866330c0186311b0e0849f2637788dba40b77e0abc9383f146fa3437819f619f819f))) (jP 38 (jP 59 (jP 60 (jP 66 (wTM 0x3995e0f6ea7127a15d94e0a783401a0166ebf201820cd4e7f337be733d18ce807e053d4f5a31ab819f) (jP 64 (wF6 0xf751d3021f46a706a72c1beda9c1a9c854c6150015115a79ba8e0ffc50178ca7e1b7c6fbee3f170fcdf4502bfa9d8a9f819f) (wTM 0x5d014026065753888d146ca7053c1700b808d77b9b14da676737fe0f1b98c5805e053d4f5731a7819f))) (jP 60 (wAG 0x38d7d0fe62070ff4d58cd5c0d5d1fc7580ac0579d61ca1c94e08613f8e0f92f8f1781f80a79abd2338957819f) (jP 53 (wFI 0x2c61e81c7bfd84a4e9066fb07d90707860c32ae041702144f4cb038fcbec03e9389fce925f2e567bed45e51203819f) (jP 49 (wNG 0xcc3a081d058f4844d4c14e09409424e804104d4c1c492ce0fcb8af80fc8e529d4b8d5819f) (jP 64 (wAv 0x26c689f4666d9b460d191403500140069aea60110b463b9137fe550f882c8609f2c50751568d5e20b5b819f) (wTU 0x2eab84cbbb2f64deccbc197a5466240c48347b5fe0513ef0832534cdfffc37ec66bb063e65f57ec717819f)))))) (wD0 0xbc61f917f1ce67fbc27b920f37de0fbc8398de403c804abbab3cf2f019e2fbc08a5389ee3f28ff814ffbd4e3f180f819f)) (jD 1704856 0x1bdab4e0dfd82bf0c05057e37fe618d30c40471b601b607f7ac319487848793c9a1a18215b49785231c4f09f02ff0c602bb6cccb3c0cf))))))
  ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,b2⟩⟩⟩,⟨⟨⟨d9,h3⟩,⟨a9,h⟩⟩,⟨⟨p,e7⟩,⟨I,⟨A,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨G,q⟩,⟨x,r⟩⟩,⟨⟨b8,a8⟩,⟨t,c1⟩⟩⟩,⟨⟨⟨c,c0⟩,⟨D,b1⟩⟩,⟨⟨a7,c4⟩,⟨n,⟨b3,b4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨E,d8⟩,⟨b9,b7⟩⟩,⟨⟨C,M⟩,⟨Xh,k4⟩⟩⟩,⟨⟨⟨d2,c6⟩,⟨e5,W⟩⟩,⟨⟨v,K1⟩,⟨f7,⟨l0,h0⟩⟩⟩⟩⟩,⟨⟨⟨⟨s1,U3⟩,⟨R4,U4⟩⟩,⟨⟨old62,score62⟩,⟨ubT,ubU⟩⟩⟩,⟨⟨⟨ubW,ubk⟩,⟨ucI,ubZ⟩⟩,⟨⟨ub0,ubp⟩,⟨pluseq67b22,⟨pluseq67b26,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDmT {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= yr)
 (b7:0<= -yr+uu)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:0<= -2+l-o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (h0:bZFF xr uu rA)
 (s1:bZCg k l T rA)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZK2 R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 rcases v with v|v
 ·exact uDmS L V F c2 j c3 d4 b2 d9 h3 a9 h p e7 I A a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W v K1 f7 l0 h0 s1 U3 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 pluseq67b26 bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFCB
    (jP 22 (jP 45 (jD 1733272 0x2e1b5d52e7c03eb9f8b9fa08fcc0c8b2e8b9f8c0ca560805c781e14db173f00784973f459c8b2e87a0a3c771d3d83b02db9fa05b) (jP 24 (jD 2155416 0x25a2d6eb4163a4b7e030304b7e408d975d2093c712df875d22d2e094be614b8052e1315a97fe897886a460c628aeae3a9e97f014f551b384080b7) (jP 31 (wIu 0x58b9738e0beb460bfc2ffbbe0bfcef833fa700700e3c2ff37e17e2769961761f61543abdc780dfbedc6301c0b7) (wK9 0x3c5c7cb0b83f982c6de4171ff9d7fa57fa4e02702538aff323091896d21e34f0760eaf4bf01bebff4ec557c0b7)))) (jP 22 (jP 45 (jD 1610395 0x8e77bea3fc026c951ff23fe64c17d110cf888ff8443519e99000f8488487a591ff2d5f2151e164678577179ef4c75398f816ed5e05b) (jP 24 (wYL 0x1e45499d187a79f8f9f900f97ab8131b8f3f0f571981146e321f021f022b7250f6cc4450409fe428f428046bf475391bb814f07de4a1ec0b7) (wZr 0x1c69f4f3593fe1ff1703a3fe8ff830b0581e70ff8a3c1fe0ff25fa17c9fe54f0809d5f17814e979a3c0b7))) (jP 45 (wPo 0x2cc57ef284592e40b3091425d2845c422e097770ab8531c422e215725219980d0904246117ce312cfe14bb0a3792e5cea788ac0b74c7c0b7) (jP 24 (wIK 0x1f1359d99c00f977e004077ea5df8338c77e05df98a059331900640cfd5e747fc3490a7c78c1d4e43f814f011920fc0b7) (jP 31 (wMn 0x178993d5fd5160bff0bffb7b05ff9bd823ded902c80e3f0bff2517051725e778b0d189f7c21751cc74bb8fc06fbdb2c9cc07c0b7) (jD 1704857 0x6f2ad3437f60af23010dff0dff015fb8634c31a36c036c0fef1863290f090f27936343042b292f0a463abe13e037a98f36cccb3c0b7))))))
    ⟨⟨⟨⟨⟨L,⟨V,F⟩⟩,⟨c2,⟨j,b2⟩⟩⟩,⟨⟨d9,⟨h3,e2⟩⟩,⟨a9,⟨h,p⟩⟩⟩⟩,⟨⟨⟨e7,⟨I,A⟩⟩,⟨a1,⟨G,r⟩⟩⟩,⟨⟨b8,⟨a8,t⟩⟩,⟨c1,⟨c,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨D,⟨n,b3⟩⟩,⟨b4,⟨E,b9⟩⟩⟩,⟨⟨b7,⟨C,M⟩⟩,⟨Xh,⟨e5,U⟩⟩⟩⟩,⟨⟨⟨v,⟨K1,m7⟩⟩,⟨U4,⟨old62,score62⟩⟩⟩,⟨⟨ubT,⟨ubU,ucI⟩⟩,⟨⟨ubZ,ub0⟩,⟨pluseq67b26,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDmU {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:0<= -2+l-o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (h0:bZFF xr uu rA)
 (s1:bZCg k l T rA)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZK2 R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain b7|b7:=b7
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFCC
    (jP 20 (jD 1414 0xb08147dff4) (jP 37 (jP 18 (jD 1057685 0x1083920e80fe5260ee12612647601f9cc24ca080358f41ec14ca3b5d0a04ba7c097) (jP 18 (jD 2007960 0x948543b949fb7cd88737873c129fccd9799b2f1365ece61014044c506a389b2f0b9b70b8dc91f98e3c0c38cb1e3b5d365c0877345736c097) (jD 1475225 0x27139ea27a4e1e441120b5ddde172dc70b9c2ead8026dc007f0ba4608d1b14ff32c253845676f7c3021915a92e04b))) (jP 27 (jP 18 (jD 1479321 0x3c38fac2e1fd02c5bc05cffcd7fb5ff2bf805c9c09c129caff6462464b6a1e69e1d83b7a5f809ebfc0373b2abe04b) (jP 18 (jD 1049497 0x31ae44c0fe7f31e02c4790b0a74480909711e2ac1f83f22690ca98383b7e5c04f9bc966ac097) (jD 1704601 0xde2b4e1bfc0af0602057d6ffb86370c730c402e36c06d83fbcc31a90f121e9e4d1a1842b525e2918edf09f013e18c036db3659e04b))) (jP 18 (wK9 0x3c1c7cb0b83f902c2de0171ff9d7fa57fa4e02702538aff323091896ca1e34f0760edf4bf013ebff4ec557c097) (jP 18 (wEH 0x1e1c7cdb0fe42c0b81717feecfa59f6704e094e2cf8abe123848e6d921f2a7c1d93b7e5f809f67f277357c097) (jD 1704856 0x6f0ad3437f40af0301015f2dff78634c31a36c036c0fef1863290f090f27932343042b292f0a463b7e13e027e18f36cccb3c097))))))
    ⟨⟨⟨⟨⟨V,c2⟩,⟨j,⟨b2,d9⟩⟩⟩,⟨⟨h3,h⟩,⟨p,⟨e7,I⟩⟩⟩⟩,⟨⟨⟨A,a1⟩,⟨G,⟨r,b8⟩⟩⟩,⟨⟨a8,t⟩,⟨c1,⟨c,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨D,n⟩,⟨b3,⟨b4,E⟩⟩⟩,⟨⟨b9,b7⟩,⟨C,⟨M,Xh⟩⟩⟩⟩,⟨⟨⟨e5,K1⟩,⟨U4,⟨old62,score62⟩⟩⟩,⟨⟨ubU,ucI⟩,⟨ubZ,⟨ub0,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmT L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I A a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 h0 s1 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 pluseq67b26 bad62
set_option maxHeartbeats 14000000 in
theorem uDmV {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:0<= -2+l-o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain ub0|ub0:=ub0
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFCD
    (jP 24 (jP 18 (wF2 0x30cfe07c65c94b84bedfcb3f867eec065ca9425f8a505f0cf01e0430730531ebf9fed58097) (jP 18 (jD 1475224 0xa225c2f3c68d3c38f007dfa897112d08246ef1920334c3479a6284112aca1443e9111e9e25c02e40604b) (jD 1475223 0x28a9b0bcf1a34f0e3c01f7ea25c44b42091bbc6b4c4499a6284112aca1443e9111e9e25c02e40604b))) (jP 31 (jP 32 (wSb 0x8237179220063c9fe101ff) (jP 20 (wC 0x828c16840) (jP 18 (jD 1880724 0x3e47f946475751191d668ebff007eb8081425fad867618524721f06b9c53e11919e3ccd180ad191b57c04b) (jP 18 (jD 1745557 0x791fca277472227758f75ff007f4e0e2097cd5e30b385850ee43c142e29e113b3c798f602b44edabc04b) (jD 2015893 0x1f8abf03fe5110ea951110eb143affe00fe8807ea12feae0cdc1855a390fc10d38a7e1268cf1e628602b49a36afc04b))))) (jP 18 (wNS 0x1592d2bf92a57995e6a862f332464839ea78490fa54c2c8f07bed79d6ac097) (jP 18 (jD 1311638 0x458828d004188fc86cadd2b7108084060616e8a5dd9a8fa2bc91041722dd3c1d1fd6eda5c097) (jD 1835672 0x3c489de09064e30120c78fd0c5abb555da915be073c6a98bb55196d196cb7ae33e94f652b7c2be45b0cf0678f806eed500bc4ee04b)))))
    ⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,b2⟩,⟨d9,⟨e2,a9⟩⟩⟩⟩,⟨⟨⟨p,I⟩,⟨a5,⟨A,a1⟩⟩⟩,⟨⟨G,x⟩,⟨t,⟨c1,c⟩⟩⟩⟩⟩,⟨⟨⟨⟨c0,D⟩,⟨n,b3⟩⟩,⟨⟨E,C⟩,⟨M,⟨Xh,d2⟩⟩⟩⟩,⟨⟨⟨c6,e5⟩,⟨K1,⟨l8,t7⟩⟩⟩,⟨⟨U4,ubT⟩,⟨ubU,⟨ub0,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmU L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I A a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 h0 s1 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 pluseq67b26 bad62
private def bKG:=tree85 jP (fun _=>(wBq 0)) (fun i=>[(wBq),(wTZ),(wDk),(wYJ),(wDz),(wFS),(wA),(wAZ),(wEl),(wB8),(wEW),(wC7),((fun t=>jD (t%268435456) (t >>> 28))),(wA0),(wJx),(wW7),(wMm),(wX8),(wAf),(wOW),(wPo),(wJJ)].getD i (wBq)) (wBq) 7 1 5
set_option maxHeartbeats 14000000 in
theorem uDmW {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:0<= yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain K1|K1:=K1
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebd k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFCE
    (bKG 0x1d1d411f402a270f47f011effe53f4a7c95b3b03b0c6754fd748f48fd9cc83a9cf82c953237dd5f897e057d3f4ae00fddb9abe0778b75ea47d0ff00be671dffd16b7097faf44097f455985401512961b982d6e957155c4e3487c582076e66f026fb932e05bad6e12ff297f809e55f81de38d3be87f805f338effe8b5b84bfd7a204bfa2acc2a00a894b0dcc16b74ab8aae271a43e2c103b73378137dc99702dddb04bfca5fe027957e0778e14e9cc84c89f5e8ca9ff2ab31500540a4bc8ec953000c30b0bf8513e6fbc8607cb7faaab9ea616b703be26cfc9424043d2b9548ea415210b32a01503ee9ef1c880347420fe1208df7b08202ed71ea442e754e2a4c0ef8a92efcfde47f5c195ff92773cb06584dccec0760c4fd9f0378dbc0b249a79bef8704bf0fb014fcb1379ddb8d5f03be2b4bc94130958982354815210598a802a05ee9778d220068d4207f08826fbe61054c15da2a44173d4c349e80902cb8b2cfe47f5c195ff92773cb06584dccec0760c4f9fb1cf81bc6de369e6fbe1c12fc164814fcb1379ddb8d5f03be2b4bbfa7fe017c935afffa5e4e17930e836ec1bb197fca0a399f29e090ff0669a53fdd9637dc8df0ad6820fc68d5fe0778bb1ff47f805f5a29ffd1eae7a915666e0370a5fca5ff19ca1e443f04fb453f3c61590df78d810f815955f81de2ac3b62a7503801adc30e5239622c0dc0e536e910805a22d13f9a64f066fbdab470b72e3740ef88afe32284080025dc8903f1a069a2e821aedb490278d633ad98206941f11f086059befea2a5c8b45dcac603be03009282e3396217c22a4a1f602a4c280715fce920bc71306064bc183063e04903658090713ec70be4075100f0407e8a6bed8a8b3062d65907952994a327c1a004a60cad5d00b21590dd8f84735ce4fd92d29e32b03be233bc121172e4157e264364064b7181320901809621320190be0ef1befabecc9901e87cde32284080025dc8903f1a069a2e821aedb48d630027cad98206941f11f086059bef3dba5c8b45dcac603be03009282e3396217c22a4a1f602a4c280715fce920bc70880e1c181527060c18f81240d960241c4fb1cdf900f0407e8a6bed8a8d10d1074031ba73e1887c2f045300f193f9278a8605311e3885890c04be14e38df8bf67a4957e87aaed2fe429e2a60942b580ac053cccc0840c206180a46c0ce0fcf8efcb53c4a4955fa2127be310f85e08a601e327f09e8c78a8605311e3885890c04be14e38df8bf67a4957e8808fa5fc6520a9e2a60942b580ac053cccc0840c206180a46c0ce0fcf8efcb53c4a4955fa229fb443441d00c6f0420f17c4a0d4028b7c12a1700a11428014128354df7cab28caba1997b3390fdb7e33f1398f3c14270223782fd22c00d0c381cc54e3807393ebe2cf467b0abc0ef88e4ed49cb19491c05beb88bf56e60b730aee2b16c0b5ddd38c8aadc172dab8f8dffaa1dab5d05b9813bb85f1216e792e5b04fe2f0f8c94c82327e067db2633ce0ce1c899a08861f0eb2519f8263629e72be7d835f9b965a3c13f8942e4b518f900cdf59637363a0c6c4c751070e3e400e621863757be013cdf7d8da7200c742798337067e2807a885e11bda1f406f70aad8afce7c178c422f06f7808bc31e03e06ca039989f4737e55b8203e8960e39)
    ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,b2⟩⟩⟩,⟨⟨⟨d9,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨e7,I⟩⟩⟩⟩,⟨⟨⟨⟨a5,A⟩,⟨c8,a1⟩⟩,⟨⟨G,q⟩,⟨x,r⟩⟩⟩,⟨⟨⟨d3,b8⟩,⟨a8,t⟩⟩,⟨⟨c1,c⟩,⟨c0,⟨D,b1⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a7,c4⟩,⟨n,b3⟩⟩,⟨⟨b4,E⟩,⟨d8,b9⟩⟩⟩,⟨⟨⟨b7,C⟩,⟨M,Xh⟩⟩,⟨⟨k4,d2⟩,⟨c6,⟨e5,K1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f7,l0⟩,⟨L5,h0⟩⟩,⟨⟨l8,j6⟩,⟨s1,U3⟩⟩⟩,⟨⟨⟨U4,old62⟩,⟨score62,ubU⟩⟩,⟨⟨ubW,ubk⟩,⟨ubZ,⟨ub0,bad62⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact uDmV L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 h0 l8 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 pluseq67b26 bad62
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNqFourthFlat68Part2
section UnitCompanionNqFourthFlat68
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem uDmX {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZEV i e m π₀)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (plusintA2:bZIa a)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain b9|b9:=b9
 ·exact uDmQ L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 h0 l8 s1 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 plusintA2 bad62
 ·exact uDmW L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 pluseq67b26 bad62
set_option maxHeartbeats 14000000 in
private theorem uDmY {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZBD a d o i R e m g₁)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (plusintA2:bZIa a)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain a8|a8:=a8
 ·exact uDmN L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ucI ubZ ub0 bad62
 ·exact uDmX L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 pluseq67b26 plusintA2 bad62
set_option maxHeartbeats 14000000 in
private theorem uDmZ {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZFI k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (plusintA2:bZIa a)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain c0|c0:=c0
 ·exact uDmK L V F c2 j c3 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 L5 h0 l8 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ucI ubZ ub0 pluseq67b22 bad62
 ·exact uDmY L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 pluseq67b26 plusintA2 bad62
set_option maxHeartbeats 14000000 in
private theorem uDma {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:0<= yy+g-rC)
 (R4:bZA0 d g₁ P)
 (U4:bZCY k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ucd:bZZ m)
 (plusboost63:bZo b m k i)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (plusintA2:bZIa a)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 obtain U4|U4:=U4
 ·exact uDmI L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubc ubT ubU ubW ubk ucI ucd plusboost63 ubZ ub0 ubp pluseq67b22 pluseq67b26 plusintA2 ub1 ubb bad62
 ·exact uDmZ L V F c2 j c3 d4 b2 d9 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubT ubU ubW ubk ucI ubZ ub0 ubp pluseq67b22 pluseq67b26 plusintA2 bad62
set_option maxHeartbeats 140000000 in
private theorem uDl3 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (d4:0<= -H+e)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (c8:0<= g)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:bZAF g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:bZAs a o R T g uu)
 (b4:bZBJ a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (d8:bZ9 xr yr)
 (b9:bZAR xr yr)
 (b7:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (k4:0<= rA)
 (d2:0<= 1-rA)
 (c6:0<= w+rA)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:bZDC w yr rB zz rC)
 (K1:bZAY l o)
 (f7:bZDd d P)
 (l0:bZDa k R T)
 (L5:bZH s)
 (h0:bZFF xr uu rA)
 (l8:bZDG k o R rA)
 (j6:bZEl k xr rB)
 (s1:bZCg k l T rA)
 (t7:bZEZ g g₁)
 (U3:bZD1 k d o T rA)
 (m7:bZGZ yy g rC)
 (R4:bZA0 d g₁ P)
 (U4:bZCY k a g₁ rB)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ucI:0<= 1+o)
 (ucd:bZZ m)
 (plusboost63:bZo b m k i)
 (ubZ:bZi P d g g₁)
 (ub0:bZAM R T)
 (ubp:bZBQ R T)
 (pluseq67b22:bZFd P d)
 (pluseq67b26:bZG1 P d)
 (plusintA2:bZIa a)
 (ub1:bZO b a k R)
 (ubb:0<= 1-a\/0<= a-3\/0<= -z):
 0<=38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w:=by
 by_contra! bad62
 obtain m7|m7:=m7
 ·exact uDma L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D b1 a7 c4 n b3 b4 E d8 b9 b7 C M Xh k4 d2 c6 e5 W U v K1 f7 l0 L5 h0 l8 j6 s1 t7 U3 m7 R4 U4 old62 score62 ubc ubT ubU ubW ubk ucI ucd plusboost63 ubZ ub0 ubp pluseq67b22 pluseq67b26 plusintA2 ub1 ubb bad62
 ·linarith only[G,U,c8,m7]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uBCm (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc)
 (rootLoc:(R-T)%8=0)
 (common67:bZOs d g g₁ P)
 (strong67:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m≤1)
 (pole66:e=1->i=0->a=1->h=0->m<=1):
 0<=38*k-21*l-43*s+17*a-10*d+24*o-17*(a%2)+130*i-8*b+38*P-31*R+21*H+32*w:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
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
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine uDl3 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - r18 r30;omega
 ·clear * - r45;omega
 ·clear * - na r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - r32;omega
 ·clear * - eu ex r18 r30;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - common67;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNqFourthFlat68
