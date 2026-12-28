import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO






set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem uDwy {k l s a d o z i b yy R H v g e m xr yr rA:ℤ}
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (q:0≤ -l+2*s-o)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (h:bZh l a o R g yr)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (b6:bZAB d)
 (q9:bZCh k a)
 (n:0≤ -4+yy-g+rA)
 (ub3:0≤ 1-i)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYH k l s a d o z i b yy R H v g e m xr yr rA)
   jFAv
  (jP 23 (jD 1606544 0x37c04c09c182e982ed1c182f2e013463c1f560c163684c3e540e7abd49c0bf) (jP 16 (jD 1745809 0x229251cd28e600c03b40dc001814732d58356711bc3cc3d1196749e63d1ceabdab8087) (jP 13 (jD 1749650 0x53f53dfd3df819448f21f44f7eb214598c1f50d0b7b06f4fdfeb7b1e8fad803790d321e037) (jP 24 (jD 1471123 0xc7d18f463820e5318ebf504c2fc2172958cc4499fc4b1e7c44434f00dff4fc037) (jD 2016147 0xe47011716bcf4d79e06942a5c43841af3cc749243225517d68d267823a71f463cfcb0c2ded88e9d474806f)))))
  ⟨⟨⟨⟨j,⟨x,B⟩⟩,⟨⟨b5,I⟩,⟨b0,e4⟩⟩⟩,⟨⟨d5,⟨p,a2⟩⟩,⟨⟨E,q⟩,⟨e5,W⟩⟩⟩⟩,⟨⟨⟨c0,⟨h,d4⟩⟩,⟨⟨J,g7⟩,⟨g0,G⟩⟩⟩,⟨⟨⟨a6,S⟩,⟨b6,q9⟩⟩,⟨⟨n,ub3⟩,⟨udJ,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)

private def bKA:=tree85 jP (fun i=>[jGXJ,jG0A,jG0B,jG0C,jG0D,jG0E].getD i jGXJ) (fun i=>[(wZ1),(wLu),(wHH),(wPc),(wEX),(wMT),(wE),(wA),(wR1),(wRl),(wE8),(wE5),(wQ1),(waQ),(wJg),(wOK),(wB1),(wLt),(wAW),(wCu),(wFi),((fun t=>jD (t%268435456) (t >>> 28))),(wAh),(wA9),(wJC),(wTS)].getD i (wZ1)) (wZ1) 6 3 5
set_option maxHeartbeats 14000000 in
private theorem uDwz {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:bZAT o g m)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:0≤ 2*o+4*g-3*m)
 (Xh:bZG s yy R T g)
 (W:0≤ a+d-o+R+g)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:0≤ k-2*z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (j6:bZGq R T zz)
 (x9:bZHG R T)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF)
   jFAw
  (bKA 0x172820988252eac9e02fcb9dbefc92f1240482b8dbe779b7e1271df9de3abeb95b010ef3817e1ee7d2ac684e5f0380877b5c7e29138279100817cdc4e231d8cf9daeb478cc043af810e1e63d44f56fb13812cb8046f4af3b86e15cdbeef2dba0cf7eef1d5ef85bc0376fbec0870127293122be312a619911af5030c1c0d0a88b63fe25084390d59d8f18501a8aa049ad994c08787b7e20c8852790149d38d0090d3814056130ec196763f2090920122ee01b5bee0031ad88e1e03f8b76808b5b3b710dc06e660789eddb0c4dff3afdbea23d9c0869ce047b7c04380d49c98ad5ff62be470aaf88318f1bf0bf26f0dbe02c18c6d43bf9dafe623cdfe6de021e1ed390c40461a161a3504e0302f8583701382c773e9c12a27805d3f0a21b0ab26f0b012b02f04004904970d61aa012e48c091cef59d4f95e561cadfc4ef80852f1a957124fe0286d00fe4fc9d32a07453fb9e438070c5250ecb18e6135cecf3aa4fc35b045c458f3845701c85848d21ec0b1cae3f0af019e1d84db0b40ab9dafd3c91493f00ee1c33d94c508b7b894085549049173e2879df04f076638c763eb864f04de1c3f90c42a174291751301b8582b05c0b1dafd3ba7804eef310448c2dc095ce3808f1b21500f246738e61a11e2d00d031a08ce01f903996f3a5cedef0fcab023e2537c21a60c8ac86ef25010dc43c3928d241491628055d823464f1146c59ae74bff659dfa494325021f1359d0545c42a63a090810844337c2d3a5f8d0d565602fe12afa816b2d82d11018b46c162d01dddcc5c4e979bad0a9cd680bf864af10b5605cb2fa0be219d3017e0806b05012bce97e02c06fb402d4f3f00e7b11e43953b98ea9016055030725c8d859f9d2f24eb33c4f3826f0e91d04cb162162170063f84cc4e858c16030dd0448460022e57b8b052e2c50c043020291b2a6c10410c74fc98e5898087a9021e1e17ae2f807873a523df38103c4197384c8598a902900dfc627d4a7c15816fc258e9f9078cb2bf73331bf810f14c9e53701ab7ef0bce46088c1450e070375862430e354c1b1d3f32e2d9481830d306ca1c08788c3e92c2892b1708acb4ef6395960dec2ff4019432b2c7590ab280c5d81371b9eb036203623a5f36dc2d88d1a28565c054174942fec7e2a2579e2740dd78018c513c8409d809f85ff129e74bcd3bb4f04de1d879799d02282f40a41c58074c0e83880e8023f0981d2fa67de480640e4d)
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨B,⟨b5,I⟩⟩⟩,⟨⟨d0,⟨b0,d5⟩⟩,⟨⟨p,a2⟩,⟨t,q⟩⟩⟩⟩,⟨⟨⟨L,⟨e5,A⟩⟩,⟨Xh,⟨W,c0⟩⟩⟩,⟨⟨c2,⟨h,F⟩⟩,⟨⟨c4,d4⟩,⟨J,g7⟩⟩⟩⟩⟩,⟨⟨⟨⟨g0,⟨G,a6⟩⟩,⟨S,⟨V,a3⟩⟩⟩,⟨⟨g8,⟨d2,b6⟩⟩,⟨⟨r5,h6⟩,⟨q9,c3⟩⟩⟩⟩,⟨⟨⟨n,⟨P,j5⟩⟩,⟨⟨j6,x9⟩,⟨ucr,ud9⟩⟩⟩,⟨⟨ubW,⟨ub3,ubn⟩⟩,⟨⟨plush1,plush2⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

private def bKB:=tree85 jP (fun i=>[jG0F,jGCs,jG0G].getD i jG0F) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wJg),(wB6),(wCu),(wUQ),(wRs),(wAW),(wNb),(wC7),(wFG),(wAk),(wAI),(wVC),(wPG),(wOE),(wKy),(wAE),(wAl),(wBS),(wLM),(wA9),(wTZ),(wAB),(wAZ),(wAA),(wGZ),(wBW),(wU2),(wL5)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDw9 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZII a o i R g m)
 (Xh:bZG s yy R T g)
 (W:0≤ a+d-o+R+g)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:0≤ k-2*z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (k7:bZDT d)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr zz rA rE)
   jFAx
  (bKB 0x27264d21a689542b08c004020602e9a060ec3a0616e0c002e86ee807810e8628c8980881d29d7fa5e2406ef19dd9898bf7897601bb02c3a8324184bc04a0384bc361c14bbc2190071fc760ca569c1c6c0c63c2b7b9ccfab712c187097965e952efe861e7b03300c055029caba104aa4ba4542e2e2801221196af788b672fb8603d5bc08f5de92013e23efdc9c03700e80b4e8b4d0b4c39c12d206a1a0b007095793d829ec3e4c2fc743e454708e267cc82e6256bd4b5e270780d76796f96933da7c4486c7f0470bf3a9cce384bf8700afb683813e1ee79f04df80f8095d7dc631e855e3c6019f0bf050381f841c17e349f3a5f7e0bb02909dc22e8a7f989b8e5805c0766d73d2722906a045c4a81a461281531ccfb20e4000c0561cea1ae13b457a622dfd80200c742183c398c3306001ec68d00c0f0c5048e1829cef84bf04f00e493cc8d98876f7a26011f92bb11104ae20e0d919a27111089dc7e9899765b60b2c3e189d33a3e52e488d44f625604fc50afa172a611991ad5030c1c0d0a88b63fe25204390d59d4f18d01a8aa0499d994c09f87b4f725a04c8224004e8e2d399e79aa40599a027e12cf984c045b73230373ef1910330a90f038401522221c0f73a7f60374238cf98792ef0095b021c20050c521501dc6861873148f743c399f595c38ac0b34a9990e61f47e4c8a36ae4a9a05e00b045b543b6482dce7615f0b211238c978a70d1f0171cdf8308b8c9cb1601809eaafcdf6027e27c39d6b65a0529c30e81878d01834b04928230854a7044a3c0e0ff1c18981899ccff9b07132694e09f01cb4a81da00b4b0a8c00f423148e083012d7d259896b812c3011a35f16ece2523c44b5829171411ee823d0f7f8e047113ee733c3e5248e1804a91f01fe491c09f80e4a4b0e00f82f62c588f820fceb8e7e2ab84a627187ae88d839e0d382a61c3b97fcac5530cec30895fcda798040184c4c07ff2071dfc34f09fc5270a2c24b08bd16b0dfc5a3397f0d8516045842605380a927f99bf3121fc5c0057504ea13f148830c1442f0074c9b0a3c27d128ce77e0a0358008071153f46ecc45777c083bc5e5c83129c4c9260f85a10d705c0124e6fcc04c01b00e829aaceb2b1a813f111bc780301cfac5b89f28eacdaf8e71a651b9cbe1ce38370361a004bbf6a6027c3d677800ce71cfac7a7c4241c20ada252184016d1a961b4053021139ff8443b8153cbdc4267a9f312d7c6e00e05bd9d82dd9c85545da3c10580eb0c18c4ad39ce8f5982b4b380de2bd43027c0480e4c4b0760fa9e1989e0882e0587e008e61ef078e6fcc1f111231bd30c15c4302f735726c46af242c485a2170020d5e28cd0438fc7d8ecfb61734a17642e04fc434f4308484cbc44c09fccbd400e62332f7cb265890c25966621670b87efb8e54ddbfcc1655c10f965826f01684141641e46815905ca69a6c4260dca01a6c5a5004e1b943390117051612f409b18d1634dfc29b1ccff2cf7b9c0c57314d1f2645117cf28739438b9962f629604038049c5780bc1a3051fc04c026399f2df093292265ef3118fce00206a8001ea46a1b411211e012603cc18f8440040d9052b3b7fe02ffe049cc4037d12067810b391be243088df1864db5811bf568413939ccf9dbd86c098ef038fcc06256384407800a7333b389106702d06130d0940a23b3f2c2d5071300e058e0cc1c7c01ce6bc5908d7c7f035f014e724153c5e39cbfaaec2e6727cc342fa89ab09f1a023db80033b0dcb6c1c173afdb7009f8484f41310840461a2619f504e0302f8586701382c76be9c129a7985c3ec2198873ece9847021e0a00450cc4780002e3b1f1024fa13e6190b9d025ff25833094c01fe87910e5d48cbc098a2a9aceebfd8313dcf071582778092a0888a0e4210a89d0a44d44c06e1616c1702c763f4ec9e613878b40b1d44f44501c680a38263640f002322c69d6ffb49b013f8093a470720e57)
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨B,b5⟩,⟨I,d0⟩⟩⟩,⟨⟨b0,⟨e4,d5⟩⟩,⟨⟨C,g5⟩,⟨p,a2⟩⟩⟩⟩,⟨⟨⟨t,⟨q,L⟩⟩,⟨⟨e5,A⟩,⟨Xh,W⟩⟩⟩,⟨⟨⟨c0,c2⟩,⟨h,F⟩⟩,⟨⟨c4,d4⟩,⟨J,g7⟩⟩⟩⟩⟩,⟨⟨⟨⟨g0,⟨G,a6⟩⟩,⟨⟨S,V⟩,⟨a3,d2⟩⟩⟩,⟨⟨b6,⟨r5,h6⟩⟩,⟨⟨q9,c3⟩,⟨n,P⟩⟩⟩⟩,⟨⟨⟨j5,⟨k7,v1⟩⟩,⟨⟨j6,x9⟩,⟨y1,ubc⟩⟩⟩,⟨⟨⟨ucr,ud9⟩,⟨ubW,ub3⟩⟩,⟨⟨ubn,plush1⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem uDxA {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:0≤ a+d-o+R+g)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:0≤ k-2*z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (k7:bZDT d)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 rcases A with A|A
 ·exact uDwz d3 j x B b5 I d0 b0 d5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 j6 x9 ucr ud9 ubW ub3 ubn plush1 plush2 udJ bad62
 ·exact uDw9 d3 j x B b5 I d0 b0 e4 d5 C g5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 b6 r5 h6 q9 c3 n P j5 k7 v1 j6 x9 y1 ubc ucr ud9 ubW ub3 ubn plush1 udJ bad62

set_option maxHeartbeats 14000000 in
private theorem uDxB {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:0≤ a+d-o+R+g)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:bZFO k z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (k7:bZDT d)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain h6|h6:=h6
 ·obtain b6|b6:=b6
  ·linarith only[C,I,a2,b6,e4,h6,p,ub3]
  ·linarith only[B,C,G,I,V,b0,b6,bad62,e5,g0,g7,h6,n,ub3,t]
 ·exact uDxA d3 j x B b5 I d0 b0 e4 d5 C g5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 k7 v1 j6 x9 y1 ubc ucr ud9 ubW ub3 ubn plush1 plush2 udJ bad62

private def bKC:=tree85 jP (fun i=>[jGXK,jGNJ,jG0H,jG0I,jG0J,jG0K,jG0C].getD i jGXK) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wAo),(wHi),(wI7),(wCF),(wAW),(wEl),(wEK),(wBM),(wHH),(wEX),(wHD),(wJD),(wPq),(wLt),(wRl),(wJw),(wHu),(wJ4),(wU),(wEC),(wE5),(wQr),(wF2),(wZk),(wLu),(wFk),(wBB),(wBb),(wCu),(wPv),(wBf),(wA9),(wBK),(wVC),(wAH),(wFE)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDxC {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:bZAT o g m)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:0≤ 2*o+4*g-3*m)
 (Xh:bZG s yy R T g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:0≤ k-2*z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (k7:bZDT d)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (l0:bZEG yy g xr rA rE)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF)
   jFAy
  (jP 44 (bKC 0x8533244956a8569e043ca705310a081464e6938e78a1cdca06b0ec898ceafa4cafe442393821f0fd8f193c96f9bb00be8e00ff5c85d85c23c5ac81c01c30c5cf9873df1e3e5bc74fe188922394b8a3f043c4f5f988087306ab21d3060d950061bcdb8f467ce49add3204757bc2ca874c1331bc087884b7215b1d04840842219be169cefc892ab03021f0955f41020bc22e2d66b4ba0cdc24c32570eb10d0220a011701b78631c24ee33bf00d01a3c0d40263a3fd63135cdbe029a9fb843c0eea127819bce63e312714002000bae0da061784d1c677e0ce051f9d3f917845fc83c124fababc05453b6b2398e037d932bf88731c593103e24d444789cc77cc4008900518be0d31cf735c0660118ecf605ea4a00a73aae04380e59ca8cc070a0413805785734cf3ae019e5fc19c32c25805808c08407fc8784b83379cef9ee41c4fbef5a023a7e80582d36c3b40b021006234330b101dcee617139dfd93425e22d40360795020600217041a090041728c09014e87c2b48082545300a52f1891c8646fc05fcb65506ce98ce0c894fc15e1949c76be413ce406045c3847c3c18788312d01878e91d6173036b94dd85c984f1cef90f6780da03df88b7807c87c0287a2c5615171c8117211c2901c0a34e77d0ef64c50b00bcff4b7c04c063993e238171c047b80b814d093386702c392712e795039d9e64fd7e045c0620e404903c6c493f80a1b404f93f274ca81d14fee790e01c314943b2c63984d73b3cea93f0d6c117114ee8100918017065a230c033a2f69179b2d043fc4b5007f0a1a32c10fd3c983de257de254e2f1f3adf5cac07243fc3a2e047b9360438ca6f21899a170920696829805f014c0f310ac24f00fceffe4091c44f00d4cef00181ace6a1470f593ac23433a01a8046e06c315704c4c14c773ed438670354064e02297e260aca40805f00f0e76a47be702078832e70990b315205201bf8c4fa94f82b02df84b1cff20f19697e466021e6fe043c562be2e11596ddec72b2c1bd85fe8032865658eb21565018bb026e373d606c406c473be6db85b12a3450acb80a84f2c5bc1c1b780978beb6e3e197454a4a9466905b42b71e03984ab32b9e30183fbf152c09e79daf6e3e54b021e03967262d81e54c4082a50b4bae7743cc8f3048c34ce2ab01e443a00e808307c7850c353e1b3e1a71d2f9680aa121f087a1e6b896475f12b96b2e847f08b185dc2f43fc07e00a1c371e106094f8d1fcea7f48174240f188b93da053f01387e230011e99d07042087660b310ba809810a426410a0f7059e9d8f9231d23b38c5d60218dd1a0b3a1670860820c60de1221cc04c01ae01c0adc25f8cfb0b56757eb971a083c04217bd2849420000206a54181875be029bc80402771870135b74373ef12919001002701714f19f01b02f3adf6e1ce8a70bf00ec3e9298e01601fe1c94158fc97821805fa50a5274f24cef64645c92b9daea5e10809780b41c808e07a081024f9227f5b16e862dc7e90ec0f11ed6146042e0504700abe19f86755821ab02fd608c81831d4fac0e63c9c6f6bc160780c017c3199b0a62eca486400809c0bf0280c05704c05c76bed269a09f00d41e1b40b003fe8a288a038d014704c3c81e0046458d3b1ff6936025f012748e0ec0e4f) (bKC 0x849c5087112e017d19143421c41188b61613c5c24f173cc338a0cc3a72dc753cf00aec1821e24c9f250988104ab8b84d0891104a1c988a0644300602a0f3850c6de0430778763a5f90220da833dc3e8ffc043abe8e2abe4198f37e2fd378dbe0586336a3bf9dafcc8f006ffedbc04387d17891938ace32fb8d0184b3161947d03a0561e78a1c5be7df1dc74bf30afd5f159c52e087c4487aec333235ea0618381a15116c7fc4a108721ab3ade31a0351540935b329810f0f60e38027bf89056b4f83e22987ac36191874ced7fc1901022751f994e01bbfe2e001307658365d3d961018176586d94222e0117018184485c11fbc6f4c14fae753e56c88d815fa78c5f40567b90c40461a261a3504e0302f8583701382c773e9c12a27805cefc31988714c5d9531b6057c1e00b22b82602e3b5f34849e427c13f00d9ce1278087a65096f725042805792124b9f287bbe13c3b338c763d7193c13701273901040f11710ad8e8242042110cdf0b4e77e547559580bf84aaf14059e5a82d088061686c0b0b403b9dcc2e273be6e9a129cab570d1bf9893305652040b8be01e1ced48f7ce040f1065ce1321662a40a4037f189f529f05605bf09639fe41e32d2fdcccc6fe043c532bb700d3dfba179a4608460914380e037583110c386a981b1cff9970b64903030698332878090d749627f010f7e2a2579e2740dd78018c513c8409d809f85ff129e73bcd3db4f04de1f33da2b))
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨B,b5⟩,⟨I,d0⟩⟩⟩,⟨⟨b0,⟨d5,p⟩⟩,⟨⟨a2,t⟩,⟨q,L⟩⟩⟩⟩,⟨⟨⟨e5,⟨A,Xh⟩⟩,⟨⟨W,c0⟩,⟨c2,h⟩⟩⟩,⟨⟨F,⟨c4,d4⟩⟩,⟨⟨J,g7⟩,⟨g0,G⟩⟩⟩⟩⟩,⟨⟨⟨⟨a6,⟨S,V⟩⟩,⟨⟨a3,g8⟩,⟨d2,b6⟩⟩⟩,⟨⟨r5,⟨h6,q9⟩⟩,⟨⟨c3,n⟩,⟨P,j5⟩⟩⟩⟩,⟨⟨⟨k7,⟨v1,j6⟩⟩,⟨⟨u8,x9⟩,⟨l0,ucr⟩⟩⟩,⟨⟨⟨ud9,ubW⟩,⟨ub3,ubn⟩⟩,⟨⟨plush1,plush2⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem uDxD {k l s a d o z i b yy R H T v g e m rA:ℤ}
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (C:0≤ k+2*i-m)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZII a o i R g m)
 (Xh:bZG s yy R T g)
 (W:bZI2 a d o i R g e m)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (V:0≤ yy+v-g+rA)
 (h6:0≤ k-2*z)
 (q9:0≤ -k-2*a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (ud9:0≤ 1+o)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYI k l s a d o z i b yy R H T v g e m rA)
   jFAz
  (jP 25 (jD 1208974 0x5a16002f44b6344c0007cd051c4cb21e011958d3cdfda067) (jP 23 (jP 26 (jD 1606418 0xef013f482ac724461223e3ca43975ca013cad46fe6bc5656472e5ecf2fab1c999dd63c177) (wUQ 0x4b85482db0ac372cb0705cf3f6c0d7)) (jP 14 (wUf 0x844342d148352606e2c1b0b82c7a3e9d27e) (jP 14 (wFx 0x611910e7b34c47043c2802284c2f000171e8f1049f04fe) (wIc 0x2110230a143190ea138182f8b09c09c2c7abd3c27e)))))
  ⟨⟨⟨⟨⟨j,x⟩,⟨B,b5⟩⟩,⟨⟨I,d0⟩,⟨C,p⟩⟩⟩,⟨⟨⟨a2,t⟩,⟨q,L⟩⟩,⟨⟨e5,A⟩,⟨Xh,W⟩⟩⟩⟩,⟨⟨⟨⟨g7,g0⟩,⟨G,a6⟩⟩,⟨⟨V,h6⟩,⟨q9,c3⟩⟩⟩,⟨⟨⟨n,P⟩,⟨j5,ud9⟩⟩,⟨⟨ub3,ubn⟩,⟨udJ,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem uDxE {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (j:0≤ b)
 (x:0≤ -i+e)
 (B:0≤ H)
 (I:0≤ a-z)
 (b0:0≤ 1-z)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZII a o i R g m)
 (Xh:bZG s yy R T g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (h:bZh l a o R g yr)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (b6:bZAB d)
 (r5:0≤ -xr+rE)
 (h6:0≤ k-2*z)
 (q9:0≤ -4+k+2*a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (ubW:bZBY o d)
 (ubn:0≤ 1-b)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr zz rA rE)
   jFA0
  (jP 34 (jP 31 (jD 1610770 0x143094c047c8c1181d6ae61d0a8c21d5b7c5bf13c5a351e0c2d371df87b6777eb575b5783ef) (jP 14 (jD 1610894 0x18e0919914e33401a868a7ec78229e193038c601050c278f3e3e8c7e) (jP 14 (wXx 0x238044042a87720f0041084386c2110814ec91e1133149020f89d93a437a3c5c9de04394cc077) (jP 27 (jD 1606933 0x15e0898283f193963493a0fc6c60830ac61a0fc641f2107c55e09abca28f0cefce4f70e11ddffd8cdd2be4d5fc) (jP 19 (wHY 0x5c0299bf108010d4379c13911b01c1818a6326c23b3c5fe8cb7727d11be) (jP 35 (wB7 0x2300504b08b1c5e24833429982a6d2c0e41308e180d0706a8387e677bf58f6af991c3e) (jP 33 (wLM 0x1324e1812e0090013638b4ee79c6aa5792e) (jP 37 (wA 0xc4884a) (jP 37 (wB0 0x8ef4e432052e80422700067131d8259dcf2190647879227e) (jP 37 (wDO 0x93aac4300c3b4211531ce383a9a0ec268ed7ce14c268671a4de7013f) (wBT 0x10c86f4e432052ea04108518e7131d8259dcf119064787b223e))))))))))) (jD 1877011 0x35d08ae02be2c6cc58d8983b7508258ddec620b1b2764783863578a9a12116a9b84a4c8bc8f321ceefcc1d844f))
  ⟨⟨⟨⟨⟨j,x⟩,⟨B,⟨I,b0⟩⟩⟩,⟨⟨d5,C⟩,⟨p,⟨a2,t⟩⟩⟩⟩,⟨⟨⟨q,L⟩,⟨e5,⟨A,Xh⟩⟩⟩,⟨⟨W,c0⟩,⟨h,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,g7⟩,⟨G,⟨a6,S⟩⟩⟩,⟨⟨V,a3⟩,⟨b6,⟨r5,h6⟩⟩⟩⟩,⟨⟨⟨q9,c3⟩,⟨n,⟨P,j5⟩⟩⟩,⟨⟨ubW,⟨ubn,plusboost63⟩⟩,⟨plush1,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

private def bKD:=tree85 jP (fun i=>[jGXC,jG0L,jGIU,jGXL,jGXM].getD i jGXC) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wFR),(wIW),(wD4),(wEN),(wH4),(wBH),(wEZ),(wAJ),(wEJ),(wBY),(wCE),(wBc),(wB7),(wBk),(wBZ),(wFE),(wJC),(wKS),(wPG),(wEI),(wXN),(wGp),(wKq),(wFL),(wXw),(wHe),(wR8),(wVj),(wNl),(wF6),(wLB),(wIp),(wDY),(wZ0),(wF2),(wDq),(wHg),(wFK)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDxF {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZII a o i R g m)
 (Xh:0≤ -s-T-g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (c4:bZF3 a o yy R g zz)
 (d4:0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:bZAi yr)
 (r5:0≤ -4+xr-rE)
 (h6:0≤ k-2*z)
 (q9:0≤ -4+k+2*a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:0≤ -8-4*R)
 (j6:0≤ -4-R+T+2*zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr zz rA rE)
   jFA1
  (jP 39 (jP 42 (jD 2012436 0x37f8227c3c16ea4e4f058aa94e947e2e0b24429c4240e2b8e1a6f1c638785c324cf2a81f8c853c6310eeafea94e5a94f09df) (jD 1065622 0x2b8ce06b33897007e21f8673d0cc10a04a810e34860134adbd4c18eb64b89609f)) (jP 51 (bKD 0xc953c78f1395f34a02dc8d823e42213f17c27946122e2089172c7ced422e128c1738fe080475a011e396f027e281fdb00286f4406a9501326f54f4d6540c6c06c4acc53c5461bf14a8e3fbc397f3d0b2a1609fc4927ecd9b3e7c262cc6280b794e057b720cc0e0a90a3648d814081c48b434ca3f38bec85343e8ac453827f124ee98998c280b7d305733903301c1290a3648d80a040e31453c91f9c5fd212683e8562a604fe249be9780ef8c0dfde8bc48898619130c001379dd3f253c32389d913d5928c023ee14895e09f88c67d5ab5780ef8c0dfde8bc48898619130c001379dd3f253c32548e0f644f66463008fb915e09f88c67d1b81acec03fe0dc75c4be2f5ce9a5e0c5a7687173006e88804f25c09f00e42951040ed801437ad9501326f54f4d6540c6c06c4acc53c5461bf14a8e3f8199e193f9e85950b04fe2493dc0042d5b2404c65aa8c9ac9037721e0a66046c0a39632290377389f01e1bb9233e5b2cb609fc4c2f8c46e7202de76fe037071704bc8bc5c3a1a1780c469c68717ccb4215b813f87a576c00a1bd6ca809937aa7a6b2a0636036256629e2a30df8a5471fc0caf0cdfcf42ca85827f1249e2c008225b7d824118ec99840ee022a23805c0928a00ab02925205e1231c9fbcb85c98904fe2511c22f005856dcd4b3470e734f816c09e2d1091b911b8078125c60c470e910e743ca3c234eeee4f604fe280fe314c5931bafc8ac0d2489828264162fac0a7141022b07dc686e29b0fdcb82e4631cdf4e00f2a4e73a7811f8aa37b02cab01975758c6053b042016027591d616046e551446ab9d0f18c04153fd0e704fe218bfe7c5e700954f14783124c72fdf48353cf023f0884f1688408e654c1b443350a7090c80c49c64b1ce2fa7a401959a2704fe1c07ea0bce00053de28f0624985e757f3bc9e7811f848175e5822fa384858581889195f38bfd5d17971b023f0a41e27) (jP 48 (jP 43 (bKD 0xe16295ac427c992035d7e2270099af584ff0e5e27e45f145f49eee6be22f8a5f34fe7438247641664c7f39b029e2937e30ef2b380d7568ae78239ae79b3877c8ac0cc145700febc4a7e0463bee73214f1c8e7d45cb3dc84aaefe08f8acd7c9a3468f1e3c538bf8fa010c730e2f9c28829f0355f505a9200d8c4c0b7293c7b2290401814214992935e22bfc25b89f18efa411cde2db252a6db0b6f055c5067fcf9ce1fe4e80431ce94d01af359070241a301093022090d37e1b1591a8b4f95ece1f5fc9d007fdce0a6d136053c4b43ead5a8a240581c4a73230e1fd15f1300c260b25a2c08fc285ff6324ed4043b7a9c3b482708522ed3b044ae7848ff38fcc2380ffe69c13f0e96e2ee021c11d1c6fecaa528b8ec2214be0100a161301cc399e00a20a7c0d578e57a0014414f81aaf089cb74053e8aee80888224f838309e4dc3161b623269ad1e8a53555c6d8e77db371463e4f46fc09f8a0a72c90c82ece95fcd0c83df4d06c11c32c02de9d11c4dce4f979e989d8a39a1a37827f1113ed12b00eecb99c0570305e85e908a14094a141c659aa5c28459c9e6361930684a917b084e5813f014439614c0e8e234f32d7a582dba89c697e7a619f033850c07e22cf16717b8a6bc81c743d6c469e271e76e04fe278fc6e011f11efe545ce51ef82bf3f61fe04e1960de44e17e331f240f391f5cecc849e304e39c09fc4d4b884868814010e8b50c0001fc5b80b1848fc124c652530c8e19d3f138188609f87e8fddb9251e00c75807704b9d75804769db5149c1d1be07d0e93709232b9ba393d1b17599a30ef3813f1290e2d) (bKD 0x230d18a9b7024b57c29df01f469df1a6c1a388af02c21f7cc5f827d124bc02b0e4bc6c3049639be9d9d8b3b47c11f8b72fddbaa3be914e06b20dac1f03c5c2583e1fbc4539fb50615b35b005cee009b10c139e79a56f1b6366399922c04660f05580c494b0c407b58a977011f506c4f0231c4f077e3de3670b3860d0a7c17c367c73c14e393e8e5832c38227849814f8984f1838087a6a744e07c78d8585a58f81b9c9f4eacac09c23829f0ca4fa34685140ffa1203dba1205590aa40512f012fa2fe11ac35d7bb9c3214c9c9f34532700548df6054ed912c415701603961700f4a780ff77e024ddf84fe67c4406c81178ff1af659319b946272bb8b4980422ce64233bc2af1ba053c4f8fb00418ba80d7751f046b218384c63048e822c2e41a3808ec9e34b4d74e4f73e917a5b05d4fe0f00a4a0a78aaa78b7468d1b8b4dd70db8e54e1b8e3a63a9058846c63e4c914f8bcf8df7097393fe3152f6d30d2f0b8e153e26c5e791e7650c057b801bfd8173f609fc1e704fd79072285e93250677978f174778e673478f3af6055c4f3fc5a5d1a347cf9ce1fe4e80431ddc8cf81afac58f81c6ffc1cb09fc7226a04d453b532c7c44237a79b664cf9c1f04c04f68e3193744e057c5587e2a9b353d5835fe9351fdbd1a8fd9eadf60de828b24c8e24ad36005f449bc90b66c9a08b80e5faaa4fac047947c06f3b1846e031262c3401e210810fb806fd56b21aadcb71074d84afaa53329a94e0e3b0c4e5fe0ebb6aaf56e11bc04150504d03aa5dc06bf74207dc6f8bb0780ad8785a4e55718ac532a816385f31cb0d56ee5601fafe08f89307c5518eb4e035bb4fbc0ec00ff7863f34e31e8ec1207c600b8c53d8a8bda2e88045c72728aa905c8046f702ac05a4a585b03fcf967804f010f671b79f032c79ff0b3f825e059f9c1e183c389a305e5fdf141f8267c2431c1f4a7e756025cb79f055e2e3fecf009e021ece36f3e0658f3fe167f04bc0b3f383c307871333b7d3fbe283f04cf8486383f82fceac04b96f3e0abc5c7f96700270c4371a25c430a3b00651a3b059f044302cf122101070cb35763141fe2e9c099c70becd9aa189d5a51d81578bcf714f809713b860539117a770c2a5100e853fc342714fcbb803f20355e16ebe15a2e1465777300872b9e2b497c57be0b30011ef2813f1a9df1d7808c021d2156b0f294684400ccef6790c02f661fb15592142a0a5d8916a060727920a91696bd9808f87813f165ce33)) (wFK 0x13f25bfbfd80574e2bf3e93bca9bc17d13fe10e04ff53b0738b9c4a6ec9e4671317ac6f9e786fc7379a3d14dc187))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨x,b1⟩⟩,⟨⟨B,N⟩,⟨b5,I⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨C,g5⟩⟩,⟨⟨p,a2⟩,⟨t,q⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨A,Xh⟩⟩,⟨⟨W,c0⟩,⟨M,c2⟩⟩⟩,⟨⟨⟨h,c4⟩,⟨d4,J⟩⟩,⟨⟨g7,g0⟩,⟨G,a6⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨S,V⟩,⟨a3,d2⟩⟩,⟨⟨r5,h6⟩,⟨q9,c3⟩⟩⟩,⟨⟨⟨n,P⟩,⟨j5,A2⟩⟩,⟨⟨k7,k1⟩,⟨v1,j6⟩⟩⟩⟩,⟨⟨⟨⟨u8,x9⟩,⟨y1,l0⟩⟩,⟨⟨ubc,uo6⟩,⟨ulW,ucr⟩⟩⟩,⟨⟨⟨ubW,ub3⟩,⟨ubn,ucf⟩⟩,⟨⟨plusboost63,plush1⟩,⟨uce,⟨udJ,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

private def bKE:=tree85 jP (fun i=>[jGXN,jG0M].getD i jGXN) (fun i=>[(wC6),(wBK),(wE),(wDz),(wNx),(wBP),(wA9),(wBT),((fun t=>jD (t%268435456) (t >>> 28))),(wUO),(wNZ),(wCy),(wR8),(wQ5),(wMm),(wBk),(wSJ),(wBZ),(wA),(wAC),(wVD),(wCA),(wFK),(wAs),(wPG),(wIp)].getD i (wC6)) (wC6) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDxG {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (C:0≤ k+2*i-m)
 (p:0≤ 1+2*d-o)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (A:bZII a o i R g m)
 (Xh:0≤ -s-T-g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:bZAi yr)
 (r5:0≤ -4+xr-rE)
 (h6:0≤ k-2*z)
 (q9:0≤ -4+k+2*a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:0≤ 4+4*R)
 (j6:0≤ -4-R+T+2*zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr zz rA rE)
   jFA2
  (bKE 0x12a109c9d80573cbacc18b70d622c878bb19e46ca3939e618472de10c6bf4dc77fa7e0878899f83152ada29017c475a17c50082c50a725312c12512585307d34b07d03f397e9a4b2ab225a0a7c44c71369a565ef70144b704f913c6a1284a243a9bc1763f0ac1b032ce5fd445752b82bf10eff44eb831c8dda69201dd99384023b331f913063c9e401410a07384f7e652645f05b187b914845c73fe40b9c5e502be2c5be4c9922c51f5789b7f158c1bae31f39b5913c19ae3bd1d2985af8ee38db584ece77edac23e0c4a3aac277c05214505747376f8e3051f837e09789be710097048c90f1bc71a82c1a7c280de39de6e992ecac827f11abcf006025d77dada4fa101270d393e29b84231450354c448e7f674c7149f4719e04bc43a7b9326417c1bf0d2d5402decfb3046c5b30d2c5572085c845eb2f7590b85bfdccfccbc642e14b4e35d75e085f01685141651f307d0d350028f39f1933023614c31848c0543042801e51344e1ce679df15601658e3aee09fc4b9f3736686686801a5e12b13219b0680c17c99323bae7810f3700fede280ade79ea626a494284860379c8c39c1bb42f263ee678e89759a112900bf4a027d8c10b80b418b0c08e2196700ae9949fe27e4880f126077c671ee4ccb692a7a82d4cf56c1f8e5fe21b436b6702be2547960bc1bc04b6f7291c0174b770f84100cc42239981926c447327a9c091c05fb161df0a1f124861da737c6f820526102dbd87e7548f025f020b4961d11c8f80738715a9e5170477116000e211608fe0c56147e46ce16ce3d36351e054dc603895f8e7fe2b3ac9e0a7c5787a0d8110b6ab96d812b535c1b0ea23427589d600826b1ac64b81ae2a99563b1e9f91204be233fd4b97b870b9814c063bb42ce262255785cf93b8173d1d8c82e627e78e6e7f532f45e7391ce8f9da3cf01da927c147151dcce60466c5c6b33a0cee133425e9e0ce7c51380ce790ce1fcb0cd7f1cae13bee91abc8f339c8f873ec6743adc044c0bbc606fa6043018f3702f8838a5e14f10f829c93660f141fa9569cdd4cc06638ffded37072083d63fc1471399c7801b11d94a2d657e12e03e4a638dcf386f8a98e3739de9411c17c02c75c8ac097c435f1780cfb1047e414c6c31c43496054b9e7051077e60cf34a839d2f620242c6a9fd33812f11d5cce0a70d5a5dc1c2be50c98d83833f066e39e2720bb951b9d4b290e51bce7f9c812aae9f15ee0a3c4f07cd9a764c992b5e4e9106d11484cea7a0066933827f00a048a08d1d199f941c5c0c44bc33c2f9739ffe2e39e7dd78217c2a4fa971f01bf065d3b69c6065170bf8dd789fa5bc1de256e79fe5fcf7e3ef39dfa70f79faceffd62c13bc052105455471243e86d63013f241f8342c0d098342a470343a7fa1f42b39021f0d4fc82450202878190cc098948058c1004104898c10298321c33b1e86102886097c3f3718c68b80858f6d95e05f1392e053267168da0b86e0533a1ea63552b825f0ecbc8a51c8ed89c6c1092198886000e12880108922a240111d0f92941c412f8744e33033862d25665b1c590389c62431958aac00642b310121e39cdfdb1472207c56c70e043e248fc2562643360d0182e500c18928196a712512d302a02a02c1c0aa0abc6309c19f82a39bf3f2c14b504be210788701daeec128cc2e66e1cf02ef16719f82ec07e137032755be08bc6438bf835c0d63b5f85c12f89c0e4b)
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨b1,B⟩,⟨N,b5⟩⟩⟩,⟨⟨I,⟨d0,b0⟩⟩,⟨⟨C,p⟩,⟨E,t⟩⟩⟩⟩,⟨⟨⟨q,⟨L,A⟩⟩,⟨⟨Xh,W⟩,⟨c0,M⟩⟩⟩,⟨⟨⟨c2,h⟩,⟨F,c4⟩⟩,⟨⟨d4,J⟩,⟨g0,G⟩⟩⟩⟩⟩,⟨⟨⟨⟨a6,⟨S,V⟩⟩,⟨⟨a3,d2⟩,⟨r5,h6⟩⟩⟩,⟨⟨⟨q9,c3⟩,⟨n,P⟩⟩,⟨⟨j5,A2⟩,⟨k7,k1⟩⟩⟩⟩,⟨⟨⟨v1,⟨j6,u8⟩⟩,⟨⟨x9,y1⟩,⟨l0,ubc⟩⟩⟩,⟨⟨⟨ucr,ubW⟩,⟨ub3,ubn⟩⟩,⟨⟨plush1,uce⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem uDw0 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZII a o i R g m)
 (Xh:0≤ -s-T-g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:bZAi yr)
 (r5:0≤ -4+xr-rE)
 (h6:0≤ k-2*z)
 (q9:0≤ -4+k+2*a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:bZId R)
 (j6:0≤ -4-R+T+2*zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain v1|v1:=v1
 ·exact uDxF d3 j x b1 B N b5 I d0 b0 C g5 p a2 t q L e5 A Xh W c0 M c2 h c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
 ·exact uDxG d3 j x b1 B N b5 I d0 b0 C p E t q L A Xh W c0 M c2 h F c4 d4 J g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc ucr ubW ub3 ubn plush1 uce udJ bad62

set_option maxHeartbeats 14000000 in
private theorem uDw1 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:0≤ -yr∨0≤ -2+yr)
 (r5:0≤ -4+xr-rE)
 (h6:0≤ k-2*z)
 (q9:0≤ -4+k+2*a)
 (c3:0≤ -rA∨0≤ -2+rA)
 (n:0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (A2:0≤ 2-d∨0≤ -3+d)
 (k7:0≤ 1-d∨0≤ -2+d)
 (k1:0≤ -rE∨0≤ -2+rE)
 (v1:0≤ -8-4*R∨0≤ 4+4*R)
 (j6:0≤ -4-R+T+2*zz)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (x9:0≤ 4-5*R+T∨0≤ -8+5*R-T)
 (y1:0≤ 8-k-2*z∨0≤ -12+k+2*z)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (ubc:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (uo6:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-6∨0≤ 4-(m-a-e+i-(2*o)))
 (ulW:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (ucr:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (ubW:0≤ -o+2*d∨0≤ o-2*d-1)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:0≤ -(yy)+(1)∨0≤ (yy)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (uce:0≤ -a∨0≤ a-2∨0≤ z-1)
 (udJ:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 rcases Xh with Xh|Xh|Xh
 ·linarith only[A,B,C,I,W,Xh,bad62,c4,d3,d5,g5,j,plush1,udJ,q,q9,r5,x]
 ·linarith only[A,B,C,I,W,Xh,a2,bad62,c4,d5,g7,j,p,plush1,udJ,q,r5,t,x]
 ·exact uDw0 d3 j x b1 B N b5 I d0 b0 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62

set_option maxHeartbeats 14000000 in
private theorem uDw2 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:0≤ -yr∨0≤ -2+yr)
 (r5:0≤ -4+xr-rE)
 (h6:0≤ k-2*z)
 (q9:0≤ -4+k+2*a)
 (c3:0≤ -rA∨0≤ -2+rA)
 (n:0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (A2:0≤ 2-d∨0≤ -3+d)
 (k7:0≤ 1-d∨0≤ -2+d)
 (k1:0≤ -rE∨0≤ -2+rE)
 (v1:0≤ -8-4*R∨0≤ 4+4*R)
 (j6:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (x9:0≤ 4-5*R+T∨0≤ -8+5*R-T)
 (y1:0≤ 8-k-2*z∨0≤ -12+k+2*z)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (ubc:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (uo6:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-6∨0≤ 4-(m-a-e+i-(2*o)))
 (ulW:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (ucr:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (ubW:0≤ -o+2*d∨0≤ o-2*d-1)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:0≤ -(yy)+(1)∨0≤ (yy)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (uce:0≤ -a∨0≤ a-2∨0≤ z-1)
 (udJ:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain j6|j6:=j6
 ·exact uDw1 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
 ·linarith only[A,B,F,I,L,V,W,a3,a6,b5,bad62,c0,d4,h,j,j6,n,p,ub3,plush1,r5,t,x]

set_option maxHeartbeats 14000000 in
private theorem uDw3 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:0≤ -yr∨0≤ -2+yr)
 (r5:0≤ -4+xr-rE)
 (h6:0≤ k-2*z)
 (q9:0≤ -4+k+2*a)
 (c3:0≤ -rA∨0≤ -2+rA)
 (n:0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (A2:0≤ 2-d∨0≤ -3+d)
 (k7:0≤ 1-d∨0≤ -2+d)
 (k1:0≤ -rE∨0≤ -2+rE)
 (v1:0≤ -8-4*R∨0≤ 4+4*R)
 (j6:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (x9:0≤ 4-5*R+T∨0≤ -8+5*R-T)
 (y1:0≤ 8-k-2*z∨0≤ -12+k+2*z)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (ubc:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (uo6:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-6∨0≤ 4-(m-a-e+i-(2*o)))
 (ulW:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (ucr:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (ubW:0≤ -o+2*d∨0≤ o-2*d-1)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:0≤ -(yy)+(1)∨0≤ (yy)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (uce:0≤ -a∨0≤ a-2∨0≤ z-1)
 (udJ:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain d4|d4:=d4
 ·linarith only[A,B,C,I,J,V,a6,bad62,c0,c4,d4,g0,h,j,n,p,ub3,plush1,q9,r5,t]
 ·exact uDw2 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62

set_option maxHeartbeats 14000000 in
private theorem uDw4 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZII a o i R g m)
 (Xh:bZG s yy R T g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:0≤ k-2*z)
 (q9:0≤ -4+k+2*a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain r5|r5:=r5
 ·exact uDxE j x B I b0 d5 C p a2 t q L e5 A Xh W c0 h c4 d4 J g7 G a6 S V a3 b6 r5 h6 q9 c3 n P j5 ubW ubn plusboost63 plush1 udJ bad62
 ·exact uDw3 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62

set_option maxHeartbeats 14000000 in
private theorem uDw5 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZII a o i R g m)
 (Xh:bZG s yy R T g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:0≤ k-2*z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain q9|q9:=q9
 ·exact uDxD j x B b5 I d0 C p a2 t q L e5 A Xh W g7 g0 G a6 V h6 q9 c3 n P j5 ud9 ub3 ubn udJ bad62
 ·exact uDw4 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62

set_option maxHeartbeats 14000000 in
private theorem uDw6 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:0≤ k-2*z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 rcases A with A|A
 ·exact uDxC d3 j x B b5 I d0 b0 d5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 k7 v1 j6 u8 x9 l0 ucr ud9 ubW ub3 ubn plush1 plush2 udJ bad62
 ·exact uDw5 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ud9 ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62

set_option maxHeartbeats 14000000 in
private theorem uDw7 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZI2 a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:bZFO k z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain h6|h6:=h6
 ·obtain b6|b6:=b6
  ·linarith only[C,I,a2,b6,e4,h6,p,ub3]
  ·linarith only[B,C,G,I,V,b0,b6,bad62,e5,g0,g7,h6,n,ub3,t]
 ·exact uDw6 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ud9 ubW ub3 ubn ucf plusboost63 plush1 plush2 uce udJ bad62

set_option maxHeartbeats 14000000 in
private theorem uDw8 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:bZFO k z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:0≤ -yy+g-rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 rcases W with W|W
 ·exact uDxB d3 j x B b5 I d0 b0 e4 d5 C g5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 k7 v1 j6 x9 y1 ubc ucr ud9 ubW ub3 ubn plush1 plush2 udJ bad62
 ·exact uDw7 d3 j x b1 B N b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ud9 ubW ub3 ubn ucf plusboost63 plush1 plush2 uce udJ bad62

set_option maxHeartbeats 140000000 in
private theorem uDwx {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:bZFO k z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:bZHV yy g rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (A2:bZHY d)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (uce:bZAd a z)
 (udJ:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0≤5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v:=by
 by_contra! bad62
 rcases n with n|n
 ·exact uDwy j x B b5 I b0 e4 d5 p a2 E q e5 W c0 h d4 J g7 g0 G a6 S b6 q9 n ub3 udJ bad62
 ·exact uDw8 d3 j x b1 B N b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ud9 ubW ub3 ubn ucf plusboost63 plush1 plush2 uce udJ bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBu (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0≤5*k-2*l-6*s+4*a+7*d-4*(a%2)+21*i-1*b+14*yy+6*H+7*v:=by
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
 refine uDwx (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r26;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - prev67;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
