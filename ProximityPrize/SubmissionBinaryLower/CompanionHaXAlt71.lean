import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthFlat70
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthFlat70
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.Frame53Part4
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (rL8)
noncomputable section
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (rL8 [jGCN,jGk,jGAK7,jGPx,jGdD,jGGM,jGJd,jGAK8,jGx,jGdE,jGPy,jGt,jGdF,jGJf,jGdG,jGdH,jGALA,jGPz,jgl,jGP0,jG9,jGEH,jGJg,jGGN,jGJh,jGJe,jGALB,FTS,jGH,jG5,jGALC,jGu,jGDE,jGALD,jGAH,jGALE,jGdJ,jGdK,jGGO,jGALF,jGdL,jGdM,jGdN,jGdO,jGALG,jGBH,jGdP,jGEJ,jGALH,jGdI,jGEI,jGJj,jGE,jGALK,jGDF,jGALL,jGALM,jGJk,jGf,jGAz,jGdQ,jGALP,jGALQ,jGALR,jGdR,jGP1,VEg,jGBI,jGP2,jGdS,jGdT,jGdU,jGJ,jGGP,jGJl,VzD,FX8,jGdV,FNP,jGALV,jGP3,jGJm,jGAn,jGJn,jGdW,jGP4,jGGQ,jGALW,jGALX,jGP7,jGALY,jGBd,jGJo,jGAo,jGALZ,jGdX,jGJp,jGP5,Vy2,jGdY,jGP6,VqC,jGALa,jGdZ,Fzv,jGJq,jGda,jGDI,jGALc,jGEK,jGEL,jGdb,jGP8,jGCO,jGEM,jGdc,jGJr,jGGR,jGALg,jGP9,FLG,jGJs,jGdd,VzR,jGALh,jGde,jGALi,jGDG,jGQA,VAD,jGALk,jGdf,jGDH,jGBe,jGGS,jGALl,xWa,jGALm,jGALn,jGJi,jGALp,jGIi,jGALq,jGALr,jGALs,jGdg,jGCP,jGdj,jGdk,FYi,jGdh,jGdi,jGGT,jGALu,jGGU,jGdm,jGQB,jGGV,jGJt,Fmh,Xg1,jGALv,jGAI,jGdn,jGdo,jGQC,jGEN,jGEO,jGdp,jGJu,jGdq,jGQD,jGGW,jGdr,jGQE,jGds,XiS,jGQF,xNQ,jGdt,FMR,FxM,joq,jLH,jGQG,jGdu,XhE,jGALz,jGJv,jGGZ,jGAU,FLC,jGAA,jGEQ,jGQH,jGJw,Fnc,jGdv,jhL,jlv,jGAL5,Vnu,jGdw,jGJx,jGAL6,jGQI,jGdx,jGAL7,jGAL8,Vrf,jGGa,jGdz,jGd0,jGAMA,jGQJ,jGQK,FqP,jGER,jGJy,jGd1,jGd2,jGQL,jGAMC,jGJz,jGJ0,jGAMD,jGAME,jGd3,jGAMF,jGAMG,jGd4,jGAMH,jGAMI,jGAMJ,jGAMK,FvB,jGAMM,jGAMN,jao,jGd5,jGd6,jGAMO,jGAMS,jGd9,jGAMT,jGAMU,VI4,jGeA,jGDK,jGQM,jGeC,jGAMV,jGeB,jGAMW,jGES,jGJ2,jGeD,jGeE,jGCS,jGeF,jGCT,jGQO,jGAMX,jGAMY,jGQP,jGeG,jGeH,jGJ3,jGeI,jGAMZ,jG1,jGl,jGBg,jGDL,jGGb,jGeJ,jGAMa,jGET,Fuu,VHP,VPu,jGeL,jGy,jGQQ,jGQR,jGeM,jGAMc,xRI,jGAMd,jGAMe,jGAMf,jGEU,jGAMg,jGAMh,jGAMi,jGGc,jGeN,jGeO,jGQS,jGeP,FKt,jGGd,jGAMk,jGAMl,jGAMm,jGQT,jGAW,jGAMn,jGGe,jGeK,jGAMo,jGAMp,jGEV,jGeQ,jGQU,jGAMr,jGQV,jGQW,jGAq,jGQX,jGAMs,Vh9,jGeS,jGDM,Vvy,jzG,jGAMu,jGJ7,jGDN,jGQY,jGGf,jGAMw,jGAMx,jGAM0,jGeU,VTv,jGAM1,FOV,jGAM2,jGeV,jGAM3,jGAM4,jGAM8,FWv,jGANB,jGANC,FSd,jGANE,jGANF,jGANG,jGeZ,jGANH,jGQZ,jGANI,jGANJ,jGea,jGANL,jGANM,jGeR,jGANN,jGdl,jGANO,jGeb,jGec,jGANQ,Ve4,jGed,FXE,jGANT,jGee,jGQa,jGANU] jGCN).get (rL8 [((fun t=>jD (t%268435456) (t >>> 28))),(wPB),(wDw),(wAF),(wA),(wDo),(wBl),(wAE),(wDC),(wNS),(wW6),(wAZ),(wEN),(wAm),(wS),(wCK),(wTs),(wRz),(wCy),(wC1),(wEC),(wAX),(wGj),(wE0),(wL6),(wCL),(wBn),(wAQ),(wGe),(wVt),(wCW),(wZ),(wDs),(wN),(wCp),(wL9),(wAA),(wVo),(wAu),(wA2),(wGP),(wDd),(wNi),(wA7),(wYQ),(wAK),(wGt),(wKV),(wRc),(wC8),(wEV),(wEg),(wMB),(wCE),(wBm),(wNg),(wIs),(wGb),(wHo),(wAg),(wHI),(wYA),(wAn),(wb0),(wOV),(wBp),(wW3),(wVa),(wDK),(wIz),(was),(wFm),(wRu),(wPy),(wYB)] ((fun t=>jD (t%268435456) (t >>> 28)))).get ((fun t=>jD (t%268435456) (t >>> 28))) 7 9 7
set_option maxHeartbeats 140000000 in
private theorem uDwh {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (W:0<= 1-i-H)
 (d9:0<= -H+e)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:wc9 o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (f3:0<= y)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:wdu a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (c5:wkf i R g P a o m y)
 (p:0<= k+3*i+T)
 (s3:wdT R e π₀)
 (L:wdg T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:wds a i R m)
 (I:bZd b m k i)
 (a5:bZu b a k R)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:wew g a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:wdo a o R T g uu)
 (a8:wdU a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:wdC a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:we1 yy v g zz)
 (F:bZL k l s a d o z i b P)
 (s4:0<= rA)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (h1:0<= rB)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (f4:wmy uu rB)
 (j8:bZH g)
 (n9:bZH H)
 (q9:bZH rA)
 (f6:wpI k i)
 (r8:0<= -d-2*R-2*T-2*xr-2*uu-P\/0<= -2+d+2*R+2*T+2*xr+2*uu+P)
 (g8:wny k o i R)
 (k0:0<= -k-2*o-2*yy-2*R+2*g-2*rA\/0<= -4+k+2*o+2*yy+2*R-2*g+2*rA)
 (j2:wxe k xr uu)
 (j6:zrJ k a g₁ rB)
 (n6:0<= -k+2*d+xr+rB\/0<= -2+k-2*d-xr-rB)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucX:wh2 e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (uhH:bZn yr)
 (ucI:0<= 1+o)
 (ucA:bZn s)
 (udO:wgX a z)
 (ubZ:bZi P d g g₁)
 (ub0:zHv R T)
 (udU:0<= (0)-(2*R+2*g₁)\/0<= (2*R+2*g₁)-(2))
 (ufF:0<= (-2)-(yy-1*g+g₁+rA)\/0<= (yy-1*g+g₁+rA)-(0))
 (uzC:0<= (4)-(k-1*xr+rB)\/0<= (k-1*xr+rB)-(6))
 (uj7:0<= (0)-(-2*d+2*zz-2*P)\/0<= (-2*d+2*zz-2*P)-(2))
 (uv3:0<= (-4)-(yy-1*g+g₁+rA)\/0<= (yy-1*g+g₁+rA)-(-2))
 (u2h:0<= (6)-(-1*xr+2*P+rB)\/0<= (-1*xr+2*P+rB)-(8))
 (pluseq67b19:wqH P d)
 (plusextra7213:Xde g₁)
 (pluslocal67:bZg e i a m y o d)
 (uce:wi8 a z)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusred:wdS g yy)
 (plususe65nr:0<= 74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v)
 (plususe68NrFlat:0<= 21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v)
 (plususe70NrFourthFlat:0<= 38*k-6*l-44*s+10*a+22*d-4*o-10*z+131*i-15*b+8*yy+6*P-1*R+4*v)
 (plususe70NrRoot:0<= 3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v)
 (plususe71NrEighthFlat:0<= 67*k-11*l-77*s+18*a+38*d-8*o-18*z+234*i-54*b+10*yy+12*P-1*R+58*H+5*v):
 0<=70*k-13*l-76*s+19*a+38*d-11*o-19*z+242*i-31*b+4*yy+12*P+2*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFEg
  (jP 34 (bKA 0x1f2300eae63a1c0c7d34f2269e1c7257c134f6495c688b1a1b43a1346df51b373ea5bb930603fd34fbd67c11780d2a488ae03cf403069c9e80006046454017241724223c00022c88d49b0fe564ef1009234807a03890006be9c09e8222249d118cf19e46df59b0f490b9c900ff4f7ac11787207c601d3aae002e504e8005e004ad59001ac00206402bc23015022005e31c83ae31dcc26988a303b208c32c12c2cc11432bb4f0c79c3fc72625d6c32c117c06996404901dd00680174002f00256800b9005ac18e100f57349102c582e041702b8818e4e01f00248084576c7863e6a7f88478c7733e32d865e201ca690150070022f) (jP 34 (jP 29 (jP 62 (jP 60 (jP 76 jGx (jP 58 (jP 45 (jP 86 (jP 33 (bKA 0x233081037fba03a3c416e123c5af07636c45b8fb8d5fe33dbe70819c177b3b2b5e05d8f7744707ed1c802c82e4103106ae1640c41682904a610207ff2dc0985104478bab3b762dc78869fea28e325fb6a2df5602ec713a1f02e11) (bKA 0x3900542b4905c827e0bb6569181a43686505a0d631e82ab859215a0690ca1841682970b2420621841682904b20850564b8fc17649082284107ae15d204138b1bb29b6fb6b91fc705be0c85e16649ea302ac95858585804d0a21342684d092841142083d0520b41ac2145a00c138250724f)) (bKA 0x4639005424292b45c829211b5c84fc176427844d908105a1f6d240180dfba04dd51715e1ca31462959d7cca573d711a7fd4e3807fcfc11fe1c273e203bc4713c328490eaf4155c2c90a4846d7480810fa1243082dec02e055eb35a2e9d66ba451acd68f4d8501e08cf8a33e3e213804c044cb42b7cd77caa4ae3d1c15566b02bef4d822f01a8495198074282aeb290920f33c2257298428811021f416d9490790920b43ac2145a00c13871072708181ffc1009c2d22ebe547c39781181b00de3e91abfc73db3623f6d7c0bb8f4ba2188f68e40164ad288080dfccc066737144162083380d026816b0b73a881a7f5319aa770b189bb0e7b19d5105220077c500fc3283d7200a610207ffdc04c2d05d8ca4785970220ee3e834ff3647192d994bb611f6d8c9a3a2086e4f)) (jP 33 (bKA 0x158e5195d25651d21382c60a52d2e1e9727844c7490ada6e8016bd7048059867f0110594093b62c19c13f583301099401858256f351fc02c84028900b52016b276e20187693170071522942aae12c0d7ef0077d03b2328b07c4a1f29b78653c24ba029f39459b3f8df8cefc69d6839ef2a87c08ce328be80b2aca8ba03c3945c00c138a11823a8c2851adee6e3f0bcdf3127daeb022f090670ea1f44c82d0e2246baca4a3a4270c4400607df2681481163f7092b049583254165144d5479020b131a8fcaf212b8324c5a5a481e663f72481745721e52d209e9727844bf48006daea3563d584aa0940a97bc48e168182ac44d06f7c4ea3af79b5fcbdb15402a06d5c37aebab0140d5a0645efe8bc3fc7490ad15229710206bf38270a6a47d78b11c238730c7e5b8fc0242294d5f9e976d4bb84c067e93f7c5a23e077c4e1dcb10281af8381dc24ca3bb00f24fdaed85ddca9ce7766cfdbc29d63de3233803018e8cdb15553f68776077c561bc1a8a1608ea30a146b7c6e3f0bf622f07daeb022f08c6713a2644a82d122c202071f6839309432ec658e0db60220b71d43357f464b66f6b42d382397a4ad8c174350fa250be3200838f23384c98a4472eabf1c86eec5357e2397ee84466031bc46d7540ba6c503be228ae45) (bKA 0x5646215749215949120036eebccc75412032e670a3051874245d474066aff1c95be2256c42216decce56672203e8965788105a2d438c9230c57219224006ddd78cacea824eb2ca79e7ec1b81ea3a759aafa5782392b8ef9c70f3f8047d6cae925704a7913afa2a94e1c6ca4ab9c85e8394618a3043882d72ae4242b2928e90824208aa25676a26d7edf42d854c0067a0d13e0d44e89912a0b45ad9490bd12a0b448988081c7b43931286bb1ac70db60442dcea19abf4696cd6ea5ad169c23af4ab63450c0ef8904ba146594821394157480b90b3251c2044c8710eb055d202e42cc90810e21d45a87d05a3200838f23384c98a4472eabf1c86eec5357e2397ea975c2233018de236baa8c503be228ae3428d006dbf9334dc0c20a11e57))) (wGj 0x2a1020d3004dc7d681035d21d))) (bKA 0x2b231d0748d598727440ae1ca8c0546cd75a4e0e11bb383846ea30151b2357bf010f048b02df8438ea986b2d11dc24bff092ffc23482ec3501128424c6b19ecfc61d2b357fe857467f85210228943da88ee44c35f408296507301c68cc0cd0421f)) (jP 46 (bKA 0xf027f000690c01d5f0936f60301b012cd37018030012309907064d560d80c4c7ac14a778a53b0d803162ff1c1fb4080c9e86ec065c9aac929dba041cb2c3c80eb530e988800d7a5adcd3013498d5409a612570641b04d3124a83aac26aa1b5500bf8dc7e529a98012b80cd52e699720d91aaba3018e84f43e47abd0f91ea0863261d074b9005ac4fe000d21803abe126dec06036026300606c06249aac1b01898f583d460254200c018269b82c018aae38d4fd9075da043f6032e4d564600dd020e5961e00742427a0aa3c6c9e82ac80f10fa0b5e82a8f11db2a4016067e8b0c39e84b92ae58116197070d06f0511e86e0c4b9795cb0c350dcb2d3b1b9f3e26e44ac4bb3516182e55506f4b9603be3597e27) (bKA 0xf0ddf06bc312ae739fd7721a337e22337d861df8c7dff023a660bfd3c1b91100db0b0efe230efc661df94b96f383f21ca42623eb519bf5dfe9e430effa0452b2c3f80eb51930e83a5090ab909f888b9415948470811321f41687520a2d518808fdaeb27e222e5042f43a90505a8c40460c9573f1117282b2908e9c163242b652d27886c7380a921229450920f619336bf560512a4082df8326b8990fa0b43a905462023f4388ed98588140cffbc4ee136522b36b0778369aeb862b9538f6c67236bfc25466ee21706f781b55b4d11581df1483f1a3189c007b777652262ab82ec18021f4c38f809130387c1d91095e13a98bae23a9c5d31bbfd6fce4517a44c1d929c3e4e9ba3019e46c405b0801c0c7d032c980612172a176359381032c20cfc10ba4b0d854ddc5086085d8e176582d8dcfecfcefc400ff40cb042eaa0cfd217603be03da92e3e00e51))) (jP 62 (bKA 0x261e1cab902b0728cdac9e243344c5d2307492defc021e048b5a10e344a3d64d11dc17400ba004690251eb09406a48da74d4ffd08829e4a09dcb04f67ebd11de2020a6911840719a8c05494d646125407401b3c486b872c111d232e8036ba789091d8223a464669150422f) (bKA 0x5c788c984040435534000c19c311100a0ca01210c0074703190a1ddfc184fc423d0d9073402e926d7fe9c1c21d04cffae909e27a6438b6001b6430072afcad7651e1dc51e1d2108e21b1ac4447877060915910216061e4c16bd671627bc3c6b18b71731c1fc40681a2671a8f0eebc122b231ac432042b204e2b2c4580e365e0016b430084afddeb651aa5c51aa52185621a92d4446a9705fd5182042e26139c16ab1316158c3a4b58b6d8f1c1fb37601c1271a8d52ebbfaa32292d43810bb204e2b2c4580e1f5184800dbbac957155333071c02ae09d653e0ac11750ce78ed825c6a3eebd458db38f2aea7404eb26674513ddc8540002e5b7b02647a0433e1c2142421195110d2c404894086e39d511e220638ca88e52068d47d031f88dd8267108880ea8429440c704371c951174763bdfa6001db5da33b1eae12ac826869c0d1e006c070f04ec49582b0624d824f0b9e14e46eff83664ea1572dc3c89c745a39c9c003f65de4e54cabc455d026c64e4647c19141c3ca95c360c44dc227c4e7c49cce17ce5018311caa957af87909cf4058165c6501c76b2f11999621876200500dc25c0485e2e2220d0a14bc52cdcf9ebe007f99dcba580ef8886fcc115042f1315c804d49aa356345600216860282ba032fed1c31c0470c6883a00de4d40470c7260f81811c31c88379e14d0f11107418602541f26b17bf346a7e41f9f7224197a3863af07c0c8f26ae81382cb11803cf13d322735d10036bf24530a38f78b0178a42c204bc5896d1e08b9f32c202b0892d111a9fa1b3dc1320acbcb6f165db47a1721f203dab263300ef428988019d7f83e981c11e24080deec12af452af500cc58488b81ac85c0c4719957af154f90eaf58a9b799a8fd572f884660157a00ee41bbddca5572c1590b9157aba045eb304580e4d410cc11504231))) (jP 29 (jP 35 (jP 62 (jP 87 (jP 65 (bKA 0xf0e40448cc607528207) (jP 56 (bKA 0x1e1c86cd9463a0e99240982a23b660a88ed0e330544689497429ab4e4326ca7844cc21212114516a514a2821292e40167844cc1450422d) (jP 58 (jP 60 (jP 45 (bKA 0x2e39005ac2b284fc1764a61090a7844d916d29276001702bf9db182e9a76c53b609db3a998942841e259db2336322652114894286afc16c05fc0b42db9c6ab58ceda93b7d4ed81cd86a1403be3923f654c214bc949042594aaa1592139005428c927a2eb3c22662b0acc821385f8548108148b90848788460148787d1da1c5e8b8cf0899892ac2b3205b500b69916d2d2594688612c2575c802d61592aa49) (bKA 0x1c864d92e5615942429298429e1125b45a8218c0e33059468c93f0db002bb61a5191e094616478170c148e61e401e85843b0078c42b464792111b939e41c0fae105238055415d20a7df0dc3264795bdc0912643c8e8ea97cf08917b181c662989801dbb698f19a83ac86e26630a6f2f30e280dc236e6dbfad13424e05cf85a926bd4a1c1b3c117c4f49cbc8d12ab585650909ea30ba9719242989e1125b4c08b52faf5185d4b8c94c4f08917a604be95529241)) (bKA 0xb8e4364d4a0390d97a3336531253c4850908d49a9a034b2464684ce8492ca604a4b90d97a3326565253c48662b0c6995302644a4d9494c4f121ac31a624c098529237)) (bKA 0x23074d94f121987840721b2f5406964ac170de9713726d4d8b90d97a5ca034b25686f6c0de9b936a5c4d89ad1a26801054d5fe83aa0cf4099fe27)))) jGP8) (bKA 0x2e3c4f1d1412b55c70631d074c1390c9707e590046037fa6807ff5c12ebdcc170eb8382840e5b0d25438033099ae8a610849100048639befbf85aeb375c9305c01d49fc60fe3822f1b13f40b3c434e2875987435b04e43267886b821212120116b6480500a0138a7f468c9391103d3f0b389f80a125203682e9bb841571c18c3f27d4f8cf1ed38a7a5c1e278e89e582ae382b518e83a5e8ba9dd7a3c2775d0a6a121390053b2585c8029d93ab3cf074648e69c938a5f)) (jP 62 (jP 60 (jP 79 (jP 87 (jP 65 jGdf (jP 58 (jP 45 (bKA 0x17262b10aa1213900570427e0bb645b4a4a2942364e4015c230448131e00d0ef3b82a6dbf79ca7a026ccf155ab03e087c2e53d0ca11032e4015c2310ea19422085c2ca6109c802a13d22542ac42b245b63038a190c2f4896b10ad92212e1435506a3e720e1528179d061477200b58856310ea19042575c802c64c562154223b662b10aa111a251) (bKA 0x4c212156215b242702da8445a819b2ac42a2f6b10a819ac42b64e0e51c91214d2945256491516a454828f51cd34a512454828f51ca3539e6d7f10a662035577a51220066b90d57a40f7c6f3b8d2e9807d805e378143f98bf338ab5d0cb32b0409235bf5cdcae45ca89fc2207bc0f3b8703df8089ffa1d24039d7e4f1bdd022e59720807929090173648c516d923145a5f5088190423f)) (jP 76 (jP 70 jGE jGf) jGDI))) jGCP) jGAH) (jP 87 jGGM (jP 79 jGCP jGJ))) (jP 46 (bKA 0x279e0e89cd784d31930b55c98609090909d074a4d286a7c41bbfe99cac19d0515fb2b244250d4f88351f25a672f3a0a2bf2494438ba0e949a1d5328ed9882ae4c2e86b569090909288b5b2724baf49652aa5149ae0864e29fd1a239) (bKA 0x279e0e89cd784d330b4e86b509090ab930c139271b22da9b4fe8b5ae4c30564e49c45eb92714da7f6b930c1392714da7f5d0d6c139005ae4c3248484e08518770017b719cf67e4a3d3033f0603833b096f60bff09af808f4c2d6443760c510ac388f49c552c6eff483cfc00567e4a3d3013b34aa50152f91bdba3b25e865149c53ea7d4f49fd0423f)))) (jP 35 (jP 56 (jP 79 (jP 62 (jP 76 jGx (wYQ 0x6cda01360418d0294d97f12dcbd521d)) jGCO) (jP 62 jGJ (jP 46 (jP 70 (jP 36 (bKA 0x9878b64fa9e6493a9c91a209) (jP 60 Xg1 (jP 91 (jP 32 (jP 73 (bKA 0x10d0d310ca55d0daa911a304a2546c128950a0f) (jP 73 (bKA 0x412898686985323454ecc2991a20b) (jP 88 (bKA 0x21a1a62a21a0944ab155aa8468c128955304a2662a152aa11a215) (bKA 0x58412898686b0b0b098b48eb8a25bb0cb66c17ec744745800c13af9593510cac57aacd8e5e2bb468d1542e95cab86d262e2a21a896ead95ab1d696f885506618b70c5958247e91240884d27a00855d4e035e6724232e27a4e03be202deb4566ac91a2146a2621958ac51a2af554d8582c1b49854a34428cc542a557a3461a1a62a21a0944ab1572ad468c128955304a2662a152ab51a25f)))) (jP 32 jGAA jGEQ)) Fmh))) (bKA 0x92b64fa908124804f001b00136b3b6d63e0b1cb53092471178e791c166c26bb8ae81a6fac6585e2d4615946eb1f4c8e0f81c3c9f12987a2fafea0ada2805ec9e9001c031f9eef495621dc581b2fac568137eef099a2c3a1daeec4586bc2020309603212460265a35b3003a2b01155d907398b209b8d26dc440c56469bfdcb322a1311f5d15a4c9877192cba27a4f5c60265a35b3003a2b01155d907398b20e84cc6dc23c0e21491a6ff70f719cc8107d15a4c9877192cba28a4e1243ea750e219)) (bKA 0x78b64fa4a82a521c9588556817f0f04ac68e2820f84034060a0a8d27d97c083e56a1f043913a22b0f24b4435d0a6a753920b)))) (jP 46 (jP 32 (jP 65 (jP 79 (jP 62 jGdv (jP 60 jGGR jGJs)) (jP 62 jGJ (jP 67 (jP 60 jGGR (jP 78 jhL jlv)) (bKA 0x7848868c9290b69c9032866c3714cd758fe403fc09feae39ce69f2c43e04abf7db6c0b10f888870910e402fc65938e82214a5464be6b3d10f52516ba0b60389833bc255fb814f919af06197f10c77f2b6c0077c09b925c8e01d9ab556b2f4ce598b0d0fa1c642d8ca72429ae1aeb351e31c0a3fe89d658c0f9681236938c4404813c9104671ded39acf45853d0fac3e5029fe4c3a7822f141976b2d35aac9495858584e34969b0cd4562c33515730cd4556ce34969b0ca5671a4b45643192520f4ce569a0b3d0fa1c54ec846495b3f3d3399cb860800813fc4e62cba0b8714d049bab5f5d5256a864df9adbe68fd976cc6cd34265853722a77334a98b30359c696020f17d8f66acc596b290e2e48d592b213aa5f)))) (jP 79 (bKA 0x15c925f231e0f2ad3754cb30f0795b28d1746e2e518b4db5e094805310206be9f09db97160050f00360c0d604a3d8361eb785de56e93f4bb0d7822f1019fb28c24b3064f1250d0d0cda5b4b696d2645b2bc494919d092615b28d129231) (jP 62 jGJ (jP 67 (jP 78 jhL jlv) (jP 67 (bKA 0x2d3c4e5b3d461756fade5a4e31001d7a5b6849c14d30479be929a1b1f7c66ab00e91e0298c8140ca20141b2fc66fc095e55343c2ace45679334e01e6fd252e00d67c85343e81062cb8f40390d67a0d) (jP 91 (bKA 0x8c929c6927c88026b99e5bf9c8b1da03044b5600613f5542c259d02ae42ab00d37dcacb263f05db987d441648a4c11d466b60860f22b03a3334e1c521e144a814f20b) (jP 25 (bKA 0x9078b48c741d2f45d6d1cab9198b2b472ae45c28d1b28c7a2eb0ce35c4cc4338d712345c2b812d221) (jP 60 jGJ0 (jP 67 (jP 71 (wCE 0x38c181479b52b0a54980f44291af252397466e3d949c1315a8ee996a28e0ffc4d7974194019f) (jP 72 (wCE 0x38c181479b52b0a54980f44291af252397466dfd94a41315a8ee996a28e0ffc4d7974194019f) (jP 78 (bKA 0x5a463d1758e741d370fcef6624a51dcd14859533b5762ea5d2ba10e23b5ceb99988e7a6fae8f06e1f9deca3b9a290b2a676b24ec5d6ba974ae85ceb991a2c0802057f371bc415421b427305c0deec26393351fee2e0ca47b0e69066e9a928c2c190e128d139ba28b6e35) (bKA 0xb87e8e77ae6642d1ea30bab7d747831d4cd7651dcc93d98c0e330f6468bc5a66bb1d616161611924f45d5ea8717a214631e8bac93d50e2f45d1e6bc974372f25e2b5966a39)))) (jP 72 (wNg 0x37186c0a3f063179b86160a4e43bdbb374a8e3a4df9b9fab90e1e2e141a3e706a50b86cfc531ec6e019f) jGd3)))))))))) (bKA 0x279f20969e10231f0be16024350231e1f0be5787c2f94821b509e97d4182a823fd2564678af930807dc05640b348274d87e2fd92fa52b80ffa73008786b388acf45571de23101f0b0140864886b67c2c154ebe17c2c04ea9217c783cb055c9256a31babdd7429aa1b9d126abfd426142a502f3a0c96e756b924c13a3717278252b4db402d94612598781cad946894962a49)) (bKA 0x7c9eb04bb465dfcc941e0e6090758a06ff85780bc041e2b20d91158264c20411406c108e9b0fef5b99283d4cbc197c829d179cf78413055c9256a31babdd7429b187e5ee9f182ae214152d02180101a10024a623f8806261131705823a4835bf33c0e94a84e083045f10d87746e2f080e44a630928e5722531849662c8ca4a7890d01a56d26464a7890d01a59233a124c29491a2b5653c22661b2c63751a2e4db4a4cc11413846ebb946abeaa84f171a9ea400ef8030a488520382162a47))) (jP 46 (jP 79 (bKA 0xf8e1055c925e134bf148784d3181d4a0bc26941a7160ab924b83a3ed7d2e8fb5f4a44c77017815f7ebed76023c764845b4ad389fb3c0744cb93a3643adb45de6c3f9af548fc0573f5e073cac07dc8f35e08b80e49c98ca03821781ea95bc2f1413960c379befc2b8677f80047f095d741a23) (jP 36 (jP 56 (bKA 0xf9192520f080816c9f584b01b64fb04fd594a750fa1c6d93ea7924217) (jP 65 (bKA 0x203e463c4820435b421612fe58087d0eaf10c816d08584b017f324504e49217c868c78b690a081b0cf447802f01bf1d3e03fce3285e521c15e86793a8035f8e502802f393e51d3e1a2854c790f0b377f22bd0711cf2e15ef221dc3c20389f045e373cf01016420cc94a40182a1c5fe87d6521d6da428206bc433d41d8080b210665200c157fb24504e4bc3f3a411a081b0cf50260202ca401ac47059f280371d2311e9397b91a6902be7cc6e23db75db1b4ed34e725ced33fb8a8a5df417b5d47f4500446e4d4a0cc18faa078f710938b9b3b040f01eb4171f4078187f918a90e35181116103fe28c86ecb34663805587784111fd695fa2844f414ff99ec880ff2c3047f9de057cd086f844f01664171a8077fa5b53cdcff900032c808bbee053cbf92425b) (bKA 0xf880f518f0e48d4ee009c06fcc2fea1cc13969f07d61a6ccd100391d3fe49180273122630bca6ff2250cddff4c68a18e9b1cdea3ebea5005e5e08bc684fc74016037e467cbacc701018ce99744181947239716181c8697c8984ddffcaa170e74004d40797304882a5d030077c5d7de0ead5b4320421206240d7f51d52db60c65332109d82300da8095b424210a3a5a97db30dbbdd41c413fd3da099dea2a71c3d4a421075f0187517198077f270f5e5a545001510300c0c684005c087841a6250016094847cd27d2f4410b5256933008825c93a01c4b3a2a80f0cf16c8108580c1a2f7929405402cb305fc52000c8080846000341805c69be259242192a4bd25208023c86e80722cd8a203be57f36c9a0b3f2294e36864d936406dda6200f3b6965d049b5dd30f872c937699f62980cdb3d9132067bba6557864d06c9719b76103e32bdf18f0fd5c0a7924223))) (jP 32 (jP 56 (jP 91 (jP 73 (bKA 0x8c0e2f104a261a19f2194acc2911a248546a8539211) (jP 70 (jP 60 Xg1 (jP 65 (jP 67 (bKA 0x7c9092b0b0b05830a614c295332561616160b06d15285184b09612a9924219) (bKA 0x8692b0b0b07c90b0b090873691cbc61a16af58e5e30d65651061ec2d5eb44ba570da4843986a146c2c2d23978c32b15eb1cbc576d12e95c3690d4289217c9086862b161a16ac5242f9210d0c55cc342d572485f2421a18aad8685aab490a9953a51)) jGAI)) jGJw)) Fmh) (jP 67 jGES (jP 65 (jP 91 (bKA 0x928c61af10cf93925616151136c2c2c23a9a2ac5159ab96d29a2ac510a2af6a226ab5a889aa86414cdc2995930d4112567d29324c0a0c39919b950910c8d2938c1a4f8a1b0601702bf5352002212e27a48077c467fe2292153aa061a3038bc432959c7c522486229c951a3b) (jP 60 (jP 70 Xg1 jG5) (jP 72 (jP 70 (jP 67 jGEO (jP 78 (bKA 0x7c7a812fce90461acaca20da4c504498ca3461eca46180a089317630002cf3f3108974b22979441d370681499a7fe850f0f8d47835cc9cb25d51a0bbc4381e22c592421b) (jP 62 jGJ (jP 92 jGy (jP 83 (bKA 0xa27e86b2b2882e9046924ed45a3d409a09330924650c3d8faf5025d208c05249da0933177048020a7f115ef3d161947e34d0520dbd2bb71692a96a87836e3e542d33ee42c8b75563d1528d97dc5de6fec3158679afb34a71d06359c74b0207c07294607d01e824ad43a4117a81301092471240304ffc4b756b3c7348685017fe471db291e9e190aeb49c5a47dfa3d4ae5b4d296c7432b86209f385cc9a7ac840b59e3296c207c6b7be40c7d8db0d236d1f9d208d45a489a090af5026029080b3e90d2314718a61228842b7b687395479cb4d27846a4088230ccc63d26e53750038e2b9284077c5183e059fdb16c618d70021642d24b0b2ed16728daeb08d2fcdd5b0160d4043d031aa7355e0978fa22c077c5283e40c7d8dafd40ed1e63ac718da49) (bKA 0xa2a08698b30652c348da0927eb47482351692f65cc55748236550ed1e6525ad24b120b3fd410c34d364301394b6cf147b29c32ebad23f1a4082b8ab96fd4c66b9a79a72824032f1fa2ca075f156178ab2b636ca994a23)))))) jGu) (jP 67 (bKA 0x118f9254138f532569a0bf5c5160167a30637b1864ca808e372553a2c0825f9564cf60223e05538238e6a3ec2010a6f618a4eea5b50a11183944bc0e8ba1edc72422a9c0ef8e11bc90c810a40a3c9f227b6a4f893db027b6f4e0eb3e24678a7b649e03d1b04f1075489a250646bbd3db1324b519557d113c04bd3db99f03d538ac525a700ef8f517e10e055e8af6ac0ac23ff259a87ceccd0c082e051a0b8282726c3e2fd447d6bde915e52bc0ffe0f8487c6188b340ef8bd13c69508b02af35b93345b04108cce48ea65c05c0cdb9405eb01d48267504726c3dbdf710b332635bc9dbc0ccf194232f1ca223a81df19e1f892ff43892153a17) (jP 78 (jP 62 jGJ (jP 80 (jP 72 (bKA 0x7e8c927a9cb650d65106d1d074cc4958585858584e1a89c2e055e1e4cf2878b3c0ceb450c4f15f0e7884011bc040c2818239a0d3fe88f3c81e5213838097e7a51432fc7dc48a03be3047f38670ce19c30e476c3d88b33438d93d4dd749b30d65106d24a4ac2c2c2c2c268d1544a461809ab05572ae19a334668cd18733461ec4599a31e2007d752df7aaf78917fd120f0269e5bd101d4d71a2ff9d07bc7aaf1a824367f545f04afc5fd1f32ccc18bf8d48f2534fd2d1fe044981acfe47a23a03dab304080e45) (bKA 0x868c7a9cb24fd6565106d1d074c6587ae83a676ce90e2f53c5f9d26cd959441b48cb0f676ce988a21)) jGGb)) (jP 62 jGJ (jP 83 (jP 72 (bKA 0x3f514f9b48691b254063038d01a0b092b08ea4b0b08e9f2be428cf99eb493e67ad2474f99f33d63038ba1b5b2b28e8eb0b0b09fa1467ecfd5f33f61ec7475858584f90a33e67caf99f2e86e6927ccf58e23059fc7e10e1abf1ce0b35e406e39d7f7b8e7966bfa58dda47d1b1bc15e5d3ed47c76c087f9d3a3c72f8fd8b200ebe2f48e45) (jP 81 (jP 67 (jP 80 Vh9 (jP 63 jGeS (jP 90 (jP 88 (bKA 0x74373651925648484f532692a217a9934961e871a4a434763249ea64d190e2ed456a29288d0d8fa21) (jP 73 (bKA 0x8c0e2e86d6923a3ac2c2c290851a434857cd21a3a11) (jP 88 (bKA 0x3a3cdb2b24242a4a88692c3da320b) (jP 71 (bKA 0x232ca4a1cbd4c9b874a53654c61ec69a5b250e5d294d2521a3a15) (bKA 0x4647585859494397a99370e83a6ca98c3d8d34b428d93d4c9b8b24242a92886a4c3d8d34951686af9b0b08e928736570f54e6c9090aa0a21a830f634d25c53d8d34357c851b28eb87aa736484854d510d3587b1a57cd2521a1a4b))))) (bKA 0x24aa2d244c858fb181c5d0dad253da3a0d)))) jGEU) (bKA 0x5c43593f594418c927a9934927682a8c23e08012be791f2a961315b3aed84c101718910c06234890ac2b8c79a7f92d1824ec72ed04c56c0523a9b7d119c638088bd18224e08924bea054c010c1c90c0e8ff27ca10e34149276a8c27ce48027827ff59618f1cacf2edf050c1f8cc11c56a7f035fa15b96d4ffcf4e8eda3fe612c0c161405dbc3bf3d071631367971f53fc18bd80c0fd8d5b2bf3608f4e03ac14075050c1f844f812828c93a03ca19d2fd1924f5326924ed050da9a1c682924ed0d927a9e3535d0dabd4f1a9b3a6824ad058d237))) (bKA 0xb892a0a28698b3061a46da54483f5a4bd9734264aaac398ab20fd6165615118f53263a525ac94398eb0b0ada146b6af99496b250e6c9d294d6987af55963a525ac94398eb0b0b2ac30f428d956187abe5d294d5d8aae8f36accadb27437356656d0992aab0e652ca98d259)))))))) (jP 91 (bKA 0x8c927c61a48438bc28950209) (jP 62 jGJ (jP 67 (bKA 0x169ea327264ce590a0789ca6b8acb1a6429ccdd892435fec096f2b837b4b9e9078ff1c700704bef49e06cdc60abc090780e990460a2d06cbf81fafc0f085de85fbd2bff817df5177e43c0fa034cb2e3480e17) (jP 78 (bKA 0x8c86ae3115e21ab8c4550209) (jP 72 (bKA 0x4607d7886a6b8a27a812fd950605e0a017017fd4b0608fec588e080965998337cb7d03fac4361e3ce687603adbd5a5fd7af00eeb6a4895770b0e15f0cc58350aff34df3d540f0773ae113e041ca2e4380f65255d651068262c7595b2b63654d7504c5928eb2364654d8d91b1a6c4d33f5c5818d3615fae2c0c69a2afae568e904681dabac758016fe2ac838282301b19cc570dc3c259d660d9a77c9ab55047808820699ccceaa0cb8cf4b0075f00e451a1500784af2680b7f1a437cedb3d82fbb8eb00ca3d03ff976deca5867b92fdc3ddc0c632d4bf8fdc13d0df0fe9e163adc10fcd3c2e6561ce7006af05f77199aa103e3ccaf40ed5d63ac712da9e6e7fc8000479045df50243) (bKA 0x1e21a9ae28aba41e1c3b3c69470fd20799b89766895203699f8935e8587124021be23f498e7a7e80bd02f861955840fc059d8505801c2cd8d91b1a6c4dc533f581b0afd6068abec85a475057195b1b53516f63ec6493a0e97a9931d6e57c8717a9e31d616e5d0dccc5b91a2be5d294c25b5b4b411d5c656c6d4ad5a1b3ae94a6ba10cad6da9b4ab5686cec71ae0b2f49b89af52717bc02070c592980ceb898c0271e1c52f701f805320e211694d47ce7ceae8c59c81e97702ec0bdf2263a2e8ff516663ec6970259))))))))) (bKA 0x8c82707c5a7840b92c0486a05c95c1bda5cf483c7f8e3803825f7a4f0366e3055e0483c074c82305168365fc0fda177a17ef4affe05f7d45df87c0f11e07d01a65971a407242f92520f0816c9f582b014ea1f438921787c9040b6b8ac158087d2421d5e209c102dae4b056036c9f544c3205b485c5b8ac1580be48205c1602817058092150243)))) (bKA 0x3e4f3c245cd7e70200000000ca75f808ccebb06025d5a83c5093c28711809d0186210d424d098c182294d87e0fc1b095da8560fe915d010459e19007b64fb5e80023208832c9b551c9a6db10d36d5fb5e0c32a70c5bc0759001a6db1c6ee311342f3126ad0fb5e00466353f148feb36286083e69b6d2a47fc31bb8c9ed7ba049cb2c4380ecb56886c948245cd8c741d330fc175968ed987435a9d4689103d053737bfe480a6a03682e9b9e9784d2fc67890d72497d229))))))
  ⟨⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨d0,⟨a4,W⟩⟩⟩,⟨⟨d9,⟨a0,j⟩⟩,⟨d1,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,⟨Q,w⟩⟩,⟨e2,⟨f3,b9⟩⟩⟩,⟨⟨b0,⟨b1,b3⟩⟩,⟨a1,⟨n,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨rowX63,⟨c5,p⟩⟩,⟨s3,⟨L,d6⟩⟩⟩,⟨⟨a3,⟨b8,I⟩⟩,⟨a5,⟨c,b4⟩⟩⟩⟩,⟨⟨⟨A,⟨c7,b7⟩⟩,⟨b2,⟨B,J⟩⟩⟩,⟨⟨a8,⟨c8,r⟩⟩,⟨⟨n3,C⟩,⟨q,K⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨F,⟨s4,d7⟩⟩,⟨d2,⟨h1,e0⟩⟩⟩,⟨⟨c9,⟨f4,j8⟩⟩,⟨n9,⟨q9,f6⟩⟩⟩⟩,⟨⟨⟨r8,⟨g8,k0⟩⟩,⟨j2,⟨j6,n6⟩⟩⟩,⟨⟨ubc,⟨ubT,ubU⟩⟩,⟨⟨ubW,ucX⟩,⟨ubk,ubg⟩⟩⟩⟩⟩,⟨⟨⟨⟨uhH,⟨ucI,ucA⟩⟩,⟨udO,⟨ubZ,ub0⟩⟩⟩,⟨⟨udU,⟨ufF,uzC⟩⟩,⟨uj7,⟨uv3,u2h⟩⟩⟩⟩,⟨⟨⟨pluseq67b19,⟨plusextra7213,pluslocal67⟩⟩,⟨uce,⟨ubb,pluspolar62⟩⟩⟩,⟨⟨plusred,⟨plususe65nr,plususe68NrFlat⟩⟩,⟨⟨plususe70NrFourthFlat,plususe70NrRoot⟩,⟨plususe71NrEighthFlat,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem jTb (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (red72:g₁=0\/zd=0) (sec72:(g₁-zd)%2=0 /\ g₁%2=0)
 (rootLoc:(R-T)%16=0)
 (common67:zqR d g g₁ P)
 (strong67:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1):
 0<=70*k-13*l-76*s+19*a+38*d-11*o-19*(a%2)+242*i-31*b+4*yy+12*P+2*v:=by
 have use70NrRoot:=u2m r pr (R-T) (by clear*-rootLoc;omega) common67 strong67
 have use70NrFourthFlat:=u5I r pr (by clear*-rootLoc;omega) common67 strong67
 have use68NrFlat:=u5H r pr (by clear*-rootLoc;omega) common67 strong67
 have use71NrEighthFlat:=u5J r pr (by clear*-rootLoc;omega) common67 strong67
 have use65nr:=zPe r pr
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
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 refine uDwh (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r13;omega
 ·clear*-r13;omega
 ·clear*-r28;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r17;omega
 ·clear*-yr0;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-r46 r7 r8;omega
 ·clear*-r38;omega
 ·clear*-r39;omega
 ·clear*-r24;omega
 ·clear*-r23 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33;omega
 ·clear*-r0 r11 r3 r40 r9;omega
 ·clear*-r18 r25;omega
 ·clear*-r18 r19 r41 r8;omega
 ·clear*-r18 r19 r42;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tw;omega
 ·clear*-ext₀;omega
 ·clear*-nc;omega
 ·clear*-nonzero;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ext₀;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nc;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r32;omega
 ·clear*-na nb r45;omega
 ·clear*-eu ex na nb;omega
 ·clear*-eu ex na nb;omega
 ·clear*-nb r32;omega
 ·clear*-ex;omega
 ·clear*-r32;omega
 ·clear*-r26 r32 r0 r11;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r29 r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear*-;omega
 ·clear*-common67;omega
 ·clear*-rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * -;omega
 ·clear*-sec72;omega
 ·clear*-r32;omega
 ·clear * -;omega
 ·clear*-sec72;omega
 ·clear * -;omega
 ·clear*-r45;omega
 ·clear*-sec72;omega
 ·clear*-strong67 r7 r18 r15 r13 r0;by_contra! bad;have b67:=strong67 (by omega) (by omega) (by omega) d (by omega) (by omega);omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r20 r8;omega
 ·clear*-red;omega
 ·linarith only[use65nr]
 ·linarith only[use68NrFlat]
 ·linarith only[use70NrFourthFlat]
 ·linarith only[use70NrRoot]
 ·linarith only[use71NrEighthFlat]
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
section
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
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (b5:0<= a)
 (I:0<= a-z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:wc9 o g m)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (q:0<= -l+2*s-o)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (h:bZh l a o R g yr)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (b6:wej d)
 (q9:wqE k a)
 (n:0<= -4+yy-g+rA)
 (ub3:0<= 1-i)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYH k l s a d o z i b yy R H v g e m xr yr rA)
   jFAv
  (jP 23 (jD 1606544 0x37c04c09c182e982ed1c182f2e013463c1f560c163684c3e540e7abd49c0bf) (jP 16 (jD 1745809 0x229251cd28e600c03b40dc001814732d58356711bc3cc3d1196749e63d1ceabdab8087) (jP 13 (jD 1749650 0x53f53dfd3df819448f21f44f7eb214598c1f50d0b7b06f4fdfeb7b1e8fad803790d321e037) (jP 24 (jD 1471123 0xc7d18f463820e5318ebf504c2fc2172958cc4499fc4b1e7c44434f00dff4fc037) (jD 2016147 0xe47011716bcf4d79e06942a5c43841af3cc749243225517d68d267823a71f463cfcb0c2ded88e9d474806f)))))
  ⟨⟨⟨⟨j,⟨x,B⟩⟩,⟨⟨b5,I⟩,⟨b0,e4⟩⟩⟩,⟨⟨d5,⟨p,a2⟩⟩,⟨⟨E,q⟩,⟨e5,W⟩⟩⟩⟩,⟨⟨⟨c0,⟨h,d4⟩⟩,⟨⟨J,g7⟩,⟨g0,G⟩⟩⟩,⟨⟨⟨a6,S⟩,⟨b6,q9⟩⟩,⟨⟨n,ub3⟩,⟨udJ,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
private def wdv:=tree85 jP (fun i=>[jGXJ,jG0A,jG0B,jG0C,jG0D,jG0E].getD i jGXJ) (rL8 [(wZ1),(wLu),(wHH),(wPc),(wEX),(wMT),(wE),(wA),(wR1),(wRl),(wE8),(wE5),(wQ1),(waQ),(wJg),(wOK),(wB1),(wLt),(wAW),(wCu),(wFi),((fun t=>jD (t%268435456) (t >>> 28))),(wAh),(wA9),(wJC),(wTS)] (wZ1)).get (wZ1) 6 3 5
set_option maxHeartbeats 14000000 in
private theorem uDwz {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:wc9 o g m)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:0<= 2*o+4*g-3*m)
 (Xh:bZG s yy R T g)
 (W:0<= a+d-o+R+g)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (g8:0<= 2-rF)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:0<= k-2*z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (j6:zTV R T zz)
 (x9:qmt R T)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF)
   jFAw
  (wdv 0x172820988252eac9e02fcb9dbefc92f1240482b8dbe779b7e1271df9de3abeb95b010ef3817e1ee7d2ac684e5f0380877b5c7e29138279100817cdc4e231d8cf9daeb478cc043af810e1e63d44f56fb13812cb8046f4af3b86e15cdbeef2dba0cf7eef1d5ef85bc0376fbec0870127293122be312a619911af5030c1c0d0a88b63fe25084390d59d8f18501a8aa049ad994c08787b7e20c8852790149d38d0090d3814056130ec196763f2090920122ee01b5bee0031ad88e1e03f8b76808b5b3b710dc06e660789eddb0c4dff3afdbea23d9c0869ce047b7c04380d49c98ad5ff62be470aaf88318f1bf0bf26f0dbe02c18c6d43bf9dafe623cdfe6de021e1ed390c40461a161a3504e0302f8583701382c773e9c12a27805d3f0a21b0ab26f0b012b02f04004904970d61aa012e48c091cef59d4f95e561cadfc4ef80852f1a957124fe0286d00fe4fc9d32a07453fb9e438070c5250ecb18e6135cecf3aa4fc35b045c458f3845701c85848d21ec0b1cae3f0af019e1d84db0b40ab9dafd3c91493f00ee1c33d94c508b7b894085549049173e2879df04f076638c763eb864f04de1c3f90c42a174291751301b8582b05c0b1dafd3ba7804eef310448c2dc095ce3808f1b21500f246738e61a11e2d00d031a08ce01f903996f3a5cedef0fcab023e2537c21a60c8ac86ef25010dc43c3928d241491628055d823464f1146c59ae74bff659dfa494325021f1359d0545c42a63a090810844337c2d3a5f8d0d565602fe12afa816b2d82d11018b46c162d01dddcc5c4e979bad0a9cd680bf864af10b5605cb2fa0be219d3017e0806b05012bce97e02c06fb402d4f3f00e7b11e43953b98ea9016055030725c8d859f9d2f24eb33c4f3826f0e91d04cb162162170063f84cc4e858c16030dd0448460022e57b8b052e2c50c043020291b2a6c10410c74fc98e5898087a9021e1e17ae2f807873a523df38103c4197384c8598a902900dfc627d4a7c15816fc258e9f9078cb2bf73331bf810f14c9e53701ab7ef0bce46088c1450e070375862430e354c1b1d3f32e2d9481830d306ca1c08788c3e92c2892b1708acb4ef6395960dec2ff4019432b2c7590ab280c5d81371b9eb036203623a5f36dc2d88d1a28565c054174942fec7e2a2579e2740dd78018c513c8409d809f85ff129e74bcd3bb4f04de1d879799d02282f40a41c58074c0e83880e8023f0981d2fa67de480640e4d)
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨B,⟨b5,I⟩⟩⟩,⟨⟨d0,⟨b0,d5⟩⟩,⟨⟨p,a2⟩,⟨t,q⟩⟩⟩⟩,⟨⟨⟨L,⟨e5,A⟩⟩,⟨Xh,⟨W,c0⟩⟩⟩,⟨⟨c2,⟨h,F⟩⟩,⟨⟨c4,d4⟩,⟨J,g7⟩⟩⟩⟩⟩,⟨⟨⟨⟨g0,⟨G,a6⟩⟩,⟨S,⟨V,a3⟩⟩⟩,⟨⟨g8,⟨d2,b6⟩⟩,⟨⟨r5,h6⟩,⟨q9,c3⟩⟩⟩⟩,⟨⟨⟨n,⟨P,j5⟩⟩,⟨⟨j6,x9⟩,⟨ucr,ud9⟩⟩⟩,⟨⟨ubW,⟨ub3,ubn⟩⟩,⟨⟨plush1,plush2⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKB:=tree85 jP (fun i=>[jG0F,jGCs,jG0G].getD i jG0F) (rL8 [((fun t=>jD (t%268435456) (t >>> 28))),(wJg),(wB6),(wCu),(wUQ),(wRs),(wAW),(wNb),(wC7),(wFG),(wAk),(wAI),(wVC),(wPG),(wOE),(wKy),(wAE),(wAl),(wBS),(wLM),(wA9),(wTZ),(wAB),(wAZ),(wAA),(wGZ),(wBW),(wU2),(wL5)] ((fun t=>jD (t%268435456) (t >>> 28)))).get ((fun t=>jD (t%268435456) (t >>> 28))) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDw9 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:xAM a o i R g m)
 (Xh:bZG s yy R T g)
 (W:0<= a+d-o+R+g)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:0<= k-2*z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (k7:wp2 d)
 (v1:qBk R)
 (j6:zTV R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr zz rA rE)
   jFAx
  (bKB 0x27264d21a689542b08c004020602e9a060ec3a0616e0c002e86ee807810e8628c8980881d29d7fa5e2406ef19dd9898bf7897601bb02c3a8324184bc04a0384bc361c14bbc2190071fc760ca569c1c6c0c63c2b7b9ccfab712c187097965e952efe861e7b03300c055029caba104aa4ba4542e2e2801221196af788b672fb8603d5bc08f5de92013e23efdc9c03700e80b4e8b4d0b4c39c12d206a1a0b007095793d829ec3e4c2fc743e454708e267cc82e6256bd4b5e270780d76796f96933da7c4486c7f0470bf3a9cce384bf8700afb683813e1ee79f04df80f8095d7dc631e855e3c6019f0bf050381f841c17e349f3a5f7e0bb02909dc22e8a7f989b8e5805c0766d73d2722906a045c4a81a461281531ccfb20e4000c0561cea1ae13b457a622dfd80200c742183c398c3306001ec68d00c0f0c5048e1829cef84bf04f00e493cc8d98876f7a26011f92bb11104ae20e0d919a27111089dc7e9899765b60b2c3e189d33a3e52e488d44f625604fc50afa172a611991ad5030c1c0d0a88b63fe25204390d59d4f18d01a8aa0499d994c09f87b4f725a04c8224004e8e2d399e79aa40599a027e12cf984c045b73230373ef1910330a90f038401522221c0f73a7f60374238cf98792ef0095b021c20050c521501dc6861873148f743c399f595c38ac0b34a9990e61f47e4c8a36ae4a9a05e00b045b543b6482dce7615f0b211238c978a70d1f0171cdf8308b8c9cb1601809eaafcdf6027e27c39d6b65a0529c30e81878d01834b04928230854a7044a3c0e0ff1c18981899ccff9b07132694e09f01cb4a81da00b4b0a8c00f423148e083012d7d259896b812c3011a35f16ece2523c44b5829171411ee823d0f7f8e047113ee733c3e5248e1804a91f01fe491c09f80e4a4b0e00f82f62c588f820fceb8e7e2ab84a627187ae88d839e0d382a61c3b97fcac5530cec30895fcda798040184c4c07ff2071dfc34f09fc5270a2c24b08bd16b0dfc5a3397f0d8516045842605380a927f99bf3121fc5c0057504ea13f148830c1442f0074c9b0a3c27d128ce77e0a0358008071153f46ecc45777c083bc5e5c83129c4c9260f85a10d705c0124e6fcc04c01b00e829aaceb2b1a813f111bc780301cfac5b89f28eacdaf8e71a651b9cbe1ce38370361a004bbf6a6027c3d677800ce71cfac7a7c4241c20ada252184016d1a961b4053021139ff8443b8153cbdc4267a9f312d7c6e00e05bd9d82dd9c85545da3c10580eb0c18c4ad39ce8f5982b4b380de2bd43027c0480e4c4b0760fa9e1989e0882e0587e008e61ef078e6fcc1f111231bd30c15c4302f735726c46af242c485a2170020d5e28cd0438fc7d8ecfb61734a17642e04fc434f4308484cbc44c09fccbd400e62332f7cb265890c25966621670b87efb8e54ddbfcc1655c10f965826f01684141641e46815905ca69a6c4260dca01a6c5a5004e1b943390117051612f409b18d1634dfc29b1ccff2cf7b9c0c57314d1f2645117cf28739438b9962f629604038049c5780bc1a3051fc04c026399f2df093292265ef3118fce00206a8001ea46a1b411211e012603cc18f8440040d9052b3b7fe02ffe049cc4037d12067810b391be243088df1864db5811bf568413939ccf9dbd86c098ef038fcc06256384407800a7333b389106702d06130d0940a23b3f2c2d5071300e058e0cc1c7c01ce6bc5908d7c7f035f014e724153c5e39cbfaaec2e6727cc342fa89ab09f1a023db80033b0dcb6c1c173afdb7009f8484f41310840461a2619f504e0302f8586701382c76be9c129a7985c3ec2198873ece9847021e0a00450cc4780002e3b1f1024fa13e6190b9d025ff25833094c01fe87910e5d48cbc098a2a9aceebfd8313dcf071582778092a0888a0e4210a89d0a44d44c06e1616c1702c763f4ec9e613878b40b1d44f44501c680a38263640f002322c69d6ffb49b013f8093a470720e57)
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨B,b5⟩,⟨I,d0⟩⟩⟩,⟨⟨b0,⟨e4,d5⟩⟩,⟨⟨C,g5⟩,⟨p,a2⟩⟩⟩⟩,⟨⟨⟨t,⟨q,L⟩⟩,⟨⟨e5,A⟩,⟨Xh,W⟩⟩⟩,⟨⟨⟨c0,c2⟩,⟨h,F⟩⟩,⟨⟨c4,d4⟩,⟨J,g7⟩⟩⟩⟩⟩,⟨⟨⟨⟨g0,⟨G,a6⟩⟩,⟨⟨S,V⟩,⟨a3,d2⟩⟩⟩,⟨⟨b6,⟨r5,h6⟩⟩,⟨⟨q9,c3⟩,⟨n,P⟩⟩⟩⟩,⟨⟨⟨j5,⟨k7,v1⟩⟩,⟨⟨j6,x9⟩,⟨y1,ubc⟩⟩⟩,⟨⟨⟨ucr,ud9⟩,⟨ubW,ub3⟩⟩,⟨⟨ubn,plush1⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxA {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:wpu o g m a i R)
 (Xh:bZG s yy R T g)
 (W:0<= a+d-o+R+g)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (g8:0<= 2-rF)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:0<= k-2*z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (k7:wp2 d)
 (v1:qBk R)
 (j6:zTV R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 rcases A with A|A
 ·exact uDwz d3 j x B b5 I d0 b0 d5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 j6 x9 ucr ud9 ubW ub3 ubn plush1 plush2 udJ bad62
 ·exact uDw9 d3 j x B b5 I d0 b0 e4 d5 C g5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 b6 r5 h6 q9 c3 n P j5 k7 v1 j6 x9 y1 ubc ucr ud9 ubW ub3 ubn plush1 udJ bad62
set_option maxHeartbeats 14000000 in
private theorem uDxB {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:wpu o g m a i R)
 (Xh:bZG s yy R T g)
 (W:0<= a+d-o+R+g)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (g8:0<= 2-rF)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:zDB k z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (k7:wp2 d)
 (v1:qBk R)
 (j6:zTV R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain h6|h6:=h6
 ·obtain b6|b6:=b6
  ·linarith only[C,I,a2,b6,e4,h6,p,ub3]
  ·linarith only[B,C,G,I,V,b0,b6,bad62,e5,g0,g7,h6,n,ub3,t]
 ·exact uDxA d3 j x B b5 I d0 b0 e4 d5 C g5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 k7 v1 j6 x9 y1 ubc ucr ud9 ubW ub3 ubn plush1 plush2 udJ bad62
private def bKC:=tree85 jP (fun i=>[jGXK,jGNJ,jG0H,jG0I,jG0J,jG0K,jG0C].getD i jGXK) (rL8 [((fun t=>jD (t%268435456) (t >>> 28))),(wAo),(wHi),(wI7),(wCF),(wAW),(wEl),(wEK),(wBM),(wHH),(wEX),(wHD),(wJD),(wPq),(wLt),(wRl),(wJw),(wHu),(wJ4),(wU),(wEC),(wE5),(wQr),(wF2),(wZk),(wLu),(wFk),(wBB),(wBb),(wCu),(wPv),(wBf),(wA9),(wBK),(wVC),(wAH),(wFE)] ((fun t=>jD (t%268435456) (t >>> 28)))).get ((fun t=>jD (t%268435456) (t >>> 28))) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDxC {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:wc9 o g m)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:0<= 2*o+4*g-3*m)
 (Xh:bZG s yy R T g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (g8:0<= 2-rF)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:0<= k-2*z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (k7:wp2 d)
 (v1:qBk R)
 (j6:zTV R T zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (l0:qiH yy g xr rA rE)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF)
   jFAy
  (jP 44 (bKC 0x8533244956a8569e043ca705310a081464e6938e78a1cdca06b0ec898ceafa4cafe442393821f0fd8f193c96f9bb00be8e00ff5c85d85c23c5ac81c01c30c5cf9873df1e3e5bc74fe188922394b8a3f043c4f5f988087306ab21d3060d950061bcdb8f467ce49add3204757bc2ca874c1331bc087884b7215b1d04840842219be169cefc892ab03021f0955f41020bc22e2d66b4ba0cdc24c32570eb10d0220a011701b78631c24ee33bf00d01a3c0d40263a3fd63135cdbe029a9fb843c0eea127819bce63e312714002000bae0da061784d1c677e0ce051f9d3f917845fc83c124fababc05453b6b2398e037d932bf88731c593103e24d444789cc77cc4008900518be0d31cf735c0660118ecf605ea4a00a73aae04380e59ca8cc070a0413805785734cf3ae019e5fc19c32c25805808c08407fc8784b83379cef9ee41c4fbef5a023a7e80582d36c3b40b021006234330b101dcee617139dfd93425e22d40360795020600217041a090041728c09014e87c2b48082545300a52f1891c8646fc05fcb65506ce98ce0c894fc15e1949c76be413ce406045c3847c3c18788312d01878e91d6173036b94dd85c984f1cef90f6780da03df88b7807c87c0287a2c5615171c8117211c2901c0a34e77d0ef64c50b00bcff4b7c04c063993e238171c047b80b814d093386702c392712e795039d9e64fd7e045c0620e404903c6c493f80a1b404f93f274ca81d14fee790e01c314943b2c63984d73b3cea93f0d6c117114ee8100918017065a230c033a2f69179b2d043fc4b5007f0a1a32c10fd3c983de257de254e2f1f3adf5cac07243fc3a2e047b9360438ca6f21899a170920696829805f014c0f310ac24f00fceffe4091c44f00d4cef00181ace6a1470f593ac23433a01a8046e06c315704c4c14c773ed438670354064e02297e260aca40805f00f0e76a47be702078832e70990b315205201bf8c4fa94f82b02df84b1cff20f19697e466021e6fe043c562be2e11596ddec72b2c1bd85fe8032865658eb21565018bb026e373d606c406c473be6db85b12a3450acb80a84f2c5bc1c1b780978beb6e3e197454a4a9466905b42b71e03984ab32b9e30183fbf152c09e79daf6e3e54b021e03967262d81e54c4082a50b4bae7743cc8f3048c34ce2ab01e443a00e808307c7850c353e1b3e1a71d2f9680aa121f087a1e6b896475f12b96b2e847f08b185dc2f43fc07e00a1c371e106094f8d1fcea7f48174240f188b93da053f01387e230011e99d07042087660b310ba809810a426410a0f7059e9d8f9231d23b38c5d60218dd1a0b3a1670860820c60de1221cc04c01ae01c0adc25f8cfb0b56757eb971a083c04217bd2849420000206a54181875be029bc80402771870135b74373ef12919001002701714f19f01b02f3adf6e1ce8a70bf00ec3e9298e01601fe1c94158fc97821805fa50a5274f24cef64645c92b9daea5e10809780b41c808e07a081024f9227f5b16e862dc7e90ec0f11ed6146042e0504700abe19f86755821ab02fd608c81831d4fac0e63c9c6f6bc160780c017c3199b0a62eca486400809c0bf0280c05704c05c76bed269a09f00d41e1b40b003fe8a288a038d014704c3c81e0046458d3b1ff6936025f012748e0ec0e4f) (bKC 0x849c5087112e017d19143421c41188b61613c5c24f173cc338a0cc3a72dc753cf00aec1821e24c9f250988104ab8b84d0891104a1c988a0644300602a0f3850c6de0430778763a5f90220da833dc3e8ffc043abe8e2abe4198f37e2fd378dbe0586336a3bf9dafcc8f006ffedbc04387d17891938ace32fb8d0184b3161947d03a0561e78a1c5be7df1dc74bf30afd5f159c52e087c4487aec333235ea0618381a15116c7fc4a108721ab3ade31a0351540935b329810f0f60e38027bf89056b4f83e22987ac36191874ced7fc1901022751f994e01bbfe2e001307658365d3d961018176586d94222e0117018184485c11fbc6f4c14fae753e56c88d815fa78c5f40567b90c40461a261a3504e0302f8583701382c773e9c12a27805cefc31988714c5d9531b6057c1e00b22b82602e3b5f34849e427c13f00d9ce1278087a65096f725042805792124b9f287bbe13c3b338c763d7193c13701273901040f11710ad8e8242042110cdf0b4e77e547559580bf84aaf14059e5a82d088061686c0b0b403b9dcc2e273be6e9a129cab570d1bf9893305652040b8be01e1ced48f7ce040f1065ce1321662a40a4037f189f529f05605bf09639fe41e32d2fdcccc6fe043c532bb700d3dfba179a4608460914380e037583110c386a981b1cff9970b64903030698332878090d749627f010f7e2a2579e2740dd78018c513c8409d809f85ff129e73bcd3db4f04de1f33da2b))
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨B,b5⟩,⟨I,d0⟩⟩⟩,⟨⟨b0,⟨d5,p⟩⟩,⟨⟨a2,t⟩,⟨q,L⟩⟩⟩⟩,⟨⟨⟨e5,⟨A,Xh⟩⟩,⟨⟨W,c0⟩,⟨c2,h⟩⟩⟩,⟨⟨F,⟨c4,d4⟩⟩,⟨⟨J,g7⟩,⟨g0,G⟩⟩⟩⟩⟩,⟨⟨⟨⟨a6,⟨S,V⟩⟩,⟨⟨a3,g8⟩,⟨d2,b6⟩⟩⟩,⟨⟨r5,⟨h6,q9⟩⟩,⟨⟨c3,n⟩,⟨P,j5⟩⟩⟩⟩,⟨⟨⟨k7,⟨v1,j6⟩⟩,⟨⟨u8,x9⟩,⟨l0,ucr⟩⟩⟩,⟨⟨⟨ud9,ubW⟩,⟨ub3,ubn⟩⟩,⟨⟨plush1,plush2⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxD {k l s a d o z i b yy R H T v g e m rA:ℤ}
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (C:0<= k+2*i-m)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:xAM a o i R g m)
 (Xh:bZG s yy R T g)
 (W:qrb a d o i R g e m)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (V:0<= yy+v-g+rA)
 (h6:0<= k-2*z)
 (q9:0<= -k-2*a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYI k l s a d o z i b yy R H T v g e m rA)
   jFAz
  (jP 25 (jD 1208974 0x5a16002f44b6344c0007cd051c4cb21e011958d3cdfda067) (jP 23 (jP 26 (jD 1606418 0xef013f482ac724461223e3ca43975ca013cad46fe6bc5656472e5ecf2fab1c999dd63c177) (wUQ 0x4b85482db0ac372cb0705cf3f6c0d7)) (jP 14 (wUf 0x844342d148352606e2c1b0b82c7a3e9d27e) (jP 14 (wFx 0x611910e7b34c47043c2802284c2f000171e8f1049f04fe) (wIc 0x2110230a143190ea138182f8b09c09c2c7abd3c27e)))))
  ⟨⟨⟨⟨⟨j,x⟩,⟨B,b5⟩⟩,⟨⟨I,d0⟩,⟨C,p⟩⟩⟩,⟨⟨⟨a2,t⟩,⟨q,L⟩⟩,⟨⟨e5,A⟩,⟨Xh,W⟩⟩⟩⟩,⟨⟨⟨⟨g7,g0⟩,⟨G,a6⟩⟩,⟨⟨V,h6⟩,⟨q9,c3⟩⟩⟩,⟨⟨⟨n,P⟩,⟨j5,ud9⟩⟩,⟨⟨ub3,ubn⟩,⟨udJ,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxE {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (I:0<= a-z)
 (b0:0<= 1-z)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:xAM a o i R g m)
 (Xh:bZG s yy R T g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (h:bZh l a o R g yr)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (b6:wej d)
 (r5:0<= -xr+rE)
 (h6:0<= k-2*z)
 (q9:0<= -4+k+2*a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (ubW:wl7 o d)
 (ubn:0<= 1-b)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr zz rA rE)
   jFA0
  (jP 34 (jP 31 (jD 1610770 0x143094c047c8c1181d6ae61d0a8c21d5b7c5bf13c5a351e0c2d371df87b6777eb575b5783ef) (jP 14 (jD 1610894 0x18e0919914e33401a868a7ec78229e193038c601050c278f3e3e8c7e) (jP 14 (wXx 0x238044042a87720f0041084386c2110814ec91e1133149020f89d93a437a3c5c9de04394cc077) (jP 27 (jD 1606933 0x15e0898283f193963493a0fc6c60830ac61a0fc641f2107c55e09abca28f0cefce4f70e11ddffd8cdd2be4d5fc) (jP 19 (wHY 0x5c0299bf108010d4379c13911b01c1818a6326c23b3c5fe8cb7727d11be) (jP 35 (wB7 0x2300504b08b1c5e24833429982a6d2c0e41308e180d0706a8387e677bf58f6af991c3e) (jP 33 (wLM 0x1324e1812e0090013638b4ee79c6aa5792e) (jP 37 (wA 0xc4884a) (jP 37 (wB0 0x8ef4e432052e80422700067131d8259dcf2190647879227e) (jP 37 (wDO 0x93aac4300c3b4211531ce383a9a0ec268ed7ce14c268671a4de7013f) (wBT 0x10c86f4e432052ea04108518e7131d8259dcf119064787b223e))))))))))) (jD 1877011 0x35d08ae02be2c6cc58d8983b7508258ddec620b1b2764783863578a9a12116a9b84a4c8bc8f321ceefcc1d844f))
  ⟨⟨⟨⟨⟨j,x⟩,⟨B,⟨I,b0⟩⟩⟩,⟨⟨d5,C⟩,⟨p,⟨a2,t⟩⟩⟩⟩,⟨⟨⟨q,L⟩,⟨e5,⟨A,Xh⟩⟩⟩,⟨⟨W,c0⟩,⟨h,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,g7⟩,⟨G,⟨a6,S⟩⟩⟩,⟨⟨V,a3⟩,⟨b6,⟨r5,h6⟩⟩⟩⟩,⟨⟨⟨q9,c3⟩,⟨n,⟨P,j5⟩⟩⟩,⟨⟨ubW,⟨ubn,plusboost63⟩⟩,⟨plush1,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKD:=tree85 jP (fun i=>[jGXC,jG0L,jGIU,jGXL,jGXM].getD i jGXC) (rL8 [((fun t=>jD (t%268435456) (t >>> 28))),(wFR),(wIW),(wD4),(wEN),(wH4),(wBH),(wEZ),(wAJ),(wEJ),(wBY),(wCE),(wBc),(wB7),(wBk),(wBZ),(wFE),(wJC),(wKS),(wPG),(wEI),(wXN),(wGp),(wKq),(wFL),(wXw),(wHe),(wR8),(wVj),(wNl),(wF6),(wLB),(wIp),(wDY),(wZ0),(wF2),(wDq),(wHg),(wFK)] ((fun t=>jD (t%268435456) (t >>> 28)))).get ((fun t=>jD (t%268435456) (t >>> 28))) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDxF {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:xAM a o i R g m)
 (Xh:0<= -s-T-g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (c4:wdC a o yy R g zz)
 (d4:0<= yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:whj yr)
 (r5:0<= -4+xr-rE)
 (h6:0<= k-2*z)
 (q9:0<= -4+k+2*a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:0<= -8-4*R)
 (j6:0<= -4-R+T+2*zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:zey a e i m o)
 (ulW:znP a e i m o)
 (ucr:bZR e g o d)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:wi8 a z)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr zz rA rE)
   jFA1
  (jP 39 (jP 42 (jD 2012436 0x37f8227c3c16ea4e4f058aa94e947e2e0b24429c4240e2b8e1a6f1c638785c324cf2a81f8c853c6310eeafea94e5a94f09df) (jD 1065622 0x2b8ce06b33897007e21f8673d0cc10a04a810e34860134adbd4c18eb64b89609f)) (jP 51 (bKD 0xc953c78f1395f34a02dc8d823e42213f17c27946122e2089172c7ced422e128c1738fe080475a011e396f027e281fdb00286f4406a9501326f54f4d6540c6c06c4acc53c5461bf14a8e3fbc397f3d0b2a1609fc4927ecd9b3e7c262cc6280b794e057b720cc0e0a90a3648d814081c48b434ca3f38bec85343e8ac453827f124ee98998c280b7d305733903301c1290a3648d80a040e31453c91f9c5fd212683e8562a604fe249be9780ef8c0dfde8bc48898619130c001379dd3f253c32389d913d5928c023ee14895e09f88c67d5ab5780ef8c0dfde8bc48898619130c001379dd3f253c32548e0f644f66463008fb915e09f88c67d1b81acec03fe0dc75c4be2f5ce9a5e0c5a7687173006e88804f25c09f00e42951040ed801437ad9501326f54f4d6540c6c06c4acc53c5461bf14a8e3f8199e193f9e85950b04fe2493dc0042d5b2404c65aa8c9ac9037721e0a66046c0a39632290377389f01e1bb9233e5b2cb609fc4c2f8c46e7202de76fe037071704bc8bc5c3a1a1780c469c68717ccb4215b813f87a576c00a1bd6ca809937aa7a6b2a0636036256629e2a30df8a5471fc0caf0cdfcf42ca85827f1249e2c008225b7d824118ec99840ee022a23805c0928a00ab02925205e1231c9fbcb85c98904fe2511c22f005856dcd4b3470e734f816c09e2d1091b911b8078125c60c470e910e743ca3c234eeee4f604fe280fe314c5931bafc8ac0d2489828264162fac0a7141022b07dc686e29b0fdcb82e4631cdf4e00f2a4e73a7811f8aa37b02cab01975758c6053b042016027591d616046e551446ab9d0f18c04153fd0e704fe218bfe7c5e700954f14783124c72fdf48353cf023f0884f1688408e654c1b443350a7090c80c49c64b1ce2fa7a401959a2704fe1c07ea0bce00053de28f0624985e757f3bc9e7811f848175e5822fa384858581889195f38bfd5d17971b023f0a41e27) (jP 48 (jP 43 (bKD 0xe16295ac427c992035d7e2270099af584ff0e5e27e45f145f49eee6be22f8a5f34fe7438247641664c7f39b029e2937e30ef2b380d7568ae78239ae79b3877c8ac0cc145700febc4a7e0463bee73214f1c8e7d45cb3dc84aaefe08f8acd7c9a3468f1e3c538bf8fa010c730e2f9c28829f0355f505a9200d8c4c0b7293c7b2290401814214992935e22bfc25b89f18efa411cde2db252a6db0b6f055c5067fcf9ce1fe4e80431ce94d01af359070241a301093022090d37e1b1591a8b4f95ece1f5fc9d007fdce0a6d136053c4b43ead5a8a240581c4a73230e1fd15f1300c260b25a2c08fc285ff6324ed4043b7a9c3b482708522ed3b044ae7848ff38fcc2380ffe69c13f0e96e2ee021c11d1c6fecaa528b8ec2214be0100a161301cc399e00a20a7c0d578e57a0014414f81aaf089cb74053e8aee80888224f838309e4dc3161b623269ad1e8a53555c6d8e77db371463e4f46fc09f8a0a72c90c82ece95fcd0c83df4d06c11c32c02de9d11c4dce4f979e989d8a39a1a37827f1113ed12b00eecb99c0570305e85e908a14094a141c659aa5c28459c9e6361930684a917b084e5813f014439614c0e8e234f32d7a582dba89c697e7a619f033850c07e22cf16717b8a6bc81c743d6c469e271e76e04fe278fc6e011f11efe545ce51ef82bf3f61fe04e1960de44e17e331f240f391f5cecc849e304e39c09fc4d4b884868814010e8b50c0001fc5b80b1848fc124c652530c8e19d3f138188609f87e8fddb9251e00c75807704b9d75804769db5149c1d1be07d0e93709232b9ba393d1b17599a30ef3813f1290e2d) (bKD 0x230d18a9b7024b57c29df01f469df1a6c1a388af02c21f7cc5f827d124bc02b0e4bc6c3049639be9d9d8b3b47c11f8b72fddbaa3be914e06b20dac1f03c5c2583e1fbc4539fb50615b35b005cee009b10c139e79a56f1b6366399922c04660f05580c494b0c407b58a977011f506c4f0231c4f077e3de3670b3860d0a7c17c367c73c14e393e8e5832c38227849814f8984f1838087a6a744e07c78d8585a58f81b9c9f4eacac09c23829f0ca4fa34685140ffa1203dba1205590aa40512f012fa2fe11ac35d7bb9c3214c9c9f34532700548df6054ed912c415701603961700f4a780ff77e024ddf84fe67c4406c81178ff1af659319b946272bb8b4980422ce64233bc2af1ba053c4f8fb00418ba80d7751f046b218384c63048e822c2e41a3808ec9e34b4d74e4f73e917a5b05d4fe0f00a4a0a78aaa78b7468d1b8b4dd70db8e54e1b8e3a63a9058846c63e4c914f8bcf8df7097393fe3152f6d30d2f0b8e153e26c5e791e7650c057b801bfd8173f609fc1e704fd79072285e93250677978f174778e673478f3af6055c4f3fc5a5d1a347cf9ce1fe4e80431ddc8cf81afac58f81c6ffc1cb09fc7226a04d453b532c7c44237a79b664cf9c1f04c04f68e3193744e057c5587e2a9b353d5835fe9351fdbd1a8fd9eadf60de828b24c8e24ad36005f449bc90b66c9a08b80e5faaa4fac047947c06f3b1846e031262c3401e210810fb806fd56b21aadcb71074d84afaa53329a94e0e3b0c4e5fe0ebb6aaf56e11bc04150504d03aa5dc06bf74207dc6f8bb0780ad8785a4e55718ac532a816385f31cb0d56ee5601fafe08f89307c5518eb4e035bb4fbc0ec00ff7863f34e31e8ec1207c600b8c53d8a8bda2e88045c72728aa905c8046f702ac05a4a585b03fcf967804f010f671b79f032c79ff0b3f825e059f9c1e183c389a305e5fdf141f8267c2431c1f4a7e756025cb79f055e2e3fecf009e021ece36f3e0658f3fe167f04bc0b3f383c307871333b7d3fbe283f04cf8486383f82fceac04b96f3e0abc5c7f96700270c4371a25c430a3b00651a3b059f044302cf122101070cb35763141fe2e9c099c70becd9aa189d5a51d81578bcf714f809713b860539117a770c2a5100e853fc342714fcbb803f20355e16ebe15a2e1465777300872b9e2b497c57be0b30011ef2813f1a9df1d7808c021d2156b0f294684400ccef6790c02f661fb15592142a0a5d8916a060727920a91696bd9808f87813f165ce33)) (wFK 0x13f25bfbfd80574e2bf3e93bca9bc17d13fe10e04ff53b0738b9c4a6ec9e4671317ac6f9e786fc7379a3d14dc187))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨x,b1⟩⟩,⟨⟨B,N⟩,⟨b5,I⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨C,g5⟩⟩,⟨⟨p,a2⟩,⟨t,q⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨A,Xh⟩⟩,⟨⟨W,c0⟩,⟨M,c2⟩⟩⟩,⟨⟨⟨h,c4⟩,⟨d4,J⟩⟩,⟨⟨g7,g0⟩,⟨G,a6⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨S,V⟩,⟨a3,d2⟩⟩,⟨⟨r5,h6⟩,⟨q9,c3⟩⟩⟩,⟨⟨⟨n,P⟩,⟨j5,A2⟩⟩,⟨⟨k7,k1⟩,⟨v1,j6⟩⟩⟩⟩,⟨⟨⟨⟨u8,x9⟩,⟨y1,l0⟩⟩,⟨⟨ubc,uo6⟩,⟨ulW,ucr⟩⟩⟩,⟨⟨⟨ubW,ub3⟩,⟨ubn,ucf⟩⟩,⟨⟨plusboost63,plush1⟩,⟨uce,⟨udJ,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKE:=tree85 jP (fun i=>[jGXN,jG0M].getD i jGXN) (rL8 [(wC6),(wBK),(wE),(wDz),(wNx),(wBP),(wA9),(wBT),((fun t=>jD (t%268435456) (t >>> 28))),(wUO),(wNZ),(wCy),(wR8),(wQ5),(wMm),(wBk),(wSJ),(wBZ),(wA),(wAC),(wVD),(wCA),(wFK),(wAs),(wPG),(wIp)] (wC6)).get (wC6) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDxG {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (C:0<= k+2*i-m)
 (p:0<= 1+2*d-o)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (A:xAM a o i R g m)
 (Xh:0<= -s-T-g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:0<= yr)
 (J:0<= 2+yy+v-g)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:whj yr)
 (r5:0<= -4+xr-rE)
 (h6:0<= k-2*z)
 (q9:0<= -4+k+2*a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:0<= 4+4*R)
 (j6:0<= -4-R+T+2*zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:wi8 a z)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr zz rA rE)
   jFA2
  (bKE 0x12a109c9d80573cbacc18b70d622c878bb19e46ca3939e618472de10c6bf4dc77fa7e0878899f83152ada29017c475a17c50082c50a725312c12512585307d34b07d03f397e9a4b2ab225a0a7c44c71369a565ef70144b704f913c6a1284a243a9bc1763f0ac1b032ce5fd445752b82bf10eff44eb831c8dda69201dd99384023b331f913063c9e401410a07384f7e652645f05b187b914845c73fe40b9c5e502be2c5be4c9922c51f5789b7f158c1bae31f39b5913c19ae3bd1d2985af8ee38db584ece77edac23e0c4a3aac277c05214505747376f8e3051f837e09789be710097048c90f1bc71a82c1a7c280de39de6e992ecac827f11abcf006025d77dada4fa101270d393e29b84231450354c448e7f674c7149f4719e04bc43a7b9326417c1bf0d2d5402decfb3046c5b30d2c5572085c845eb2f7590b85bfdccfccbc642e14b4e35d75e085f01685141651f307d0d350028f39f1933023614c31848c0543042801e51344e1ce679df15601658e3aee09fc4b9f3736686686801a5e12b13219b0680c17c99323bae7810f3700fede280ade79ea626a494284860379c8c39c1bb42f263ee678e89759a112900bf4a027d8c10b80b418b0c08e2196700ae9949fe27e4880f126077c671ee4ccb692a7a82d4cf56c1f8e5fe21b436b6702be2547960bc1bc04b6f7291c0174b770f84100cc42239981926c447327a9c091c05fb161df0a1f124861da737c6f820526102dbd87e7548f025f020b4961d11c8f80738715a9e5170477116000e211608fe0c56147e46ce16ce3d36351e054dc603895f8e7fe2b3ac9e0a7c5787a0d8110b6ab96d812b535c1b0ea23427589d600826b1ac64b81ae2a99563b1e9f91204be233fd4b97b870b9814c063bb42ce262255785cf93b8173d1d8c82e627e78e6e7f532f45e7391ce8f9da3cf01da927c147151dcce60466c5c6b33a0cee133425e9e0ce7c51380ce790ce1fcb0cd7f1cae13bee91abc8f339c8f873ec6743adc044c0bbc606fa6043018f3702f8838a5e14f10f829c93660f141fa9569cdd4cc06638ffded37072083d63fc1471399c7801b11d94a2d657e12e03e4a638dcf386f8a98e3739de9411c17c02c75c8ac097c435f1780cfb1047e414c6c31c43496054b9e7051077e60cf34a839d2f620242c6a9fd33812f11d5cce0a70d5a5dc1c2be50c98d83833f066e39e2720bb951b9d4b290e51bce7f9c812aae9f15ee0a3c4f07cd9a764c992b5e4e9106d11484cea7a0066933827f00a048a08d1d199f941c5c0c44bc33c2f9739ffe2e39e7dd78217c2a4fa971f01bf065d3b69c6065170bf8dd789fa5bc1de256e79fe5fcf7e3ef39dfa70f79faceffd62c13bc052105455471243e86d63013f241f8342c0d098342a470343a7fa1f42b39021f0d4fc82450202878190cc098948058c1004104898c10298321c33b1e86102886097c3f3718c68b80858f6d95e05f1392e053267168da0b86e0533a1ea63552b825f0ecbc8a51c8ed89c6c1092198886000e12880108922a240111d0f92941c412f8744e33033862d25665b1c590389c62431958aac00642b310121e39cdfdb1472207c56c70e043e248fc2562643360d0182e500c18928196a712512d302a02a02c1c0aa0abc6309c19f82a39bf3f2c14b504be210788701daeec128cc2e66e1cf02ef16719f82ec07e137032755be08bc6438bf835c0d63b5f85c12f89c0e4b)
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨b1,B⟩,⟨N,b5⟩⟩⟩,⟨⟨I,⟨d0,b0⟩⟩,⟨⟨C,p⟩,⟨E,t⟩⟩⟩⟩,⟨⟨⟨q,⟨L,A⟩⟩,⟨⟨Xh,W⟩,⟨c0,M⟩⟩⟩,⟨⟨⟨c2,h⟩,⟨F,c4⟩⟩,⟨⟨d4,J⟩,⟨g0,G⟩⟩⟩⟩⟩,⟨⟨⟨⟨a6,⟨S,V⟩⟩,⟨⟨a3,d2⟩,⟨r5,h6⟩⟩⟩,⟨⟨⟨q9,c3⟩,⟨n,P⟩⟩,⟨⟨j5,A2⟩,⟨k7,k1⟩⟩⟩⟩,⟨⟨⟨v1,⟨j6,u8⟩⟩,⟨⟨x9,y1⟩,⟨l0,ubc⟩⟩⟩,⟨⟨⟨ucr,ubW⟩,⟨ub3,ubn⟩⟩,⟨⟨plush1,uce⟩,⟨udJ,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDw0 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:xAM a o i R g m)
 (Xh:0<= -s-T-g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:0<= yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:whj yr)
 (r5:0<= -4+xr-rE)
 (h6:0<= k-2*z)
 (q9:0<= -4+k+2*a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:qBk R)
 (j6:0<= -4-R+T+2*zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:zey a e i m o)
 (ulW:znP a e i m o)
 (ucr:bZR e g o d)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:wi8 a z)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain v1|v1:=v1
 ·exact uDxF d3 j x b1 B N b5 I d0 b0 C g5 p a2 t q L e5 A Xh W c0 M c2 h c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
 ·exact uDxG d3 j x b1 B N b5 I d0 b0 C p E t q L A Xh W c0 M c2 h F c4 d4 J g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc ucr ubW ub3 ubn plush1 uce udJ bad62
set_option maxHeartbeats 14000000 in
private theorem uDw1 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:0<= 2*o+4*g-m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:0<= -a-2*d+3*o+i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:0<= -2*l+4*i+3*m)
 (A:0<= a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
 (Xh:0<= -s\/0<= -s-yy-R\/0<= -s-T-g)
 (W:0<= 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0<= -k+2*a+4*R-4*H+2*xr)
 (M:0<= k-2*a-4*R+4*H-2*xr)
 (c2:0<= l+2*a-o+4*R-2*g+2*yr)
 (h:0<= -l-2*a+o-4*R+2*g-2*yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:0<= -a+o+yy-R+g-zz)
 (d4:0<= yr)
 (J:0<= 2+yy+v-g)
 (g7:0<= 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0<= 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0<= 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0<= 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:0<= -yr\/0<= -2+yr)
 (r5:0<= -4+xr-rE)
 (h6:0<= k-2*z)
 (q9:0<= -4+k+2*a)
 (c3:0<= -rA\/0<= -2+rA)
 (n:0<= -yy+g-rA)
 (P:0<= -i\/0<= -1+i)
 (j5:0<= yy-g+rA\/0<= -4-yy+g-rA)
 (A2:0<= 2-d\/0<= -3+d)
 (k7:0<= 1-d\/0<= -2+d)
 (k1:0<= -rE\/0<= -2+rE)
 (v1:0<= -8-4*R\/0<= 4+4*R)
 (j6:0<= -4-R+T+2*zz)
 (u8:0<= -8-R+T+2*zz\/0<= 4+R-T-2*zz)
 (x9:0<= 4-5*R+T\/0<= -8+5*R-T)
 (y1:0<= 8-k-2*z\/0<= -12+k+2*z)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE\/0<= -8+4*yy-4*g+xr+4*rA-rE)
 (ubc:0<= a+e-i-m\/0<= -m\/0<= (k+2*i-m+z+e-i)-2\/0<= 0-(k+2*i-m+z+e-i))
 (uo6:0<= a+e-i-m\/0<= -m\/0<= (m-a-e+i-(2*o))-6\/0<= 4-(m-a-e+i-(2*o)))
 (ulW:0<= a+e-i-m\/0<= -m\/0<= (m-a-e+i-(2*o))-8\/0<= 6-(m-a-e+i-(2*o)))
 (ucr:0<= -e\/0<= -g\/0<= o-2*d-1)
 (ubW:0<= -o+2*d\/0<= o-2*d-1)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:0<= -(yy)+(1)\/0<= (yy)-(2))
 (plusboost63:0<= b-2\/0<= -b\/0<= -m\/0<= k+2*i-m-1)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:0<= -a\/0<= a-2\/0<= z-1)
 (udJ:0<= 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 rcases Xh with Xh|Xh|Xh
 ·linarith only[A,B,C,I,W,Xh,bad62,c4,d3,d5,g5,j,plush1,udJ,q,q9,r5,x]
 ·linarith only[A,B,C,I,W,Xh,a2,bad62,c4,d5,g7,j,p,plush1,udJ,q,r5,t,x]
 ·exact uDw0 d3 j x b1 B N b5 I d0 b0 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
set_option maxHeartbeats 14000000 in
private theorem uDw2 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:0<= 2*o+4*g-m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:0<= -a-2*d+3*o+i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:0<= -2*l+4*i+3*m)
 (A:0<= a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
 (Xh:0<= -s\/0<= -s-yy-R\/0<= -s-T-g)
 (W:0<= 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0<= -k+2*a+4*R-4*H+2*xr)
 (M:0<= k-2*a-4*R+4*H-2*xr)
 (c2:0<= l+2*a-o+4*R-2*g+2*yr)
 (h:0<= -l-2*a+o-4*R+2*g-2*yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:0<= -a+o+yy-R+g-zz)
 (d4:0<= yr)
 (J:0<= 2+yy+v-g)
 (g7:0<= 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0<= 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0<= 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0<= 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:0<= -yr\/0<= -2+yr)
 (r5:0<= -4+xr-rE)
 (h6:0<= k-2*z)
 (q9:0<= -4+k+2*a)
 (c3:0<= -rA\/0<= -2+rA)
 (n:0<= -yy+g-rA)
 (P:0<= -i\/0<= -1+i)
 (j5:0<= yy-g+rA\/0<= -4-yy+g-rA)
 (A2:0<= 2-d\/0<= -3+d)
 (k7:0<= 1-d\/0<= -2+d)
 (k1:0<= -rE\/0<= -2+rE)
 (v1:0<= -8-4*R\/0<= 4+4*R)
 (j6:0<= -4-R+T+2*zz\/0<= R-T-2*zz)
 (u8:0<= -8-R+T+2*zz\/0<= 4+R-T-2*zz)
 (x9:0<= 4-5*R+T\/0<= -8+5*R-T)
 (y1:0<= 8-k-2*z\/0<= -12+k+2*z)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE\/0<= -8+4*yy-4*g+xr+4*rA-rE)
 (ubc:0<= a+e-i-m\/0<= -m\/0<= (k+2*i-m+z+e-i)-2\/0<= 0-(k+2*i-m+z+e-i))
 (uo6:0<= a+e-i-m\/0<= -m\/0<= (m-a-e+i-(2*o))-6\/0<= 4-(m-a-e+i-(2*o)))
 (ulW:0<= a+e-i-m\/0<= -m\/0<= (m-a-e+i-(2*o))-8\/0<= 6-(m-a-e+i-(2*o)))
 (ucr:0<= -e\/0<= -g\/0<= o-2*d-1)
 (ubW:0<= -o+2*d\/0<= o-2*d-1)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:0<= -(yy)+(1)\/0<= (yy)-(2))
 (plusboost63:0<= b-2\/0<= -b\/0<= -m\/0<= k+2*i-m-1)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:0<= -a\/0<= a-2\/0<= z-1)
 (udJ:0<= 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain j6|j6:=j6
 ·exact uDw1 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
 ·linarith only[A,B,F,I,L,V,W,a3,a6,b5,bad62,c0,d4,h,j,j6,n,p,ub3,plush1,r5,t,x]
set_option maxHeartbeats 14000000 in
private theorem uDw3 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:0<= 2*o+4*g-m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:0<= -a-2*d+3*o+i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:0<= -2*l+4*i+3*m)
 (A:0<= a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m)
 (Xh:0<= -s\/0<= -s-yy-R\/0<= -s-T-g)
 (W:0<= 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0<= -k+2*a+4*R-4*H+2*xr)
 (M:0<= k-2*a-4*R+4*H-2*xr)
 (c2:0<= l+2*a-o+4*R-2*g+2*yr)
 (h:0<= -l-2*a+o-4*R+2*g-2*yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:0<= -a+o+yy-R+g-zz)
 (d4:0<= -xr+yr\/0<= yr)
 (J:0<= 2+yy+v-g)
 (g7:0<= 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0<= 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0<= 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0<= 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:0<= -yr\/0<= -2+yr)
 (r5:0<= -4+xr-rE)
 (h6:0<= k-2*z)
 (q9:0<= -4+k+2*a)
 (c3:0<= -rA\/0<= -2+rA)
 (n:0<= -yy+g-rA)
 (P:0<= -i\/0<= -1+i)
 (j5:0<= yy-g+rA\/0<= -4-yy+g-rA)
 (A2:0<= 2-d\/0<= -3+d)
 (k7:0<= 1-d\/0<= -2+d)
 (k1:0<= -rE\/0<= -2+rE)
 (v1:0<= -8-4*R\/0<= 4+4*R)
 (j6:0<= -4-R+T+2*zz\/0<= R-T-2*zz)
 (u8:0<= -8-R+T+2*zz\/0<= 4+R-T-2*zz)
 (x9:0<= 4-5*R+T\/0<= -8+5*R-T)
 (y1:0<= 8-k-2*z\/0<= -12+k+2*z)
 (l0:0<= 4-4*yy+4*g-xr-4*rA+rE\/0<= -8+4*yy-4*g+xr+4*rA-rE)
 (ubc:0<= a+e-i-m\/0<= -m\/0<= (k+2*i-m+z+e-i)-2\/0<= 0-(k+2*i-m+z+e-i))
 (uo6:0<= a+e-i-m\/0<= -m\/0<= (m-a-e+i-(2*o))-6\/0<= 4-(m-a-e+i-(2*o)))
 (ulW:0<= a+e-i-m\/0<= -m\/0<= (m-a-e+i-(2*o))-8\/0<= 6-(m-a-e+i-(2*o)))
 (ucr:0<= -e\/0<= -g\/0<= o-2*d-1)
 (ubW:0<= -o+2*d\/0<= o-2*d-1)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:0<= -(yy)+(1)\/0<= (yy)-(2))
 (plusboost63:0<= b-2\/0<= -b\/0<= -m\/0<= k+2*i-m-1)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:0<= -a\/0<= a-2\/0<= z-1)
 (udJ:0<= 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain d4|d4:=d4
 ·linarith only[A,B,C,I,J,V,a6,bad62,c0,c4,d4,g0,h,j,n,p,ub3,plush1,q9,r5,t]
 ·exact uDw2 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
set_option maxHeartbeats 14000000 in
private theorem uDw4 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:xAM a o i R g m)
 (Xh:bZG s yy R T g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:0<= k-2*z)
 (q9:0<= -4+k+2*a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:qBk R)
 (j6:zTV R T zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:zey a e i m o)
 (ulW:znP a e i m o)
 (ucr:bZR e g o d)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:wi8 a z)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain r5|r5:=r5
 ·exact uDxE j x B I b0 d5 C p a2 t q L e5 A Xh W c0 h c4 d4 J g7 G a6 S V a3 b6 r5 h6 q9 c3 n P j5 ubW ubn plusboost63 plush1 udJ bad62
 ·exact uDw3 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
set_option maxHeartbeats 14000000 in
private theorem uDw5 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:xAM a o i R g m)
 (Xh:bZG s yy R T g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:0<= k-2*z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:qBk R)
 (j6:zTV R T zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:zey a e i m o)
 (ulW:znP a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:wi8 a z)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain q9|q9:=q9
 ·exact uDxD j x B b5 I d0 C p a2 t q L e5 A Xh W g7 g0 G a6 V h6 q9 c3 n P j5 ud9 ub3 ubn udJ bad62
 ·exact uDw4 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
set_option maxHeartbeats 14000000 in
private theorem uDw6 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:wpu o g m a i R)
 (Xh:bZG s yy R T g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (g8:0<= 2-rF)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:0<= k-2*z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:qBk R)
 (j6:zTV R T zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:zey a e i m o)
 (ulW:znP a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (uce:wi8 a z)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 rcases A with A|A
 ·exact uDxC d3 j x B b5 I d0 b0 d5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 k7 v1 j6 u8 x9 l0 ucr ud9 ubW ub3 ubn plush1 plush2 udJ bad62
 ·exact uDw5 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ud9 ubW ub3 ubn ucf plusboost63 plush1 uce udJ bad62
set_option maxHeartbeats 14000000 in
private theorem uDw7 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:wpu o g m a i R)
 (Xh:bZG s yy R T g)
 (W:qrb a d o i R g e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (g8:0<= 2-rF)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:zDB k z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:qBk R)
 (j6:zTV R T zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:zey a e i m o)
 (ulW:znP a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (uce:wi8 a z)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 obtain h6|h6:=h6
 ·obtain b6|b6:=b6
  ·linarith only[C,I,a2,b6,e4,h6,p,ub3]
  ·linarith only[B,C,G,I,V,b0,b6,bad62,e5,g0,g7,h6,n,ub3,t]
 ·exact uDw6 d3 j x b1 B N b5 I d0 b0 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ud9 ubW ub3 ubn ucf plusboost63 plush1 plush2 uce udJ bad62
set_option maxHeartbeats 14000000 in
private theorem uDw8 {k l s a d o z i b yy R H T v g e m xr yr zz rA rE rF:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:wpu o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (g8:0<= 2-rF)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:zDB k z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:0<= -yy+g-rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:qBk R)
 (j6:zTV R T zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:zey a e i m o)
 (ulW:znP a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (uce:wi8 a z)
 (udJ:qeB k s a d o z i b yy H v)
 (bad62:5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v<0) : False:=by
 rcases W with W|W
 ·exact uDxB d3 j x B b5 I d0 b0 e4 d5 C g5 p a2 t q L e5 A Xh W c0 c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 k7 v1 j6 x9 y1 ubc ucr ud9 ubW ub3 ubn plush1 plush2 udJ bad62
 ·exact uDw7 d3 j x b1 B N b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ud9 ubW ub3 ubn ucf plusboost63 plush1 plush2 uce udJ bad62
set_option maxHeartbeats 140000000 in
private theorem uDwx {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:wpu o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (g8:0<= 2-rF)
 (d2:whj yr)
 (b6:wej d)
 (r5:wt0 xr rE)
 (h6:zDB k z)
 (q9:wqE k a)
 (c3:whj rA)
 (n:qdI yy g rA)
 (P:bZH i)
 (j5:zxO yy g rA)
 (A2:zFh d)
 (k7:wp2 d)
 (k1:whj rE)
 (v1:qBk R)
 (j6:zTV R T zz)
 (u8:qeD R T zz)
 (x9:qmt R T)
 (y1:qr1 k z)
 (l0:qiH yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:zey a e i m o)
 (ulW:znP a e i m o)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ucf:bZZ yy)
 (plusboost63:bZo b m k i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (uce:wi8 a z)
 (udJ:0<= 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0<=5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v:=by
 by_contra! bad62
 rcases n with n|n
 ·exact uDwy j x B b5 I b0 e4 d5 p a2 E q e5 W c0 h d4 J g7 g0 G a6 S b6 q9 n ub3 udJ bad62
 ·exact uDw8 d3 j x b1 B N b5 I d0 b0 e4 d5 C g5 p a2 E t q L e5 A Xh W c0 M c2 h F c4 d4 J g7 g0 G a6 S V a3 g8 d2 b6 r5 h6 q9 c3 n P j5 A2 k7 k1 v1 j6 u8 x9 y1 l0 ubc uo6 ulW ucr ud9 ubW ub3 ubn ucf plusboost63 plush1 plush2 uce udJ bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBu (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=5*k-2*l-6*s+4*a+7*d-4*(a%2)+21*i-1*b+14*yy+6*H+7*v:=by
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
 have prev67:=qyi r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine uDwx (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r17;omega
 ·clear*-r45;omega
 ·clear*-r38;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 r19 r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-r26 r32 r0 r11;omega
 ·clear*-r26;omega
 ·clear*-r26;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-;omega
 ·clear*-prev67;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
section
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
section ProofsCompanionHaXAlt71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaXAlt71
section ProofsCompanionHaX71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
private noncomputable abbrev jD:=ubO.jD
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(jD 1480589 0xc1873ff96ae6fcfebdde9acb812001f0140f17bf00c1821ac0523c5cb782)
private abbrev JB:=(jD 399237 0x1673f0ce60f08)
private abbrev JC:=(jD 1573773 0x577848eaee3e7877831e9be41bc06753f35de19049e4b57f286364fc89e8)
private abbrev JD:=(jD 1749906 0x2618327ac61bbc3194c354ee4ca4077cc31ac600fcd894c334c2b06797c5c98d508209dc930f4a8ba)
private abbrev JE:=(jD 1745806 0x20cf1d5da7059e419821ecc785be778187d1c2e700be4198833c9e2e93f557bcb9eb2a7a)
private abbrev JF:=(jD 1472399 0x816da6fdf907a69bfad7c20dbd41cb80c2144ce146ac153005e028660f081a7b82)
private abbrev JG:=(jD 1880975 0xb41c73f2476243ad07093cc3818766e181d8b4192d06d6839f3a506c41ba42b3b41e98e7a)
private abbrev JH:=(wVD 0x19f1abe981175dc42fbe087c191b586041f780579626c6e8b7391cc919624d4984326fd632)
private abbrev JI:=(jD 1074064 0x1d6393acc2ff4c1f782011dd20c07fe632807f4c1d66b18d98549075752)
private abbrev JJ:=(wQd 0x3cc26f47c0e7a3c3afc4fd05de492a04dc8f289ec4d538ca9275ce36cfb00fcbb53fa)
private abbrev JK:=(WD 50 (WD 44 (jD 1745808 0x18b833fa741e3b16655fdb4fc2bf01c0a7b16267807731554f125bc193e244fa563bc5c94f2) JJ) JD)
private abbrev JL:=(waB 0x165c72f3d64b858e3ac3ef2c9f530e0839e5f803f45e5f31c8758b2e50b9c8e4cbdec0c3a7c933a)
private abbrev JM:=(jD 1471375 0x4a6243b6b80bf28e0f7e3031e81e5ba1b5936b464a290f7945f335b6bd3c7a)
private abbrev JN:=(jD 2008977 0x1bdf80c2fc5360f9848ef7f829c9f57c33bc08c2fd4e17f86ebc08c2fc360a022380215384154f085b831fff82)
private abbrev JO:=(jD 1880978 0x107c232980fe505c32f282e033da6b0adc68814f282e682aa25058eb414682a3790234e929b1cb3453e8fffa)
private abbrev JP:=(wES 0x408a249256)
private abbrev JQ:=(jD 1885067 0x1bbf99cf6221b5c79c0bbb18a0b1804f93f2f63ea2dc40dd15fd9bb7a)
private abbrev JR:=(WD 332 JQ (jD 1881364 0xbd5df97d7ab84efe2b660cf90bf90b710ff0c6083b0c9ebaf4b820fc9ebcc208a4f5c6833c73d4fc5618fb2c9c8387c54c8e5216e4))
private abbrev JS:=(jD 2286481 0x5809c33fddf41ebac04e17f9b8e03118ac04f4c47028f19b8c0264b013b2c04ed311e56027136db1045ee9b7750a7fa)
private abbrev JT:=(jD 2020242 0x10af022e495078f0af18578047d6f70adc516057d45dce80d197a01c5642b926449f2be00fc580a47633a5094defa)
private abbrev JU:=(jD 2098325 0x50d7d510b2510b0c5e506e0bfe89fc24f84abc34c580dd4822f00cf204e912bf3001c14a1af0513f128b9350d73a0df05e81032bd434c54a1255)
private abbrev JV:=(jD 1181326 0x1a3bf4622ffd1fa23bc9209fc10088d11f2a276c370834517760c7c0)
private abbrev JW:=(jD 1180815 0x68c17fe8ef4619bf4615bc460bfc9227f100a345f2a9db3708d1577631f0)
private abbrev JX:=(wBm 0x6deb5b1f3cf53f0d7f93f0bbf070b3c8243eb9920a1a9f80a7c27219b78e1fc00e03e8a421f38450e2)
private abbrev JY:=(jD 1885841 0x3a520ca7c34fff866e2db8be15fd23305f86b938c044383fc30394e05f842b9270aa8c0a1df216ff8570fc2)
private abbrev JZ:=(jD 1746572 0x1ad065fcd6f6e78f6b6fff4975e3081b1c5d7614c704a98036fc935bc2)
private abbrev Ja:=(jD 2008212 0x40730bde2aaabfcf9570c9ff7c48e56a2a36083d19fc9572054d813519a39589561233f5ac9b13dc3277e33151b4665b2a3732)
private abbrev Jb:=(jD 1311891 0x3a91d3f25f3be217eb353a41ef82a485a852083d0b4095d0b13bc4853ea46ab47b4c29485ca412)
private abbrev Jc:=(jD 1480333 0x8976747fd17888ca600817b810a89458534808c82d1818c876082)
private abbrev Jd:=(WD 332 JQ (jD 1741971 0x1b9d9f9fb5a33e055e797885f89bd641f07be8f133c09bd9e42c84ee34cbc59e11e5c4ce24d6d132fbcf8a8af2))
private abbrev Je:=(WD 204 (jD 1311891 0xe6425782a20be39039f31ebfe217ed754f41ef832493826f49dc4b449c4ff124cf9914be015493ca652) Jd)
private abbrev Jf:=(jD 2155665 0x81ff191e4b980dfd3e7c29f305cf1fdd0861b041f4f99e96f08a3a653e4b64f8503fe1fd68020d2604a453e79118a2)
private abbrev Jg:=(wES 0x408a4ad38e)
private abbrev Jh:=(WD 199 Jg (wBG 0x232548e))
private abbrev Ji:=(jD 1882003 0x19ba6910f24f8c288b8c505f8473bfd0c7022bfe16378013f1fe36047c7c10090192e0014c0caff8371a1d6bc10de385)
private abbrev Jj:=(jD 1614993 0x563893f4c3849f18d13b8b2901ff563bb6204c39cc21984bc0b1f8b8b1a510413b8a61e55172)
private abbrev Jk:=(jD 1606546 0xb3c41fcf019e8df675f03bd31e0f7ab9237c17f23fb46fb237aa128abc7f17d1871187a69fa9efa)
private abbrev Jl:=(wa2 0x35383e3010e44feb53063efbc087e4af07bc9b93ef02bea2cdd79bef189e27dc92e945878623cbc5685e3a9c176fa)
private abbrev Jm:=(wNZ 0xb9e3afaff0b1d64dbc067ef82ff0f2df567e0978b803fdf36f2590b9e5eb95fe6dd03c6bc9bfa3f2)
private abbrev Jn:=(jD 1610774 0xc681a7969c19f90def1abb2f8c7fb6f8b3f03951609fe48f10fb4227458e1a191b43a92c9c854299098dc70a7958dd60)
private abbrev Jo:=(jD 1881110 0x527c1e7945f5371e097cd1fdfd35ee3f10fe36c0fff71f8b3f04e572e0b3e074e014ae5c7a3c345c05fcd1b8a7b38850aff09f4f196e7c164)
private abbrev Jp:=(jD 1610643 0x25dc34fd37971831fa7839741925dc1374bbc1c997dcb8c52eec9777ebe5a0ea09ee9e8cf734f0ddfa)
private abbrev Jq:=(jD 1070097 0x9b311ff04af7b81df5fdfc42ff461efca0bbeb2ada5fb4d9bbe656e53d3f8a9cea0)
private abbrev Jr:=(jD 1881110 0xa4f834f371ee517c15f9a3fbfa6bdc7e21fc6d879f8272b97053fdc7ea074e014ae5c7a3c345c05fcd1b8a7b38850aff09f4f196e7c164)
private abbrev Js:=(jD 1880976 0x87bc157225f625842fd1fe0f797f008e0dc09b80f1f7e22bd225a239569e698448cfe225e0ea7a)
private abbrev Jt:=(wVj 0x6c7854f9f8087cfd4bdf025c110c3e0f967e011e6302bf9faaca19f8ce63337869c3a3120fd046061a846053fa)
private abbrev Ju:=(jD 799883 0xea2e2c37c3f7930d1e7c17f927527161e6)
private abbrev Jv:=(WD 332 JQ (jD 131972 0x6d9dfeb))
private abbrev Jw:=(wN8 0x388daf2dd1d01fea6193ff414c31f80829f53133c291293711291851215090792a725313d0)
private abbrev Jx:=(wC6 0xea6377f25502c07f9982f7db9947863f094788107a8f140f4b7c4643463bc62c4c69d8d494c41e22a3e5622)
private abbrev Jy:=(jD 1885205 0xdd5d2effbb8c4794da1257833f498e7f7e12eb031f2950adff770d9f027057f40f01bf9316b478e07cb75e16ec6ad71cf6ec306bc4fbced1e4)
private abbrev Jz:=(wBm 0x81ee5cfb572ee7c3cfdb7c21fc7c245f04dfbb0ae7cb0e00b848be12b05742ad0953c85de020b3f784ffe2)
private abbrev J0:=(jD 1614871 0xeb188f8bc0c3fcf037fd2d717afbfe5efc0f2a2e09ff5b8fcff6118c3f1a2e36942ada4eb19629eed21585330a2fc5333cae4)
private abbrev J1:=(jD 1614739 0x782189d066d4b013fac813fd67879f1eb087c432d640a7eb3e16a22896b2cae87823b8a262d8d200fd8fe62d0)
private abbrev J2:=(jD 1745942 0x1fb81879ccf661b82bf29feff75f23e5efc0f2a2e0a7fccf9806102521f8d171d3e1c3405fce3f90ac2af84fdf1223de571dce0)
set_option maxRecDepth 19000
private def wcZ:=tree85 WD (rL8 [JA,JB,JC,JD,JE,JF,JG,JH,JI,JK,JL,JM,JN,JO,JP,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jh,JJ,Ji,JQ,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jg,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2] JA).get (rL8 [((fun t=>jD (t%268435456) (t >>> 28))),(wBG),(wGm),(wQq),(wES),(wOb),(wHf),(wOR),(wOW),(wXx),(wVH),(waZ),(wXf),(wSJ),(wEJ),(wMk),(wXl),(wYA),(wIh),(wTZ),(wa2),(wFH),(wMm),(wVj),(wU8),(wSk),(wHe),(wVM),(wR8),(wLF),(wKu),(wPq),(wHg),(wFn),(wAO),(wJq),(wKQ),(wC6),(wIp),(wDz),(wNZ),(waz),(wBM),(wR5),(wOm)] ((fun t=>jD (t%268435456) (t >>> 28)))).get ((fun t=>jD (t%268435456) (t >>> 28))) 9 6 6
set_option maxHeartbeats 140000000 in
private theorem uDwW {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (F0:0<= i-b)
 (x:0<= -i+e)
 (b1:0<= 1-e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (t:0<= yy)
 (b2:wdS g yy)
 (q:0<= -l+2*s-o)
 (h1:0<= -d+o-z+i)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (d4:weW xr yr)
 (J:0<= 2+yy+v-g)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (g3:qxV k l s a d o z i b yy v)
 (G:zig k l s a d z i b yy v)
 (j2:qeS k s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (c8:wqD yy g)
 (b6:wej d)
 (d7:bZH d)
 (c3:whj rA)
 (e3:zFf k z)
 (P:bZH i)
 (B8:bZF7 yy g xr rA rE)
 (j5:zxO yy g rA)
 (C8:bZJ2 k z)
 (k1:whj rE)
 (x9:qmt R T)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:qiH yy g xr rA rE)
 (q1:bZK1 yy g rA)
 (r6:bZJJ yy g xr rA rE)
 (x3:0<= 40-k-2*z\/0<= -44+k+2*z)
 (z9:0<= 52-k+2*a\/0<= -56+k-2*a)
 (A0:bZPI k z)
 (D0:0<= 12+yy-g+rA\/0<= -16-yy+g-rA)
 (E7:bZH5 yy R T g zz rA)
 (E8:0<= -36+l-2*a-o-2*g\/0<= 32-l+2*a+o+2*g)
 (x7:0<= 4-R+T+xr-rE\/0<= -8+R-T-xr+rE)
 (z7:0<= -4+4*yy-R+T-4*g+2*zz+4*rA\/0<= -4*yy+R-T+4*g-2*zz-4*rA)
 (C6:bZKm k z)
 (z8:0<= -32+l-2*a-o-2*g\/0<= 28-l+2*a+o+2*g)
 (w9:0<= 4+3*yy-R+T-3*g+2*zz+3*rA\/0<= -8-3*yy+R-T+3*g-2*zz-3*rA)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plusboost63:bZo b m k i)
 (udT:bZMq R)
 (ubp:bZLX d R)
 (uhI:0<= (-2)-(v-1*g)\/0<= (v-1*g)-(-1))
 (ufy:0<= (3)-(d-1*g)\/0<= (d-1*g)-(4))
 (plush1:0<= v-g+yy+zz-xr+rE)
 (pluspolar62:bZM o g m i a R)
 (udJ:0<= 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0<=59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v:=by
 by_contra! bad62
 exact IntSum67.M71.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  jFAu
  (WD 23 (jD 1201291 0xaec217f567025f4dc5ac53c9df02915f156d64f2) (WD 47 (jD 1475723 0x15dc2d7a7a15bc2cec13f99f8a9b0dfc90ac7947dee3b28) (WD 76 (wBG 0x212d198) (WD 58 (WD 24 (WD 56 (WD 53 (WD 82 (wcZ 0x360b81e0ac1225c7af1c1fab9541f80781ffd2ae09dc43f087f078557158e047fabf391c1ab8c9501d7c373249e009c5eb842a8dcc4e4d52e19090563111f9d9008fdb1c6630cafd61ca63041c097002c1d1021c09fe06700dc2bb02678201067921240e5a5a2b831fb943023f68afe057913f7843e5e5e4a96e04fd7e7c168afeaa138bf2792a5b917e79ee5e93b74bc5d6f16a6d13aaf1848f1bf3f39909f404e07283e81c24248561892e29251912e210d4b83c20874b2e19be60c21fecbba0ef810c70b9e31d104c083d65844f95f7840d98b2894f909f819f8b3c80b2860992cb8a71885d178cabbe137c4a84b7d77e15dc173c9fa10eb041f5dcf9fc230ccaecbbfc2aef826d6be0c23c44aef9381100d5a488b20715160602398e232548e01c1e9760d3ebdc4bff96ae6fdf4d65c09000f80a078bdf8060c10d60291e2e5bc100b4bc688607e61ebd1fb3672f0050bee1cc33647d85f38462bf4047c063f82a33f011dc1c47811cc304bec04b3f80dce029b3c3a370601cb7931a00e803463a4c00509d2e11190345a1a70d3e3f876efc0778f043e3ca1813720e4ffe4a0a4078c3382b29cdc7483c0473869ffa1243e4f0b8b6f08fc9bf820e4dfc8ef70ebedb36bc5b305be2f814fb6c027b22cb6a9f7f317bc426c26836642dbd1937403947242f01c9c093043fa23ed8383813a610ffd00642e78427d21842e8cbae3f025dcd2165cbea6fe163810c14f72465b29d809e6a5eb4537ae5f9e45eb403087242b01c152e0122bb39381dc37ab368ac8f7abdef8f294560222be0cfa80a247808ae0e4540913dc215b78011d702969e009f8c55f678201eb7921a00e3f) (wcZ 0x310d82e0482b07897108321e131c1c54ed53e04fb6ac42f833843e09f503fa77b041db2e027839d40fc9b549b2df84ccda6012e08dc1ded6cbd43cd00d01ca0d0075510ee383cb6a8ffc01aea3c27fd8c0a7df7c21f82c4fb026f4f8b7fcc265787100849e35af1f0927e89f8bc621608e317111ff9038fb3abadcd6fc0c56745c4107ecfe6ce9d387a3c2aa0cc87d60868a266d3880290a222801e7ce10bcb4bde8cf233e68fc49f84e5abd7b9821f91373b4be60eac6f1d5e31a3e720807f8f4f37cc64f9d7730f867241eb159007290546d03a0ce047f067e06fd067c2cfc19d989be15bc59e88868107c19cecc301294e833115dc4887126c42de11c07420ef170a44f2d100f6a498d80722f4717f0ebfc5e9747fe8be26393f178772c00c21d170499848bf807a8179402d60a19020f82ff41219c2018a6931740e122b7365ce8ebbf1e27956df867c0917d30bb81ae0d6c0218122f83ba0420609c1c217780520e46e09ffc100b3bc98b6078a781bfc7843fe3fc0af92febcde0f798e460f826f3f8b8fe01fe4e460fb4fcb8d12fc336784ff980589ff5a7fa01aa3931880e4e25c1e0482b26cd081e117e31f9fbf19ffee077f21710ff2e0a7fee19df948a6fbe3767c8796e8336675e0ac59477cad7e3293000b3a8a0c607514d19091a0840f056660f45c327fc7976e67c1075d204fd3d6703fe417f19fc4bb72ba4307b6f1040fd907ee13799f5ee31a95b00fe3c27b482fd8cfae03fab53ec33cf6dccfd8fe64497d5ba7c057022b3162340e321de8797bc26103ca9f154c097ebbf217e833887f13ca81f84df365c09f8e6540fcd5df3d95717a4250bc26e8d87bd2b65ea879a00d520a0dc0745722c92560284e225ef87e12df861f28de087f12e057f2ffe19fe18af04cb8643fcb094087e097a70bf711ec928cfc40396b202c01d245c4b84c07311fa3a091f4b1e2ffef1d73aef7530e30fe42d146de10c219d103bfa9871d572e2f92ebbce530ceba3c66abd747457061f0516987a8072d454770389d7c445f2422ff7e68c5e8bd861dc2343c022fc06024768bc1e9bc2245c16a7c0729780eef00cc101c5f02a8704c5f0500d5c098d0074b8577311f3a241f2bbdca4ef6b782bf967c43fdda22eb083f2938d85ef101955de71499498b35f4f10ec8aa411759549e565d90061d4546c0399f885e428e20bfed7cacb7c38f02c72891f0b4e098e0d3060a0c06fc0f0fc06a84daf8200a3c0809e074b83c1584bc613bf3fd9d1fc69fffb81bff51843fc278bfdcb9ba09bf012383317fb86d1f8dfd9f3fc32721cbc6728e0cdd15fdf2fb11006ad4506d03a28ca08ac97078323307a497095e4c267c3809fcb06ce2e031e5c10f839678137e73e7008f9e2ca2e6725cf48f389da93849939f57642b8fcb616313dc78137a665875fc3e27c97025bf0b9e2050554e0cac07fc96fc4699f84b7c897813b2c4979c6066c3d880829d5448d2dfd407ad25072038c9eee223fd08277ce871e7f0ec2e7e1d82139eb98aea81dfc3b0cef2cff441d2ed70e1bf0efa0d021f422a467b86200d52898c607aec283d76bb570adc63008f338107aec6bb1833b5ec43d6574ae320ed0c305efa5045252577a49ba018a39315c0e43)) (wcZ 0x97078410eb638e1e77c0b776e173a7f051d87843ef24fe0afac01fa7f276ee272d8d8d7e135ec7f2a9c00a29c88a207196d50c3e57470786db00a097d1d881ba2ba299c76a83b5014289b4584ac6b2016048e1100e07)) (wcZ 0x1e138123046aad9d9dbf96b67e1e7f21f043f881c25b3814fd6cfc4a590c0ca12d9c16df8f1e3e4e9986af10659a2ab1b8650e000f6ac90ce074d1a0920905df021cb9e06795bc05fb9f879edbf087c7e48bf04deee573fb0f017922fcd6c5764d9254fd20b840b77c9ffe85a278b05225ce2cc36c2d834fe6978447e4cabc968db821f934b5dce3fef47ff90bfb3d0f10ff201e2997cf09bf2e26e59a5e287f50d22f9265f3c6d1ffc771357932ae510b64ae26f2b405720127a8a91c07122ce7f5922f7f17ef6f841b7a839701842899c28d582a6048660f081a7b82016778e1140ed22d25c1268e37bc4ba71f9a7b4bc3cfd9e10fc0f245c137996497881a203aa2e26988ca7a38b868cbc32e51390a2576561090ac6654c087d63e10f9534fee037e17b029d2bf087c13940f029f58fe122503c8549903106a121c9489b0b554e75ac806ace506503ae8482e7819e56f017ee7e177ddc06fb6fc21f1f922fc14fb9fd8780bc917e6b62bb26c92a7e177c105c205bbe4fff42d13d6424525a1bc4073e92f873f6a7ebd1e087e52e2607027f4430d25f4c4709258981c3a9e1b2d2cd38a19c2877e2cb793d4f201cc4931980e5a21)) (WD 78 (WD 66 (WD 49 (WD 151 (WD 50 Jf JD) (jD 1573781 0x78b954e8be043b4785ce0be0a7b4792672caec5de45fb347756e55dc93380312012c43ca00ad1f0a221444377a)) (WD 30 (wcZ 0x25c32120ac32448b5a6e438c4674bb093c20c04714f04bc0e597d959f64ba4976ea89683504ec53e33dac8f403007202701c9e66298296cfe7d18587d1824f1780cc01fa27825e53319ab445a25b926632d1fb7e0c334ef5df2016939113c0f0a8d2e1f3af25823e5d5623397cf849e41a0c8a065e0252f9c6f9d6531cf5a188015a4f1c6f2399b53a6403d87202d01c582486c817d239e512b085e5b354978a53c0a7970d193fc7049fa8167970cc6c6e308ca3cb21abaa53d1e14a780f4c806152485603ff846b3039e6bf842faf8117f01fa29f849f038bfe04deff10ffe2053ffc34f0f3d054784ebea6c399cfe51f100d4a498c0071267039e58f866f2c7c0676c9e127e3e063d03f961d0d939364e9f551c5e517f8d1c2996d93e9eafa01ca3901600e5a19) (WD 52 (wcZ 0x12e158a4090701709218105c973f43dcc7d3ff1d3f1705c5f73e21ff07e1e7f80f0a55c5a57043ff0d83ee7c300604048d2ae0d4f8161a7c9f812d61586f1505f1806ad85875038c8f77cc47a33f081e837c19fa26adfbf887f48fe05fff7c03fef0d69f1dda538b7f04f2c0f833fcfbf79f13f878f47ceba63d5118c7ae7c79c4d8747c8039882c3f81c40b988f158097a4f83bfab80cfead62b0bbf43af8e343f39bf16fe170cbc73f067f9f8daa3719e05cd8cceaed40f10facae3678805a505c6f0391cf262f1d1f1fc811e18b09fe25d0cf8ac7c23eac9c2ff813240e0cfd0388c5132678bc5408ca370c6065cb278ac7068e42f19e6706cc47d19213be997173f289dd41735ad9d6b62ffe04b8a7fc2215087f29fb42767a0b9cb5a71078d3fe71f08d192701f843da5abda8068145473039cca8483055e2dc0438dbed5ad0fc2efbf008f43f0adcfcafc0b3fb8afa5f8ed8af93c9307e153ce0b0bfc8abc22fd0aa5f23542b26e10f97f819eafed83e49b856ecc95fc17f28702c95fc9112bf54caa2f0d999690ee6185e7a01673951640e520c1231a02821d) (WD 46 (wcZ 0x90a49ded976c063c3d4d7e0ffafcc8603fedfe16789c0afa07c03f40abb4ea647cf8db055991421e043f197358ba1589e970c2e1f1fbef0a4bac24ff75c5e1727e77dbaa7fe96757247c7b0e08c2f827dc24a3057e7c422be0c75045fc073b08975c0bffe100e5b4a0dc074bcf62a646054c8c61f27a483931f9353e6cc927bd13be56805fc3a41105532206b46409448b847e560323f4086a680227f00f93e00a69c0d569b82024f7941f80e07) (WD 56 (WD 43 JO (wcZ 0x909e1608e6392e29060662982f1a69f96f311fbc6640e107f1fca64f392c5bfcb7cd478c7f81389e3083f51f95be364a328eb0423e8632a6b0c613c65a3e52c6401605161c00f0a3a994d1fc40cf162063f04648c0ced96e2547c604a951c62de0419025183bc40b1207a10254850c401e20a8f0a0280f2a3081cfa817fcdd8c7f8b8107b1f917583705bf8fa7ce7a2b0b7e15048c0a3fcec47f10d85e6377b16ff16db6ec90c6379845e578eb18fcce08b9c166163cc1f784023f40d3cc1d64ae7067aa90ea9ad00829c787e07662981d8d9b4fefc11f969f041cb4f875eb4c18f88f242eb18c083ceb008e26cd0b9a75227669598d35f3eed5198463224ee9203a1914f0b29b0f5d43b069f7d823fcaa045d2e7195435b89d05723bec09befb009e92cb7d9b7d5cf5ce7f7a54a5c9209a403567243001e952ee7e8c7f392820f8979164c2e783cd9c2686af957d863f02d808c4147abef1abe657d3b268bc5c6f5ec297129793d845c26064f201a04951b80e361253aa08fc5557e5c04ba5c805750f618fb97f0e5c4541e6c5349826fd1e4973f1de926936e8eb6cdceebb6c3a3258b97f0f5e403987283581c5aa115dc307958eab1e187cc86291f033e8330b1e09f281f826f56d9563d85a2503f32b6ae8fc4aeee04d048f956dc523e149b201a04941a80e6cbc23f2b1f041cac7c9093864f3ec043d63061e3bc96781371067013dfa92cf3832a9d7e6723c43b617213ec8833ccfb03ee7403d67283701d2ead23afe08868f217236ed37857f01a45ad506820f48e42fe5c1992338ba292c49c8a25508a0834a47903d21593ecc531f66d3dc11fe408fe41fbb3857e1008dd50c107b8067b9ac94e6596ba50e929a5342125e1504bb49868f58c8eb1bf6887ae18c0a61934c30901a0530c0d3081106708a77c0151701593c0b137067940104b82261e14072de4c68039243025c520d835316623f4cbd0fb34a3eebdc43ff00d750e9af318ff803445382d841ffebcc30cead0f1cbc9629c748a1a650c06860147bce500b030a8d60719317311f78e42382dfe4671ac15fc675a4e27fecccd1f2922307e03c54f083f47c667d733391e73ac6a7ad7b184eb8fc6679805014586a038b4411d0e623e358117d14308bf40dd63585ffcb516b916d70bbf87e9a83e0ffe957bc9f175f1c81b192ae7695c70887af864ba72af8cd704d7f20e08f66298345a69fd98c47da2e50206ff537ebef89dfb4feecd136f5a578bbf85a2b2083f2071c87e4fbc7027a6fbcec1591503ca67641910f0a46319463a4bbff28e57ede44e12bd18a330591f7750c6fbc229fc2dc1dd8294d3c079ec749c0eb0c0fec069bc1d141f3e031d0300a440a8ce074439f3fc3f8f2fc43844fc3f8e4c16f76d1ef02e217e93e0b7fbe5aeb8bbf918bfe09bf3bf69a7affc35a31f7965b67834ddfc310e81acfe62a84bbfcc6cb38d884496e07ccfb7be806c61762b6c0205d882ca601269a2cefc4ccf62653049640275018242c03130263101d6f3095fbefc3cbf3eb038fcf5cb8cf939b7f9715961ab091faefd191f871fc0be2d5fc137e1a7167afe757f0ce2a1834c7b79868a91c60e3877cb1a782ee72007b545c8603e28707cfaa39818f97610bd0b821f75e163c0449fd54c0d203ff3e29ff29fcd3c78a1531a1b50905e893fa8ac7721cb1d1e11c486c16feb8b243af65830f853006d3e23020fd961463d4799121f36ca362ec78da08f86138989b20662178de523640928b0971489bf988fd2f4b0b836fff3f10bfbbe08375d10f9fd33d23f16ff16e0a7ffa62acf0d889f10f9df48e4dc3f17d74bc5457d2fa796cf880356a2a3901c446c4294d533c94c90a602cc44ef0b908f3a9f6c5680393016ded323ce0a64f0aef40db7b071e416a1f11dfc11b6816bf0201ab7931980e71709bd4de073d17c3af67a8fc16f93cbd604dcaee4cffaf20552f59d7568ae682f87e87fb52ff403127242b01c47e26fe0b6a0018521413038b0473c8c0803463a4c00509c644b8a4374b840f80bc7ecf80ffda3fefb4f085ff1dc1fab937f30de5dfa75b0c7f827c554bf09bf637758254d54bf1e8fc3c6eaedd2e30f9978dde379770df9c401ed5162080e421a525017848fd33e03ff4d2fde91f085fd2be0d60e4c24e1ab07fa561960b785dfc0ef17ab704dfa2bdd204a8606397d5b8734b8715eaea02f7c57bc6ac1f0c3ce2010728b10c074b8445aa1e109e27610b970ea4bca53c0a72e1c64f858f523813739170d8d8e9cc6a3d34357a94f8f14a781e9a01853941600e0a725f)) (wcZ 0x92090a4ad18fc08731fb20781bf495c7f83fe8b07de2f28b814fc7fa69885d22e50337c92a1c047738a6c0a3e2fe40303ffa16d6f622d25c520495b53e1e3a7d23e16bde907df1bd1df812face507d0f481e1e3d17107c5a38f6f089e5d7c4031491e2601d84248b7d8bbf81be20e762dfc21f3b6041c605c2c706e56bc0a7c5bfe0ee56bcaef9b1126169cbc47d909f06a6041ce3859883fa01eb3951ac0eba11)))))) (WD 49 (wcZ 0x1e0ac120c897148cc5304f3f7e5f3cfc207817813fe8ff1b3eeb6173e13e5b075edb820fa4c732df1b57f30956d838da3f9c98807fc0ff384758f9876dcb263d68bc8039882a3c01e148a2a584afe210dd2c04b88809f4de1b3a182e709240e09ba8f702c0476b19b1a33bc65079a766a54c43c4a8fab121687e35104300b7f095da3c457118087b1808ffd83678f82e709952c09ba8f95d8bc3808f4b17e8d1cef1ca499a77353531878ca8fe8bee72318ca306e1f178c257f108de2203ffac1b3c782e7092b7026ea3ca58c0b011edc5d468cef194b669d9a95310f12a3eac48561f910393b12ef138d2c9180ad7381af58366dc17316b381364fd33eb07011e72d4cf003f13a97dc8e9975d803e9fd761f7aec0bcdf1d8a6e4bbe2c36fd34073e2c13f9dc053f3f807e80e17381c0a7a039678067628c04f162891cf8b0c54dd89ce03ca9b8a78eac0646be2a554de5f636e67c74e13a30aacbb7012b9980d6d88a9f0f1d01a980e14064203fb02a7b037b0800a44090ac07f1f1e30b1e704adf1e1710bef37c3c42273389eae5f50b19e7bb94d1e22bfa9ba27bb9e4ae593bc291fdc027121767dddc0a078c3dd027760f3cc09588181f027a610a6c01b183eef0a0300f283481e912bbf3d4c47a91075e04416fd171b3e5e45cf819537a137d9b98e53a02047cde9a8b3336f41ccdb9ecd33736c4df378a913886611c0058105c73039c9695bff82c851fcc428f3a8c48160be67e9eb43f57c23fd57082ccaf24701c4bc162c3029fd5c4fb0e0792b82c17e012367880106c090dc0721d405b1fba1dc1f006a7b86e0ac08006190a0940f838e1e51816e7058fb366c07f32c2e71919e0abd0e023a7e46aeb951cc2e487b3071ea9e4c702631c8db84ae7df133ff2027cd60b1d1201fd627bf05ce17226f826e85f6eb7011ce0e46a242f6f3f27732c8f39753b849ca17f4635b90869d06eb44979851cfe13fee3cedcccff81734c173e098e4472f80aade03ff5cd3051cbc2035108153c53a0df051cf825cd21f41b86b9ffe0af8f0086fbd3734e281382ca90e073995c13fb4e039fff5c0bc2b725c02392be083ffe286793cbdace2c3a2562ff925a4b8f913d389157d0fff48bfa1657e970c8c912ea2d) (WD 52 (wcZ 0x25c1e0d8520c8120b8383314c23f7bf2fe8c7c005e4c9cd9e8ff2d33c5c57843fe55ecedcc2fff09f0bbce2e07c11ff90f0a12a3761c1b47f0d6e43817971f3038be156e78733e07f1c200e630b9040785ac1e56bfbc9318804784c6b8cd2d70b4c69339e33e8ebf09e0540fd4c8f84f7f80e5a80dd181ec2703434c1cb782cc780753815d1f0398e01f3e0401ab8171f40f487c2078179dd9f81ffd1fe27fcb7c0afdd6ceaa1c5ff84f9779d6903c26f84ab779c6d1fcea8403fdd9f9cdb8e90fb8f98711cb543d577c8039882a3c01e60c1c79a3ee05813f985f7d9af46710fe3381ffe8ce2cfc132b9609fe4c380ff074ee58f0b0cc202fe6398a1a71142b684ecf18f4f859006a90587503c08a09912493201af7221e03f9d4f017e6d80bf30fe1a7a7319cbe1778472e9ea07cb24813f06a6affc61f12724b5c0ea7b753e612a931003e539c8b43a1a5de265f017d3bf817e893c25fbba0fbc4f9207f04fdbf8a3f621e6b0fc112706fceee8265f37bc641f826e0453e6ff0243eb7f9b03f434bbc92090a417105e123d77c0ffd3f89ff1f817faec684e2ffc1e5abaf7e097e030825b571a9f9c2403fd77cdde382f715867e584f54b9005a505468038ac320fc2587311fa46940f4c47b795c097ec2bae91975ff887f9cf033f9c72ee3f167f09e2a07e19ffbfc3c2a18e31e6a71f094cc783a9c571e1a91e168fc80356a2e3f01de5e623fd7c970eb7530337a508c5ebe2f31710fff8e772f4332b8b3fc130b03827fe3397433c30440866248cf0f3526318533c29afe0e8e1006a985c7803a2b916492b014274515a5456c4a41588e7918bc75f823c31613fc4ba19f158e043c8f8b270bfe04c90382af8ff081c46289933c5e2a04651b863032e593c56383472184ce8a2e27bc74777f0b7c9a7bf017eef151f0bfc1e59f553f0df1538157cf9d1c89a13de501cbbf9f7a93ce8fe80b49ca0b407f278d4e78087bc468f0b9cae3047ccff0b3c1bf5781472ffe8d3f0f62b8c3cde4557259fa1d089fd0dfa01a639216c0e32822d) (WD 30 JU (WD 73 (wcZ 0x1592e2902417070ad239e4641b862f1bfe08e25180ff31613fc4ba19f158fc47c31f813240e09bd93e207118a264cf178a811946e18c0cb964f158e0d1c861338cc215e38fccb22edc07fcf609febb92970ddeea1c08870c5e0d8ad7026f55fe5ae14f43578e15e3ac8576ef118eafe3778125e432c1d643081f247792381ffd1f8a9f2459bb4c13f8d445ef813d4fee137cfef60097019a9fdcda3e63fb01ff2477b21a956cd2eeafef37698b23d006810587803bb780b78be019d4ff09fcfba4e91cba029fb7f0bbc0f809f153e04dd4f806f61fc53f129e7dbce67f0eb544f888d26be397415f90d0ff9d3929b516d3780df9d4e59d4e025cf1b3eba25824f5a5b44cf701df94f3e15b84e7815fff1f12f63fa0eb66b69be3c6cc19d4cd54d40b69bc14d99b1659c5aaa744b85a5b998d67a02703972400e15) (wcZ 0x241592e2905c1c2b49e1b06466298279fbf2f9e7ec5be073e05e7767e07ff47f8cbf75b0c7f09f2d83af6dc107d263d84ab6c1c6d1fce4c403fe35f9c23ac7cc3b6e5931eb45e401cc4151e00f0a410dc3f0e43e178e578be25880887ca31fd6cb1ec612056e4ca3c65b80ba80d181de30296c0dd303520a6201e20547c1588100a43ca8be0720193e31fcbbfbc4c9bf533e03fc89c32fcb831f8b8bdc09bcc7f3dc3121c71e4f8a738fbf8997abb8d8fc9f7c8589fd2e12ba9e277c2e03fa2e177a51a6b5c18f832cec4c07fafe033e718a37ce97287985cc35260bbabfe8a5378e612bf8845735181010eccc07f68e193d2806831f09240e09ba8f01df4468cef19d11a766a54c43c4a8fab121647eb99caa75fc979036162ff0423503bf58c3bc58354ef8e0e94d4ee32e2f07a740f01b034eb81cc0c0eaf01af20725403118169de14031502a3801c5fbe5275ff30b86f1712da61eb3bcf58e2ad7c0355b103b2953bc759d01a760730f818720330381abe0a4ac02238153be1406ade506a038cf612bfc4267d7474ec07fcf82e7a5a23c18fc24481c137a8fc40e29e1a31de3154e34ec6a4a620f1151f2b110b52f55259c63f43810777f01fef60cfdde0c3c1e5175bd902c077a0780cf1715e8c0ce59cf84667cc3d49e17b281f523216dce2c104360c8463183310c370f0391105ef311f36e123aae706bf21eb36123f28e3d7e2c5ce09bfce1ae7ae70e186cc7bde3486367e324e776599f1b705f78f9803149c7e6629884e9a7e54623e5b832f11035fd1f68e30fe125b75b0820fdb8c44047ce476e368e6b67953ae8c656621f12adf38f0a83401484171a00f0a305bf84af68f119e23758c302e03fff60cbefb063f098b2604dea3e273552c2fd0d1c778e292634ee353298c1e3151fa8bcaf191e569ef205923be3777a16ce01cf84c0a173b83fdeb7038151bd3557c651bc1eae0764703aa81eae030581c4e07abf0a01698151a40f8b82305184d3317bc612ba9c3f7b7815ee30e2e74323b01fd4e3278815f3380ce53068e325330b243b20f33ec24c7d98bd13c977feade554ffc90c242e55d305c982f7d0ade0367f2153678781507c35dc7e83e3283e06d20320f07ab70346b1b83f032ef0601688161c00f09caefca8c47cb706de22d48608ff47da38c3f8496dc137edc622023e723b71b4735b3ca9d746327486691dd6f8b07368e8029082e3501c5778dffd6780ec78ef7db8277d1d2f12de3c2dfc3c23cf04df35761e7856c1d50ebbc290e17cf090f953c36af129f885f8bab20467047cfbe13be1c13e02de77e18b82c076250704dca0ea1e015fc61f71a09919d91c4ce64efa8a750715f80b6b71bba6f817160e1e4c3c79f05fe49d49c58798030d22c2903d184b64bbe3a189fc73f2ce91529c13be8ebff30c5f0109ec09bef6164948dc0a609e87d219e82420b28fee0a5b0298296c030c3d51d737ea8fc26c3c878e85efa9f89dfd1e5d9e1bbf81c2cbc137f4989028f9783a783248f7b83318b898793815470e3e1005a58546903dca79c737df6079f7d8e56f1bec6e7c07017fb740ffccf197df602ad7d394e93cbcc7548d61234a5f7b9b3e258b900d52098c207118e623f1ad106e563f0f897cc3d091ff4b2357871fe098581c147fd2cac0e34d5029370d9b0e6b8718c6c660f47063180018a6141a40eab6fe35788c04bbc380fffb067f1f061e132a5af8c083a8f95d8057a58bf468e778e524cd3b9a9a98c3c6547eac642db9f66cc47d26f26ccdd1c09ff8b71addc5cfe8e7ba158d9f8222d98c26fd1b0cc324072d2867234bbacb49b9c411e3716eb1006294506903d08e17731fc2ad1676ab0d29f8c17e26b07089a40c2125053850050408074079d29b514d0fcc07c037b01f2603e025c8a87d7276b116fc337a0c7e15b8e3f02fe24bc615fae03f08a860603ccf7e8301f4559e68ef4684f9410b03e664c5ac0a13fa024f3972180f6251)))))) (wcZ 0x97078120ac311482d118c60e02e0d43251834241bf8f01bf4bf1d5ffc578d12c1303b672186e1e8722009e1d92efeff988f9318cff491b573873819fff973c61fe2c5ce0a7f569e70df977fc692c6b9c6ad736e17de336e001475151840e50109cc47e4c217f7d38d8ed4b3964c247f55f4f717dc2fff0e0affc4f66c83761e138666c367e7a7029c29df0d38153e200a3b0b0ce07164623e273049ffb34e66133b83ff9897d2b107f5fb84a7e3d7e0a299dc29fe557333bbd64b2ff8c41e71d2d8c1fb0d8c001885141a40e3e11cc723e0bff3c7311ef1814788eb61c0cfd64f6f1ad29e2efd570bff09cb6f829faebc07fa5e3b7c7648cab3cf1cfc5013f31c3e396af1f8e168fa00c520b8f207a553c7311ea76051e23eb177033f4fef6a76143e94e04bf40e17fe13e5b7f053f4bf00ff4bf1dbf8e7f46a067a78e6820dc09d663e1f1f2a81f3f1f0b47f401cc4172080f6311e347c17fe1ec615fe9e77ef75dc34fd3c2efa19aceb195375efaaf99cc01ca8242281d1e623ca60abcb60f7df7653bc98b1ffd8c9f01859ffd80ff33b9f6d1e629931ba8cc9f2a71539c8c0048104c5803b317a2e4bbff45e554ff915820fc579e01dde226e1f8b05a1ad66da20e05cf33e780d141745c0d09819b8147c12a3c2e7c0c029102a3301c6dc7cfc7ee788127bad60b057f958ab5ca560bfe0b02cf5d94861578cea14a95f25bb8c4634271db82de1db80595798a311e4a88b02bfcb5c41b9118d5fc10ddf01299827fcb80bf99952d38a3531911a918494a5e679a325f753200b420a8c00714795df416623deb834fb7588813fdafba35d032f7e125b7053fb3603fd2c76e35af682ccdd33a5551a47d68e6aa001484151900e29e075e4a3c16fb647ba7ae3038bff8c0e2efe860b3f181cc3abbf0d66c8ec9479c81b921bee50fcd52f8f0cedb0a87f31aae003928283681c53ecc47e6c8e1782bfa1b398b1d7f5d38c1fa48a860a7f10f8f9cf433d2a63c238eed65791866c522dbd38e32b180062144c6403ccd18350c8360b83410433108370f0391243e14ac647edcf113d4dbd47865fc7831fc240a7f1e0a07651828e1d2b0ff83aac29a29880a6c48fc4d1c24200ad571f8f9c977895189e714d9da0f3950707cc4f9815f68e17fd38869f0120b3c18b9032a0e068c07ca3193bb268849da8ac107ce868c867afe294ac647edd411294dbd47854fa6a11e0c7f09029fc78281d9460a3874ac3fe0eab39880a6c48fc4d1c24200ad57c137f8c8fa7016f68e10628354b701fe460c3dfa0cfc16057e6e019d2204146ff365199740741d817c60e7f7201693941780ed8b92ef3b86279b1730e1f6427f86b1814f0a7e197c560b6fe18bc0e053e2b1179f7678909f853c2151918f3167e53b415c26c5c29e1526e038d3cf9fcc47d63c0fbe6521c3f56df36c0e31fe2fe8d23820fdb038d52fb617c310f0eb6f9f60479870ee3f9c17c358f1d5cc1a4716da7963f79007314547803dce4d136323c93018e0d594e301fd3b70cbe369d1305fe1348528147e8a015c528ced151274839fba38fd95c6a61413ff4a27a665d00d59ca8da0710e7311fcb422fc17fd5c0bfe1af7cb0d3fabf8b3f1f82afd5c2abfd47ad0d62ab4c39cd4a7266f95785bfe267f72b8657e642f001894161bc0e2e2958c8f6e037c44d4d80fea3c33f8f061e12053e3c50380cf4628e74acff8eab29aa620a6d23f4d1c9080a9471a0821123988fe86414bf923d95dc581c097edcbaf430d3fc0fe2cfe2782bfd03fc9b9612ec98d9c6639a7cf258f0544f0dde3f2e0b47e3f3c01b91f9226ee623d3682df837f23813fadded36187f071c1c2ffc4e0afe81f32b80af96ecd0679bb99d8ce1de03fd8e1537a907ce6e168f9efc0031282c3981cb51c70f271e05bbfd70cbfbbac5070bbca18023028fddca518b83594667facbbb381ae6531808e401cb8c74741d30ef29bc06453a292efd5a6623fce4333c22fdf96397e5e297fc60fc3414fe5e1dfa35658b8e4d31925c74232922c225b7af868a0925c622b000c428a8d807867e577cc69cc47a58bc117f85ff8917b7d617ff69c31fc7f829fda71969fc91f00ff448b35a6731a73d3235a7f516e9467f7169f1338f351bf345ff001eb4162000e7158e6f8ed11d820fcace077c8ef327e77831f921e26d84174c769674a3ba638f72a9dcdb3a91e803548202b01cc5b311ea91854a841fd0281dfbcfd84ec51fa55471f86ac2ef80dd50afabcfb62defcd5d26766dd39339afdc00681044600395d8c8f5d82ff5d870ecf858e13830e4581ef2bb6bb2a0c27dba66d3b8d933c00a01c788c072938b191e2c0bff783676305ce0e01a051d8c6e475500d5dc4c4dc59cf192642d41c3eca6490fa1328ea29a321259))) (wcZ 0x148970783413812061b3aa9a49048186ce686044b9087be112842ffa3ffa5f8806d300e07df022b898bc2b4e0c1d024678c44b80753840354d1e2701c5871691683009366a424cd65090e9e0c3c797b17dc21fbcbe21fd0d28fb837f863c58f83973c14fde5fd052e7942fb7a7013f2cfce3c36252fbdc287326fc006a10506a03ae93812061a3aa9a300601268c88499ab212061a39b1a32bf888fc6061ebc72fc796bad9820fa72aff2fc20cf5ce4cb74a6d26c31b8e11b34cb2b8e8024e8282801c242bc09fd7f07fde41f79792bfa9bc107af2aff19c2ecd5fb5728b29df35c4d466c66ca8cabfa12e8e2d45c02bce62a6f85ae5a583fedd783dec3945e04dd17222fe14be3a7122fcc5e6459169692c78d7fb5dcd773cefd0b6bf32382e7f0c2915fcd430ff489d70928295f178ee1450c0c3380c4114c8fc201cc68c1100e39)))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨F0,⟨x,b1⟩⟩⟩,⟨⟨B,N⟩,⟨d8,⟨b5,I⟩⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨d5,⟨C,g5⟩⟩⟩,⟨⟨p,⟨a2,t⟩⟩,⟨b2,⟨q,h1⟩⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨Xh,⟨W,c0⟩⟩⟩,⟨⟨M,h⟩,⟨F,⟨c4,d4⟩⟩⟩⟩,⟨⟨⟨J,g7⟩,⟨g0,⟨g3,G⟩⟩⟩,⟨⟨j2,⟨a6,s2⟩⟩,⟨S,⟨V,j3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a3,c8⟩,⟨b6,⟨d7,c3⟩⟩⟩,⟨⟨e3,P⟩,⟨B8,⟨j5,C8⟩⟩⟩⟩,⟨⟨⟨k1,x9⟩,⟨w6,⟨n9,l0⟩⟩⟩,⟨⟨q1,⟨r6,x3⟩⟩,⟨z9,⟨A0,D0⟩⟩⟩⟩⟩,⟨⟨⟨⟨E7,E8⟩,⟨x7,⟨z7,C6⟩⟩⟩,⟨⟨z8,⟨w9,ubc⟩⟩,⟨ucr,⟨ud9,ubW⟩⟩⟩⟩,⟨⟨⟨ub3,ubn⟩,⟨plusboost63,⟨udT,ubp⟩⟩⟩,⟨⟨uhI,⟨ufy,plush1⟩⟩,⟨pluspolar62,⟨udJ,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem FUc (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=59*k-42*l-15*s+20*a+34*d-17*o-5*(a%2)+244*i-42*b+52*yy+26*v:=by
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
 have prev67:=qyi r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine uDwW (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r17;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear*-r38;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 r19 r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex nc;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex nc;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-r26 r32 r0 r11;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r20 r8;omega
 ·clear*-prev67;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX71
end
