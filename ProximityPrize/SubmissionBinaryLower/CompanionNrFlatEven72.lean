import ProximityPrize.SubmissionBinaryLower.CompanionNqStep31673
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthRoot72
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthFlat70
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthFlat71
import ProximityPrize.SubmissionBinaryLower.CompanionEb64
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.afJ
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.ah6
open ProximityPrize.SubmissionBinaryLower.IntSum67.kB
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private inductive _B4 (α:Type)
 | L (x:α)
 | K (a b c d:α)
 | N (a b c d:_B4 α)
private def _g4{α:Type}:_B4 α->ℕ→α
 | .L x,_=>x
 | .K a b c d,i=>
  bif Nat.beq (Nat.land i 2) 0 then (bif Nat.beq (Nat.land i 1) 0 then a else b)
  else (bif Nat.beq (Nat.land i 1) 0 then c else d)
 | .N a b c d,i=>
  let j:=Nat.shiftRight i 2
  bif Nat.beq (Nat.land i 2) 0 then (bif Nat.beq (Nat.land i 1) 0 then _g4 a j else _g4 b j)
  else (bif Nat.beq (Nat.land i 1) 0 then _g4 c j else _g4 d j)
private def bAz:_B4 IntSum67.Proof:=(.N (.N (.N (.N (.K SQ kN9 SQ SQ) (.K kNx jvD SQ SQ) (.L kFs) (.L gPU)) (.N (.K juo gQj SQ SQ) (.K kEX juY SQ SQ) (.L juT) (.L jun)) (.N (.K kzw jvq SQ SQ) (.K kCk kFN SQ SQ) (.L dTf) (.L gR5)) (.N (.K juv jvy SQ SQ) (.K gTp jv3 SQ SQ) (.L dTr) (.L gVA))) (.N (.N (.K gVB kzf SQ SQ) (.K gTm c6h SQ SQ) (.L gQK) (.L gnj)) (.N (.K jG9 jvo SQ SQ) (.K kNC ju0 SQ SQ) (.L kNM) (.L kNc)) (.N (.K kNp jvt SQ SQ) (.K gTo jvY SQ SQ) (.L kNP) (.L ju7)) (.N (.K jGE kAO SQ SQ) (.L kCm) (.L gnB) (.L jvh))) (.N (.N (.K jGx kFD SQ SQ) (.K jGJ gQL SQ SQ) (.L b7j) (.L juk)) (.N (.K kCf dTy SQ SQ) (.K juE jvQ SQ SQ) (.L kAK) (.L gnH)) (.N (.K kNr kOi SQ SQ) (.K gnt gVF SQ SQ) (.L kNQ) (.L jva)) (.N (.K juy gQ1 SQ SQ) (.L gnw) (.L kFy) (.L kzy))) (.N (.N (.K kNm kOe SQ SQ) (.K gnr jvG SQ SQ) (.L juQ) (.L jul)) (.N (.K jGH kFF SQ SQ) (.K kCj jvT SQ SQ) (.L kFt) (.L kNe)) (.N (.K juu gnN SQ SQ) (.K juI jv2 SQ SQ) (.L gRu) (.L jvd)) (.N (.K kNw kFJ SQ SQ) (.L juK) (.L kCp) (.L gVJ)))) (.N (.N (.N (.K jGk kOa SQ SQ) (.K gTl gnP SQ SQ) (.L gnx) (.L eWa)) (.N (.K gTz kzz SQ SQ) (.K gSe gnQ SQ SQ) (.L kNK) (.L gnl)) (.N (.K jur jvr SQ SQ) (.K gTn jvW SQ SQ) (.L juV) (.L ju5)) (.N (.K gVC kFH SQ SQ) (.K eVV kOr SQ SQ) (.L kFx) (.L jvf))) (.N (.N (.K eWr gTG SQ SQ) (.K kNy ckv SQ SQ) (.L ky1) (.L gVG)) (.N (.K kzQ gQZ SQ SQ) (.K kEY ju1 SQ SQ) (.L gnz) (.L ju3)) (.N (.K kNq jvu SQ SQ) (.K gnn jvZ SQ SQ) (.L kFu) (.L ju8)) (.N (.K juw eX4 SQ SQ) (.L eWs) (.L gnC) (.L jvi))) (.N (.N (.K kNl kOc SQ SQ) (.K gRt kFM SQ SQ) (.L juO) (.L gnk)) (.N (.K gSc kOg SQ SQ) (.K kEZ jvR SQ SQ) (.L juU) (.L eWb)) (.N (.K kNs kOj SQ SQ) (.K kCl jv1 SQ SQ) (.L kCo) (.L jvb)) (.N (.K kCg kOl SQ SQ) (.L gSf) (.L kNV) (.L gTF))) (.N (.N (.K kCd jvn SQ SQ) (.K kNB juX SQ SQ) (.L eWE) (.L kFA)) (.N (.K jG5 kOh SQ SQ) (.K eVI jvU SQ SQ) (.L kAM) (.L kFC)) (.N (.K kyW eWu SQ SQ) (.K kzS gnY SQ SQ) (.L kNS) (.L jve)) (.N (.K juz kFK SQ SQ) (.L kNJ) (.L eWt) (.L jvk)))) (.N (.N (.N (.K jtE gQx SQ SQ) (.K gno gVK SQ SQ) (.L juM) (.L kFz)) (.N (.K cki gRw SQ SQ) (.K kyL juZ SQ SQ) (.L eVW) (.L gRv)) (.N (.K gPW jvs SQ SQ) (.K gnm jvX SQ SQ) (.L gPX) (.L ju6)) (.N (.K eV9 eVG SQ SQ) (.K kzU gTH SQ SQ) (.L b7l) (.L jvg))) (.N (.N (.K kCc jvl SQ SQ) (.K kNz jvE SQ SQ) (.L kAJ) (.L eKX)) (.N (.K kCe gnM SQ SQ) (.K kAI ju2 SQ SQ) (.L eX1) (.L gTE)) (.N (.K kAH jvv SQ SQ) (.K juH eX5 SQ SQ) (.L kzV) (.L kNf)) (.N (.K kzx jvA SQ SQ) (.L juJ) (.L ckm) (.L dTw))) (.N (.N (.K kFm kOd SQ SQ) (.K kCh kAP SQ SQ) (.L juP) (.L kNW)) (.N (.K jup jGy SQ SQ) (.K juF gnV SQ SQ) (.L kAL) (.L kCq)) (.N (.K kNt kFG SQ SQ) (.K kNF kOp SQ SQ) (.L kNR) (.L jvc)) (.N (.K jGf kFI SQ SQ) (.L kNI) (.L dTq) (.L kN8))) (.N (.N (.K kNn jG1 SQ SQ) (.K gns kOm SQ SQ) (.L juR) (.L kNX)) (.N (.K juq jvp SQ SQ) (.K juG eYa SQ SQ) (.L kCn) (.L ju4)) (.N (.K kNv jvw SQ SQ) (.K kzT kOq SQ SQ) (.L kFw) (.L ckl)) (.N (.K juA eVJ SQ SQ) (.L juL) (.L eVF) (.L eWc)))) (.N (.N (.N (.K gTy kOb SQ SQ) (.K eVN eV4 SQ SQ) (.L gVE) (.L gSg)) (.N (.K kEW kOf SQ SQ) (.K kCi kOn SQ SQ) (.L kNL) (.L kNY)) (.N (.K jus gQ0 SQ SQ) (.K gVD kOo SQ SQ) (.L kNO) (.L gVz)) (.N (.K gSd jvz SQ SQ) (.K kNH jv4 SQ SQ) (.L kNU) (.L kNh))) (.N (.N (.K jtF jvm SQ SQ) (.K kNA gR6 SQ SQ) (.L juN) (.L eKY)) (.N (.K kAG dTx SQ SQ) (.K juD gnD SQ SQ) (.L eX2) (.L kFB)) (.N (.K jut kAN SQ SQ) (.K kNE jv0 SQ SQ) (.L gQY) (.L ju9)) (.N (.K jux jvB SQ SQ) (.L eW4) (.L cEJ) (.L kN7))) (.N (.N (.K jGt kBW SQ SQ) (.K gnq jvF SQ SQ) (.L eWG) (.L eWH)) (.N (.K gm5 kFE SQ SQ) (.K ky0 jvS SQ SQ) (.L kNN) (.L kNd)) (.N (.K kNu kOk SQ SQ) (.K eV3 eYb SQ SQ) (.L kFv) (.L gnI)) (.N (.K gP6 jvC SQ SQ) (.L gnv) (.L juW) (.L jvj))) (.N (.N (.K kNo jGl SQ SQ) (.K juC dTz SQ SQ) (.L juS) (.L jum)) (.N (.K jGu b7k SQ SQ) (.K kND jvV SQ SQ) (.L c53) (.L eWI)) (.N (.K kzR jvx SQ SQ) (.K kNG gnZ SQ SQ) (.L kNT) (.L kNg)) (.N (.K juB kFL SQ SQ) (.L eV2) (.L gni) (.L kBV)))))
private def bAA:_B4 (ℕ->IntSum67.Proof):=(.N (.N (.N (.K ((fun t=>jD (t%268435456) (t >>> 28))) (wOV) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wTs)) (.L (wDs)) (.L (wRc))) (.N (.K (wA) (wDK) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wEC)) (.L (wAA)) (.L (wMB))) (.N (.K (wDC) (wRu) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wL6)) (.L (wGP)) (.L (wIs))) (.K (wEN) (wGe) (wYQ) (wHI))) (.N (.N (.K (wPB) (wBp) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wRz)) (.L (wN)) (.L (wC8))) (.N (.K (wDo) (wIz) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wAX)) (.L (wVo)) (.L (wCE))) (.N (.K (wNS) (wPy) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wCL)) (.L (wDd)) (.L (wGb))) (.K (wAm) (wVt) (wAK) (wYA))) (.N (.N (.K (wDw) (wW3) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wCy)) (.L (wCp)) (.L (wEV))) (.N (.K (wBl) (was) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wGj)) (.L (wAu)) (.L (wBm))) (.N (.K (wW6) (wYB) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wBn)) (.L (wNi)) (.L (wHo))) (.K (wS) (wCW) (wGt) (wAn))) (.N (.N (.K (wAF) (wVa) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wC1)) (.L (wL9)) (.L (wEg))) (.N (.K (wAE) (wFm) ((fun t=>jD (t%268435456) (t >>> 28))) ((fun t=>jD (t%268435456) (t >>> 28)))) (.L (wE0)) (.L (wA2)) (.L (wNg))) (.K (wAZ) (wAQ) (wA7) (wAg)) (.K (wCK) (wZ) (wKV) (wb0))))
private def lF:=IZ jP (fun i=>bif Nat.blt i 372 then _g4 bAz i else SQ) (fun i=>bif Nat.blt i 75 then _g4 bAA i else ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 7 9 7
set_option maxHeartbeats 140000000 in
private lemma mZc{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<=-i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (W:0<=1-i-H)
 (d9:0<=-H+e)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:sX o g m)
 (Q:0<=k+2*i-m)
 (w:0<=-2*d+o)
 (e2:0<=1+2*d-o)
 (f3:0<=y)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:Dh a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<=-d+P)
 (wa:0<=d+P)
 (c5:ae7 i R g P a o m y)
 (p:0<=k+3*i+T)
 (s3:Go R e π₀)
 (L:tZ T π₀)
 (d6:Ip a i m π₀ e)
 (a3:sR l i m)
 (b8:CJ a i R m)
 (I:NP b m k i)
 (a5:bZu b a k R)
 (c:AU s R zd T g₁)
 (b4:RY a d o R g g₁ i e m)
 (A:MR g a d i e m g₁)
 (c7:Dy k a R H xr)
 (b7:tC k a R H xr)
 (b2:AD l a o R g yr)
 (B:tO l a o R g yr)
 (J:BL a o R T g uu)
 (a8:GC a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:DV a o yy R g zz)
 (n3:GH xr yr)
 (C:Gp yr uu zz)
 (q:0<=1+yy+v-g)
 (K:PD yy v g zz)
 (F:CB k l s a d o z i b P)
 (s4:0<=rA)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (h1:0<=rB)
 (e0:0<=1-rB)
 (c9:0<=yy+v-g+zz+rB)
 (f4:ahe uu rB)
 (j8:oS g)
 (n9:oS H)
 (q9:oS rA)
 (f6:akl k i)
 (r8:0<=-d-2*R-2*T-2*xr-2*uu-P\/0<=-2+d+2*R+2*T+2*xr+2*uu+P)
 (g8:aip k o i R)
 (k0:0<=-k-2*o-2*yy-2*R+2*g-2*rA\/0<=-4+k+2*o+2*yy+2*R-2*g+2*rA)
 (j2:aql k xr uu)
 (j6:aEn k a g₁ rB)
 (n6:0<=-k+2*d+xr+rB\/0<=-2+k-2*d-xr-rB)
 (wj:Ha a e i m k z)
 (we:0<=1-i)
 (wf:0<=1-b)
 (wg:EZ b i)
 (wo:ace e g y)
 (wl:Gk e g₁ o d)
 (wk:Ll e g₁ o d)
 (wt:Rt yr)
 (wn:0<=1+o)
 (wm:Rt s)
 (wq:abp a z)
 (wh:Gv P d g g₁)
 (wd:aPY R T)
 (wr:0<=(0)-(2*R+2*g₁)\/0<=(2*R+2*g₁)-(2))
 (ws:0<=(-2)-(yy-1*g+g₁+rA)\/0<=(yy-1*g+g₁+rA)-(0))
 (ww:0<=(4)-(k-1*xr+rB)\/0<=(k-1*xr+rB)-(6))
 (wu:0<=(0)-(-2*d+2*zz-2*P)\/0<=(-2*d+2*zz-2*P)-(2))
 (wv:0<=(-4)-(yy-1*g+g₁+rA)\/0<=(yy-1*g+g₁+rA)-(-2))
 (wc:0<=(6)-(-1*xr+2*P+rB)\/0<=(-1*xr+2*P+rB)-(8))
 (E:ak5 P d)
 (D:dSB g₁)
 (G:bZg e i a m y o d)
 (wp:aen a z)
 (wi:Gc a z)
 (O:UX o g m i a R)
 (V:GB g yy)
 (S:0<=74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v)
 (t:0<=21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v)
 (f:0<=38*k-6*l-44*s+10*a+22*d-4*o-10*z+131*i-15*b+8*yy+6*P-1*R+4*v)
 (u:0<=3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v)
 (h:0<=67*k-11*l-77*s+18*a+38*d-8*o-18*z+234*i-54*b+10*yy+12*P-1*R+58*H+5*v):
 0<=70*k-13*l-76*s+19*a+38*d-11*o-19*z+242*i-31*b+4*yy+12*P+2*v:=by
 by_contra! wb
 exact IntSum67.Ci
  (ebd k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   kpl
  (jP 34 (lF 0x1f2300eae63a1c0c7d34f2269e1c7257c134f6495c688b1a1b43a1346df51b373ea5bb930603fd34fbd67c11780d2a488ae03cf403069c9e80006046454017241724223c00022c88d49b0fe564ef1009234807a03890006be9c09e8222249d118cf19e46df59b0f490b9c900ff4f7ac11787207c601d3aae002e504e8005e004ad59001ac00206402bc23015022005e31c83ae31dcc26988a303b208c32c12c2cc11432bb4f0c79c3fc72625d6c32c117c06996404901dd00680174002f00256800b9005ac18e100f57349102c582e041702b8818e4e01f00248084576c7863e6a7f88478c7733e32d865e201ca690150070022f) (jP 34 (jP 29 (jP 62 (jP 60 (jP 76 jGx (jP 58 (jP 45 (jP 86 (jP 33 (lF 0x233081037fba03a3c416e123c5af07636c45b8fb8d5fe33dbe70819c177b3b2b5e05d8f7744707ed1c802c82e4103106ae1640c41682904a610207ff2dc0985104478bab3b762dc78869fea28e325fb6a2df5602ec713a1f02e11) (lF 0x3900542b4905c827e0bb6569181a43686505a0d631e82ab859215a0690ca1841682970b2420621841682904b20850564b8fc17649082284107ae15d204138b1bb29b6fb6b91fc705be0c85e16649ea302ac95858585804d0a21342684d092841142083d0520b41ac2145a00c138250724f)) (lF 0x4639005424292b45c829211b5c84fc176427844d908105a1f6d240180dfba04dd51715e1ca31462959d7cca573d711a7fd4e3807fcfc11fe1c273e203bc4713c328490eaf4155c2c90a4846d7480810fa1243082dec02e055eb35a2e9d66ba451acd68f4d8501e08cf8a33e3e213804c044cb42b7cd77caa4ae3d1c15566b02bef4d822f01a8495198074282aeb290920f33c2257298428811021f416d9490790920b43ac2145a00c13871072708181ffc1009c2d22ebe547c39781181b00de3e91abfc73db3623f6d7c0bb8f4ba2188f68e40164ad288080dfccc066737144162083380d026816b0b73a881a7f5319aa770b189bb0e7b19d5105220077c500fc3283d7200a610207ffdc04c2d05d8ca4785970220ee3e834ff3647192d994bb611f6d8c9a3a2086e4f)) (jP 33 (lF 0x158e5195d25651d21382c60a52d2e1e9727844c7490ada6e8016bd7048059867f0110594093b62c19c13f583301099401858256f351fc02c84028900b52016b276e20187693170071522942aae12c0d7ef0077d03b2328b07c4a1f29b78653c24ba029f39459b3f8df8cefc69d6839ef2a87c08ce328be80b2aca8ba03c3945c00c138a11823a8c2851adee6e3f0bcdf3127daeb022f090670ea1f44c82d0e2246baca4a3a4270c4400607df2681481163f7092b049583254165144d5479020b131a8fcaf212b8324c5a5a481e663f72481745721e52d209e9727844bf48006daea3563d584aa0940a97bc48e168182ac44d06f7c4ea3af79b5fcbdb15402a06d5c37aebab0140d5a0645efe8bc3fc7490ad15229710206bf38270a6a47d78b11c238730c7e5b8fc0242294d5f9e976d4bb84c067e93f7c5a23e077c4e1dcb10281af8381dc24ca3bb00f24fdaed85ddca9ce7766cfdbc29d63de3233803018e8cdb15553f68776077c561bc1a8a1608ea30a146b7c6e3f0bf622f07daeb022f08c6713a2644a82d122c202071f6839309432ec658e0db60220b71d43357f464b66f6b42d382397a4ad8c174350fa250be3200838f23384c98a4472eabf1c86eec5357e2397ee84466031bc46d7540ba6c503be228ae45) (lF 0x5646215749215949120036eebccc75412032e670a3051874245d474066aff1c95be2256c42216decce56672203e8965788105a2d438c9230c57219224006ddd78cacea824eb2ca79e7ec1b81ea3a759aafa5782392b8ef9c70f3f8047d6cae925704a7913afa2a94e1c6ca4ab9c85e8394618a3043882d72ae4242b2928e90824208aa25676a26d7edf42d854c0067a0d13e0d44e89912a0b45ad9490bd12a0b448988081c7b43931286bb1ac70db60442dcea19abf4696cd6ea5ad169c23af4ab63450c0ef8904ba146594821394157480b90b3251c2044c8710eb055d202e42cc90810e21d45a87d05a3200838f23384c98a4472eabf1c86eec5357e2397ea975c2233018de236baa8c503be228ae3428d006dbf9334dc0c20a11e57))) (wGj 0x2a1020d3004dc7d681035d21d))) (lF 0x2b231d0748d598727440ae1ca8c0546cd75a4e0e11bb383846ea30151b2357bf010f048b02df8438ea986b2d11dc24bff092ffc23482ec3501128424c6b19ecfc61d2b357fe857467f85210228943da88ee44c35f408296507301c68cc0cd0421f)) (jP 46 (lF 0xf027f000690c01d5f0936f60301b012cd37018030012309907064d560d80c4c7ac14a778a53b0d803162ff1c1fb4080c9e86ec065c9aac929dba041cb2c3c80eb530e988800d7a5adcd3013498d5409a612570641b04d3124a83aac26aa1b5500bf8dc7e529a98012b80cd52e699720d91aaba3018e84f43e47abd0f91ea0863261d074b9005ac4fe000d21803abe126dec06036026300606c06249aac1b01898f583d460254200c018269b82c018aae38d4fd9075da043f6032e4d564600dd020e5961e00742427a0aa3c6c9e82ac80f10fa0b5e82a8f11db2a4016067e8b0c39e84b92ae58116197070d06f0511e86e0c4b9795cb0c350dcb2d3b1b9f3e26e44ac4bb3516182e55506f4b9603be3597e27) (lF 0xf0ddf06bc312ae739fd7721a337e22337d861df8c7dff023a660bfd3c1b91100db0b0efe230efc661df94b96f383f21ca42623eb519bf5dfe9e430effa0452b2c3f80eb51930e83a5090ab909f888b9415948470811321f41687520a2d518808fdaeb27e222e5042f43a90505a8c40460c9573f1117282b2908e9c163242b652d27886c7380a921229450920f619336bf560512a4082df8326b8990fa0b43a905462023f4388ed98588140cffbc4ee136522b36b0778369aeb862b9538f6c67236bfc25466ee21706f781b55b4d11581df1483f1a3189c007b777652262ab82ec18021f4c38f809130387c1d91095e13a98bae23a9c5d31bbfd6fce4517a44c1d929c3e4e9ba3019e46c405b0801c0c7d032c980612172a176359381032c20cfc10ba4b0d854ddc5086085d8e176582d8dcfecfcefc400ff40cb042eaa0cfd217603be03da92e3e00e51))) (jP 62 (lF 0x261e1cab902b0728cdac9e243344c5d2307492defc021e048b5a10e344a3d64d11dc17400ba004690251eb09406a48da74d4ffd08829e4a09dcb04f67ebd11de2020a6911840719a8c05494d646125407401b3c486b872c111d232e8036ba789091d8223a464669150422f) (lF 0x5c788c984040435534000c19c311100a0ca01210c0074703190a1ddfc184fc423d0d9073402e926d7fe9c1c21d04cffae909e27a6438b6001b6430072afcad7651e1dc51e1d2108e21b1ac4447877060915910216061e4c16bd671627bc3c6b18b71731c1fc40681a2671a8f0eebc122b231ac432042b204e2b2c4580e365e0016b430084afddeb651aa5c51aa52185621a92d4446a9705fd5182042e26139c16ab1316158c3a4b58b6d8f1c1fb37601c1271a8d52ebbfaa32292d43810bb204e2b2c4580e1f5184800dbbac957155333071c02ae09d653e0ac11750ce78ed825c6a3eebd458db38f2aea7404eb26674513ddc8540002e5b7b02647a0433e1c2142421195110d2c404894086e39d511e220638ca88e52068d47d031f88dd8267108880ea8429440c704371c951174763bdfa6001db5da33b1eae12ac826869c0d1e006c070f04ec49582b0624d824f0b9e14e46eff83664ea1572dc3c89c745a39c9c003f65de4e54cabc455d026c64e4647c19141c3ca95c360c44dc227c4e7c49cce17ce5018311caa957af87909cf4058165c6501c76b2f11999621876200500dc25c0485e2e2220d0a14bc52cdcf9ebe007f99dcba580ef8886fcc115042f1315c804d49aa356345600216860282ba032fed1c31c0470c6883a00de4d40470c7260f81811c31c88379e14d0f11107418602541f26b17bf346a7e41f9f7224197a3863af07c0c8f26ae81382cb11803cf13d322735d10036bf24530a38f78b0178a42c204bc5896d1e08b9f32c202b0892d111a9fa1b3dc1320acbcb6f165db47a1721f203dab263300ef428988019d7f83e981c11e24080deec12af452af500cc58488b81ac85c0c4719957af154f90eaf58a9b799a8fd572f884660157a00ee41bbddca5572c1590b9157aba045eb304580e4d410cc11504231))) (jP 29 (jP 35 (jP 62 (jP 87 (jP 65 (lF 0xf0e40448cc607528207) (jP 56 (lF 0x1e1c86cd9463a0e99240982a23b660a88ed0e330544689497429ab4e4326ca7844cc21212114516a514a2821292e40167844cc1450422d) (jP 58 (jP 60 (jP 45 (lF 0x2e39005ac2b284fc1764a61090a7844d916d29276001702bf9db182e9a76c53b609db3a998942841e259db2336322652114894286afc16c05fc0b42db9c6ab58ceda93b7d4ed81cd86a1403be3923f654c214bc949042594aaa1592139005428c927a2eb3c22662b0acc821385f8548108148b90848788460148787d1da1c5e8b8cf0899892ac2b3205b500b69916d2d2594688612c2575c802d61592aa49) (lF 0x1c864d92e5615942429298429e1125b45a8218c0e33059468c93f0db002bb61a5191e094616478170c148e61e401e85843b0078c42b464792111b939e41c0fae105238055415d20a7df0dc3264795bdc0912643c8e8ea97cf08917b181c662989801dbb698f19a83ac86e26630a6f2f30e280dc236e6dbfad13424e05cf85a926bd4a1c1b3c117c4f49cbc8d12ab585650909ea30ba9719242989e1125b4c08b52faf5185d4b8c94c4f08917a604be95529241)) (lF 0xb8e4364d4a0390d97a3336531253c4850908d49a9a034b2464684ce8492ca604a4b90d97a3326565253c48662b0c6995302644a4d9494c4f121ac31a624c098529237)) (lF 0x23074d94f121987840721b2f5406964ac170de9713726d4d8b90d97a5ca034b25686f6c0de9b936a5c4d89ad1a26801054d5fe83aa0cf4099fe27)))) gTp) (lF 0x2e3c4f1d1412b55c70631d074c1390c9707e590046037fa6807ff5c12ebdcc170eb8382840e5b0d25438033099ae8a610849100048639befbf85aeb375c9305c01d49fc60fe3822f1b13f40b3c434e2875987435b04e43267886b821212120116b6480500a0138a7f468c9391103d3f0b389f80a125203682e9bb841571c18c3f27d4f8cf1ed38a7a5c1e278e89e582ae382b518e83a5e8ba9dd7a3c2775d0a6a121390053b2585c8029d93ab3cf074648e69c938a5f)) (jP 62 (jP 60 (jP 79 (jP 87 (jP 65 gVE (jP 58 (jP 45 (lF 0x17262b10aa1213900570427e0bb645b4a4a2942364e4015c230448131e00d0ef3b82a6dbf79ca7a026ccf155ab03e087c2e53d0ca11032e4015c2310ea19422085c2ca6109c802a13d22542ac42b245b63038a190c2f4896b10ad92212e1435506a3e720e1528179d061477200b58856310ea19042575c802c64c562154223b662b10aa111a251) (lF 0x4c212156215b242702da8445a819b2ac42a2f6b10a819ac42b64e0e51c91214d2945256491516a454828f51cd34a512454828f51ca3539e6d7f10a662035577a51220066b90d57a40f7c6f3b8d2e9807d805e378143f98bf338ab5d0cb32b0409235bf5cdcae45ca89fc2207bc0f3b8703df8089ffa1d24039d7e4f1bdd022e59720807929090173648c516d923145a5f5088190423f)) (jP 76 (jP 70 jGE jGf) eV3))) eVW) gPW) (jP 87 eWr (jP 79 eVW jGJ))) (jP 46 (lF 0x279e0e89cd784d31930b55c98609090909d074a4d286a7c41bbfe99cac19d0515fb2b244250d4f88351f25a672f3a0a2bf2494438ba0e949a1d5328ed9882ae4c2e86b569090909288b5b2724baf49652aa5149ae0864e29fd1a239) (lF 0x279e0e89cd784d330b4e86b509090ab930c139271b22da9b4fe8b5ae4c30564e49c45eb92714da7f6b930c1392714da7f5d0d6c139005ae4c3248484e08518770017b719cf67e4a3d3033f0603833b096f60bff09af808f4c2d6443760c510ac388f49c552c6eff483cfc00567e4a3d3013b34aa50152f91bdba3b25e865149c53ea7d4f49fd0423f)))) (jP 35 (jP 56 (jP 79 (jP 62 (jP 76 jGx (wYQ 0x6cda01360418d0294d97f12dcbd521d)) eVV) (jP 62 jGJ (jP 46 (jP 70 (jP 36 (lF 0x9878b64fa9e6493a9c91a209) (jP 60 dTf (jP 91 (jP 32 (jP 73 (lF 0x10d0d310ca55d0daa911a304a2546c128950a0f) (jP 73 (lF 0x412898686985323454ecc2991a20b) (jP 88 (lF 0x21a1a62a21a0944ab155aa8468c128955304a2662a152aa11a215) (lF 0x58412898686b0b0b098b48eb8a25bb0cb66c17ec744745800c13af9593510cac57aacd8e5e2bb468d1542e95cab86d262e2a21a896ead95ab1d696f885506618b70c5958247e91240884d27a00855d4e035e6724232e27a4e03be202deb4566ac91a2146a2621958ac51a2af554d8582c1b49854a34428cc542a557a3461a1a62a21a0944ab1572ad468c128955304a2662a152ab51a25f)))) (jP 32 gPU eWa)) c53))) (lF 0x92b64fa908124804f001b00136b3b6d63e0b1cb53092471178e791c166c26bb8ae81a6fac6585e2d4615946eb1f4c8e0f81c3c9f12987a2fafea0ada2805ec9e9001c031f9eef495621dc581b2fac568137eef099a2c3a1daeec4586bc2020309603212460265a35b3003a2b01155d907398b209b8d26dc440c56469bfdcb322a1311f5d15a4c9877192cba27a4f5c60265a35b3003a2b01155d907398b20e84cc6dc23c0e21491a6ff70f719cc8107d15a4c9877192cba28a4e1243ea750e219)) (lF 0x78b64fa4a82a521c9588556817f0f04ac68e2820f84034060a0a8d27d97c083e56a1f043913a22b0f24b4435d0a6a753920b)))) (jP 46 (jP 32 (jP 65 (jP 79 (jP 62 gVG (jP 60 eWs gSf)) (jP 62 jGJ (jP 67 (jP 60 eWs (jP 78 eKX eKY)) (lF 0x7848868c9290b69c9032866c3714cd758fe403fc09feae39ce69f2c43e04abf7db6c0b10f888870910e402fc65938e82214a5464be6b3d10f52516ba0b60389833bc255fb814f919af06197f10c77f2b6c0077c09b925c8e01d9ab556b2f4ce598b0d0fa1c642d8ca72429ae1aeb351e31c0a3fe89d658c0f9681236938c4404813c9104671ded39acf45853d0fac3e5029fe4c3a7822f141976b2d35aac9495858584e34969b0cd4562c33515730cd4556ce34969b0ca5671a4b45643192520f4ce569a0b3d0fa1c54ec846495b3f3d3399cb860800813fc4e62cba0b8714d049bab5f5d5256a864df9adbe68fd976cc6cd34265853722a77334a98b30359c696020f17d8f66acc596b290e2e48d592b213aa5f)))) (jP 79 (lF 0x15c925f231e0f2ad3754cb30f0795b28d1746e2e518b4db5e094805310206be9f09db97160050f00360c0d604a3d8361eb785de56e93f4bb0d7822f1019fb28c24b3064f1250d0d0cda5b4b696d2645b2bc494919d092615b28d129231) (jP 62 jGJ (jP 67 (jP 78 eKX eKY) (jP 67 (lF 0x2d3c4e5b3d461756fade5a4e31001d7a5b6849c14d30479be929a1b1f7c66ab00e91e0298c8140ca20141b2fc66fc095e55343c2ace45679334e01e6fd252e00d67c85343e81062cb8f40390d67a0d) (jP 91 (lF 0x8c929c6927c88026b99e5bf9c8b1da03044b5600613f5542c259d02ae42ab00d37dcacb263f05db987d441648a4c11d466b60860f22b03a3334e1c521e144a814f20b) (jP 25 (lF 0x9078b48c741d2f45d6d1cab9198b2b472ae45c28d1b28c7a2eb0ce35c4cc4338d712345c2b812d221) (jP 60 gR5 (jP 67 (jP 71 (wCE 0x38c181479b52b0a54980f44291af252397466e3d949c1315a8ee996a28e0ffc4d7974194019f) (jP 72 (wCE 0x38c181479b52b0a54980f44291af252397466dfd94a41315a8ee996a28e0ffc4d7974194019f) (jP 78 (lF 0x5a463d1758e741d370fcef6624a51dcd14859533b5762ea5d2ba10e23b5ceb99988e7a6fae8f06e1f9deca3b9a290b2a676b24ec5d6ba974ae85ceb991a2c0802057f371bc415421b427305c0deec26393351fee2e0ca47b0e69066e9a928c2c190e128d139ba28b6e35) (lF 0xb87e8e77ae6642d1ea30bab7d747831d4cd7651dcc93d98c0e330f6468bc5a66bb1d616161611924f45d5ea8717a214631e8bac93d50e2f45d1e6bc974372f25e2b5966a39)))) (jP 72 (wNg 0x37186c0a3f063179b86160a4e43bdbb374a8e3a4df9b9fab90e1e2e141a3e706a50b86cfc531ec6e019f) gVz)))))))))) (lF 0x279f20969e10231f0be16024350231e1f0be5787c2f94821b509e97d4182a823fd2564678af930807dc05640b348274d87e2fd92fa52b80ffa73008786b388acf45571de23101f0b0140864886b67c2c154ebe17c2c04ea9217c783cb055c9256a31babdd7429aa1b9d126abfd426142a502f3a0c96e756b924c13a3717278252b4db402d94612598781cad946894962a49)) (lF 0x7c9eb04bb465dfcc941e0e6090758a06ff85780bc041e2b20d91158264c20411406c108e9b0fef5b99283d4cbc197c829d179cf78413055c9256a31babdd7429b187e5ee9f182ae214152d02180101a10024a623f8806261131705823a4835bf33c0e94a84e083045f10d87746e2f080e44a630928e5722531849662c8ca4a7890d01a56d26464a7890d01a59233a124c29491a2b5653c22661b2c63751a2e4db4a4cc11413846ebb946abeaa84f171a9ea400ef8030a488520382162a47))) (jP 46 (jP 79 (lF 0xf8e1055c925e134bf148784d3181d4a0bc26941a7160ab924b83a3ed7d2e8fb5f4a44c77017815f7ebed76023c764845b4ad389fb3c0744cb93a3643adb45de6c3f9af548fc0573f5e073cac07dc8f35e08b80e49c98ca03821781ea95bc2f1413960c379befc2b8677f80047f095d741a23) (jP 36 (jP 56 (lF 0xf9192520f080816c9f584b01b64fb04fd594a750fa1c6d93ea7924217) (jP 65 (lF 0x203e463c4820435b421612fe58087d0eaf10c816d08584b017f324504e49217c868c78b690a081b0cf447802f01bf1d3e03fce3285e521c15e86793a8035f8e502802f393e51d3e1a2854c790f0b377f22bd0711cf2e15ef221dc3c20389f045e373cf01016420cc94a40182a1c5fe87d6521d6da428206bc433d41d8080b210665200c157fb24504e4bc3f3a411a081b0cf50260202ca401ac47059f280371d2311e9397b91a6902be7cc6e23db75db1b4ed34e725ced33fb8a8a5df417b5d47f4500446e4d4a0cc18faa078f710938b9b3b040f01eb4171f4078187f918a90e35181116103fe28c86ecb34663805587784111fd695fa2844f414ff99ec880ff2c3047f9de057cd086f844f01664171a8077fa5b53cdcff900032c808bbee053cbf92425b) (lF 0xf880f518f0e48d4ee009c06fcc2fea1cc13969f07d61a6ccd100391d3fe49180273122630bca6ff2250cddff4c68a18e9b1cdea3ebea5005e5e08bc684fc74016037e467cbacc701018ce99744181947239716181c8697c8984ddffcaa170e74004d40797304882a5d030077c5d7de0ead5b4320421206240d7f51d52db60c65332109d82300da8095b424210a3a5a97db30dbbdd41c413fd3da099dea2a71c3d4a421075f0187517198077f270f5e5a545001510300c0c684005c087841a6250016094847cd27d2f4410b5256933008825c93a01c4b3a2a80f0cf16c8108580c1a2f7929405402cb305fc52000c8080846000341805c69be259242192a4bd25208023c86e80722cd8a203be57f36c9a0b3f2294e36864d936406dda6200f3b6965d049b5dd30f872c937699f62980cdb3d9132067bba6557864d06c9719b76103e32bdf18f0fd5c0a7924223))) (jP 32 (jP 56 (jP 91 (jP 73 (lF 0x8c0e2f104a261a19f2194acc2911a248546a8539211) (jP 70 (jP 60 dTf (jP 65 (jP 67 (lF 0x7c9092b0b0b05830a614c295332561616160b06d15285184b09612a9924219) (lF 0x8692b0b0b07c90b0b090873691cbc61a16af58e5e30d65651061ec2d5eb44ba570da4843986a146c2c2d23978c32b15eb1cbc576d12e95c3690d4289217c9086862b161a16ac5242f9210d0c55cc342d572485f2421a18aad8685aab490a9953a51)) gPX)) gSg)) c53) (jP 67 eWc (jP 65 (jP 91 (lF 0x928c61af10cf93925616151136c2c2c23a9a2ac5159ab96d29a2ac510a2af6a226ab5a889aa86414cdc2995930d4112567d29324c0a0c39919b950910c8d2938c1a4f8a1b0601702bf5352002212e27a48077c467fe2292153aa061a3038bc432959c7c522486229c951a3b) (jP 60 (jP 70 dTf jG5) (jP 72 (jP 70 (jP 67 gQY (jP 78 (lF 0x7c7a812fce90461acaca20da4c504498ca3461eca46180a089317630002cf3f3108974b22979441d370681499a7fe850f0f8d47835cc9cb25d51a0bbc4381e22c592421b) (jP 62 jGJ (jP 92 jGy (jP 83 (lF 0xa27e86b2b2882e9046924ed45a3d409a09330924650c3d8faf5025d208c05249da0933177048020a7f115ef3d161947e34d0520dbd2bb71692a96a87836e3e542d33ee42c8b75563d1528d97dc5de6fec3158679afb34a71d06359c74b0207c07294607d01e824ad43a4117a81301092471240304ffc4b756b3c7348685017fe471db291e9e190aeb49c5a47dfa3d4ae5b4d296c7432b86209f385cc9a7ac840b59e3296c207c6b7be40c7d8db0d236d1f9d208d45a489a090af5026029080b3e90d2314718a61228842b7b687395479cb4d27846a4088230ccc63d26e53750038e2b9284077c5183e059fdb16c618d70021642d24b0b2ed16728daeb08d2fcdd5b0160d4043d031aa7355e0978fa22c077c5283e40c7d8dafd40ed1e63ac718da49) (lF 0xa2a08698b30652c348da0927eb47482351692f65cc55748236550ed1e6525ad24b120b3fd410c34d364301394b6cf147b29c32ebad23f1a4082b8ab96fd4c66b9a79a72824032f1fa2ca075f156178ab2b636ca994a23)))))) jGu) (jP 67 (lF 0x118f9254138f532569a0bf5c5160167a30637b1864ca808e372553a2c0825f9564cf60223e05538238e6a3ec2010a6f618a4eea5b50a11183944bc0e8ba1edc72422a9c0ef8e11bc90c810a40a3c9f227b6a4f893db027b6f4e0eb3e24678a7b649e03d1b04f1075489a250646bbd3db1324b519557d113c04bd3db99f03d538ac525a700ef8f517e10e055e8af6ac0ac23ff259a87ceccd0c082e051a0b8282726c3e2fd447d6bde915e52bc0ffe0f8487c6188b340ef8bd13c69508b02af35b93345b04108cce48ea65c05c0cdb9405eb01d48267504726c3dbdf710b332635bc9dbc0ccf194232f1ca223a81df19e1f892ff43892153a17) (jP 78 (jP 62 jGJ (jP 80 (jP 72 (lF 0x7e8c927a9cb650d65106d1d074cc4958585858584e1a89c2e055e1e4cf2878b3c0ceb450c4f15f0e7884011bc040c2818239a0d3fe88f3c81e5213838097e7a51432fc7dc48a03be3047f38670ce19c30e476c3d88b33438d93d4dd749b30d65106d24a4ac2c2c2c2c268d1544a461809ab05572ae19a334668cd18733461ec4599a31e2007d752df7aaf78917fd120f0269e5bd101d4d71a2ff9d07bc7aaf1a824367f545f04afc5fd1f32ccc18bf8d48f2534fd2d1fe044981acfe47a23a03dab304080e45) (lF 0x868c7a9cb24fd6565106d1d074c6587ae83a676ce90e2f53c5f9d26cd959441b48cb0f676ce988a21)) gRw)) (jP 62 jGJ (jP 83 (jP 72 (lF 0x3f514f9b48691b254063038d01a0b092b08ea4b0b08e9f2be428cf99eb493e67ad2474f99f33d63038ba1b5b2b28e8eb0b0b09fa1467ecfd5f33f61ec7475858584f90a33e67caf99f2e86e6927ccf58e23059fc7e10e1abf1ce0b35e406e39d7f7b8e7966bfa58dda47d1b1bc15e5d3ed47c76c087f9d3a3c72f8fd8b200ebe2f48e45) (jP 81 (jP 67 (jP 80 gnP (jP 63 gVK (jP 90 (jP 88 (lF 0x74373651925648484f532692a217a9934961e871a4a434763249ea64d190e2ed456a29288d0d8fa21) (jP 73 (lF 0x8c0e2e86d6923a3ac2c2c290851a434857cd21a3a11) (jP 88 (lF 0x3a3cdb2b24242a4a88692c3da320b) (jP 71 (lF 0x232ca4a1cbd4c9b874a53654c61ec69a5b250e5d294d2521a3a15) (lF 0x4647585859494397a99370e83a6ca98c3d8d34b428d93d4c9b8b24242a92886a4c3d8d34951686af9b0b08e928736570f54e6c9090aa0a21a830f634d25c53d8d34357c851b28eb87aa736484854d510d3587b1a57cd2521a1a4b))))) (lF 0x24aa2d244c858fb181c5d0dad253da3a0d)))) gQ0) (lF 0x5c43593f594418c927a9934927682a8c23e08012be791f2a961315b3aed84c101718910c06234890ac2b8c79a7f92d1824ec72ed04c56c0523a9b7d119c638088bd18224e08924bea054c010c1c90c0e8ff27ca10e34149276a8c27ce48027827ff59618f1cacf2edf050c1f8cc11c56a7f035fa15b96d4ffcf4e8eda3fe612c0c161405dbc3bf3d071631367971f53fc18bd80c0fd8d5b2bf3608f4e03ac14075050c1f844f812828c93a03ca19d2fd1924f5326924ed050da9a1c682924ed0d927a9e3535d0dabd4f1a9b3a6824ad058d237))) (lF 0xb892a0a28698b3061a46da54483f5a4bd9734264aaac398ab20fd6165615118f53263a525ac94398eb0b0ada146b6af99496b250e6c9d294d6987af55963a525ac94398eb0b0b2ac30f428d956187abe5d294d5d8aae8f36accadb27437356656d0992aab0e652ca98d259)))))))) (jP 91 (lF 0x8c927c61a48438bc28950209) (jP 62 jGJ (jP 67 (lF 0x169ea327264ce590a0789ca6b8acb1a6429ccdd892435fec096f2b837b4b9e9078ff1c700704bef49e06cdc60abc090780e990460a2d06cbf81fafc0f085de85fbd2bff817df5177e43c0fa034cb2e3480e17) (jP 78 (lF 0x8c86ae3115e21ab8c4550209) (jP 72 (lF 0x4607d7886a6b8a27a812fd950605e0a017017fd4b0608fec588e080965998337cb7d03fac4361e3ce687603adbd5a5fd7af00eeb6a4895770b0e15f0cc58350aff34df3d540f0773ae113e041ca2e4380f65255d651068262c7595b2b63654d7504c5928eb2364654d8d91b1a6c4d33f5c5818d3615fae2c0c69a2afae568e904681dabac758016fe2ac838282301b19cc570dc3c259d660d9a77c9ab55047808820699ccceaa0cb8cf4b0075f00e451a1500784af2680b7f1a437cedb3d82fbb8eb00ca3d03ff976deca5867b92fdc3ddc0c632d4bf8fdc13d0df0fe9e163adc10fcd3c2e6561ce7006af05f77199aa103e3ccaf40ed5d63ac712da9e6e7fc8000479045df50243) (lF 0x1e21a9ae28aba41e1c3b3c69470fd20799b89766895203699f8935e8587124021be23f498e7a7e80bd02f861955840fc059d8505801c2cd8d91b1a6c4dc533f581b0afd6068abec85a475057195b1b53516f63ec6493a0e97a9931d6e57c8717a9e31d616e5d0dccc5b91a2be5d294c25b5b4b411d5c656c6d4ad5a1b3ae94a6ba10cad6da9b4ab5686cec71ae0b2f49b89af52717bc02070c592980ceb898c0271e1c52f701f805320e211694d47ce7ceae8c59c81e97702ec0bdf2263a2e8ff516663ec6970259))))))))) (lF 0x8c82707c5a7840b92c0486a05c95c1bda5cf483c7f8e3803825f7a4f0366e3055e0483c074c82305168365fc0fda177a17ef4affe05f7d45df87c0f11e07d01a65971a407242f92520f0816c9f582b014ea1f438921787c9040b6b8ac158087d2421d5e209c102dae4b056036c9f544c3205b485c5b8ac1580be48205c1602817058092150243)))) (lF 0x3e4f3c245cd7e70200000000ca75f808ccebb06025d5a83c5093c28711809d0186210d424d098c182294d87e0fc1b095da8560fe915d010459e19007b64fb5e80023208832c9b551c9a6db10d36d5fb5e0c32a70c5bc0759001a6db1c6ee311342f3126ad0fb5e00466353f148feb36286083e69b6d2a47fc31bb8c9ed7ba049cb2c4380ecb56886c948245cd8c741d330fc175968ed987435a9d4689103d053737bfe480a6a03682e9b9e9784d2fc67890d72497d229))))))
  ⟨⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨d0,⟨a4,W⟩⟩⟩,⟨⟨d9,⟨a0,j⟩⟩,⟨d1,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,⟨Q,w⟩⟩,⟨e2,⟨f3,b9⟩⟩⟩,⟨⟨b0,⟨b1,b3⟩⟩,⟨a1,⟨n,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨wa,⟨c5,p⟩⟩,⟨s3,⟨L,d6⟩⟩⟩,⟨⟨a3,⟨b8,I⟩⟩,⟨a5,⟨c,b4⟩⟩⟩⟩,⟨⟨⟨A,⟨c7,b7⟩⟩,⟨b2,⟨B,J⟩⟩⟩,⟨⟨a8,⟨c8,r⟩⟩,⟨⟨n3,C⟩,⟨q,K⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨F,⟨s4,d7⟩⟩,⟨d2,⟨h1,e0⟩⟩⟩,⟨⟨c9,⟨f4,j8⟩⟩,⟨n9,⟨q9,f6⟩⟩⟩⟩,⟨⟨⟨r8,⟨g8,k0⟩⟩,⟨j2,⟨j6,n6⟩⟩⟩,⟨⟨wj,⟨we,wf⟩⟩,⟨⟨wg,wo⟩,⟨wl,wk⟩⟩⟩⟩⟩,⟨⟨⟨⟨wt,⟨wn,wm⟩⟩,⟨wq,⟨wh,wd⟩⟩⟩,⟨⟨wr,⟨ws,ww⟩⟩,⟨wu,⟨wv,wc⟩⟩⟩⟩,⟨⟨⟨E,⟨D,G⟩⟩,⟨wp,⟨wi,O⟩⟩⟩,⟨⟨V,⟨S,t⟩⟩,⟨⟨f,u⟩,⟨h,wb⟩⟩⟩⟩⟩⟩⟩
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma cL0(r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(S:aaj .nr k l s a d o i b yy P R H T v)
 (ws:g₁=0\/zd=0)(p:(g₁-zd)%2=0/\g₁%2=0)
 (c:(R-T)%16=0)
 (q:aDg d g g₁ P)
 (n:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1):
 0<=70*k-13*l-76*s+19*a+38*d-11*o-19*(a%2)+242*i-31*b+4*yy+12*P+2*v:=by
 have D:=u2m r S (R-T) (by clear*-c;omega) q n
 have u:=u5I r S (by clear*-c;omega) q n
 have C:=u5H r S (by clear*-c;omega) q n
 have x:=u5J r S (by clear*-c;omega) q n
 have J:=bJy r S
 have G:=r.data.site
 have W:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have F:=r.data.factor
 have U:=r.data.wronskian
 have r9:=r.data.plane
 have L:=r.data.plane_upper
 have M:=r.data.determinant
 have wa:=r.data.OU
 have K:=r.data.source
 have N:=r.data.second_source
 have wb:=r.data.denominator
 have t:=r.data.second_factor
 have V:=r.data.second_wronskian
 have wc:=r.data.polar
 have wd:=r.data.polar_lower
 have ww:=r.data.leading_odd
 have we:=r.data.quartic
 have wf:=r.data.GW
 have wg:=r.data.second_companion
 have wh:=r.data.parity37
 have wi:=r.g0
 have wj:=r.g1
 have O:=r.node
 have B:=r.par
 have wx:=r.s0
 have A:=r.ke
 have wk:=r.lI
 have wl:=r.h0
 have wm:=r.hc
 have wn:=r.tp
 have wo:=r.ro
 have wp:=r.one
 have wq:=r.sharp
 have wr:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wt:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46⟩:=r.nz rfl
 have I:=S.1 rfl
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have E:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain⟨na,nb,⟨nc,nd⟩⟩:=he
 have wy:=r.g1
 have wz:=r.data.denominator
 refine mZc (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-G;omega
 ·clear*-W;omega
 ·clear*-G;omega
 ·clear*-G;omega
 ·clear*-wl;omega
 ·clear*-wm;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-L U;omega
 ·clear*-M;omega
 ·clear*-N t;omega
 ·clear*-N t;omega
 ·clear*-K;omega
 ·clear*-K;omega
 ·clear*-wj;omega
 ·clear*-r6 F;omega
 ·clear*-wi;omega
 ·clear*-wb;omega
 ·clear*-wt;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-r46 F U;omega
 ·clear*-wn;omega
 ·clear*-wo;omega
 ·clear*-wf;omega
 ·clear*-we r6 F r9;omega
 ·clear*-L wa U r9;omega
 ·clear*-L wd U r9;omega
 ·clear*-G W wk;omega
 ·clear*-G M W wp r9;omega
 ·clear*-t wg;omega
 ·clear*-t V wq U;omega
 ·clear*-t V wr;omega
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
 ·clear*-E;omega
 ·clear*-nc;omega
 ·clear*-I;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-E;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nc;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-A;omega
 ·clear*-na nb r45;omega
 ·clear*-eu ex na nb;omega
 ·clear*-eu ex na nb;omega
 ·clear*-nb A;omega
 ·clear*-ex;omega
 ·clear*-A;omega
 ·clear*-wh A G M;omega
 ·clear*-G;omega
 ·clear*-W G;omega
 ·clear*-W G;omega
 ·clear*-O G;omega
 ·clear*-O t G;omega
 ·clear*-O t G;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-G F r6 r5 K;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-;omega
 ·clear*-q;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-c p A B t r45 na nb;omega
 ·clear*-r45;omega
 ·clear*-p;omega
 ·clear*-n F t N K G;by_contra! wv;have wu:=n (by omega) (by omega) (by omega) d (by omega) (by omega);omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-wc U;omega
 ·clear*-red;omega
 ·linarith only[J]
 ·linarith only[C]
 ·linarith only[u]
 ·linarith only[D]
 ·linarith only[x]
