import ProximityPrize.SubmissionLower.LegacyPart219
import ProximityPrize.SubmissionLower.LegacyPart242
import ProximityPrize.SubmissionLower.LegacyPart243
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
noncomputable section
/- Adapted from eylonyogev’s 71.00 proof for the 178276 agreement threshold. -/
/- RangeBanks71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
namespace uYW
open mS8
open fAU
def gxn(fuK:Fin 4)(i:Fin 17):ℕ:=
 (([
  [19922,24295,24453,24752,29862,45053,52883,116724,112709,225266,204050,392886,490551,138655,176694,204761,75538],
  [16402,19993,20102,20327,24485,36823,43330,95557,92958,184277,167085,322172,403820,114056,145352,168575,62203],
  [11407,13763,13963,14255,16239,21228,26280,36730,49498,88448,55074,70649,148661,77595,102549,347195,53443],
  [10245,12044,12189,11416,13453,16697,20892,28132,26270,32843,38405,55523,63714,65472,80870,92404,47704]]:List (List ℕ)).getD fuK.val []).getD i.val 0
/- Each list has 17 entries, one for every permissible stage. The default
entry is itself a certified row, so the rank lemma is total even without
a proof about the length of either list. -/
inductive Choice
 | r0
 | r1
 | r2
 | r3
 | r4
 | r5
 | r6
 | r7
 | r8
 | r9
 | r10
 | r11
 | r12
 | r13
 | r14
 | r15
 | r16
 | r17
 | r18
 | r19
 | r20
 | r21
 | r22
 | r23
 | r24
 | r25
 | r26
 | r27
 | r28
 | r29
 | r30
 | r31
 | r32
 | r33
def pick(fuK:Fin 4)(i:Fin 17):Choice:=
 let v:List Choice:=if fuK.val=2 then
  [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .r16]
 else
  [.r17, .r18, .r19, .r20, .r21, .r22, .r23, .r24, .r25, .r26, .r27, .r28, .r29, .r30, .r31, .r32, .r33]
 v.getD i.val .r0
def choose(r:Choice)(fuK:Fin 4)(i:Fin 17)(w:ℕ):mnl.mnj:=
 match r with
 | .r0=>mS9.dQK w
 | .r1=>mTa.dQK w
 | .r2=>mTu.dQK w
 | .r3=>mTm.dQK w
 | .r4=>mTC.dQK w
 | .r5=>mTp.dQK w
 | .r6=>mTD.dQK w
 | .r7=>mTE.dQK w
 | .r8=>mTF.dQK w
 | .r9=>mTG.dQK w
 | .r10=>mTb.dQK w
 | .r11=>mTc.dQK w
 | .r12=>mTq.dQK w
 | .r13=>mTd.dQK w
 | .r14=>mTe.dQK w
 | .r15=>mTr.dQK w
 | .r16=>mTs.dQK w
 | .r17=>mTf.dQK w
 | .r18=>mTg.dQK w
 | .r19=>mTt.dQK w
 | .r20=>mTv.dQK w
 | .r21=>mTw.dQK w
 | .r22=>mTh.dQK w
 | .r23=>mTi.dQK w
 | .r24=>mTx.dQK w
 | .r25=>mTy.dQK w
 | .r26=>mTz.dQK w
 | .r27=>mTj.dQK w
 | .r28=>mTk.dQK w
 | .r29=>mTl.dQK w
 | .r30=>mTA.dQK w
 | .r31=>mTn.dQK w
 | .r32=>mTB.dQK w
 | .r33=>mTo.dQK w
def dQK(fuK:Fin 4)(i:Fin 17):mnl.mnj:=
 choose (pick fuK i) fuK i (gxn fuK i)
def aK5(i:Fin 17):=([0,1,1,1,2,4,6,10,9,12,15,23,27,26,34,40,1]:List ℕ).getD i.val 0
def uZA(i:Fin 17):=([0,1,2,7,4,6,10,16,13,13,26,21,32,64,109,10,109]:List ℕ).getD i.val 0
open mn6 (mox moy mpc)
namespace uY9
def dQK(w:ℕ):mnl.mnj:=⟨⟨65,90,20,w⟩,8982364160,2008779⟩
private theorem b0:mox 90 20 20 110=2008779 :=Kq
private theorem dHd:mpc 90 20=2008779:=b0
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=65) (B:=90) (J:=20) (N:=8982364160) (M:=2008779)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp dHd
end uY9
namespace uZa
def dQK(w:ℕ):mnl.mnj:=⟨⟨76,106,24,w⟩,14483456000,3866923⟩
private theorem b0:mox 106 24 24 130=3866923 :=Kq
private theorem dHd:mpc 106 24=3866923:=b0
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=76) (B:=106) (J:=24) (N:=14483456000) (M:=3866923)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp dHd
end uZa
namespace uZb
def dQK(w:ℕ):mnl.mnj:=⟨⟨90,125,28,w⟩,23574347776,7333362⟩
private theorem b0:mox 125 28 28 153=7333362 :=Kq
private theorem dHd:mpc 125 28=7333362:=b0
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=90) (B:=125) (J:=28) (N:=23574347776) (M:=7333362)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp dHd
end uZb
namespace uZc
def dQK(w:ℕ):mnl.mnj:=⟨⟨108,150,34,w⟩,40746352640,15177896⟩
private theorem b0:mox 150 34 34 184=15177896 :=Kq
private theorem dHd:mpc 150 34=15177896:=b0
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=108) (B:=150) (J:=34) (N:=40746352640) (M:=15177896)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp dHd
end uZc
namespace uZd
def dQK(w:ℕ):mnl.mnj:=⟨⟨125,174,39,w⟩,62400757760,27047773⟩
private theorem b0:mox 174 39 39 213=27047773 :=Kq
private theorem dHd:mpc 174 39=27047773:=b0
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=125) (B:=174) (J:=39) (N:=62400757760) (M:=27047773)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp dHd
end uZd
namespace uZe
def dQK(w:ℕ):mnl.mnj:=⟨⟨180,250,57,w⟩,186291322880,115121986⟩
private theorem b0:mox 250 57 57 153=64867200 :=Kq
private theorem b1:mox 250 57 210 154=50254786 :=Kq
private theorem b2:mox 250 57 57 307=115121986:=moy b0 b1 rfl rfl rfl
private theorem dHd:mpc 250 57=115121986:=b2
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=180) (B:=250) (J:=57) (N:=186291322880) (M:=115121986)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp dHd
end uZe
def uZB(i:Fin 17):ℕ:=([770,857,905,1622,1117,1340,1843,3523,1879,2264,5700,2511,4386,50934,271272,2956,13379]:List ℕ).getD i.val 0
/- Only the shape parameters used by freeBank enter the rank calculation.
The last coordinate is supplied by freeWidth at the point of use. -/
namespace uY4
def dQK(w:ℕ):mnl.mnj:=⟨⟨124,172,38,w⟩,60131901440,25559185⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=124) (B:=172) (J:=38) (N:=60131901440) (M:=25559185)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 172 38 _ Kq)
end uY4
namespace uY5
def dQK(w:ℕ):mnl.mnj:=⟨⟨158,219,48,w⟩,122606059520,66089082⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=158) (B:=219) (J:=48) (N:=122606059520) (M:=66089082)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 219 48 _ Kq)
end uY5
namespace uY6
def dQK(w:ℕ):mnl.mnj:=⟨⟨214,297,67,w⟩,309161623552,226287616⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=214) (B:=297) (J:=67) (N:=309161623552) (M:=226287616)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 297 67 _ Kq)
end uY6
namespace uY7
def dQK(w:ℕ):mnl.mnj:=⟨⟨178,247,55,w⟩,176946151424,107778015⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=178) (B:=247) (J:=55) (N:=176946151424) (M:=107778015)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 247 55 _ Kq)
end uY7
namespace uYX
def dQK(w:ℕ):mnl.mnj:=⟨⟨250,347,78,w⟩,490108092416,418829988⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=250) (B:=347) (J:=78) (N:=490108092416) (M:=418829988)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 347 78 _ Kq)
end uYX
namespace uYY
def dQK(w:ℕ):mnl.mnj:=⟨⟨378,524,119,w⟩,1694923489280,2177690453⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=378) (B:=524) (J:=119) (N:=1694923489280) (M:=2177690453)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 524 119 _ Kq)
end uYY
namespace uYZ
def dQK(w:ℕ):mnl.mnj:=⟨⟨345,478,108,w⟩,1284701945856,1504282153⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=345) (B:=478) (J:=108) (N:=1284701945856) (M:=1504282153)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 478 108 _ Kq)
end uYZ
namespace uY0
def dQK(w:ℕ):mnl.mnj:=⟨⟨470,651,148,w⟩,3250957582336,5176394869⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=470) (B:=651) (J:=148) (N:=3250957582336) (M:=5176394869)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 651 148 _ Kq)
end uY0
namespace uY1
def dQK(w:ℕ):mnl.mnj:=⟨⟨749,1038,236,w⟩,13115102855168,33302514887⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=749) (B:=1038) (J:=236) (N:=13115102855168) (M:=33302514887)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 1038 236 _ Kq)
end uY1
namespace uY2
def dQK(w:ℕ):mnl.mnj:=⟨⟨722,1000,227,w⟩,11730838618112,28660654832⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=722) (B:=1000) (J:=227) (N:=11730838618112) (M:=28660654832)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 1000 227 _ Kq)
end uY2
namespace uY3
def dQK(w:ℕ):mnl.mnj:=⟨⟨1011,1401,318,w⟩,32159926059008,110150758881⟩
theorem rank(w:ℕ):mn9.mnS (dQK w):=
 mn9.checked (dQK w) (m:=1011) (B:=1401) (J:=318) (N:=32159926059008) (M:=110150758881)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp
  (mHU.mId 1401 318 _ Kq)
end uY3
def uZz(i:Fin 17):mnl.mnj:=
 let w:=uZB i
 match i.val with
 | 0=>uY9.dQK w
 | 1=>uZa.dQK w
 | 2=>uZb.dQK w
 | 4=>uZc.dQK w
 | 5=>uZd.dQK w
 | 7=>uZe.dQK w
 | 3=>uY4.dQK w
 | 6=>uY5.dQK w
 | 8=>uY6.dQK w
 | 9=>uY7.dQK w
 | 10=>uYX.dQK w
 | 11=>uYY.dQK w
 | 12=>uYZ.dQK w
 | 13=>uY0.dQK w
 | 14=>uY1.dQK w
 | 15=>uY2.dQK w
 | _=>uY3.dQK w
def free(i:Fin 17):lBH.mIy.Request:=
 ⟨uZz i,uZA i,(uZz i).shape.J+1,0,0⟩
theorem freeRank(i:Fin 17):mn9.mnS (uZz i):=by
 fin_cases i
 · exact uY9.rank (uZB 0)
 · exact uZa.rank (uZB 1)
 · exact uZb.rank (uZB 2)
 · exact uY4.rank (uZB 3)
 · exact uZc.rank (uZB 4)
 · exact uZd.rank (uZB 5)
 · exact uY5.rank (uZB 6)
 · exact uZe.rank (uZB 7)
 · exact uY6.rank (uZB 8)
 · exact uY7.rank (uZB 9)
 · exact uYX.rank (uZB 10)
 · exact uYY.rank (uZB 11)
 · exact uYZ.rank (uZB 12)
 · exact uY0.rank (uZB 13)
 · exact uY1.rank (uZB 14)
 · exact uY2.rank (uZB 15)
 · exact uY3.rank (uZB 16)
def uZV(fuK:Fin 4):ℕ:=if fuK.val=2 then 0 else if fuK.val=3 then 2 else 1
def uZX(fuK:Fin 4):ℕ:=if fuK.val=2 then 20 else if fuK.val=1 then 5 else 1
def uZW(fuK:Fin 4):ℕ:=if fuK.val=2 then 1 else if fuK.val=3 then 7 else 2
def uZY(fuK:Fin 4):ℕ:=if fuK.val=2 then 85 else if fuK.val=0 then 4 else 78
def uYB(fuK:Fin 4)(i:Fin 17):lBH.mIy.Request:=
 ⟨dQK fuK i,aK5 i,1,uZV fuK,uZX fuK⟩
theorem rank(fuK:Fin 4)(i:Fin 17):mn9.mnS (dQK fuK i):=by
 unfold dQK
 generalize pick fuK i=x
 cases x with
 | r0=>exact mS9.rank (gxn fuK i)
 | r1=>exact mTa.rank (gxn fuK i)
 | r2=>exact mTu.rank (gxn fuK i)
 | r3=>exact mTm.rank (gxn fuK i)
 | r4=>exact mTC.rank (gxn fuK i)
 | r5=>exact mTp.rank (gxn fuK i)
 | r6=>exact mTD.rank (gxn fuK i)
 | r7=>exact mTE.rank (gxn fuK i)
 | r8=>exact mTF.rank (gxn fuK i)
 | r9=>exact mTG.rank (gxn fuK i)
 | r10=>exact mTb.rank (gxn fuK i)
 | r11=>exact mTc.rank (gxn fuK i)
 | r12=>exact mTq.rank (gxn fuK i)
 | r13=>exact mTd.rank (gxn fuK i)
 | r14=>exact mTe.rank (gxn fuK i)
 | r15=>exact mTr.rank (gxn fuK i)
 | r16=>exact mTs.rank (gxn fuK i)
 | r17=>exact mTf.rank (gxn fuK i)
 | r18=>exact mTg.rank (gxn fuK i)
 | r19=>exact mTt.rank (gxn fuK i)
 | r20=>exact mTv.rank (gxn fuK i)
 | r21=>exact mTw.rank (gxn fuK i)
 | r22=>exact mTh.rank (gxn fuK i)
 | r23=>exact mTi.rank (gxn fuK i)
 | r24=>exact mTx.rank (gxn fuK i)
 | r25=>exact mTy.rank (gxn fuK i)
 | r26=>exact mTz.rank (gxn fuK i)
 | r27=>exact mTj.rank (gxn fuK i)
 | r28=>exact mTk.rank (gxn fuK i)
 | r29=>exact mTl.rank (gxn fuK i)
 | r30=>exact mTA.rank (gxn fuK i)
 | r31=>exact mTn.rank (gxn fuK i)
 | r32=>exact mTB.rank (gxn fuK i)
 | r33=>exact mTo.rank (gxn fuK i)
end uYW
section Merged_Z7000FarBanksPack
section Z7000FarBanks0
set_option autoImplicit true
namespace uY8.uYT
open lBH.mIy (Request mIF mIG)
open fAU.mru (mrL aaK bhu msy)
abbrev lGs:ℕ:=178276
abbrev kaQ:ℕ:=5589
abbrev mTQ:ℕ:=11372
def value(q:Request)(h:ℕ):ℤ:=
 (mIF q.dQK.shape lGs h q.aK5 q.slope q.agd q.seed 0-
  mIF q.dQK.shape lGs h q.aK5 q.slope q.agd q.seed 1:ℕ) -
  (mnl.aDc h q.dQK:ℤ)
theorem hGB(q:Request)(h:ℕ)(pos:0<q.slope)(narrow:q.dQK.shape.J<131071-h):
  value q h=bhu q.dQK lGs h q.aK5 q.slope q.agd q.seed:=by
 unfold value bhu
 rw[msy _ _ _ _ _ _ _ pos,mIG _ _ _ _ _ _ _ _ narrow,mIG _ _ _ _ _ _ _ _ narrow]
structure aEg(q:Request):Prop where
 rank:mn9.mnS q.dQK
 width:mrL q.dQK lGs kaQ q.aK5
 u1e:2*q.aK5≤q.dQK.shape.B
 uZ2:0<q.slope
 narrow:q.dQK.shape.J<131071-(kaQ+1)
 positive:0<value q kaQ
 increases:value q kaQ≤value q (kaQ+1)
theorem aEg.uZD{q:Request}(cert:aEg q){h:ℕ}(lo:kaQ≤h)(hi:h≤mTQ):
  mrL q.dQK lGs h q.aK5 ∧
  mnl.aDc h q.dQK<aaK q.dQK.shape lGs h q.aK5 q.slope q.agd q.seed:=by
 have se2:=cert.narrow.trans_le (Nat.sub_le_sub_left (Nat.le_succ kaQ) _)
 have pos:=cert.positive
 have next:=cert.increases
 rw[hGB _ _ cert.uZ2 se2] at pos
 rw[hGB _ _ cert.uZ2 se2,hGB _ _ cert.uZ2 cert.narrow] at next
 exact⟨fAU.mru.mtB _ _ _ _ _ lo (hi.trans Dp) cert.u1e cert.width,
     fAU.mru.mtv _ _ _ _ _ _ _ _ lo (hi.trans Dp) pos next⟩
theorem aEg.aEe{q:Request}(cert:aEg q){h:ℕ}(lo:kaQ≤h)(hi:h≤mTQ):
  mrL q.dQK lGs h q.aK5:=(cert.uZD lo hi).1
theorem aEg.aaK{q:Request}(cert:aEg q){h:ℕ}(lo:kaQ≤h)(hi:h≤mTQ):
  mnl.aDc h q.dQK<fAU.mru.aaK q.dQK.shape lGs h q.aK5 q.slope q.agd q.seed:=
 (cert.uZD lo hi).2
end uY8.uYT
end Z7000FarBanks0
section Z7000FarBanks1
set_option autoImplicit true
namespace uY8.uYV
open uYT (value aEg)
open lBH.mIZ (helper)
open uYW (free)
open uYW (uYB)
open fAU
theorem uZi:aEg (free 0):=by
 refine⟨uYW.freeRank 0,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZj:aEg (free 1):=by
 refine⟨uYW.freeRank 1,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZr:aEg (free 2):=by
 refine⟨uYW.freeRank 2,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZs:aEg (free 3):=by
 refine⟨uYW.freeRank 3,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZt:aEg (free 4):=by
 refine⟨uYW.freeRank 4,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZu:aEg (free 5):=by
 refine⟨uYW.freeRank 5,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZv:aEg (free 6):=by
 refine⟨uYW.freeRank 6,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZw:aEg (free 7):=by
 refine⟨uYW.freeRank 7,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZx:aEg (free 8):=by
 refine⟨uYW.freeRank 8,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZy:aEg (free 9):=by
 refine⟨uYW.freeRank 9,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZk:aEg (free 10):=by
 refine⟨uYW.freeRank 10,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZl:aEg (free 11):=by
 refine⟨uYW.freeRank 11,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZm:aEg (free 12):=by
 refine⟨uYW.freeRank 12,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZn:aEg (free 13):=by
 refine⟨uYW.freeRank 13,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZo:aEg (free 14):=by
 refine⟨uYW.freeRank 14,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZp:aEg (free 15):=by
 refine⟨uYW.freeRank 15,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZq:aEg (free 16):=by
 refine⟨uYW.freeRank 16,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZK:aEg (helper .twoSlopes):=by
 refine⟨fAU.mru.mJb,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZJ:aEg (helper .seedBoundary):=by
 refine⟨fAU.mru.mJb,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZI:aEg (helper .mixedBoundary):=by
 refine⟨fAU.mru.mJb,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZH:aEg (helper .jetBoundary):=by
 refine⟨fAU.mru.mJb,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZ5:aEg (uYB 0 0):=by
 refine⟨uYW.rank 0 0,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZ6:aEg (uYB 0 1):=by
 refine⟨uYW.rank 0 1,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0e:aEg (uYB 0 2):=by
 refine⟨uYW.rank 0 2,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0f:aEg (uYB 0 3):=by
 refine⟨uYW.rank 0 3,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0g:aEg (uYB 0 4):=by
 refine⟨uYW.rank 0 4,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0h:aEg (uYB 0 5):=by
 refine⟨uYW.rank 0 5,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0i:aEg (uYB 0 6):=by
 refine⟨uYW.rank 0 6,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0j:aEg (uYB 0 7):=by
 refine⟨uYW.rank 0 7,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0k:aEg (uYB 0 8):=by
 refine⟨uYW.rank 0 8,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0l:aEg (uYB 0 9):=by
 refine⟨uYW.rank 0 9,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZ7:aEg (uYB 0 10):=by
 refine⟨uYW.rank 0 10,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZ8:aEg (uYB 0 11):=by
 refine⟨uYW.rank 0 11,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZ9:aEg (uYB 0 12):=by
 refine⟨uYW.rank 0 12,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0a:aEg (uYB 0 13):=by
 refine⟨uYW.rank 0 13,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0b:aEg (uYB 0 14):=by
 refine⟨uYW.rank 0 14,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0c:aEg (uYB 0 15):=by
 refine⟨uYW.rank 0 15,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0d:aEg (uYB 0 16):=by
 refine⟨uYW.rank 0 16,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0m:aEg (uYB 1 0):=by
 refine⟨uYW.rank 1 0,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0n:aEg (uYB 1 1):=by
 refine⟨uYW.rank 1 1,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0v:aEg (uYB 1 2):=by
 refine⟨uYW.rank 1 2,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0w:aEg (uYB 1 3):=by
 refine⟨uYW.rank 1 3,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0x:aEg (uYB 1 4):=by
 refine⟨uYW.rank 1 4,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0y:aEg (uYB 1 5):=by
 refine⟨uYW.rank 1 5,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0z:aEg (uYB 1 6):=by
 refine⟨uYW.rank 1 6,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0A:aEg (uYB 1 7):=by
 refine⟨uYW.rank 1 7,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0B:aEg (uYB 1 8):=by
 refine⟨uYW.rank 1 8,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0C:aEg (uYB 1 9):=by
 refine⟨uYW.rank 1 9,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0o:aEg (uYB 1 10):=by
 refine⟨uYW.rank 1 10,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0p:aEg (uYB 1 11):=by
 refine⟨uYW.rank 1 11,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0q:aEg (uYB 1 12):=by
 refine⟨uYW.rank 1 12,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0r:aEg (uYB 1 13):=by
 refine⟨uYW.rank 1 13,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0s:aEg (uYB 1 14):=by
 refine⟨uYW.rank 1 14,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0t:aEg (uYB 1 15):=by
 refine⟨uYW.rank 1 15,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0u:aEg (uYB 1 16):=by
 refine⟨uYW.rank 1 16,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0D:aEg (uYB 2 0):=by
 refine⟨uYW.rank 2 0,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0E:aEg (uYB 2 1):=by
 refine⟨uYW.rank 2 1,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0M:aEg (uYB 2 2):=by
 refine⟨uYW.rank 2 2,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0N:aEg (uYB 2 3):=by
 refine⟨uYW.rank 2 3,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0O:aEg (uYB 2 4):=by
 refine⟨uYW.rank 2 4,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0P:aEg (uYB 2 5):=by
 refine⟨uYW.rank 2 5,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0Q:aEg (uYB 2 6):=by
 refine⟨uYW.rank 2 6,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0R:aEg (uYB 2 7):=by
 refine⟨uYW.rank 2 7,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0S:aEg (uYB 2 8):=by
 refine⟨uYW.rank 2 8,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0T:aEg (uYB 2 9):=by
 refine⟨uYW.rank 2 9,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0F:aEg (uYB 2 10):=by
 refine⟨uYW.rank 2 10,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0G:aEg (uYB 2 11):=by
 refine⟨uYW.rank 2 11,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0H:aEg (uYB 2 12):=by
 refine⟨uYW.rank 2 12,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0I:aEg (uYB 2 13):=by
 refine⟨uYW.rank 2 13,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0J:aEg (uYB 2 14):=by
 refine⟨uYW.rank 2 14,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0K:aEg (uYB 2 15):=by
 refine⟨uYW.rank 2 15,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0L:aEg (uYB 2 16):=by
 refine⟨uYW.rank 2 16,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0U:aEg (uYB 3 0):=by
 refine⟨uYW.rank 3 0,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0V:aEg (uYB 3 1):=by
 refine⟨uYW.rank 3 1,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u03:aEg (uYB 3 2):=by
 refine⟨uYW.rank 3 2,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u04:aEg (uYB 3 3):=by
 refine⟨uYW.rank 3 3,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u05:aEg (uYB 3 4):=by
 refine⟨uYW.rank 3 4,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u06:aEg (uYB 3 5):=by
 refine⟨uYW.rank 3 5,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u07:aEg (uYB 3 6):=by
 refine⟨uYW.rank 3 6,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u08:aEg (uYB 3 7):=by
 refine⟨uYW.rank 3 7,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u09:aEg (uYB 3 8):=by
 refine⟨uYW.rank 3 8,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u1a:aEg (uYB 3 9):=by
 refine⟨uYW.rank 3 9,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0W:aEg (uYB 3 10):=by
 refine⟨uYW.rank 3 10,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0X:aEg (uYB 3 11):=by
 refine⟨uYW.rank 3 11,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0Y:aEg (uYB 3 12):=by
 refine⟨uYW.rank 3 12,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u0Z:aEg (uYB 3 13):=by
 refine⟨uYW.rank 3 13,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u00:aEg (uYB 3 14):=by
 refine⟨uYW.rank 3 14,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u01:aEg (uYB 3 15):=by
 refine⟨uYW.rank 3 15,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem u02:aEg (uYB 3 16):=by
 refine⟨uYW.rank 3 16,(by unfold fAU.mru.mrL;decide),
  Dp,Dp,Dp, ?_, ?_⟩
 · decide+kernel
 · decide+kernel
theorem uZC(i:Fin 17):aEg (free i):=by
 fin_cases i
 · exact uZi
 · exact uZj
 · exact uZr
 · exact uZs
 · exact uZt
 · exact uZu
 · exact uZv
 · exact uZw
 · exact uZx
 · exact uZy
 · exact uZk
 · exact uZl
 · exact uZm
 · exact uZn
 · exact uZo
 · exact uZp
 · exact uZq
theorem uZF(test:mru.mI0):aEg (helper test):=by
 cases test
 · exact uZK
 · exact uZJ
 · exact uZI
 · exact uZH
theorem u1c(fuK:Fin 4)(i:Fin 17):aEg (uYB fuK i):=by
 fin_cases fuK<;>fin_cases i
 · exact uZ5
 · exact uZ6
 · exact u0e
 · exact u0f
 · exact u0g
 · exact u0h
 · exact u0i
 · exact u0j
 · exact u0k
 · exact u0l
 · exact uZ7
 · exact uZ8
 · exact uZ9
 · exact u0a
 · exact u0b
 · exact u0c
 · exact u0d
 · exact u0m
 · exact u0n
 · exact u0v
 · exact u0w
 · exact u0x
 · exact u0y
 · exact u0z
 · exact u0A
 · exact u0B
 · exact u0C
 · exact u0o
 · exact u0p
 · exact u0q
 · exact u0r
 · exact u0s
 · exact u0t
 · exact u0u
 · exact u0D
 · exact u0E
 · exact u0M
 · exact u0N
 · exact u0O
 · exact u0P
 · exact u0Q
 · exact u0R
 · exact u0S
 · exact u0T
 · exact u0F
 · exact u0G
 · exact u0H
 · exact u0I
 · exact u0J
 · exact u0K
 · exact u0L
 · exact u0U
 · exact u0V
 · exact u03
 · exact u04
 · exact u05
 · exact u06
 · exact u07
 · exact u08
 · exact u09
 · exact u1a
 · exact u0W
 · exact u0X
 · exact u0Y
 · exact u0Z
 · exact u00
 · exact u01
 · exact u02
end uY8.uYV
end Z7000FarBanks1
section Z6969Source0577
set_option autoImplicit true
namespace fAU.uWm
open a6C (L)
open dZW (dZ0 dZR l4p)
open mnl (aDc)
open mru (mrL mr8)
open uYW (free)
open uY8.uYV (uZC)
open uY8.uYT (lGs)
abbrev dQK:=uYW.uZz
abbrev aK5:=uYW.uZA
def ahw(h:ℕ)(i:Fin 17):ℕ:=mr8 (dQK i).shape lGs h (aK5 i)-1
theorem uYK(i:Fin 17):
  0<(dQK i).shape.J∧(dQK i).shape.J≤(dQK i).shape.B ∧
   (dQK i).shape.B<K1.p∧(dQK i).shape.U<K1.p∧(dQK i).shape.m*lGs<K1.p:=by
 fin_cases i<;>decide+kernel
theorem uWW{h:ℕ}(lo:5589≤h)(hi:h≤11372)(i:Fin 17):
  ahw h i+2*h*(aK5 i)<(dQK i).shape.m*lGs:=
 mIz.mIC _ _ _ _ ((uZC i).aEe lo hi)
theorem uXd{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (lo:5589≤h)(hi:h≤11372)(i:Fin 17):
  ∃P∈l4p Crt word (dQK i).shape (ahw h i),P≠0:=by
 have cert:=uZC i
 have positive:=cert.aaK lo hi
 change aDc h (dQK i)<mru.aaK (dQK i).shape lGs h (aK5 i)
  ((dQK i).shape.J+1) 0 0 at positive
 rw[mIz.mIH _ _ _ _ (by omega)] at positive
 exact mIz.mIJ Crt word (dQK i) lGs (aK5 i) (by omega) (by omega)
  cert.rank (cert.aEe lo hi) positive
end fAU.uWm
namespace fAU.uWn
open Polynomial
open a6C (Jet L)
open dZW (dZ0 dZR l4p l4t l4u)
open dHs (lFd)
open lNM (a8L jetDegree jetDegree_le)
open mru (mI0 mr8 mrL)
open uY8.uYV (uZF)
open uY8.uYT (lGs)
set_option backward.isDefEq.respectTransparency false
abbrev mJa:=mru.mJa
def uXj(h:ℕ):ℕ:=mr8 mJa.shape lGs h 10-1
theorem uXm{h:ℕ}(lo:5589≤h)(hi:h≤11372):mrL mJa lGs h 10:=
 (uZF .twoSlopes).aEe lo hi
theorem uZE{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (lo:5589≤h)(hi:h≤11372)(test:mI0){G:Jet}(irr:Irreducible G)
  (seeded:lFd G)(slope:test.slope≤G.natDegree)(seed:test.seed≤a8L G)
  (agd:G.natDegree+test.agd≤jetDegree G):
  ∃Q∈l4p Crt word mJa.shape (uXj h), ¬G∣Q:=by
 have cert:=uZF test
 exact mru.mr5 Crt word mJa lGs 10 test.slope test.agd test.seed
  (by omega) (by omega) cert.uZ2 cert.rank.nodes cert.rank.moment.1 cert.rank.moment.2
  Dp (cert.aEe lo hi) (cert.aaK lo hi) irr seeded slope seed agd
theorem uXk{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (lo:5589≤h)(hi:h≤11372):
  ∃P∈l4p Crt word mJa.shape (uXj h),P≠0:=by
 have cert:=uZF .twoSlopes
 have sup:=mru.mr7 Crt word mJa lGs 10 2 0 1 (by omega) (by omega)
  Dp cert.rank.nodes cert.rank.moment.1 cert.rank.moment.2 (cert.aEe lo hi) (cert.aaK lo hi)
 exact mru.msU Crt word mJa.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)
private theorem u1g{G:Jet}(nz:G≠0):G.natDegree≤jetDegree G:=by
 have coeff:((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree)≠0:=by
  rw[coeff_natDegree,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
 have cap:=(jetDegree_le G _).1 le_rfl _ _ coeff
 omega
theorem uZG{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (lo:5589≤h)(hi:h≤11372){G:Jet}(irr:Irreducible G)
  (seeded:lFd G)(slope:0<G.natDegree)
  (common:∀Q∈l4p Crt word mJa.shape (uXj h),G∣Q):
  G.natDegree=1∧1≤jetDegree G∧jetDegree G≤7 ∧
   1≤a8L G∧a8L G≤85∧(2≤jetDegree G→a8L G≤78):=by
 have sb:1≤a8L G:=by
  obtain⟨j,i,hs⟩:=seeded
  have ge:=(lNM.lPv G _).1 le_rfl j i
  omega
 have jb:=u1g irr.ne_zero
 have not_test (test:mI0) (a:test.slope≤G.natDegree)
   (b:test.seed≤a8L G)(c:G.natDegree+test.agd≤jetDegree G):False:=by
  obtain⟨Q,hQ,avoid⟩:=uZE Crt word lo hi test irr seeded a b c
  exact avoid (common Q hQ)
 have linear:G.natDegree=1:=by
  by_contra! bad
  exact not_test .twoSlopes (by change 2≤G.natDegree;omega) sb (by simpa[mru.mI0.agd] using jb)
 refine⟨linear,by omega, ?_,sb, ?_, ?_⟩
 · by_contra! bad
   exact not_test .jetBoundary (by change 1≤G.natDegree;omega) sb
    (by change G.natDegree+7≤jetDegree G;omega)
 · by_contra! bad
   exact not_test .seedBoundary (by change 1≤G.natDegree;omega) (by change 86≤a8L G;omega)
    (by simpa[mru.mI0.agd] using jb)
 · intro j
   by_contra! bad
   exact not_test .mixedBoundary (by change 1≤G.natDegree;omega) (by change 79≤a8L G;omega)
    (by change G.natDegree+1≤jetDegree G;omega)
theorem uXl{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (lo:5589≤h)(hi:h≤11372){G H:Jet}(g:Irreducible G)(i:Irreducible H)
  (cop:IsRelPrime G H)(gs:0<G.natDegree)(hs:0<H.natDegree)
  (gu:lFd G)(hu:lFd H)
  (allG:∀Q∈l4p Crt word mJa.shape (uXj h),G∣Q)
  (allH:∀Q∈l4p Crt word mJa.shape (uXj h),H∣Q):False:=by
 have cert:=uZF .twoSlopes
 have abd:=mru.mr7 Crt word mJa lGs 10 2 0 1 (by omega) (by omega) Dp
  cert.rank.nodes cert.rank.moment.1 cert.rank.moment.2 (cert.aEe lo hi) (cert.aaK lo hi)
 obtain⟨P,hP,np⟩:=uXk Crt word lo hi
 have hpc (j i:ℕ):((P.coeff j).coeff i).totalDegree≤ mJa.shape.U:=by
  by_cases zero:((P.coeff j).coeff i)=0
  · simp[zero]
  · exact(l4u Crt word hP j i zero).2.2
 exact mHq.mHz mJa.shape h (mr8 mJa.shape lGs h 10)
  (by omega) (l4p Crt word mJa.shape) G H P g i cop gs hs gu hu np hP
  Dp hpc (fun _ _ _ hR=>l4u Crt word hR)
  (fun W _ R hR hnR=>mi0.mja (by omega) (by omega) Crt word mJa.shape W R hR hnR)
  (fun _ _ _ hR j a hshift=>l4t Crt word rfl rfl rfl le_rfl hshift
   (mi0.mi7 Crt word hR j a))
  abd allG allH
end fAU.uWn
namespace fAU.uYU
open a6C (Jet L)
open dZW (dZ0 dZR l4p)
open dHs (lFd)
open lNM (a8L jetDegree)
open mru (mr8)
open uY8.uYV (u1c)
open uY8.uYT (lGs)
abbrev dQK:=uYW.dQK
abbrev aK5:=uYW.aK5
abbrev agd:=uYW.uZV
abbrev seed:=uYW.uZX
abbrev kdS:=uYW.uZW
abbrev rPR:=uYW.uZY
def ahw(h:ℕ)(fuK:Fin 4)(i:Fin 17):ℕ:=mr8 (dQK fuK i).shape lGs h (aK5 i)-1
theorem uYK(fuK:Fin 4)(i:Fin 17):
  0<(dQK fuK i).shape.J∧(dQK fuK i).shape.J≤(dQK fuK i).shape.B ∧
   (dQK fuK i).shape.B<K1.p∧(dQK fuK i).shape.U<K1.p∧(dQK fuK i).shape.m*lGs<K1.p:=by
 fin_cases fuK<;>fin_cases i<;>decide+kernel
theorem uWW{h:ℕ}(lo:5589≤h)(hi:h≤11372)(fuK:Fin 4)(i:Fin 17):
  ahw h fuK i+2*h*(aK5 i)<(dQK fuK i).shape.m*lGs:=
 mIz.mIC _ _ _ _ ((u1c fuK i).aEe lo hi)
theorem u1d{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (lo:5589≤h)(hi:h≤11372)(fuK:Fin 4)(i:Fin 17){G:Jet}
  (irr:Irreducible G)(seeded:lFd G)(slope:1≤G.natDegree)
  (hs:seed fuK≤a8L G)(hj:G.natDegree+agd fuK≤jetDegree G):
  ∃Q∈l4p Crt word (dQK fuK i).shape (ahw h fuK i), ¬G∣Q:=by
 have cert:=u1c fuK i
 exact mru.mr5 Crt word (dQK fuK i) lGs (aK5 i) 1 (agd fuK) (seed fuK)
  (by omega) (by omega) Dp cert.rank.nodes cert.rank.moment.1 cert.rank.moment.2
  (uYK fuK i).2.2.2.1 (cert.aEe lo hi) (cert.aaK lo hi) irr seeded slope hs hj
private theorem uZh{j u:ℕ}(loJ:1≤j)(hiJ:j≤7)
  (loU:1≤u)(hiU:u≤85)(mixed:2≤j→u≤78)
  (notSmall:¬ (j≤1∧u≤19)):
  ∃fuK:Fin 4,1+agd fuK≤j∧j≤kdS fuK∧seed fuK≤u∧u≤rPR fuK:=by
 by_cases hJ:3≤j
 · refine⟨3,?_⟩
   change 3≤j∧j≤7∧1≤u∧u≤78
   omega
 by_cases hJ2:2≤j
 · by_cases hU:u≤4
   · refine⟨0,?_⟩
     change 2≤j∧j≤2∧1≤u∧u≤4
     omega
   · refine⟨1,?_⟩
     change 2≤j∧j≤2∧5≤u∧u≤78
     omega
 · refine⟨2,?_⟩
   change 1≤j∧j≤1∧20≤u∧u≤85
   omega
theorem uZg{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (lo:5589≤h)(hi:h≤11372){G:Jet}(irr:Irreducible G)(seeded:lFd G)
  (slope:0<G.natDegree)
  (common:∀P∈l4p Crt word uWn.mJa.shape (uWn.uXj h),G∣P)
  (notSmall:¬ (lNM.jetDegree G≤1∧lNM.a8L G≤19)):
  ∃fuK:Fin 4,G.natDegree=1∧jetDegree G≤kdS fuK∧a8L G≤rPR fuK ∧
   ∀i:Fin 17, ∃Q∈l4p Crt word (dQK fuK i).shape (ahw h fuK i), ¬G∣Q:=by
 obtain⟨linear,loJ,hiJ,loU,hiU,mixed⟩:=uWn.uZG Crt word lo hi irr seeded slope common
 obtain⟨fuK,lowJ,highJ,gkJ,highU⟩:=uZh loJ hiJ loU hiU mixed notSmall
 refine⟨fuK,linear,highJ,highU,fun i=> ?_⟩
 exact u1d Crt word lo hi fuK i irr seeded (by omega) gkJ (by rw[linear];exact lowJ)
end fAU.uYU
end Z6969Source0577
section Z6969Source0578
set_option autoImplicit true
section Merged_R6960RescueGeometry
noncomputable section
namespace fAU.uWp
open Finset Polynomial
open K1 (I K)
open a6C (L FX Shape Jet gbv atX a7X)
open dZW (dZ0 dZR l4p l4u kbG d0b)
open dHs (dJB lEV toJet lFC lFd ODE)
open lEQ (lE5 Active dual ajh mass lF2 lFW lEU lFx)
open lNL (lNI lPm lPd lOQ)
open lNM (lPo jetDegree a8L)
open lNt (lNC)
open lER (lFa lFH lFI lFJ lFK)
open uYU (dQK aK5 ahw kdS rPR)
open mIX (Native)
open scoped Classical
open lQd (lWN)
open mlV (mnd mnc mlY)
open mrC (msE)
abbrev Model(u:P1.dNw) (deleted:Finset I):=P1.lGq 11372 u deleted
abbrev Family{u deleted} (M:Model u deleted) (Γ:Finset K):=P1.lGn 178276 M Γ
def word{u deleted}(M:Model u deleted):I→L:=fun i=>algebraMap K L (M.word i)
def uWt{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  (A:Ideal dJB)(γ:K):Prop:=lEV A (M.label γ) (F.scalar γ)
theorem uhR{u deleted}(M:Model u deleted):Function.Injective M.label:=
 fun _ _ h=>sub_left_inj.mp h
def uZ3(fuK:Fin 4):Shape:=⟨0,kdS fuK,1,rPR fuK⟩
def uXq(fuK:Fin 4):Fin 4→ℕ:=lNC (uZ3 fuK) (dQK fuK 0).shape
theorem uZ4(fuK:Fin 4):(uZ3 fuK).J≤(uZ3 fuK).B:=by
 fin_cases fuK<;>decide
theorem uXu(fuK:Fin 4)(k:Fin 4):uXq fuK k<K1.p:=by
 fin_cases fuK<;>fin_cases k<;>decide+kernel
theorem uXc(i:Fin 17):uWm.aK5 i<K1.p:=by
 fin_cases i<;>decide+kernel
theorem u1f(i:Fin 17):aK5 i<K1.p:=by
 fin_cases i<;>decide+kernel
theorem uWJ{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  {D:dZ0 M.E.natDegree}(Crt:dZR D)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ))
  {s:Shape}{W r:ℕ}{P:Jet}(inside:P∈l4p Crt (word M) s W)
  (width:W+2*M.E.natDegree*r<s.m*178276)
  (γ:K)(hγ:γ∈Γ):
  Native (RingHom.ker (lFC (M.label γ) (F.scalar γ))) (r+1) P:=by
 let B:=F.aqL γ hγ
 have degree:(a7X (F.scalar γ)).natDegree≤131071+M.E.natDegree:=by
  rw[a7X,Polynomial.natDegree_map]
  rcases B.ggZ with hzero | hd
  · simp[hzero]
  · change ((F.scalar γ).natDegree:ℤ)≤131071+M.gfZ at hd
    unfold P1.lGq.gfZ at hd
    omega
 refine mI2.mI4 Crt (word M) s P inside width noPole
  (M.label γ) (F.scalar γ) (residues γ hγ) degree B.bad.support B.bad.lGs ?_
 intro i hit
 rw[word,a7X,d0b,Polynomial.eval_map,Polynomial.eval₂_hom]
 exact congrArg (algebraMap K L) (B.gg0 i hit)
theorem uYS{z:K}{S:(Polynomial K)}{P:Jet}{r:ℕ}
  (adO:Native (RingHom.ker (lFC z S)) (r+1) P):gbv P z S=0:=by
 have test:=adO [] (by simp)
 change toJet P∈RingHom.ker (lFC z S) at test
 rwa[RingHom.mem_ker,dHs.lFp] at test
private theorem uZO{G Q:Jet}{s t:Shape}(irr:Irreducible G)
  (avoid:¬G∣Q)(gs:lE5 G s)(qs:lE5 Q t)(js:s.J≤s.B)(jt:t.J≤t.B):
  ∃A:Finset (Ideal dJB),mrC.mrJ A∧ajh A (lNC s t) ∧
   (∀J∈A,toJet G∈J∧toJet Q∈J) ∧
   ∀z S,gbv G z S=0→ gbv Q z S=0→ ∃J∈A,lEV J z S:=by
 have proper:=msE irr avoid
 obtain⟨A,geom,cover⟩:=lNN.proof _ _ proper
 obtain⟨finite,fit⟩:=mnc _ _ proper s t js jt gs qs A geom
 refine⟨A,?_,fit,fun J mem=>(geom J mem).2.2,cover⟩
 intro J mem
 obtain⟨prime,dim,g,q⟩:=geom J mem
 exact⟨prime,dim,mlY proper prime dim g q,finite J mem⟩
structure Initial{u deleted} {M:Model u deleted} {Γ} (F:Family M Γ)
  (G Q₀:Jet)(fuK:Fin 4) where
 dGM:lFa
 qrv:dGM.curve.totalDegree≤uXq fuK 2
 uYJ:dGM.points.card≤uXq fuK 3
 uYi:Finset FX
 uZZ:uYi.card≤uXq fuK 0
 uYq:Finset (Ideal dJB)
 parents:Finset (Ideal dJB)
 uYw:∀J∈uYq,Active J∧ ¬dual J
 uYk:∀J∈parents,Active J∧dual J∧J.height=2∧toJet G∈J∧toJet Q₀∈J
 disjoint:Disjoint uYq parents
 fits:ajh (uYq∪parents) (uXq fuK)
 covers:∀γ∈Γ,gbv G (M.label γ) (F.scalar γ)=0 →
  dGM.Covers (M.label γ)∨atX (F.scalar γ)∈uYi ∨
   (∃J∈uYq,uWt F J γ)∨ ∃J∈parents,uWt F J γ
private theorem classify{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  {G Q₀:Jet}{fuK:Fin 4}{A:Finset (Ideal dJB)}
  (geom:mrC.mrJ A)(fit:ajh A (uXq fuK))
  (rows:∀J∈A,toJet G∈J∧toJet Q₀∈J)
  (cover:∀γ∈Γ,gbv G (M.label γ) (F.scalar γ)=0→ ∃J∈A,uWt F J γ):
  Nonempty (Initial F G Q₀ fuK):=by
 classical
 let noSeeds:=A.filter (fun J=>lF2 J 0=0)
 let constY:=A.filter (fun J=>0<lF2 J 0 ∧
  ¬Function.Injective ((Ideal.Quotient.mk J).comp lFW))
 let active:=A.filter (fun J=>0<lF2 J 0 ∧
  Function.Injective ((Ideal.Quotient.mk J).comp lFW))
 let rank:=active.filter (fun J=>¬dual J)
 let parents:=active.filter dual
 have geomActive (J:Ideal dJB) (mem:J∈active):Active J∧J.height=2:=by
  obtain⟨hin,seedPos,ord⟩:=mem_filter.mp mem
  obtain⟨prime,dim,height,finite⟩:=geom J hin
  have small (k:Fin 4):=(lOQ hin k).trans_lt ((fit k).trans_lt (uXu fuK k))
  exact⟨⟨prime,dim,finite.dGM,finite.ordinate,finite.mixed,finite.jets,
   ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
 have seed_exists (J:Ideal dJB) (mem:J∈noSeeds):
   ∃C:lFa,C.curve.totalDegree≤lF2 J 2∧C.points.card≤lF2 J 3 ∧
    ∀z S,lEV J z S→ C.Covers z:=by
  obtain⟨hin,zero⟩:=mem_filter.mp mem
  obtain⟨prime,dim,_,finite⟩:=geom J hin
  exact mnd J prime dim finite zero
 let dLu (J:Ideal dJB):lFa:=
  if mem:J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
 have seed_spec (J:Ideal dJB) (mem:J∈noSeeds):
   (dLu J).curve.totalDegree≤lF2 J 2 ∧
    (dLu J).points.card≤lF2 J 3 ∧
    ∀z S,lEV J z S→(dLu J).Covers z:=by
  simpa only[dLu,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
 let onY (J:Ideal dJB):=(Γ.filter (uWt F J)).image fun γ=>atX (F.scalar γ)
 have dI6 (J:Ideal dJB) (mem:J∈constY):(onY J).card≤lF2 J 0:=by
  obtain⟨hin,seedPos,ord⟩:=mem_filter.mp mem
  apply le_trans (b:=1) _ seedPos
  apply card_le_one.mpr
  intro y hy z hz
  obtain⟨γ,hγ,rfl⟩:=mem_image.mp hy
  obtain⟨δ,hδ,rfl⟩:=mem_image.mp hz
  exact lPd (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
 refine⟨⟨lFH noSeeds dLu,?_,?_,constY.biUnion onY,?_,rank,parents,?_,?_,?_,?_,?_⟩⟩
 · exact(lFJ _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
    ((lEQ.lFQ (filter_subset _ _) 2).trans (fit 2)))
 · exact(lFK _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
    ((lEQ.lFQ (filter_subset _ _) 3).trans (fit 3)))
 · exact card_biUnion_le.trans ((sum_le_sum dI6).trans
    ((lEQ.lFQ (filter_subset _ _) 0).trans (fit 0)))
 · intro J mem
   exact⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩
 · intro J mem
   obtain⟨hin,d⟩:=mem_filter.mp mem
   obtain⟨act,ht⟩:=geomActive J hin
   exact⟨act,d,ht,rows J (mem_filter.mp hin).1⟩
 · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2 (mem_filter.mp b).2
 · apply lEQ.lFt _ fit
   exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
    ((filter_subset _ _).trans (filter_subset _ _))
 · intro γ hγ zero
   obtain⟨J,hin,on⟩:=cover γ hγ zero
   by_cases z:lF2 J 0=0
   · have mem:J∈noSeeds:=mem_filter.mpr ⟨hin,z⟩
     exact Or.inl (lFI mem ((seed_spec J mem).2.2 _ _ on))
   · by_cases ord:Function.Injective ((Ideal.Quotient.mk J).comp lFW)
     · have mem:J∈active:=mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
       by_cases d:dual J
       · exact Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,d⟩,on⟩))
       · exact Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,d⟩,on⟩))
     · have mem:J∈constY:=mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
       exact Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
        mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))
theorem uXt{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  {G Q₀:Jet}{fuK:Fin 4}(irr:Irreducible G)(avoid:¬G∣Q₀)
  (capsG:lE5 G (uZ3 fuK))(capsQ:lE5 Q₀ (dQK fuK 0).shape)
  (zero:∀γ∈Γ,gbv Q₀ (M.label γ) (F.scalar γ)=0):
  Nonempty (Initial F G Q₀ fuK):=by
 obtain⟨A,geom,fit,rows,cover⟩:=uZO irr avoid capsG capsQ (uZ4 fuK)
  (uYU.uYK fuK 0).2.1
 exact classify F geom fit rows (fun γ hγ hG=>cover _ _ hG (zero γ hγ))
theorem Initial.uYy{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {G Q₀:Jet}{fuK:Fin 4}(initial:Initial F G Q₀ fuK):
  ∃E:ODE,lEU E (mass initial.uYq 2) (mass initial.uYq 1) ∧
   ∀γ∈Γ,(∃J∈initial.uYq,uWt F J γ)→dHs.lFu E (F.scalar γ)=0:=by
 obtain⟨E,bio,roots⟩:=mrB.mta initial.uYq initial.uYw le_rfl le_rfl
 refine⟨E,bio,?_⟩
 rintro γ _ ⟨J,hJ,on⟩
 simpa only[lEQ.fBA] using RingHom.mem_ker.mp (on (roots J hJ))
end fAU.uWp
end
end Merged_R6960RescueGeometry
section Merged_R6960RescueGeometryHistory
noncomputable section
namespace fAU.uWp
open Finset Polynomial
open K1 (I K)
open a6C (L Shape Jet gbv)
open dZW (dZ0 dZR l4p l4u kbG d0b)
open dHs (dJB lEV toJet lFC)
open lEQ (lE5 Active dual ajh mass)
open lNM (lPo jetDegree a8L)
open lNt (lNC)
open uYU (dQK aK5 ahw kdS rPR)
open mIX (Native)
open scoped Classical
open lQd (lWN)
theorem uZM{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {G:Jet}{fuK:Fin 4}(irr:Irreducible G)(capsG:lE5 G (uZ3 fuK))
  (Q:Fin 17→Jet)(init:Initial F G (Q 0) fuK)(avoid:∀i,¬G∣Q i)
  (bio:∀i,lE5 (Q i) (dQK fuK i).shape)
  (adO:∀i γ,γ∈Γ→Native (RingHom.ker (lFC (M.label γ) (F.scalar γ)))
   (aK5 i+1) (Q i)):
  ∃kept:ℕ→Finset (Ideal dJB),
   kept 0=init.parents∧kept 1=init.parents∧Antitone kept ∧
   (∀i:Fin 17,∀n,i.val<n→ ∀J∈kept n,Native J (aK5 i+1) (Q i)) ∧
   (∀i:Fin 17,∀n,i.val<n→ ∀c:Fin 4,
    (aK5 i+1)*mass (kept n) c≤lNC (uZ3 fuK) (dQK fuK i).shape c) ∧
   ∀i:Fin 17,∀J∈kept i.val,J∉kept (i.val+1) →
    ∃C:Jet,lE5 C (dQK fuK i).shape∧toJet C∉J ∧
     ∀γ∈Γ,gbv C (M.label γ) (F.scalar γ)=0:=by
 have on (J:Ideal dJB) (mem:J∈init.parents):Active J∧dual J∧toJet G∈J:=
  let h:=init.uYk J mem
  ⟨h.1,h.2.1,h.2.2.2.1⟩
 choose S sub pass bound cut using fun i=>
  mIY.filter irr (avoid i) capsG (bio i) (uZ4 fuK)
   (uYU.uYK fuK i).2.1 init.parents on (aK5 i) (u1f i)
 let ahE (i:Fin 17):=if i=0 then init.parents else S i
 have first:ahE 0=init.parents:=by simp[ahE]
 have rzero:aK5 0=0:=by decide
 have contact_zero (J:Ideal dJB) (mem:J∈init.parents):Native J (aK5 0+1) (Q 0):=by
  intro w hw
  have hz:w.length=0:=by omega
  rw[List.length_eq_zero_iff.mp hz]
  exact(init.uYk J mem).2.2.2.2
 have sel_pass (i:Fin 17) (J:Ideal dJB) (mem:J∈ahE i):
   Native J (aK5 i+1) (Q i):=by
  by_cases zi:i=0
  · subst i;exact contact_zero J (first ▸ mem)
  · exact pass i J (by simpa only[ahE,ite_eq_right zi] using mem)
 have sel_bound (i:Fin 17) (c:Fin 4):
   (aK5 i+1)*mass (ahE i) c≤lNC (uZ3 fuK) (dQK fuK i).shape c:=by
  by_cases zi:i=0
  · subst i
    rw[rzero,Nat.zero_add,first,one_mul]
    exact lEQ.lFQ (subset_union_right (s₁:=init.uYq) (s₂:=init.parents)) c
     |>.trans (init.fits c)
  · simpa only[ahE,ite_eq_right zi] using bound i c
 let kept (n:ℕ):=init.parents.filter (fun J=>∀i:Fin 17,i.val<n→J∈ahE i)
 have spec {J n}:J∈kept n↔J∈init.parents∧ ∀i:Fin 17,i.val<n→J∈ahE i:=mem_filter
 refine⟨kept,?_,?_,?_,?_,?_,?_⟩
 · ext J;simp[kept]
 · ext J
   refine⟨fun h=>(spec.mp h).1,fun h=>spec.mpr ⟨h,?_⟩⟩
   intro i hi
   have zi:i=0:=Fin.ext (by omega)
   subst i
   exact first.symm ▸ h
 · intro n m h J mem
   exact spec.mpr ⟨(spec.mp mem).1,fun i hi=>(spec.mp mem).2 i (hi.trans_le h)⟩
 · intro i n hi J mem
   exact sel_pass i J ((spec.mp mem).2 i hi)
 · intro i n hi c
   have hsub:kept n⊆ahE i:=fun _ mem=>(spec.mp mem).2 i hi
   exact(Nat.mul_le_mul_left _ (lEQ.lFQ hsub c)).trans (sel_bound i c)
 · intro i J prev aJx
   obtain⟨root,aE7⟩:=spec.mp prev
   have fail:J∉ahE i:=by
    intro pass
    apply aJx (spec.mpr ⟨root,?_⟩)
    intro j hj
    by_cases auP:j=i
    · exact auP ▸ pass
    · apply aE7
      have diff:j.val≠i.val:=fun h=>auP (Fin.ext h)
      omega
   have nz:i≠0:=by
    intro z
    subst i
    exact fail (first.symm ▸ root)
   obtain⟨C,cap,proper,zero⟩:=cut i J root (by simpa only[ahE,ite_eq_right nz] using fail)
   exact⟨C,cap,proper,fun γ hγ=>zero _ _ (adO i γ hγ)⟩
structure Run{u deleted} {M:Model u deleted} {Γ} (F:Family M Γ)
  {D:dZ0 M.E.natDegree}(Crt:dZR D)(G:Jet) where
 fuK:Fin 4
 row:Fin 17→Jet
 ayz:∀i,row i∈l4p Crt (word M) (dQK fuK i).shape (ahw M.E.natDegree fuK i)
 azp:∀i,¬G∣row i
 initial:Initial F G (row 0) fuK
 kept:ℕ→Finset (Ideal dJB)
 start:kept 0=initial.parents
 uZP:kept 1=initial.parents
 antitone:Antitone kept
 uZ1:∀i:Fin 17,∀n,i.val<n→ ∀J∈kept n,Native J (aK5 i+1) (row i)
 cap:∀i:Fin 17,∀n,i.val<n→ ∀c:Fin 4,
  (aK5 i+1)*mass (kept n) c≤lNC (uZ3 fuK) (dQK fuK i).shape c
 cut:∀i:Fin 17,∀J∈kept i.val,J∉kept (i.val+1) →
  ∃C:Jet,lE5 C (dQK fuK i).shape∧toJet C∉J ∧
   ∀γ∈Γ,gbv C (M.label γ) (F.scalar γ)=0
theorem mJn{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  {D:dZ0 M.E.natDegree}(Crt:dZR D)
  (lo:5589≤M.E.natDegree)(hi:M.E.natDegree≤11372)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ))
  {G:Jet}(common:mI2.Common
   (l4p Crt (word M) uWn.mJa.shape (uWn.uXj M.E.natDegree)) G)
  (notSmall:¬ (lNM.jetDegree G≤1∧lNM.a8L G≤19)):
  Nonempty (Run F Crt G):=by
 obtain⟨fuK,linear,jCap,uCap,rows⟩:=uYU.uZg Crt (word M) lo hi
  common.1 common.2.2.1 common.2.1 common.2.2.2 notSmall
 choose Q inside avoid using rows
 have capsG:lE5 G (uZ3 fuK):=
  (lPo G _).mpr ⟨jCap,linear.le,uCap⟩
 have bio (i:Fin 17):lE5 (Q i) (dQK fuK i).shape:=
  l4u Crt (word M) (inside i)
 have adO (i:Fin 17) (γ:K) (hγ:γ∈Γ):
   Native (RingHom.ker (lFC (M.label γ) (F.scalar γ))) (aK5 i+1) (Q i):=
  uWJ F Crt noPole residues (inside i) (uYU.uWW lo hi fuK i) γ hγ
 obtain⟨ini⟩:=uXt F common.1 (avoid 0) capsG (bio 0)
  (fun γ hγ=>uYS (adO 0 γ hγ))
 obtain⟨kept,start,uZP,anti,uZ1,cap,cut⟩:=
  uZM common.1 capsG Q ini avoid bio adO
 exact⟨⟨fuK,Q,inside,avoid,ini,kept,start,uZP,anti,uZ1,cap,cut⟩⟩
theorem Run.uYk{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  {n:ℕ}{J:Ideal dJB}(mem:J∈R.kept n):
  Active J∧dual J∧J.height=2∧toJet G∈J∧toJet (R.row 0)∈J:=
 R.initial.uYk J (R.start ▸ R.antitone (Nat.zero_le n) mem)
end fAU.uWp
end
end Merged_R6960RescueGeometryHistory
section Merged_R6960RescueGeometryCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace fAU.uWp
open Finset Polynomial
open K1 (I K)
open a6C (L Shape Jet gbv atX dLt)
open dZW (dZ0 dZR l4p l4u kbG d0b)
open dHs (dJB lEV toJet lFC lFp CoordinateRing)
open lEQ (lE5 Active dual mass lF2 lEF weight dot lFk lFL
 lFM lGh)
open lQd lNu
open lER (hEX Parent)
open mlU.Bridge (mnh mm6)
open uYU (dQK aK5)
open scoped Classical
open mrw (msj)
open lNu (lWI)
def uYO:Shape:=⟨2407,3400,663,550000⟩
def uYN:ℕ:=uYO.m*178276-1
def uZf(s:Shape):Prop:=
 0<s.m∧s.B≤uYO.B∧s.J≤uYO.J∧s.U≤uYO.U
def uWz{h:ℕ}{D:dZ0 h}(Crt:dZR D)(w:I→L)(J:Ideal dJB):Prop:=
 ∀s,uZf s→ ∀P∈l4p Crt w s (s.m*178276-1),toJet P∈J
theorem uYP{h:ℕ}{D:dZ0 h}(Crt:dZR D)(w:I→L)
  {J:Ideal dJB}(failed:¬ uWz Crt w J):
  ∃(s:Shape) (P:Jet),0<s.m∧P∈l4p Crt w s (s.m*178276-1) ∧
   lE5 P uYO∧toJet P∉J:=by
 classical
 unfold uWz at failed
 push Not at failed
 obtain⟨s,⟨sm,sb,sj,su⟩,P,inside,proper⟩:=failed
 refine⟨s,P,sm,inside,?_,proper⟩
 intro j i nz
 obtain⟨b,v,u⟩:=l4u Crt w inside j i nz
 exact⟨b.trans sb,v.trans sj,u.trans su⟩
def Run.final{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G):
  Finset (Ideal dJB):=
 (R.kept 17).filter (uWz Crt (word M))
def Run.akE{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  (n:ℕ):Finset (Ideal dJB):=
 if n<17 then R.kept (n+1) else R.final
def Run.aJx{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  (n:ℕ):Finset (Ideal dJB):=
 R.akE n \ R.akE (n+1)
theorem Run.uYc{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  {i:ℕ}(hi:i<17):R.akE (i+1)⊆R.akE i:=by
 by_cases hn:i+1<17
 · simp only[Run.akE,ite_eq_left hi,ite_eq_left hn]
   exact R.antitone (by omega)
 · have eq:i+1=17:=by omega
   rw[Run.akE,Run.akE,ite_eq_right hn,ite_eq_left hi,eq]
   exact filter_subset _ _
theorem Run.uZR{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  {i:ℕ}{J:Ideal dJB}(hi:i<17)(mem:J∈R.akE i):Active J:=by
 rw[Run.akE,ite_eq_left hi] at mem
 exact(R.uYk mem).1
theorem Run.uZT{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G):
  R.akE 0=R.initial.parents:=by
 rw[Run.akE,ite_eq_left (by decide:0<17)]
 exact R.uZP
def u1b(fuK:Fin 4)(i:Fin 17):mnl.aCN:=
 ⟨aK5 i,⟨mHq.mHT (aK5 i+1) (uZ3 fuK),0,0⟩,dQK fuK i⟩
def uWU(fuK:Fin 4)(i:ℕ):Shape:=
 if hi:i+1<17 then mrw.aDf (u1b fuK ⟨i+1,hi⟩) else uYO
theorem uWV(fuK:Fin 4)(i:ℕ):(uWU fuK i).J≤(uWU fuK i).B:=by
 unfold uWU
 split
 · exact Nat.le_add_left _ _
 · decide
theorem Run.uX5 {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : dZ0 M.E.natDegree} {Crt : dZR D} {G : Jet} (R : Run F Crt G)
    (noPole : ∀ j i,(D.block j).eval (d0b i)≠0)
    (residues : ∀ γ∈Γ,kbG D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal dJB} (hi : i<17) (mem : J∈R.aJx i) :
    ∃ C : Jet, lE5 C (uWU R.fuK i) ∧ toJet C∉J ∧
      ∀ γ∈Γ,gbv C (M.label γ) (F.scalar γ)=0 := by
  obtain ⟨prev,aJx⟩ := mem_sdiff.mp mem
  rw [Run.akE,ite_eq_left hi] at prev
  by_cases hn : i+1<17
  · let j : Fin 17 := ⟨i+1,hn⟩
    rw [Run.akE,ite_eq_left hn] at aJx
    obtain ⟨C,cap,proper,zero⟩ := R.cut j J prev aJx
    refine ⟨C,?_,proper,zero⟩
    rw [uWU,dite_eq_left hn]
    apply msj (s:=u1b R.fuK j)
    · exact Nat.mul_le_mul_left _ (uZ4 R.fuK)
    · exact (uYU.uYK R.fuK j).2.1
    · exact Or.inr cap
  · have eq : i+1=17 := by omega
    rw [Run.akE,ite_eq_right hn] at aJx
    have hf : ¬ uWz Crt (word M) J := fun pass =>
      aJx (mem_filter.mpr ⟨eq ▸ prev,pass⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := uYP Crt (word M) hf
    rw [uWU,dite_eq_right hn]
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ
    apply uYS (r:=0)
    exact uWJ F Crt noPole residues inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<178276)) (by decide : 0<1)) γ hγ
private theorem uZU{J:Ideal dJB}{P:Jet}{z:K}{S:(Polynomial K)}
  (on:lEV J z S)(zero:gbv P z S=0):
  ∃Q∈lNx J P,lEV Q z S:=by
 let e:=lFC z S
 have incl:J⊔Ideal.span {toJet P}≤RingHom.ker e:=
  sup_le on ((Ideal.span_singleton_le_iff_mem _).mpr
   (RingHom.mem_ker.mpr ((lFp _ _ _).trans zero)))
 have:(RingHom.ker e).IsPrime:=RingHom.ker_isPrime e
 obtain⟨Q,minimal,aqL⟩:=Ideal.exists_minimalPrimes_le incl
 exact⟨Q,Ideal.mem_minimalPrimesFinset.mpr minimal,aqL⟩
theorem gds{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  (s:Shape){J:Ideal dJB}{P:Jet}(sl:s.J≤s.B)(act:Active J)
  (cap:lE5 P s)(proper:toJet P∉J)(zero:∀γ∈Γ,gbv P (M.label γ) (F.scalar γ)=0):
  ∃C:lEF,(∀fee,C.cost fee≤dot (weight s fee) (lF2 J)) ∧
   ∀γ∈Γ,uWt F J γ→γ∈C.direct∨ ∃Q∈C.avr,uWt F Q γ:=by
 let aAN (Q:Ideal dJB):=Γ.filter (uWt F Q)
 let direct:=(lNw J P).biUnion aAN
 have card:direct.card≤(lNw J P).card:=by
  have single (Q:Ideal dJB) (mem:Q∈lNw J P):(aAN Q).card≤1:=by
   obtain⟨comp,seed⟩:=mem_filter.mp mem
   let _:Q.IsPrime:=(lR2 act proper comp).1
   apply card_le_one.mpr
   intro γ hγ δ hδ
   apply uhR M
   apply dLt.injective
   apply(algebraMap a6C.FX (CoordinateRing Q)).injective
   exact(lWI seed (mem_filter.mp hγ).2).trans (lWI seed (mem_filter.mp hδ).2).symm
  calc
   _≤ ∑Q∈lNw J P,(aAN Q).card:=card_biUnion_le
   _≤ ∑_∈lNw J P,1:=sum_le_sum single
   _=_:=by simp
 let C:lEF:=⟨direct,lNB J P,by
  intro Q hQ
  obtain⟨comp,agu⟩:=mem_filter.mp hQ
  obtain⟨prime,dim⟩:=lR2 act proper comp
  exact⟨prime,dim,lQi.proof Q prime dim agu⟩⟩
 refine⟨C,?_,?_⟩
 · intro fee
   fin_cases fee
   · exact mlU.Bridge.ml1 s J P sl act cap proper
   · exact mlU.Bridge.ml0 s J P sl act cap proper
   · exact card.trans (mlU.Bridge.mlZ s J P sl act cap proper)
 · intro γ hγ on
   obtain⟨Q,comp,aqL⟩:=uZU on (zero γ hγ)
   by_cases c:lNr Q
   · exact Or.inl (mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨comp,c⟩,mem_filter.mpr ⟨hγ,aqL⟩⟩)
   · exact Or.inr ⟨Q,mem_filter.mpr ⟨comp,c⟩,aqL⟩
theorem Run.uWT{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ))
  {i:ℕ}(hi:i<17):
  ∃C:lEF,(∀fee,C.cost fee≤dot (weight (uWU R.fuK i) fee) (mass (R.aJx i))) ∧
   ∀γ∈Γ,(∃J∈R.aJx i,uWt F J γ)→γ∈C.direct∨ ∃Q∈C.avr,uWt F Q γ:=by
 have oneCut (J:Ideal dJB) (mem:J∈R.aJx i):
   ∃C:lEF,(∀fee,C.cost fee≤dot (weight (uWU R.fuK i) fee) (lF2 J)) ∧
    ∀γ∈Γ,uWt F J γ→γ∈C.direct∨ ∃Q∈C.avr,uWt F Q γ:=by
  obtain⟨P,cap,proper,zero⟩:=R.uX5 noPole residues hi mem
  exact gds F _ (uWV _ _) (R.uZR hi (mem_sdiff.mp mem).1) cap proper zero
 let C (J:Ideal dJB):lEF:=
  if mem:J∈R.aJx i then Classical.choose (oneCut J mem) else lFk
 have spec (J:Ideal dJB) (mem:J∈R.aJx i):
   (∀fee,(C J).cost fee≤dot (weight (uWU R.fuK i) fee) (lF2 J)) ∧
    ∀γ∈Γ,uWt F J γ→γ∈(C J).direct∨ ∃Q∈(C J).avr,uWt F Q γ:=by
  simpa only[C,dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
 refine⟨lFL (R.aJx i) C,?_,?_⟩
 · intro fee
   exact(lFM _ _ _).trans ((sum_le_sum fun J mem=>(spec J mem).1 fee).trans_eq (lGh _ _))
 · rintro γ hγ ⟨J,mem,on⟩
   rcases (spec J mem).2 γ hγ on with point | ⟨Q,hQ,hmark⟩
   · exact Or.inl (mem_biUnion.mpr ⟨J,mem,point⟩)
   · exact Or.inr ⟨Q,mem_biUnion.mpr ⟨J,mem,hQ⟩,hmark⟩
theorem Run.uYD{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  {J:Ideal dJB}(mem:J∈R.initial.parents):
  J∈R.final∨ ∃i<17,J∈R.aJx i:=by
 by_cases h:∃i<17,J∈R.aJx i
 · exact Or.inr h
 · have akE:∀n≤17,J∈R.akE n:=by
    intro n hn
    induction n with
    | zero=>exact R.uZT.symm ▸ mem
    | succ n ih=>
     by_contra absent
     exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
   exact Or.inl (by simpa[Run.akE] using akE 17 le_rfl)
def uWu{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  (q:hEX)(γ:K):Prop:=
 ∀P∈q.asIdeal,gbv P (M.label γ) (F.scalar γ)=0
def uWy{h:ℕ}{D:dZ0 h}(Crt:dZR D)(w:I→L)(q:hEX):Prop:=
 ∀s,uZf s→ ∀P∈l4p Crt w s (s.m*178276-1),P∈q.asIdeal
theorem uWy.original{h:ℕ}{D:dZ0 h}{Crt:dZR D}{w:I→L}
  {q:hEX}(pass:uWy Crt w q):
  ∀P∈l4p Crt w uYO uYN,P∈q.asIdeal:=
 pass uYO ⟨by decide,le_rfl,le_rfl,le_rfl⟩
theorem Run.uYR{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G):
  ∃S:Finset hEX,(∀q∈S,Parent q∧uWy Crt (word M) q) ∧
   (∀q∈S,∃J∈R.final,q.asIdeal=J.comap dHs.toJet) ∧
   ∀γ∈Γ,(∃J∈R.final,uWt F J γ)→ ∃q∈S,uWu F q γ:=by
 let getGeom (J:R.final):=R.uYk (mem_filter.mp J.property).1
 let agK (J:R.final):=mnh J.val (getGeom J).1.prime
 let S:=R.final.attach.image agK
 refine⟨S,?_,?_,?_⟩
 · intro q hq
   obtain⟨J,_,rfl⟩:=mem_image.mp hq
   have hJ:=getGeom J
   exact⟨mm6 hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
 · intro q hq
   obtain⟨J,_,rfl⟩:=mem_image.mp hq
   exact⟨J.val,J.property,rfl⟩
 · rintro γ _ ⟨J,hJ,on⟩
   let q:R.final:=⟨J,hJ⟩
   refine⟨agK q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
   intro P mem
   rw[←lFp]
   exact RingHom.mem_ker.mp (on mem)
theorem Run.uYQ{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G):
  ∃S:Finset hEX,(∀q∈S,Parent q∧uWy Crt (word M) q) ∧
   ∀γ∈Γ,(∃J∈R.final,uWt F J γ)→ ∃q∈S,uWu F q γ:=by
 obtain⟨S,geom,_,marks⟩:=R.uYR
 exact⟨S,geom,marks⟩
end fAU.uWp
end
end Merged_R6960RescueGeometryCuts
section Merged_R6960RescueGeometryBills
noncomputable section
namespace fAU.uWp
open Finset Polynomial
open K1 (I K)
open a6C (Shape Jet atX gbv)
open dZW (dZ0 dZR kbG d0b)
open dHs (dJB)
open lEQ (mass weight dot lEF lFk lFQ)
open lNt (lNC)
open lER (hEX Parent)
open uYU (dQK aK5)
open mrB (kBv msM msc msN mty mrO)
open scoped Classical
def uXr(fuK:Fin 4):kBv:=fun k=>uXq fuK k
def history(fuK:Fin 4):ℕ→kBv
 | 0=>uXr fuK
 | n+1=>fun k=>
  if hn:n+1<17 then
   let i:Fin 17:=⟨n+1,hn⟩
   min (history fuK n k)
    ((lNC (uZ3 fuK) (dQK fuK i).shape k:ℚ)/(aK5 i+1))
  else history fuK n k
theorem Run.uZN{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  (n:ℕ)(k:Fin 4):msM (R.kept n) k≤uXr R.fuK k:=by
 have sub:R.kept n⊆R.initial.parents:=by
  simpa only[R.start] using (R.antitone (Nat.zero_le n):R.kept n⊆R.kept 0)
 exact(Nat.cast_le (α:=ℚ)).mpr ((lFQ (sub.trans subset_union_right) k).trans (R.initial.fits k))
theorem Run.uZL{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  {i n:ℕ}(hi:i<17)(aE7:i<n)(k:Fin 4):
  msM (R.kept n) k≤history R.fuK i k:=by
 induction i with
 | zero=>exact R.uZN n k
 | succ i ih=>
  simp only[history,dite_eq_left hi]
  apply le_min (ih (by omega) (by omega))
  let j:Fin 17:=⟨i+1,hi⟩
  change msM (R.kept n) k≤(lNC (uZ3 R.fuK) (dQK R.fuK j).shape k:ℚ)/(aK5 j+1)
  have pos:(0:ℚ)<aK5 j+1:=by positivity
  apply(le_div_iff₀ pos).mpr
  have bound:=R.cap j n aE7 k
  rw[Nat.mul_comm] at bound
  unfold msM
  exact_mod_cast bound
theorem Run.uZS{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  {i:ℕ}(hi:i<17)(k:Fin 4):msM (R.akE i) k≤history R.fuK i k:=by
 rw[Run.akE,ite_eq_left hi]
 exact R.uZL hi (Nat.lt_succ_self _) k
theorem Run.uXG{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  {i:ℕ}(hi:i<17)(k:Fin 4):msM (R.akE i) k≤uXr R.fuK k:=by
 rw[Run.akE,ite_eq_left hi]
 exact R.uZN _ k
def d49(fuK:Fin 4)(fee:Fin 3)(i:ℕ):kBv:=
 fun k=>weight (uWU fuK i) fee k
def uYE(fuK:Fin 4):ℚ:=mty 17 (d49 fuK 0) (history fuK)
def uYl(fuK:Fin 4):ℚ:=mty 17 (d49 fuK 2) (fun _=>uXr fuK)
def uXs(fuK:Fin 4):ℕ:=(K1.p+1)*uXq fuK 2+uXq fuK 3
theorem uYI(fuK:Fin 4):uYE fuK<(K1.p:ℚ):=by
 fin_cases fuK<;>decide+kernel
def Initial.uYF{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {G Q₀:Jet}{fuK:Fin 4}(ini:Initial F G Q₀ fuK):Finset K:=
 Γ.filter (fun γ=>ini.dGM.Covers (M.label γ))
def Initial.uYg{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {G Q₀:Jet}{fuK:Fin 4}(ini:Initial F G Q₀ fuK):Finset K:=
 Γ.filter (fun γ=>atX (F.scalar γ)∈ini.uYi)
theorem Initial.lF9{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {G Q₀:Jet}{fuK:Fin 4}(ini:Initial F G Q₀ fuK):
  ini.uYF.card≤uXs fuK:=by
 have bound:=lER.lF9 (T:=ini.uYF) (uhR M).injOn ini.dGM
  (ini.qrv.trans_lt (uXu fuK 2)) (fun _ hγ=>(mem_filter.mp hγ).2)
 exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.qrv) ini.uYJ)
theorem Initial.uZ0{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {G Q₀:Jet}{fuK:Fin 4}(ini:Initial F G Q₀ fuK):
  ini.uYg.card≤uXq fuK 0:=by
 refine(card_le_card_of_injOn (fun γ=>atX (F.scalar γ)) (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.uZZ
 intro γ hγ δ hδ eq
 exact F.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1 (lER.lF0 eq)
structure uWl{u deleted} {M:Model u deleted} {Γ} {F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G) where
 cover:ℕ→lEF
 cost:∀i<17,∀fee,(cover i).cost fee≤dot (weight (uWU R.fuK i) fee) (mass (R.aJx i))
 covers:∀i<17,∀γ∈Γ,(∃J∈R.aJx i,uWt F J γ) →
  γ∈(cover i).direct∨ ∃Q∈(cover i).avr,uWt F Q γ
theorem Run.uWS{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ)):Nonempty (uWl R):=by
 have pick (i:ℕ):∃C:lEF,i<17 →
   (∀fee,C.cost fee≤dot (weight (uWU R.fuK i) fee) (mass (R.aJx i))) ∧
   ∀γ∈Γ,(∃J∈R.aJx i,uWt F J γ)→γ∈C.direct∨ ∃Q∈C.avr,uWt F Q γ:=by
  by_cases hi:i<17
  · obtain⟨C,cap,cover⟩:=R.uWT noPole residues hi
    exact⟨C,fun _=>⟨cap,cover⟩⟩
  · exact⟨lFk,fun h=>(hi h).elim⟩
 choose C hC using pick
 exact⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩
theorem uWl.uWO{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}{R:Run F Crt G}
  (C:uWl R){i:ℕ}(hi:i<17)(fee:Fin 3):
  ((C.cover i).cost fee:ℚ)≤msc (d49 R.fuK fee i) (msM (R.aJx i)):=by
 have bound:=(Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
 simpa only[d49,msc,dot,msM,Nat.cast_sum,Nat.cast_mul] using bound
theorem uWl.uYG{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}{R:Run F Crt G}
  (C:uWl R):(∑i∈range 17,((C.cover i).cost 0:ℚ))≤uYE R.fuK:=
 (sum_le_sum fun _ h=>C.uWO (mem_range.mp h) 0).trans
  (mrO 17 _ _ R.akE R.aJx (fun _ hi=>R.uYc hi) (fun _ _=>subset_rfl)
   (fun _ hi=>R.uZS hi))
def uWl.uYm{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}{R:Run F Crt G}
  (C:uWl R):Finset K:=(range 17).biUnion fun i=>(C.cover i).direct
theorem uWl.uYn{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}{R:Run F Crt G}
  (C:uWl R):(C.uYm.card:ℚ)≤uYl R.fuK:=by
 calc
  _≤ ∑i∈range 17,((C.cover i).cost 2:ℚ):=by
   exact_mod_cast (show C.uYm.card≤ ∑i∈range 17,(C.cover i).direct.card from card_biUnion_le)
  _≤ ∑i∈range 17,msc (d49 R.fuK 2 i) (msM (R.aJx i)):=
   sum_le_sum fun i h=>C.uWO (mem_range.mp h) 2
  _≤_:=mrO 17 _ _ R.akE R.aJx (fun _ hi=>R.uYc hi) (fun _ _=>subset_rfl)
   (fun _ hi=>R.uXG hi)
def uWB(first:kBv)(adu:ℕ→kBv):ℕ→kBv
 | 0=>first
 | i+1=>adu i
private def Run.uXz{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G):
  ℕ→Finset (Ideal dJB)
 | 0=>R.initial.uYq∪R.initial.parents
 | i+1=>R.akE i
private def Run.uXA{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G):
  ℕ→Finset (Ideal dJB)
 | 0=>R.initial.uYq
 | i+1=>R.aJx i
theorem Run.uXC{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  (rank:kBv)(cut:ℕ→kBv):
  msc rank (msM R.initial.uYq)+(∑i∈range 17,msc (cut i) (msM (R.aJx i))) +
   msc (mrB.running (uWB rank cut) 18) (msM R.final) ≤
   mty 18 (uWB rank cut) (uWB (uXr R.fuK) (history R.fuK)):=by
 have aav:=mrB.mrP 18 (uWB rank cut) (uWB (uXr R.fuK) (history R.fuK))
  R.uXz R.uXA ?_ ?_ ?_
 · rw[show 18=17+1 by decide,sum_range_succ'] at aav
   have final:R.uXz 18=R.final:=by simp[Run.uXz,Run.akE]
   simpa only[uWB,Run.uXA,final,add_comm] using aav
 · intro i hi
   cases i with
   | zero=>simpa only[Run.uXz,R.uZT] using
     (subset_union_right:R.initial.parents⊆ R.initial.uYq∪R.initial.parents)
   | succ i=>exact R.uYc (by omega)
 · intro i hi
   cases i with
   | zero=>
    intro J mem
    apply mem_sdiff.mpr
    refine⟨mem_union_left _ mem,?_⟩
    rw[Run.uXz,R.uZT]
    exact fun h=>(disjoint_left.mp R.initial.disjoint) mem h
   | succ i=>exact subset_rfl
 · intro i hi k
   cases i with
   | zero=>exact(Nat.cast_le (α:=ℚ)).mpr (R.initial.fits k)
   | succ i=>exact R.uZS (by omega) k
theorem Run.uXB{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{G:Jet}(R:Run F Crt G)
  (rank:kBv)(cut:ℕ→kBv):
  msc rank (msM R.initial.uYq)+(∑i∈range 17,msc (cut i) (msM (R.aJx i))) ≤
   mty 18 (uWB rank cut) (uWB (uXr R.fuK) (history R.fuK)):=
 (le_add_of_nonneg_right (mrB.mst 18 (uWB rank cut) R.final)).trans
  (R.uXC rank cut)
theorem uZQ{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  {D:dZ0 M.E.natDegree}(Crt:dZR D)
  (lo:5589≤M.E.natDegree)(hi:M.E.natDegree≤11372)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ))
  {G:Jet}(common:mI2.Common
   (dZW.l4p Crt (word M) uWn.mJa.shape (uWn.uXj M.E.natDegree)) G)
  (notSmall:¬ (lNM.jetDegree G≤1∧lNM.a8L G≤19)):
  ∃(R:Run F Crt G) (C:uWl R) (S:Finset hEX),
   (∀q∈S,Parent q∧uWy Crt (word M) q) ∧
   ∀γ∈Γ,gbv G (M.label γ) (F.scalar γ)=0 →
    γ∈R.initial.uYF∨γ∈R.initial.uYg ∨
    (∃J∈R.initial.uYq,uWt F J γ)∨γ∈C.uYm ∨
    (∃i<17,∃Q∈(C.cover i).avr,uWt F Q γ)∨ ∃q∈S,uWu F q γ:=by
 obtain⟨R⟩:=mJn F Crt lo hi noPole residues common notSmall
 obtain⟨C⟩:=R.uWS noPole residues
 obtain⟨S,geom,pass⟩:=R.uYQ
 refine⟨R,C,S,geom,?_⟩
 intro γ hγ zero
 rcases R.initial.covers γ hγ zero with seed | ordinate | rank | ⟨J,mem,on⟩
 · exact Or.inl (mem_filter.mpr ⟨hγ,seed⟩)
 · exact Or.inr (Or.inl (mem_filter.mpr ⟨hγ,ordinate⟩))
 · exact Or.inr (Or.inr (Or.inl rank))
 · rcases R.uYD mem with final | ⟨i,hi,aJx⟩
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pass γ hγ ⟨J,final,on⟩)))))
   · rcases C.covers i hi γ hγ ⟨J,aJx,on⟩ with point | curve
     · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩))))
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,curve⟩))))
end fAU.uWp
end
end Merged_R6960RescueGeometryBills
end Z6969Source0578
end Merged_Z7000FarBanksPack
end
