import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
import ProximityPrize.SubmissionBinaryLower.PriceLift85x12
import ProximityPrize.SubmissionBinaryLower.PriceLift85x7
import ProximityPrize.SubmissionBinaryLower.PriceLift85x8
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kYF {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have AV:=JXH q gate.cross15
 have AW:=JQP q gate.crossPlus73
 have T:=JsB q gate.cross3
 have _X:=JsA q gate.crossEven73
 have BC:=JXw q gate.short63
 have AE:=Jg3 q gate.short41b
 have AC:=Jst q gate.wr72
 have I:=JsE q triple
 have M:=udf q b.p15
 have N:=udr q b.p10
 have AJ:=ug9 q b.p12
 have A:=ueo q b.p11
 have BB:=uwd q b.r2
 have K:=ueR q b.p17
 have O:=uiy q b.r0
 have AN:=uoP q b.r1
 have AF:=uiz q b.r3
 have B:=ume q cut
 have D:=uph q mn
 have E:=usm q cutX
 have AP:=uej q band.cc
 have F:=udW q (le_refl 0)
 have AQ:=uf5 q (le_refl 0)
 have R:=ui6 q ht
 have G:=udy q (le_refl 0)
 have _Y:=ueb q band.cap
 have H:=udX q b.p9
 have P:=udY q b.p16
 have AR:=uiN q b.p16
 have W:=ud3 q b.p8
 have AG:=uhS q b.p13
 have AS:=ueI q band.xx
 have AT:=ueC q b.p14
 have S:=ug5 q rfl
 have L:=udh q b.n0
 have AU:=ueh q b.n1
 have U:=udt q b.n3
 have _Z:=Jos q gate.extra359
 have AD:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have J:=uyt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=kx9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AB:=kx6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have V:=kxh q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have Q:=knI q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AH:=knJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AX:=JQD q geo.tr.1
 have AI:=JQQ q band
 have AY:=JrF q geo.tr.1
 have AZ:=Jsv q geo.tr.2
 have BA:=JsF q geo.tr.2
 have AK:=JZY q band
 have AL:=v74 q band
 have AM:=vt0 q band
 have AO:=yIb q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6L (z:=q) AW AC I M N A K B D E (ui2 q gFee pos) (ugA q bad) F G _Y H W S L J V Q
  ·exact k6M (z:=q) AW AC I M N A K O B D E (ui3 q gFee neg) (ugA q bad) F G _Y H P S L J V Q
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6V (z:=q) AV AE I M N A K B D E (ui2 q gFee pos) (ugS q bad) F R G _Y H W S U J Q
  ·exact k6W (z:=q) AV AE I M N A K O B D E (ui3 q gFee neg) (ugS q bad) F R G _Y H P S U J Q
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6T (z:=q) I M N AJ A BB K O AN B D E (ui2 q gFee pos) (uf9 q a9) F R G H (ubz q pos) P AR W S L AU _Z AD J V Q AL AM AX BA
  ·exact k6U (z:=q) BC AC I M N A K O B D E (ui3 q gFee neg) (uf9 q a9) F R G H P S L AU _Z J V Q AL AM
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6P (z:=q) T (JoS q bad) I M N A K B D E (ui2 q gFee pos) F R G H W S L U J AB Q
  ·exact k6Q (z:=q) T (JoS q bad) I M N A K O B D E (ui3 q gFee neg) F R G H P S L U J AB Q
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6Z (z:=q) T _X I M N A K B D E (ui2 q gFee pos) (ugL q bad) F AQ G _Y H W L J V
  ·exact k70 (z:=q) T _X I M N A K O B D E (ui3 q gFee neg) (ugL q bad) F AQ G _Y H P L J V
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6R (z:=q) T _X I M N A K B D E (ui2 q gFee pos) (ugK q a8) F R G H W S L J AB Q
  ·exact k6S (z:=q) T _X I M N A K O B D E (ui3 q gFee neg) (ugK q a8) F R G H P S L J AB Q
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k75 (z:=q) T I M N A K B D E (ui2 q gFee pos) (ugJ q bad) F R G H W S L U J AB Q
  ·exact k76 (z:=q) T I M N A K O B D E (ui3 q gFee neg) (ugJ q bad) F R G H P S L U J AB Q
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6X (z:=q) AC I M N A B D E (ui2 q gFee pos) (ugC q a7) F R G H (ubz q pos) W S L _Z AD J Q
  ·exact k6Y (z:=q) AC I M N A K O B D E (ui3 q gFee neg) (ugC q a7) F R G H P S L _Z AD J Q
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k71 (z:=q) T _X I A K O B D E (ui2 q gFee pos) (ugE q bad) F G H (ubz q pos) P L U J AA V
  ·exact k72 (z:=q) T _X I A K O AF B D E (ui3 q gFee neg) (ugE q bad) F G H P AG L U J AA V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YUa (z:=q) AE I M N A K O B D E (ui2 q gFee pos) (ugB q bad) F R G H P L U J AA
  ·exact YUb (z:=q) AE I A K O AF B D E (ui3 q gFee neg) (ugB q bad) F R G H P AG L U J AA
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k73 (z:=q) I M N AJ A K O AN B D E (ui2 q gFee pos) (ulD q ab) AP F R G _Y H (ubz q pos) P AR W AS AT S L _Z AD J V Q AH AK AI AY AZ AO
  ·exact k74 (z:=q) I M N A K O B D E (ui3 q gFee neg) (ulD q ab) AP F R G H P AS AT S L _Z AD J V Q AH AK AI AO
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6N (z:=q) T _X I A K O B D E (ui2 q gFee pos) (ugj q ai) F G H (ubz q pos) P L U J AA V
  ·exact k6O (z:=q) T _X I A K O AF B D E (ui3 q gFee neg) (ugj q ai) F G H P AG L U J AA V
theorem kYG {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have ao:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AK:=JrN q gate.crossFour68
 have AJ:=Jg3 q gate.short41b
 have E:=JsE q triple
 have A:=udf q b.p15
 have Q:=ue8 q r.r3
 have R:=udr q b.p10
 have M:=ud8 q r.r0
 have U:=uen q r.r4
 have _X:=ueo q b.p11
 have S:=ueR q b.p17
 have J:=ueE q r.r6
 have B:=ume q cut
 have G:=uph q mn
 have H:=udW q r.dn
 have BC:=ujr q ao
 have AO:=uf5 q r.tn
 have AE:=ugu q r.ht
 have W:=udy q r.un
 have AF:=ujs q r.ixn
 have AB:=ufd q r.ha
 have V:=ueb q band.cap
 have AC:=ufe q r.sn
 have D:=udX q b.p9
 have K:=udY q b.p16
 have P:=ud3 q b.p8
 have BG:=ug5 q rfl
 have L:=udh q b.n0
 have O:=ueh q b.n1
 have I:=udt q b.n3
 have F:=uyt q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9E (z:=q) AK AJ E A Q M U J B G (ui2 q gFee pos) (ugD q bad) AE W AB V AC D K L O I F
  ·exact k9F (z:=q) AK AJ E A Q M U J B G (ui3 q gFee neg) (ugD q bad) AE W AB V AC D K L O I F
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcy (z:=q) AJ E A R _X S B G (ui2 q gFee pos) (ugb q bad) H AO W V D P O I F
  ·exact k9D (z:=q) AJ E A R _X S J B G (ui3 q gFee neg) (ugb q bad) H BC AO AF V D K BG O I F
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have cutX:=(band.cut64x73 rfl).2
  have triple:=band.triple64x73 rfl
  have gFee:=rebate.1.1
  norm_num at gFee
  have E:=JsE q triple
  have A:=udf q b.p15
  have R:=udr q b.p10
  have _X:=ueo q b.p11
  have S:=ueR q b.p17
  have J:=ueE q r.r6
  have B:=ume q cut
  have G:=uph q mn
  have N:=usm q cutX
  have AD:=unh q r.bn
  have H:=udW q r.dn
  have W:=udy q r.un
  have AF:=ujs q r.ixn
  have V:=ueb q band.cap
  have D:=udX q b.p9
  have K:=udY q b.p16
  have P:=ud3 q b.p8
  have L:=udh q b.n0
  have O:=ueh q b.n1
  have F:=uyt q prices
  have AH:=kxz q duo
  have AI:=kxh q duo
  intro hd ht hu hi
  by_contra ab
  obtain ⟨h1,h2⟩:=not_or.mp ab
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcB (z:=q) E A R _X S B G N (ui2 q gFee pos) AD H W V D P L O F AH AI (JR3 q ⟨ht,bad⟩)
  ·exact kcC (z:=q) E A R _X S J B G N (ui3 q gFee neg) AD H W AF V D K L O F AH AI (JR3 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,aq,al,ap⟩:=js
    norm_num at cashmin
    have boundJB:JB+256<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut64x73 rfl).2
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have _Y:=Jli q failB
    have E:=JsE q triple
    have A:=udf q b.p15
    have Q:=ue8 q r.r3
    have M:=ud8 q r.r0
    have U:=uen q r.r4
    have J:=ueE q r.r6
    have B:=ume q cut
    have G:=uph q mn
    have N:=usm q cutX
    have H:=udW q r.dn
    have _Z:=uiY q bound
    have AA:=uid q gm
    have AB:=ufd q r.ha
    have T:=ug3 q jn
    have AP:=uge q lm
    have AC:=ufe q r.sn
    have D:=udX q b.p9
    have K:=udY q b.p16
    have P:=ud3 q b.p8
    have L:=udh q b.n0
    have O:=ueh q b.n1
    have I:=udt q b.n3
    have F:=uyt q prices
    have AU:=yIL q boundJB
    have AV:=kxR q jetPay
    by_contra! bad
    obtain ⟨ab,a9,ak,am,ai,aj,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kcF (z:=q) (Jss q a7) (Jsw q a8) _Y E A Q M U B G N (ui2 q gFee pos) H _Z AA T AP D (ubz q pos) P L O I F AU AV
    ·exact kcG (z:=q) (Jss q a7) (Jsw q a8) _Y E A Q M U J B G N (ui3 q gFee neg) H _Z AA AB T AP AC D K L O I F AU AV
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,aq,al,ap⟩:=js
    norm_num at cashmin
    have boundJB:JB+128<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+1*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut64x73 rfl).2
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have _Y:=Jli q failB
    have E:=JsE q triple
    have A:=udf q b.p15
    have Q:=ue8 q r.r3
    have M:=ud8 q r.r0
    have U:=uen q r.r4
    have J:=ueE q r.r6
    have B:=ume q cut
    have G:=uph q mn
    have N:=usm q cutX
    have AN:=u3s q boostT
    have H:=udW q r.dn
    have _Z:=uiY q bound
    have AA:=uid q gm
    have AB:=ufd q r.ha
    have T:=ug3 q jn
    have AG:=umJ q ln
    have AC:=ufe q r.sn
    have D:=udX q b.p9
    have K:=udY q b.p16
    have P:=ud3 q b.p8
    have I:=udt q b.n3
    have F:=uyt q prices
    have AS:=yIK q boundJB
    have AT:=kxQ q jetPay
    by_contra! bad
    obtain ⟨ab,a9,ak,am,ai,aj,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kcD (z:=q) (JQM q aj) (JY4 q a9) (Jss q a7) (Jsw q a8) _Y E A Q M U B G N (ui2 q gFee pos) AN H _Z AA T AG D (ubz q pos) P I F AS AT
    ·exact kcE (z:=q) (JQM q aj) (JY4 q a9) (Jss q a7) (Jsw q a8) _Y E A Q M U J B G N (ui3 q gFee neg) AN H _Z AA AB T AG AC D K I F AS AT
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,aq,al,ap⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut64x73 rfl).2
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have _Y:=Jli q failB
    have E:=JsE q triple
    have A:=udf q b.p15
    have Q:=ue8 q r.r3
    have R:=udr q b.p10
    have AZ:=ug9 q b.p12
    have M:=ud8 q r.r0
    have U:=uen q r.r4
    have S:=ueR q b.p17
    have J:=ueE q r.r6
    have BA:=uk5 q r.r7
    have B:=ume q cut
    have G:=uph q mn
    have N:=usm q cutX
    have BB:=uej q band.cc
    have H:=udW q r.dn
    have _Z:=uiY q bound
    have AA:=uid q gm
    have AB:=ufd q r.ha
    have T:=ug3 q jn
    have AG:=umJ q ln
    have AC:=ufe q r.sn
    have D:=udX q b.p9
    have K:=udY q b.p16
    have BD:=uiN q b.p16
    have P:=ud3 q b.p8
    have BE:=ueI q band.xx
    have BF:=ueC q b.p14
    have L:=udh q b.n0
    have O:=ueh q b.n1
    have I:=udt q b.n3
    have F:=uyt q prices
    have AH:=kxz q duo
    have AI:=kxh q duo
    have AW:=kxS q jetPay
    have AL:=JQQ q band
    have AX:=JrF q geo.tr.1
    have AY:=JsF q geo.tr.2
    have AM:=JY7 q band
    by_contra! bad
    obtain ⟨ab,a9,ak,am,ai,aj,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kcH (z:=q) (Jsz q ai) (Jss q a7) _Y E A Q R AZ M U S J BA B G N (ui2 q gFee pos) H _Z AA AB T AG AC D (ubz q pos) K BD P L O I F AH AI AW AM AL AX AY
    ·exact kcI (z:=q) (Jsz q ai) (Jss q a7) _Y E A Q R M S J B (ui3 q gFee neg) BB H _Z AA T AG D K P BE BF L O I F AH AI AW AM AL
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have E:=JsE q triple
   have A:=udf q b.p15
   have R:=udr q b.p10
   have M:=ud8 q r.r0
   have _X:=ueo q b.p11
   have S:=ueR q b.p17
   have J:=ueE q r.r6
   have B:=ume q cut
   have G:=uph q mn
   have N:=usm q cutX
   have AD:=unh q r.bn
   have H:=udW q r.dn
   have AE:=ugu q r.ht
   have W:=udy q r.un
   have AF:=ujs q r.ixn
   have T:=ug3 q jn
   have V:=ueb q band.cap
   have D:=udX q b.p9
   have K:=udY q b.p16
   have P:=ud3 q b.p8
   have L:=udh q b.n0
   have I:=udt q b.n3
   have AQ:=JjU q gate.extra376
   have F:=uyt q prices
   have AR:=kxP q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kcz (z:=q) E A R M _X S B G N (ui2 q gFee pos) (ugM q bad) AD H AE W T V D P L I AQ F AR
   ·exact kcA (z:=q) E A R _X S J B G N (ui3 q gFee neg) (ugM q bad) AD H AE W AF T V D K L I AQ F AR
theorem kYH {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have AH:=JrN q gate.crossFour68
 have AM:=JsB q gate.cross3
 have S:=JsA q gate.crossEven73
 have _Y:=Jg3 q gate.short41b
 have _Z:=Jst q gate.wr72
 have V:=Jsq q fine512
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AN:=ug9 q b.p12
 have G:=ueo q b.p11
 have M:=ueR q b.p17
 have T:=uiy q b.r0
 have AB:=uiz q b.r3
 have A:=um4 q cut
 have H:=unM q mn
 have AU:=uej q band.cc
 have B:=udW q (le_refl 0)
 have _X:=uf5 q (le_refl 0)
 have N:=ui6 q ht
 have C:=udy q (le_refl 0)
 have AP:=ueb q band.cap
 have I:=udX q b.p9
 have P:=udY q b.p16
 have AQ:=uiN q b.p16
 have U:=ud3 q b.p8
 have AR:=ujf q b.p13
 have AC:=uhS q b.p13
 have D:=ueI q band.xx
 have J:=ueC q b.p14
 have AS:=ug5 q rfl
 have AD:=uqA q b.hz
 have E:=udh q b.n0
 have AE:=ueh q b.n1
 have O:=udt q b.n3
 have AF:=Jos q gate.extra359
 have AG:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have F:=kxb q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AT:=kxA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have Q:=kxj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have R:=kxB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=kxE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=knK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AI:=knL q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AJ:=knM q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AK:=yzw q band
 have AL:=JQD q geo.tr.1
 have AO:=y1g q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k77 (z:=q) _Z K L G A H (ugA q bad) B _X C (uer q fee pos) I (ubz q pos) U D J E F Q R
  ·exact k78 (z:=q) _Z K L G M T A H (ugA q bad) B _X C (ues q fee neg) I P D J E F Q R
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7h (z:=q) _Y V K L G A H (ugS q bad) B _X C (uer q fee pos) I (ubz q pos) U D J E O F
  ·exact k7i (z:=q) _Y V K L G M T A H (ugS q bad) B _X C (ues q fee neg) I P D J E O F
 ·by_contra! bad
  have ab:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7f (z:=q) K L AN G M A H (uf9 q ab) B N C (uer q fee pos) I (ubz q pos) AQ U AR D AD E AF AG F Q R AA AO AL
  ·exact k7g (z:=q) K L G M T A H B N C (ues q fee neg) I P D J E AG F Q R (JXC q bad)
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7b (z:=q) S V (JoS q bad) K L G A H B N C (uer q fee pos) I (ubz q pos) U D J E O F W
  ·exact k7c (z:=q) S V (JoS q bad) K L G M T A H B N C (ues q fee neg) I P D J E O F W
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7l (z:=q) AM S K L G A H (ugL q bad) B N C (uer q fee pos) I (ubz q pos) U D J E F Q R
  ·exact k7m (z:=q) AM S K L G M T A H (ugL q bad) B N C (ues q fee neg) I P D J E F Q R
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7d (z:=q) S V K L G A H (ugK q a8) B N C (uer q fee pos) I (ubz q pos) U D J E O F W
  ·exact k7e (z:=q) S V K L G M T A H (ugK q a8) B N C (ues q fee neg) I P D J E O F W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7r (z:=q) S V K L G A H (ugJ q bad) B N C (uer q fee pos) I (ubz q pos) U D J E O F W
  ·exact k7s (z:=q) S V K L G M T A H (ugJ q bad) B N C (ues q fee neg) I P D J E O F W
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7j (z:=q) _Z V K L G A H (ugC q a7) B _X C (uer q fee pos) I (ubz q pos) U D E F AO
  ·exact k7k (z:=q) _Z V K L G M T A (ugC q a7) AU B _X C (ues q fee neg) I P D J E F AK
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7n (z:=q) S G M T A H (ugE q bad) B C AP (uer q fee pos) I (ubz q pos) P D E O F AT Q R
  ·exact k7o (z:=q) S G M T AB A H (ugE q bad) B C AP (ues q fee neg) I P AC D E O F AT Q R
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ1 (z:=q) AH _Y G M T A H (ugB q bad) B C (uer q fee pos) (ubz q pos) P D AD E AE O F Q AA
  ·exact YZ2 (z:=q) AH _Y M AB A H (ugB q bad) B C (ues q fee neg) P AC D AD E AE O F Q R AA
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have aj:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7p (z:=q) AN M A H (ulD q a9) (uhR q aj) B N C (uer q fee pos) I (ubz q pos) AQ U AR D J AS E AF F R AI AJ AL
  ·exact k7q (z:=q) K L G M A (ulD q a9) B N C (ues q fee neg) I U D J AS E AE AF AG F Q R AA AI AJ AK
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k79 (z:=q) S G M A H (ugj q ai) B N C (uer q fee pos) I (ubz q pos) U D J E O F Q R
  ·exact k7a (z:=q) S G M T AB A H (ugj q ai) B N C (ues q fee neg) I P AC D J E O F Q R
theorem kYI {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AP:=JrI q gate.crossFour73
 have _Y:=Jg3 q gate.short41b
 have I:=Jsq q fine512
 have F:=udf q b.p15
 have K:=ue8 q r.r3
 have L:=udr q b.p10
 have V:=ud8 q r.r0
 have T:=uen q r.r4
 have W:=ueo q b.p11
 have U:=ueR q b.p17
 have M:=ueE q r.r6
 have A:=um4 q cut
 have G:=unM q mn
 have B:=udW q r.dn
 have AE:=ujr q a8
 have AA:=uf5 q r.tn
 have AT:=ugu q r.ht
 have N:=udy q r.un
 have AM:=ujs q r.ixn
 have AB:=ufd q r.ha
 have AW:=ueb q band.cap
 have AD:=ufe q r.sn
 have C:=udX q b.p9
 have O:=udY q b.p16
 have P:=ud3 q b.p8
 have D:=ueI q band.xx
 have H:=ueC q b.p14
 have AF:=ug5 q rfl
 have Q:=udh q b.n0
 have J:=ueh q b.n1
 have R:=udt q b.n3
 have E:=kxb q prices
 have AX:=kxA q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcN (z:=q) AP I F K L T A G (ugD q bad) B AT N (uer q fee pos) C (ubz q pos) D H Q J E AX
  ·exact kcO (z:=q) AP I F K V T M A G (ugD q bad) B AT N AB AD (ues q fee neg) C O D H Q J E AX
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcJ (z:=q) _Y F L W U A G (ugb q bad) B AE AA AW (uer q fee pos) C P D H AF J R E
  ·exact kcK (z:=q) _Y I F L W U M A (ugb q bad) B AE AA AM AW (ues q fee neg) C O D H AF J R E
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine512:=band.fine512 (by decide)
  have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have I:=Jsq q fine512
  have AK:=urv q r.r2
  have F:=udf q b.p15
  have L:=udr q b.p10
  have AL:=ug9 q b.p12
  have W:=ueo q b.p11
  have U:=ueR q b.p17
  have M:=ueE q r.r6
  have A:=um4 q cut
  have G:=unM q mn
  have B:=udW q r.dn
  have AE:=ujr q a8
  have AA:=uf5 q r.tn
  have N:=udy q r.un
  have AM:=ujs q r.ixn
  have C:=udX q b.p9
  have O:=udY q b.p16
  have AN:=uiN q b.p16
  have P:=ud3 q b.p8
  have AO:=ujf q b.p13
  have D:=ueI q band.xx
  have H:=ueC q b.p14
  have AF:=ug5 q rfl
  have J:=ueh q b.n1
  have R:=udt q b.n3
  have E:=kxb q prices
  have S:=kxi q prices
  have AG:=kxj q prices
  have AY:=kxB q prices
  have AH:=kxC q prices
  have AI:=kxD q prices
  have BC:=kxE q prices
  have AJ:=JQD q geo.tr.1
  have BA:=yH3 q band
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcP (z:=q) I AK F L AL W U A G B AE AA N (uer q fee pos) C (ubz q pos) AN P AO D H AF J R E S AG AY AH AI AJ (Joo q ⟨ht,bad⟩)
  ·exact kcQ (z:=q) I F L W U M A G B AA N AM (ues q fee neg) C O D H J R E S AG AY AH AI BC BA (JXV q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have _X:=Jli q failB
   have I:=Jsq q fine512
   have AK:=urv q r.r2
   have F:=udf q b.p15
   have K:=ue8 q r.r3
   have L:=udr q b.p10
   have AZ:=uz4 q r.r5
   have AL:=ug9 q b.p12
   have V:=ud8 q r.r0
   have T:=uen q r.r4
   have U:=ueR q b.p17
   have M:=ueE q r.r6
   have A:=um4 q cut
   have G:=unM q mn
   have _Z:=uft q a7
   have B:=udW q r.dn
   have AQ:=uiY q bound
   have AR:=uid q gm
   have AB:=ufd q r.ha
   have AV:=ug3 q jn
   have AC:=uge q lm
   have AD:=ufe q r.sn
   have C:=udX q b.p9
   have O:=udY q b.p16
   have AN:=uiN q b.p16
   have P:=ud3 q b.p8
   have AO:=ujf q b.p13
   have D:=ueI q band.xx
   have H:=ueC q b.p14
   have Q:=udh q b.n0
   have J:=ueh q b.n1
   have E:=kxb q prices
   have S:=kxi q prices
   have AG:=kxj q prices
   have AH:=kxC q prices
   have AI:=kxD q prices
   have BD:=kxT q prices
   have BE:=kxU q prices
   have AJ:=JQD q geo.tr.1
   have BB:=y1g q band
   by_contra! bad
   obtain ⟨a9,ak,bad2,aj,bad4,bad5,ab,ai⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kcR (z:=q) (JY4 q ak) (JQJ q aj) _X I AK K AZ AL U A G _Z B AQ AR AB AV AC AD (uer q fee pos) C (ubz q pos) AN P AO D H Q J E S AJ
   ·exact kcS (z:=q) (Jss q ab) (Jsw q ai) _X F K L V T M A G _Z B AQ AR AV AC (ues q fee neg) C O P D Q J E S AG AH AI BD BE BB
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have _X:=Jli q failB
   have _Y:=Jg3 q gate.short41b
   have I:=Jsq q fine512
   have F:=udf q b.p15
   have K:=ue8 q r.r3
   have V:=ud8 q r.r0
   have T:=uen q r.r4
   have M:=ueE q r.r6
   have A:=um4 q cut
   have G:=unM q mn
   have _Z:=uft q a7
   have B:=udW q r.dn
   have AS:=ulq q jt
   have N:=udy q r.un
   have AU:=uiE q gn
   have AB:=ufd q r.ha
   have AC:=uge q lm
   have AD:=ufe q r.sn
   have C:=udX q b.p9
   have O:=udY q b.p16
   have P:=ud3 q b.p8
   have D:=ueI q band.xx
   have H:=ueC q b.p14
   have Q:=udh q b.n0
   have R:=udt q b.n3
   have E:=kxb q prices
   have S:=kxi q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kcL (z:=q) _X _Y I F K V T A G (ugM q bad) _Z B AS N AU AC (uer q fee pos) C (ubz q pos) P D H Q R E S
   ·exact kcM (z:=q) _X _Y I F K V T M A G (ugM q bad) _Z B AS N AU AB AC AD (ues q fee neg) C O D H Q R E S
theorem kYC {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have env:(x 15-2*x 19)<512\/512<(x 15-2*x 19)\/joint<=64:=by
  rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
  ·exact .inl h
  ·exact .inr (.inr ((band.envelope128 rfl).1 h))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have ai:=band.fine (by decide)
 have AQ:=JrN q gate.crossFour68
 have _X:=JsA q gate.crossEven73
 have AI:=Jg3 q gate.short41b
 have BR:=Jst q gate.wr72
 have Q:=JQH q ai
 have J:=udf q b.p15
 have I:=udr q b.p10
 have AH:=ug9 q b.p12
 have H:=ueo q b.p11
 have G:=ueR q b.p17
 have O:=uiy q b.r0
 have AW:=uoP q b.r1
 have AL:=uiz q b.r3
 have E:=umS q cut
 have K:=uoQ q mn
 have BS:=ury q ri
 have T:=uej q band.cc
 have A:=udW q (le_refl 0)
 have R:=uf5 q (le_refl 0)
 have _Y:=ui6 q ht
 have B:=udy q (le_refl 0)
 have N:=ueb q band.cap
 have F:=udX q b.p9
 have L:=udY q b.p16
 have AG:=uiN q b.p16
 have AB:=ud3 q b.p8
 have AM:=ujf q b.p13
 have AN:=uhS q b.p13
 have C:=ueI q band.xx
 have S:=ueC q b.p14
 have _Z:=uuE q rfl
 have AC:=uqA q b.hz
 have D:=udh q b.n0
 have AE:=ueh q b.n1
 have AA:=udt q b.n3
 have AO:=Jos q gate.extra359
 have AP:=JrL q gate.extra400
 have AD:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have V:=kxk q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=kxe q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have M:=kxn q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AX:=kxF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=knN q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=knO q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have U:=knP q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AR:=knQ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AJ:=JQD q geo.tr.1
 have AS:=JXG q env
 have AT:=JrF q geo.tr.1
 have AU:=Jsv q geo.tr.2
 have AY:=JsF q geo.tr.2
 have AK:=JXM q band
 have AV:=JZW q band
 have AZ:=yA3 q band
 have BA:=wlN q band
 have BB:=yA4 q band
 have BC:=yfU q band
 have BD:=yA7 q band
 have BE:=yA8 q band
 have BF:=yzn q band
 have BG:=yIc q band
 have BH:=yId q band
 have BI:=yIe q band
 have BJ:=yIf q band
 have BK:=yIg q band
 have BL:=yIh q band
 have BM:=yIi q band
 have BN:=yIj q band
 have BO:=yIk q band
 have BP:=yIl q band
 have BQ:=yIm q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7t (z:=q) BR Q J I AH H G O AW E K (ugA q bad) A R B (uer q fee pos) F (ubz q pos) L AG C _Z AC D V P M AF W BG AJ AY
  ·exact k7u (z:=q) Q J I H G O E (ugA q bad) T A R B (ues q fee neg) F L C S _Z AC D AD V P M AF W BH
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZs (z:=q) AI J I H G E K (ugS q bad) A R B N (uer q fee pos) F AB C _Z AC D AA P W
  ·exact YZt (z:=q) AI J I H G O (ugS q bad) T A R B N (ues q fee neg) F L C S D AA P
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZq (z:=q) J I AH H G O AW E K (uf9 q a9) T A R B (uer q fee pos) F (ubz q pos) L AG AB AM C S AC D AE AO AD V M BI AZ AK AJ
  ·exact YZr (z:=q) J I H G O E (uf9 q a9) T A R B (ues q fee neg) F L C S D AE AD V M BJ BK BB
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7x (z:=q) _X (JoS q bad) J I H E K A _Y B N (uer q fee pos) F (ubz q pos) AB C S _Z D AA W U
  ·exact k7y (z:=q) _X (JoS q bad) J I H G O E K A _Y B N (ues q fee neg) F L C S D AA AF U
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZw (z:=q) Q J I G E K (ugL q bad) T A R B N (uer q fee pos) F (ubz q pos) AG C D AE AO AP V P M BN AT AU
  ·exact YZx (z:=q) Q J I H G O E (ugL q bad) T A R B (ues q fee neg) F L C S D AE AO AP V P M BC
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7z (z:=q) _X J I H E K (ugK q a8) A _Y B N (uer q fee pos) F (ubz q pos) AB C S _Z D AA W U
  ·exact k7A (z:=q) _X J I H G O E K (ugK q a8) A _Y B N (ues q fee neg) F L C S _Z D AA W U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZC (z:=q) _X J I H E K (ugJ q bad) A _Y B N (uer q fee pos) F (ubz q pos) AB C S _Z D AA W U
  ·exact YZD (z:=q) _X J I H G O E K (ugJ q bad) A _Y B N (ues q fee neg) F L C S _Z D AA W U
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZu (z:=q) Q I AH H G O E K (ugC q a7) A R _Y B (uer q fee pos) F (ubz q pos) AG AB AM C _Z AC D AD V P M AF W BD BE AS AT AU
  ·exact YZv (z:=q) Q J I H G O E (ugC q a7) T A R _Y B (ues q fee neg) F L C S _Z AC D AD V P M AF W BL BM AS AV
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZy (z:=q) _X Q H G O E K (ugE q bad) A B N (uer q fee pos) F (ubz q pos) L C D P M AX U
  ·exact YZz (z:=q) _X Q G AL E (ugE q bad) T A B N (ues q fee neg) F L AN C D AP P M AX U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ3 (z:=q) AQ AI Q H G O E K (ugB q bad) A R B (uer q fee pos) (ubz q pos) L C AC D AA P M
  ·exact YZ4 (z:=q) AQ AI Q G AL E (ugB q bad) BS T A B (ues q fee neg) L AN C AC D AA P M U
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZA (z:=q) Q J I AH H G E K (ulD q ab) T A R B N (uer q fee pos) F (ubz q pos) AG AB AM C D AE AD V M AR BF AK AJ
  ·exact YZB (z:=q) Q J I H G E K (ulD q ab) T A R B N (ues q fee neg) F AB C D AE AD V M AR BO BP BQ AV BA AK
 ·by_contra! bad
  obtain ⟨aj,ak⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7v (z:=q) _X Q H G O E K (ugj q aj) A _Y B N (uer q fee pos) F (ubz q pos) L C D P M U
  ·exact k7w (z:=q) _X G AL (umf q ak) (ugj q aj) T A _Y B N (ues q fee neg) F L AN C S D V P M U
theorem kYJ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AR:=JrI q gate.crossFour73
 have P:=Jg3 q gate.short41b
 have A:=udf q b.p15
 have W:=ue8 q r.r3
 have E:=udr q b.p10
 have N:=ud8 q r.r0
 have O:=uen q r.r4
 have AA:=ueo q b.p11
 have _X:=ueR q b.p17
 have F:=ueE q r.r6
 have H:=umS q cut
 have I:=uoQ q mn
 have J:=uej q band.cc
 have B:=udW q r.dn
 have AJ:=ujr q a9
 have AK:=uf5 q r.tn
 have AV:=ugu q r.ht
 have M:=udy q r.un
 have AN:=ujs q r.ixn
 have AO:=ufd q r.ha
 have K:=ueb q band.cap
 have AP:=ufe q r.sn
 have C:=udX q b.p9
 have G:=udY q b.p16
 have Q:=ud3 q b.p8
 have D:=ueI q band.xx
 have R:=ueC q b.p14
 have AL:=ug5 q rfl
 have S:=udh q b.n0
 have L:=ueh q b.n1
 have T:=udt q b.n3
 have _Z:=kxk q prices
 have U:=kxe q prices
 have AF:=kxn q prices
 have BA:=kxF q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcX (z:=q) AR A W N O F H I (ugD q bad) B AV M K (uer q fee pos) C (ubz q pos) G D S L _Z AF BA
  ·exact kcY (z:=q) AR A W N O F (ugD q bad) J B AV M AO K AP (ues q fee neg) C G D R S L _Z AF BA
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcT (z:=q) P A E AA _X H I (ugb q bad) B AK M K (uer q fee pos) C Q D L T _Z U
  ·exact kcU (z:=q) P A E AA _X F (ugb q bad) J B AJ AN K (ues q fee neg) C G D R AL L T U
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have env:(x 15-2*x 19)<512\/512<(x 15-2*x 19)\/joint<=64:=by
   rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
   ·exact .inl h
   ·exact .inr (.inr ((band.envelope128 rfl).1 h))
   ·exact .inr (.inl h)
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have a7:=band.fine (by decide)
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have P:=Jg3 q gate.short41b
  have AC:=JQH q a7
  have A:=udf q b.p15
  have E:=udr q b.p10
  have AA:=ueo q b.p11
  have _X:=ueR q b.p17
  have F:=ueE q r.r6
  have H:=umS q cut
  have I:=uoQ q mn
  have J:=uej q band.cc
  have B:=udW q r.dn
  have AJ:=ujr q a9
  have AK:=uf5 q r.tn
  have M:=udy q r.un
  have AN:=ujs q r.ixn
  have K:=ueb q band.cap
  have C:=udX q b.p9
  have G:=udY q b.p16
  have AQ:=uiN q b.p16
  have Q:=ud3 q b.p8
  have D:=ueI q band.xx
  have R:=ueC q b.p14
  have AL:=ug5 q rfl
  have S:=udh q b.n0
  have L:=ueh q b.n1
  have T:=udt q b.n3
  have _Z:=kxk q prices
  have U:=kxe q prices
  have V:=kxl q prices
  have _Y:=kxm q prices
  have AF:=kxn q prices
  have AM:=kxG q prices
  have AG:=kxH q prices
  have AH:=wlS q band
  have AI:=JXG q env
  have BC:=JrF q geo.tr.1
  have BE:=JsF q geo.tr.2
  have BF:=wlZ q band
  have BL:=yH4 q band
  have BM:=yH5 q band
  have BN:=yH6 q band
  have BO:=yH7 q band
  intro hd ht hu hi
  by_contra ab
  obtain ⟨h1,h2⟩:=not_or.mp ab
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcZ (z:=q) P AC A E AA _X H I J B AJ AK M K (uer q fee pos) C (ubz q pos) AQ Q D AL S L T _Z U V _Y AF AM AG BL BF BC BE (Joo q ⟨ht,bad⟩)
  ·exact kd0 (z:=q) P AC A E AA _X F H I J B AJ AK M AN K (ues q fee neg) C G D R AL S L T _Z U V _Y AF AM AG BM BN AI BO AH (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have env:(x 15-2*x 19)<512\/512<(x 15-2*x 19)\/joint<=64:=by
    rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
    ·exact .inl h
    ·exact .inr (.inr ((band.envelope128 rfl).1 h))
    ·exact .inr (.inl h)
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:=band.fine (by decide)
   have AB:=Jli q failB
   have AC:=JQH q a7
   have A:=udf q b.p15
   have W:=ue8 q r.r3
   have E:=udr q b.p10
   have BG:=ug9 q b.p12
   have N:=ud8 q r.r0
   have O:=uen q r.r4
   have _X:=ueR q b.p17
   have F:=ueE q r.r6
   have H:=umS q cut
   have I:=uoQ q mn
   have AD:=uft q a8
   have J:=uej q band.cc
   have B:=udW q r.dn
   have AS:=uiY q bound
   have AT:=uid q gm
   have AO:=ufd q r.ha
   have AX:=ug3 q jn
   have AE:=uge q lm
   have AP:=ufe q r.sn
   have C:=udX q b.p9
   have G:=udY q b.p16
   have AQ:=uiN q b.p16
   have Q:=ud3 q b.p8
   have BQ:=ujf q b.p13
   have D:=ueI q band.xx
   have R:=ueC q b.p14
   have L:=ueh q b.n1
   have T:=udt q b.n3
   have V:=kxl q prices
   have _Y:=kxm q prices
   have AM:=kxG q prices
   have AG:=kxH q prices
   have AH:=wlS q band
   have BB:=yzB q band
   have AI:=JXG q env
   have BD:=Jsv q geo.tr.2
   have BH:=yzK q band
   have BI:=yzL q band
   have BJ:=yzM q band
   have BK:=v4h q geo.tr.1
   by_contra! bad
   obtain ⟨ab,bad1,bad2,ak,al,bad5,ai,aj⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kd1 (z:=q) (JQJ q ak) (Jsz q al) (Jss q ai) (Jsw q aj) AB AC A W E BG N O _X F H I AD J B AS AT AO AX AE AP (uer q fee pos) C (ubz q pos) G AQ Q BQ D L T V _Y AG BB BJ AI AH BK BD
   ·exact k7B (z:=q) (JQJ q ak) (Jsz q al) (Jss q ai) (Jsw q aj) AB AC A W E N O F H I AD J B AS AT AX AE (ues q fee neg) C G Q D R L T V _Y AM AG BH BI AI AH
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have AB:=Jli q failB
   have P:=Jg3 q gate.short41b
   have A:=udf q b.p15
   have W:=ue8 q r.r3
   have E:=udr q b.p10
   have N:=ud8 q r.r0
   have O:=uen q r.r4
   have F:=ueE q r.r6
   have H:=umS q cut
   have I:=uoQ q mn
   have BP:=unh q r.bn
   have AD:=uft q a8
   have J:=uej q band.cc
   have B:=udW q r.dn
   have AU:=ulq q jt
   have M:=udy q r.un
   have AW:=uiE q gn
   have K:=ueb q band.cap
   have AE:=uge q lm
   have C:=udX q b.p9
   have G:=udY q b.p16
   have Q:=ud3 q b.p8
   have D:=ueI q band.xx
   have R:=ueC q b.p14
   have AY:=uqA q b.hz
   have S:=udh q b.n0
   have U:=kxe q prices
   have V:=kxl q prices
   have _Y:=kxm q prices
   have AZ:=kxV q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kcV (z:=q) AB P A E N O F H I (ugM q bad) AD B AU M AW K AE (uer q fee pos) C G Q D AY S U V _Y AZ
   ·exact kcW (z:=q) AB P A W E N O F (ugM q bad) BP AD J B AU M AW K AE (ues q fee neg) C G D R AY S U V AZ
theorem kYE {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have AD:=JXH q gate.cross15
 have AE:=JQP q gate.crossPlus73
 have AH:=JrI q gate.crossFour73
 have _Z:=JsB q gate.cross3
 have AA:=JsA q gate.crossEven73
 have T:=Jg3 q gate.short41b
 have AJ:=Jst q gate.wr72
 have K:=udf q b.p15
 have L:=udr q b.p10
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have O:=up9 q cut
 have AC:=uuD q mn
 have Q:=uiy q b.r0
 have AF:=uiz q b.r3
 have M:=uej q band.cc
 have C:=udW q (le_refl 0)
 have D:=uf5 q (le_refl 0)
 have E:=udy q (le_refl 0)
 have F:=ueb q band.cap
 have G:=udX q b.p9
 have R:=udY q b.p16
 have S:=ud3 q b.p8
 have AG:=uhS q b.p13
 have H:=ueI q band.xx
 have U:=ueC q b.p14
 have AB:=uqA q b.hz
 have N:=udh q b.n0
 have V:=ueh q b.n1
 have P:=udt q b.n3
 have _Y:=JjU q gate.extra376
 have AK:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have W:=kxo q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have I:=kxc q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have J:=kxp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AL:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have _X:=JR8 q band
 have AI:=JY6 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7C (z:=q) AD T K L A B O (ugA q bad) M C D E F (uer q fee pos) G (ubz q pos) S H P W I J _X
  ·exact k7D (z:=q) AD T K L A B Q (ugA q bad) M C D E F (ues q fee neg) G R H U P W I J _X
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7M (z:=q) AD T K L A B O (ugS q bad) M C D E F (uer q fee pos) G (ubz q pos) S H P W I J _X
  ·exact k7N (z:=q) AD T K L A B Q (ugS q bad) M C D E F (ues q fee neg) G R H U P W I J _X
 ·by_contra! bad
  have a8:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7K (z:=q) AE AJ K L A B O (uf9 q a8) M C D E F (uer q fee pos) G S H N V I J
  ·exact k7L (z:=q) AE AJ K L A B Q (uf9 q a8) M C D E F (ues q fee neg) G R H U N V I J
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7G (z:=q) AA (JoS q bad) K L A B O M C D E F (uer q fee pos) G S H N V P I J
  ·exact k7H (z:=q) AA (JoS q bad) K L A B Q M C D E F (ues q fee neg) G R H U N V P I J
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7Q (z:=q) AE AH K L A B O (ugL q bad) M C D E F (uer q fee pos) G S H N V I J
  ·exact k7R (z:=q) AE AH K L A B Q (ugL q bad) M C D E F (ues q fee neg) G R H U N V I J
 ·by_contra! bad
  have a7:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7I (z:=q) AA K L A B O (ugK q a7) M C D E F (uer q fee pos) G S H N V P I J
  ·exact k7J (z:=q) AA K L A B Q (ugK q a7) M C D E F (ues q fee neg) G R H U N V P I J
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7Y (z:=q) _Z AA K L A B O (ugJ q bad) M C D E F (uer q fee pos) G S H N P I J
  ·exact k7Z (z:=q) _Z AA K L A B Q (ugJ q bad) M C D E F (ues q fee neg) G R H U N P I J
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7O (z:=q) T K L A B O M C D E F (uer q fee pos) G (ubz q pos) S H AB N P _Y W I J (wle q bad) _X
  ·exact k7P (z:=q) T K L A B O Q M C D E F (ues q fee neg) G R H U AB N P _Y W I J (wle q bad) _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7S (z:=q) _Z A B O AC Q (ugE q bad) C D E F (uer q fee pos) G (ubz q pos) R H N _Y W I J
  ·exact k7T (z:=q) _Z A B O Q AF (ugE q bad) M C D E F (ues q fee neg) G R AG H N _Y W I J
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7W (z:=q) T K L A B O AC Q (ugB q bad) M C D E F (uer q fee pos) G (ubz q pos) R S H AB N P _Y W I J AI
  ·exact k7X (z:=q) T K L A B O AC Q AF (ugB q bad) M C D E F (ues q fee neg) G R AG H U AB N P _Y W I J AI
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7U (z:=q) T K L A B O (uhR q a9) M C D E F (uer q fee pos) G (ubz q pos) S H AB N V _Y AK I J AL _X
  ·exact k7V (z:=q) T K L A B Q (uhR q a9) M C D E F (ues q fee neg) G R S H U AB N V _Y AK I J AL _X
 ·by_contra! bad
  obtain ⟨ab,ai⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7E (z:=q) _Z K L A B O AC Q (umf q ai) (ugj q ab) C D E F (uer q fee pos) G R H N P I J
  ·exact k7F (z:=q) _Z A B O AC Q AF (umf q ai) (ugj q ab) C D E F (ues q fee neg) G R AG H N P I J
theorem kYD {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AS:=JrI q gate.crossFour73
 have A:=udf q b.p15
 have AT:=ue8 q r.r3
 have J:=udr q b.p10
 have S:=ud8 q r.r0
 have AG:=uen q r.r4
 have K:=ueo q b.p11
 have L:=ueR q b.p17
 have Q:=up9 q cut
 have M:=ueE q r.r6
 have BC:=u1h q b.cor
 have G:=uej q band.cc
 have B:=udW q r.dn
 have AH:=ujr q a9
 have N:=uf5 q r.tn
 have AD:=ugu q r.ht
 have H:=udy q r.un
 have W:=ujs q r.ixn
 have AY:=ufd q r.ha
 have C:=ueb q band.cap
 have AZ:=ufe q r.sn
 have D:=udX q b.p9
 have O:=udY q b.p16
 have R:=ud3 q b.p8
 have E:=ueI q band.xx
 have _Y:=ueC q b.p14
 have AK:=ug5 q rfl
 have P:=uqA q b.hz
 have AF:=udh q b.n0
 have AL:=ueh q b.n1
 have I:=udt q b.n3
 have T:=JjU q gate.extra376
 have F:=kxc q prices
 have _X:=kxp q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k84 (z:=q) AS A AT S AG Q M (ugD q bad) G B AD H AY C AZ (uer q fee pos) D O E AF AL I F _X
  ·exact k85 (z:=q) AS A AT S AG M (ugD q bad) G B AD H AY C AZ (ues q fee neg) D O E _Y AF AL I F _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k80 (z:=q) A J K L Q (ugb q bad) G B AH H C (uer q fee pos) D R E AK P AL I T F _X
  ·exact k81 (z:=q) A J K L M (ugb q bad) BC G B AH N W C (ues q fee neg) D O E _Y AK P AL T F _X
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have U:=JsC q fit.area
  have A:=udf q b.p15
  have J:=udr q b.p10
  have K:=ueo q b.p11
  have L:=ueR q b.p17
  have Q:=up9 q cut
  have AR:=uuD q mn
  have M:=ueE q r.r6
  have AB:=unh q r.bn
  have G:=uej q band.cc
  have B:=udW q r.dn
  have N:=uf5 q r.tn
  have H:=udy q r.un
  have W:=ujs q r.ixn
  have C:=ueb q band.cap
  have D:=udX q b.p9
  have O:=udY q b.p16
  have R:=ud3 q b.p8
  have E:=ueI q band.xx
  have P:=uqA q b.hz
  have I:=udt q b.n3
  have AM:=kxo q prices
  have F:=kxc q prices
  have V:=kxq q prices
  have AN:=kxI q prices
  have AO:=kxJ q prices
  intro hd ht hu hi
  by_contra a7
  obtain ⟨h1,h2⟩:=not_or.mp a7
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k86 (z:=q) U A J K L Q AR AB B N H C (uer q fee pos) D R E I F V AN AO (JR3 q ⟨ht,bad⟩)
  ·exact k87 (z:=q) U A J K L M AB G B N H W C (ues q fee neg) D O E P I AM F V AN (JR3 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have _Z:=Jli q failB
   have AA:=Jg3 q gate.short41b
   have U:=JsC q fit.area
   have A:=udf q b.p15
   have J:=udr q b.p10
   have S:=ud8 q r.r0
   have AG:=uen q r.r4
   have K:=ueo q b.p11
   have L:=ueR q b.p17
   have Q:=up9 q cut
   have AR:=uuD q mn
   have M:=ueE q r.r6
   have AC:=uft q a8
   have G:=uej q band.cc
   have B:=udW q r.dn
   have AV:=uiY q bound
   have AW:=uid q gm
   have N:=uf5 q r.tn
   have AD:=ugu q r.ht
   have H:=udy q r.un
   have AI:=uiE q gn
   have W:=ujs q r.ixn
   have AE:=ug3 q jn
   have C:=ueb q band.cap
   have BD:=umJ q ln
   have AJ:=uge q lm
   have D:=udX q b.p9
   have O:=udY q b.p16
   have R:=ud3 q b.p8
   have E:=ueI q band.xx
   have _Y:=ueC q b.p14
   have P:=uqA q b.hz
   have AF:=udh q b.n0
   have I:=udt q b.n3
   have BE:=Jos q gate.extra359
   have T:=JjU q gate.extra376
   have F:=kxc q prices
   have _X:=kxp q prices
   have V:=kxq q prices
   have AN:=kxI q prices
   have AO:=kxJ q prices
   have BF:=kxW q prices
   have AP:=JR8 q band
   have AQ:=wlH q band
   have AU:=wlI q band
   by_contra! bad
   obtain ⟨a7,bad1,ai,bad3,bad4,ab,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k88 (z:=q) (JQM q ab) (JXA q a7) _Z AA U A J S AG K L Q AR AC G B AV AW N AD H AI AE C BD AJ (uer q fee pos) D (ubz q pos) R E P AF I BE T F _X V AO AQ AU
   ·exact k89 (z:=q) (JQM q ab) (JXI q ai) (JXA q a7) _Z AA U A J S K L M AC G B AV AW N AD H W AE C (ues q fee neg) D O R E _Y P AF I T F _X V AN AO BF AU AP
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have _Z:=Jli q failB
   have AA:=Jg3 q gate.short41b
   have U:=JsC q fit.area
   have A:=udf q b.p15
   have J:=udr q b.p10
   have S:=ud8 q r.r0
   have K:=ueo q b.p11
   have L:=ueR q b.p17
   have Q:=up9 q cut
   have M:=ueE q r.r6
   have AB:=unh q r.bn
   have AC:=uft q a8
   have G:=uej q band.cc
   have B:=udW q r.dn
   have AH:=ujr q a9
   have N:=uf5 q r.tn
   have AX:=ulq q jt
   have H:=udy q r.un
   have AI:=uiE q gn
   have W:=ujs q r.ixn
   have AE:=ug3 q jn
   have C:=ueb q band.cap
   have AJ:=uge q lm
   have D:=udX q b.p9
   have O:=udY q b.p16
   have R:=ud3 q b.p8
   have E:=ueI q band.xx
   have _Y:=ueC q b.p14
   have AK:=ug5 q rfl
   have P:=uqA q b.hz
   have I:=udt q b.n3
   have T:=JjU q gate.extra376
   have AM:=kxo q prices
   have F:=kxc q prices
   have V:=kxq q prices
   have BA:=yzx q geo.tr.2
   have BB:=wlU q geo.tr.1
   have AP:=JR8 q band
   have AQ:=wlH q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k82 (z:=q) _Z AA U A J S K L Q M (ugM q bad) AB AC G B N AX H AI AE C AJ (uer q fee pos) D (ubz q pos) O R E P I T AM F V AQ
   ·exact k83 (z:=q) _Z AA U A J S K L Q M (ugM q bad) AB AC G B AH N AX H AI W AE C AJ (ues q fee neg) D O R E _Y AK P I T AM F V AP BB BA
theorem kYK {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have AE:=JrN q gate.crossFour68
 have AF:=JrI q gate.crossFour73
 have Q:=JsA q gate.crossEven73
 have AH:=JXw q gate.short63
 have _X:=Jg3 q gate.short41b
 have AA:=Jst q gate.wr72
 have D:=JQE q fine2048
 have L:=udf q b.p15
 have M:=udr q b.p10
 have H:=ueo q b.p11
 have N:=ueR q b.p17
 have S:=uiy q b.r0
 have _Z:=uiz q b.r3
 have A:=um5 q cut
 have I:=unN q mn
 have AB:=ury q ri
 have AI:=uej q band.cc
 have B:=udW q (le_refl 0)
 have _Y:=uf5 q (le_refl 0)
 have W:=ui6 q ht
 have C:=udy q (le_refl 0)
 have J:=udX q b.p9
 have O:=udY q b.p16
 have T:=ud3 q b.p8
 have AC:=uhS q b.p13
 have E:=ueI q band.xx
 have K:=ueC q b.p14
 have AJ:=uqA q b.hz
 have F:=udh q b.n0
 have P:=ueh q b.n1
 have R:=udt q b.n3
 have AD:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have G:=kxd q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have V:=kxK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=knR q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AG:=knS q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AK:=JXD q band
 have AL:=y1p q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZE (z:=q) AH D L M H A I (ugA q bad) B C (uer q fee pos) J (ubz q pos) T E K F P G V
  ·exact YZF (z:=q) AH D L M H N S A I (ugA q bad) B C (ues q fee neg) J O E K F P G V
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZO (z:=q) _X D L M H A I (ugS q bad) B _Y C (uer q fee pos) J (ubz q pos) T E K F R G
  ·exact YZP (z:=q) _X D L M H N S A I (ugS q bad) B _Y C (ues q fee neg) J O E K F R G
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZM (z:=q) AA D L M H A I (uf9 q a9) B C (uer q fee pos) J (ubz q pos) T E K F P G V
  ·exact YZN (z:=q) D L M H N S A I (uf9 q a9) B W C (ues q fee neg) J O E K F AD G V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZI (z:=q) Q D (JoS q bad) L M H A I B W C (uer q fee pos) J (ubz q pos) T E K F R G U
  ·exact YZJ (z:=q) Q D (JoS q bad) L M H N S A I B W C (ues q fee neg) J O E K F R G U
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZS (z:=q) AF Q D L M H A I (ugL q bad) B C (uer q fee pos) J (ubz q pos) T E K F P G V
  ·exact YZT (z:=q) AF Q D L M H N S A I (ugL q bad) B C (ues q fee neg) J O E K F P G V
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZK (z:=q) Q D L M H A I (ugK q a8) B W C (uer q fee pos) J (ubz q pos) T E K F R G U
  ·exact YZL (z:=q) Q D L M H N S A I (ugK q a8) B W C (ues q fee neg) J O E K F R G U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZY (z:=q) Q D L M H A I (ugJ q bad) B W C (uer q fee pos) J (ubz q pos) T E K F R G U
  ·exact YZZ (z:=q) Q D L M H N S A I (ugJ q bad) B W C (ues q fee neg) J O E K F R G U
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZQ (z:=q) AA D L M H A I (ugC q a7) B _Y C (uer q fee pos) J (ubz q pos) T E K F G
  ·exact YZR (z:=q) AA D L M H N S A I (ugC q a7) B _Y C (ues q fee neg) J O E K F G
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZU (z:=q) Q D H N S A I (ugE q bad) AB B C (uer q fee pos) J (ubz q pos) O E K F P G U
  ·exact YZV (z:=q) Q D H N S _Z A I (ugE q bad) AB B C (ues q fee neg) J O AC E K F P G U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ5 (z:=q) AE _X D H N S A I (ugB q bad) B C (uer q fee pos) (ubz q pos) O E AJ F P R G V
  ·exact YTZ (z:=q) AE _X D N _Z A (ugB q bad) AB AI B C (ues q fee neg) O AC E AJ F P R G V
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZW (z:=q) D L M H A I (ulD q ab) B W C (uer q fee pos) J (ubz q pos) T E K F P AD V AG
  ·exact YZX (z:=q) D L M H N A (ulD q ab) AI B W C (ues q fee neg) J T E K F P AD G V AG AK AL
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZG (z:=q) Q D H N A I (ugj q ai) B C (uer q fee pos) J (ubz q pos) T E K F P R G U
  ·exact YZH (z:=q) Q D N _Z A I (umf q aj) (ugj q ai) B C (ues q fee neg) J O AC E K F P R G U
theorem kYL {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AI:=JrI q gate.crossFour73
 have AC:=Jg3 q gate.short41b
 have E:=JQE q fine2048
 have A:=udf q b.p15
 have M:=ue8 q r.r3
 have K:=udr q b.p10
 have R:=ud8 q r.r0
 have S:=uen q r.r4
 have V:=ueo q b.p11
 have AB:=ueR q b.p17
 have N:=ueE q r.r6
 have B:=um5 q cut
 have C:=unN q mn
 have D:=udW q r.dn
 have AD:=ujr q a8
 have _Y:=uf5 q r.tn
 have AM:=ugu q r.ht
 have O:=udy q r.un
 have AF:=ujs q r.ixn
 have AG:=ufd q r.ha
 have AH:=ufe q r.sn
 have F:=udX q b.p9
 have P:=udY q b.p16
 have U:=ud3 q b.p8
 have G:=ueI q band.xx
 have H:=ueC q b.p14
 have AE:=ug5 q rfl
 have J:=udh q b.n0
 have L:=ueh q b.n1
 have T:=udt q b.n3
 have I:=kxd q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8e (z:=q) AI E A M R S B C (ugD q bad) D AM O (uer q fee pos) F (ubz q pos) U G H J L T I
  ·exact k8f (z:=q) AI E A M R S N B C (ugD q bad) D AM O AG AH (ues q fee neg) F P G H J L T I
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8a (z:=q) AC E A K V AB B C (ugb q bad) D AD _Y (uer q fee pos) F U G H AE L T I
  ·exact k8b (z:=q) AC E A K V AB N B C (ugb q bad) D AD _Y AF (ues q fee neg) F P G H AE L T I
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine2048:=band.fine2048 (by decide)
  have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have E:=JQE q fine2048
  have A:=udf q b.p15
  have K:=udr q b.p10
  have V:=ueo q b.p11
  have AB:=ueR q b.p17
  have N:=ueE q r.r6
  have B:=um5 q cut
  have C:=unN q mn
  have D:=udW q r.dn
  have AD:=ujr q a8
  have _Y:=uf5 q r.tn
  have O:=udy q r.un
  have AF:=ujs q r.ixn
  have F:=udX q b.p9
  have P:=udY q b.p16
  have U:=ud3 q b.p8
  have G:=ueI q band.xx
  have H:=ueC q b.p14
  have AE:=ug5 q rfl
  have J:=udh q b.n0
  have L:=ueh q b.n1
  have T:=udt q b.n3
  have I:=kxd q prices
  have Q:=kxr q prices
  have AQ:=kxK q prices
  have AA:=u4b q prices
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8g (z:=q) E A K V B C D AD _Y O (uer q fee pos) F (ubz q pos) U G H AE J L T I Q AQ AA (Joo q ⟨ht,bad⟩)
  ·exact k8h (z:=q) E A K V AB N B C D _Y O AF (ues q fee neg) F P G H J L T I Q AQ AA (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have W:=Jli q failB
   have E:=JQE q fine2048
   have A:=udf q b.p15
   have M:=ue8 q r.r3
   have K:=udr q b.p10
   have R:=ud8 q r.r0
   have S:=uen q r.r4
   have N:=ueE q r.r6
   have B:=um5 q cut
   have C:=unN q mn
   have _X:=uft q a7
   have D:=udW q r.dn
   have AJ:=uiY q bound
   have AK:=uid q gm
   have AO:=ug3 q jn
   have _Z:=uge q lm
   have F:=udX q b.p9
   have P:=udY q b.p16
   have U:=ud3 q b.p8
   have G:=ueI q band.xx
   have H:=ueC q b.p14
   have J:=udh q b.n0
   have L:=ueh q b.n1
   have I:=kxd q prices
   have Q:=kxr q prices
   have AA:=u4b q prices
   by_contra! bad
   obtain ⟨a9,bad1,bad2,bad3,bad4,bad5,ab,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8i (z:=q) (Jss q ab) W E A M K R B C _X D AJ AK AO _Z (uer q fee pos) F (ubz q pos) U G H J L I Q AA
   ·exact k8j (z:=q) (Jss q ab) W E A M K R S N B C _X D AJ AK AO _Z (ues q fee neg) F P G H J L I Q AA
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have W:=Jli q failB
   have AC:=Jg3 q gate.short41b
   have AR:=Jst q gate.wr72
   have E:=JQE q fine2048
   have AP:=JsC q fit.area
   have A:=udf q b.p15
   have M:=ue8 q r.r3
   have K:=udr q b.p10
   have R:=ud8 q r.r0
   have S:=uen q r.r4
   have N:=ueE q r.r6
   have B:=um5 q cut
   have C:=unN q mn
   have _X:=uft q a7
   have D:=udW q r.dn
   have AL:=ulq q jt
   have O:=udy q r.un
   have AN:=uiE q gn
   have AG:=ufd q r.ha
   have _Z:=uge q lm
   have AH:=ufe q r.sn
   have F:=udX q b.p9
   have P:=udY q b.p16
   have G:=ueI q band.xx
   have H:=ueC q b.p14
   have J:=udh q b.n0
   have I:=kxd q prices
   have Q:=kxr q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8c (z:=q) W AC E AP A M K S B C (ugM q bad) _X D AL O AN _Z (uer q fee pos) F (ubz q pos) G H J I Q
   ·exact k8d (z:=q) W AR E AP A M R S N B C (ugM q bad) _X D AL O AN AG _Z AH (ues q fee neg) F P G H J I Q
end ProximityPrize.SubmissionBinaryLower.ucl
