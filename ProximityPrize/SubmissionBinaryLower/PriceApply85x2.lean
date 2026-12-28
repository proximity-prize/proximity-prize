import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x2
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x8
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x2
import ProximityPrize.SubmissionBinaryLower.PriceLift85x3
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kQN {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have AS:=JQP q gate.crossPlus73
 have AI:=JrN q gate.crossFour68
 have _Z:=JsB q gate.cross3
 have V:=JsA q gate.crossEven73
 have AN:=Jg3 q gate.short41b
 have AO:=Jst q gate.wr72
 have P:=JQI q fine256
 have AJ:=udf q b.p15
 have AL:=udr q b.p10
 have AM:=ug9 q b.p12
 have F:=ueo q b.p11
 have A:=ueR q b.p17
 have G:=uiy q b.r0
 have S:=uoP q b.r1
 have L:=uiz q b.r3
 have H:=um2 q cut
 have O:=upi q mn
 have BC:=yIQ q le
 have J:=uej q band.cc
 have B:=udW q (le_refl 0)
 have C:=ui6 q ht
 have D:=udy q (le_refl 0)
 have W:=ueb q band.cap
 have M:=udX q b.p9
 have E:=udY q b.p16
 have I:=uhS q b.p13
 have Q:=ueC q b.p14
 have AP:=uuE q rfl
 have _X:=ug5 q rfl
 have BD:=uqA q b.hz
 have K:=udh q b.n0
 have _Y:=ueh q b.n1
 have N:=udt q b.n3
 have AA:=Jos q gate.extra359
 have AQ:=JrL q gate.extra400
 have AB:=koF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have R:=koI q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AR:=kop q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=koy q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BE:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AC:=kJd q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AD:=kJe q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have U:=kJf q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AE:=kJg q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=kJh q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AG:=kJi q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AT:=kJj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AH:=kJk q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AU:=kJl q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have BF:=kJm q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have BG:=kJn q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AV:=JQO q band
 have AK:=JR7 q shift
 have AW:=JR2 q geo.tr.1
 have AX:=JZU q geo.tr.2
 have AY:=yzZ q band
 have AZ:=yA0 q band
 have BA:=yA1 q band
 have BB:=w4w q geo.tr.1
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YVO (z:=q) AS F A G L H (ugA q bad) J B C D W M E I _X K R AC AD U
 constructor
 ·by_contra! bad
  exact YVT (z:=q) AI AN P F A G L H (ugS q bad) J B C D M E I K N R T
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YVS (z:=q) P F A G L H (uf9 q a9) J B C D M E I Q _X K _Y AA T AC U AG AT AH AU AY
 ·by_contra! bad
  exact YVQ (z:=q) V (JoS q bad) F A G S H O B C D W E I Q N AB R AR AF
 ·exact paidArea
 ·by_contra! bad
  exact YVV (z:=q) P AJ AL F A G L H O (ugL q bad) J B C D E I Q AP K _Y AA AQ AD AK AZ AX
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YVR (z:=q) F A G S H O (ugK q a8) B C D W E I Q N AQ AB R AR AF
 ·by_contra! bad
  exact YVY (z:=q) _Z V P F A G S L H (ugJ q bad) J B C D E I K N AE AF
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YVU (z:=q) AS AO F A G L H (ugC q a7) J B C D W M E I _X K R U AH
 ·by_contra! bad
  exact YVW (z:=q) _Z P AM F A G S H O (ugE q bad) J B C D M E I AP K N T AC AD U BF BG AW
 ·by_contra! bad
  exact k0A (z:=q) AI V AN AM F A G S L H O (ugB q bad) BC J B C D M E I Q BD K N T AE AG AK BB
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YVX (z:=q) AO AJ AL F A G H O (uhR q ab) J B C D M E _X K _Y AA R T BE U AG AT AH AU BA AV
 ·by_contra! bad
  obtain ⟨badL,ai⟩:=bad
  exact YVP (z:=q) _Z V P A L (umf q ai) J B C D M E I Q K _Y N AB AE
theorem kQO {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have R:=JrI q gate.crossFour73
 have AW:=Jg3 q gate.short41b
 have D:=JQI q fine256
 have AJ:=JsC q fit.area
 have _Y:=ud8 q r.r0
 have _Z:=uen q r.r4
 have J:=ueo q b.p11
 have H:=ueR q b.p17
 have A:=ueE q r.r6
 have I:=uk5 q r.r7
 have C:=um2 q cut
 have AA:=upi q mn
 have AC:=u3r q ri
 have E:=uej q band.cc
 have F:=udW q r.dn
 have K:=udy q r.un
 have L:=ujs q r.ixn
 have AE:=ufd q r.ha
 have AG:=ufe q r.sn
 have M:=udX q b.p9
 have B:=udY q b.p16
 have AN:=uhS q b.p13
 have G:=ueC q b.p14
 have AH:=udh q b.n0
 have AI:=ueh q b.n1
 have Q:=udt q b.n3
 have N:=JjU q gate.extra376
 have AK:=kDe q prices
 have BL:=kDE q prices
 have BM:=kDF q prices
 have U:=yzA q band
 constructor
 ·by_contra! bad
  exact kr3 (z:=q) R D _Y _Z H A I C (ugD q bad) E F K AE AG B AN G AH AI Q N AK BL BM U
 ·by_contra! bad
  exact kr1 (z:=q) AW AJ J H A I AA (ugb q bad) AC L M B AN Q
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine256:=band.fine256 (by decide)
  have AO:=JrN q gate.crossFour68
  have W:=JsB q gate.cross3
  have D:=JQI q fine256
  have S:=udf q b.p15
  have V:=udr q b.p10
  have _X:=ug9 q b.p12
  have J:=ueo q b.p11
  have H:=ueR q b.p17
  have A:=ueE q r.r6
  have I:=uk5 q r.r7
  have C:=um2 q cut
  have AC:=u3r q ri
  have E:=uej q band.cc
  have F:=udW q r.dn
  have AZ:=uf5 q r.tn
  have K:=udy q r.un
  have L:=ujs q r.ixn
  have AF:=ueb q band.cap
  have M:=udX q b.p9
  have B:=udY q b.p16
  have G:=ueC q b.p14
  have Q:=udt q b.n3
  have N:=JjU q gate.extra376
  have BH:=kop q prices
  have O:=koV q prices
  have P:=koW q prices
  have AL:=kDf q prices
  have AM:=kDg q prices
  have BN:=kDG q prices
  have T:=JR2 q geo.tr.1
  have U:=yzA q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kr4 (z:=q) AO W D S V _X J H A I C AC E F AZ K L AF M B G Q N BH O P AL AM BN U T (JXV q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have AB:=Jli q failB
   have D:=JQI q fine256
   have V:=udr q b.p10
   have _X:=ug9 q b.p12
   have J:=ueo q b.p11
   have H:=ueR q b.p17
   have A:=ueE q r.r6
   have I:=uk5 q r.r7
   have C:=um2 q cut
   have AD:=uft q a7
   have E:=uej q band.cc
   have F:=udW q r.dn
   have AX:=uiY q bound
   have AY:=uid q gm
   have L:=ujs q r.ixn
   have BC:=ug3 q jn
   have BD:=umJ q ln
   have M:=udX q b.p9
   have B:=udY q b.p16
   have G:=ueC q b.p14
   have AI:=ueh q b.n1
   have O:=koV q prices
   have P:=koW q prices
   have AK:=kDe q prices
   have AL:=kDf q prices
   have AM:=kDg q prices
   have AP:=JQL q fst
   have AS:=yAL q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,a9,bad5,bad6,bad7⟩:=bad
   exact kr5 (z:=q) (Jsz q a9) AB D V _X J H A I C AD E F AX AY L BC BD M B G AI O P AK AL AM AP AS
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have R:=JrI q gate.crossFour73
   have W:=JsB q gate.cross3
   have AB:=Jli q failB
   have D:=JQI q fine256
   have AJ:=JsC q fit.area
   have S:=udf q b.p15
   have AT:=ue8 q r.r3
   have AU:=JZQ q r.r1
   have AV:=uz4 q r.r5
   have _Y:=ud8 q r.r0
   have _Z:=uen q r.r4
   have A:=ueE q r.r6
   have C:=um2 q cut
   have AA:=upi q mn
   have AD:=uft q a7
   have E:=uej q band.cc
   have F:=udW q r.dn
   have BA:=ulq q jt
   have K:=udy q r.un
   have BB:=uiE q gn
   have AE:=ufd q r.ha
   have AF:=ueb q band.cap
   have BE:=uge q lm
   have AG:=ufe q r.sn
   have B:=udY q b.p16
   have BF:=uiN q b.p16
   have BG:=ujf q b.p13
   have G:=ueC q b.p14
   have AH:=udh q b.n0
   have N:=JjU q gate.extra376
   have BI:=koy q prices
   have O:=koV q prices
   have P:=koW q prices
   have BJ:=kp3 q prices
   have BK:=kDD q prices
   have AQ:=JR7 q shift
   have AR:=JXF q geo.tr.2
   have T:=JR2 q geo.tr.1
   by_contra! bad
   exact kr2 (z:=q) R W AB D AJ S AT AU AV _Y _Z A C AA (ugM q bad) AD E F BA K BB AE AF BE AG B BF BG G AH N BI O P BJ BK AQ T AR
theorem kQP {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.K5F 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 have easy:=T60.KdC b gate gate.crossEven73 gate.cross3 aux
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have AH:=JrI q gate.crossFour73
 have _Y:=JsB q gate.cross3
 have AL:=Jg3 q gate.short41b
 have AP:=udf q b.p15
 have _X:=udr q b.p10
 have _Z:=ug9 q b.p12
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have C:=uiy q b.r0
 have D:=umC q cut
 have R:=uon q mn
 have BB:=uoP q b.r1
 have L:=uiz q b.r3
 have BD:=yIQ q le
 have BE:=u3r q ri
 have M:=uej q band.cc
 have E:=udW q (le_refl 0)
 have BF:=uf5 q (le_refl 0)
 have F:=ui6 q ht
 have G:=udy q (le_refl 0)
 have N:=ueb q band.cap
 have H:=udX q b.p9
 have I:=udY q b.p16
 have BG:=uiN q b.p16
 have P:=uhS q b.p13
 have V:=ueC q b.p14
 have Q:=ug5 q rfl
 have AF:=uqA q b.hz
 have J:=udh q b.n0
 have AG:=ueh q b.n1
 have S:=udt q b.n3
 have AB:=Jos q gate.extra359
 have AC:=JjU q gate.extra376
 have AD:=JrL q gate.extra400
 have T:=kCF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have K:=kCG q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BH:=kDh q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AM:=kDj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BI:=kDk q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AN:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have BJ:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have O:=kJo q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AE:=kJp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=kJq q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have W:=kJr q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have BK:=kJs q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AO:=yzx q geo.tr.2
 have AI:=JR7 q shift
 have AQ:=JXF q geo.tr.2
 have AR:=JR2 q geo.tr.1
 have AS:=JZU q geo.tr.2
 have AT:=JZO q band
 have AA:=JZP q band
 have AU:=JZX q band
 have AV:=wlL q band
 have AW:=y5p q band
 have AJ:=v4q q band
 have AK:=yHq q geo.tr.1
 have AX:=yHr q band
 have AY:=yHs q geo.tr.1
 have AZ:=yHt q band
 have BA:=yHu q band
 have BC:=yIs q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YVZ (z:=q) AH A B C D L (ugA q bad) M E F G N H I P Q AF J S AC AD T K AM O AE U W AW AA
 constructor
 ·by_contra! bad
  exact YW2 (z:=q) AL A B C D L (ugS q bad) M E F G N H I P Q AF J S AC T K AM O U W AA
 ·by_contra! bad
  have a8:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YW1 (z:=q) A B C D R L (uf9 q a8) M E BF F G N H I P V J AG AB T K AN O AU AJ AX
 ·exact easy.1
 ·exact paidArea
 ·by_contra! bad
  exact YW4 (z:=q) AH _Y A B C D L (ugL q bad) M E F G N H I P V Q J AG AB AD K O AE U AJ
 ·exact easy.2.1
 ·exact easy.2.2
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YW3 (z:=q) AL _X _Z A B C D R L (ugC q a7) M E F G N H I P Q J S AB AC T K O W AA AY AO
 ·by_contra! bad
  exact YW5 (z:=q) _Y _Z A B C D R L (ugE q bad) M E F G N H I V Q J S K AE U AR
 ·by_contra! bad
  exact k0B (z:=q) _Y _X _Z A B C D R L (ugB q bad) BD BE M E F G H I P V Q AF J S AC AD T K BH O U W AI BC AK AS
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YW6 (z:=q) AP _X A B C D R (uhR q a9) E F G N H I J AG AB T K AN BJ O AZ AT BA AV
 ·by_contra! bad
  obtain ⟨ab,ai⟩:=bad
  exact YW0 (z:=q) _Y _X _Z A B C D R BB L (umf q ai) (ugj q ab) M E F G N H I BG P V Q J S AD K BI O AE U W BK AI AA AK AQ
theorem kQQ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have ai:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have AD:=JrI q gate.crossFour73
 have Q:=JsB q gate.cross3
 have AH:=ue8 q r.r3
 have P:=udr q b.p10
 have AJ:=JZQ q r.r1
 have BF:=uz4 q r.r5
 have R:=ug9 q b.p12
 have S:=ud8 q r.r0
 have T:=uen q r.r4
 have U:=ueo q b.p11
 have A:=ueR q b.p17
 have B:=ueE q r.r6
 have C:=umC q cut
 have D:=uk5 q r.r7
 have E:=uej q band.cc
 have F:=udW q r.dn
 have K:=ugu q r.ht
 have G:=udy q r.un
 have AA:=ujs q r.ixn
 have V:=ufd q r.ha
 have H:=ueb q band.cap
 have W:=ufe q r.sn
 have L:=udX q b.p9
 have I:=udY q b.p16
 have BR:=uiN q b.p16
 have _X:=ujf q b.p13
 have J:=uhS q b.p13
 have BS:=ueC q b.p14
 have BU:=uqA q b.hz
 have _Y:=udh q b.n0
 have M:=ueh q b.n1
 have N:=udt q b.n3
 have AM:=Jos q gate.extra359
 have AB:=JjU q gate.extra376
 have AC:=kCF q prices
 have AO:=kCG q prices
 have BX:=kDh q prices
 have AP:=kDi q prices
 have BY:=kDI q prices
 have BZ:=kDJ q prices
 have O:=JQL q fst
 have AF:=JR7 q shift
 have AU:=JXF q geo.tr.2
 have AV:=wlU q geo.tr.1
 have AG:=JY5 q band
 have AW:=wlE q band
 have AX:=yAM q ai
 have AY:=yAN q band
 have AZ:=wlV q band
 have BA:=wlF q geo.tr.1
 constructor
 ·by_contra! bad
  exact kr8 (z:=q) AD Q AH P AJ BF R S T A B C D (ugD q bad) E F K G AA V H W L I BR _X J BS _Y M N AM AB AC BX AP BY BZ O AF AV AG AW AX AY AZ BA AU
 ·by_contra! bad
  exact kr6 (z:=q) U A B C D (ugb q bad) E F K G AA H L I J BU M N AB AC AO
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
   rcases mv.roof.fst with e|e
   ·left
    linear_combination e+mv.roof.low
   ·right
    linear_combination e+3*mv.roof.low
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AD:=JrI q gate.crossFour73
  have Q:=JsB q gate.cross3
  have BH:=yAj q fit.spread
  have _Z:=JXJ q fit.volume
  have AT:=udf q b.p15
  have P:=udr q b.p10
  have R:=ug9 q b.p12
  have U:=ueo q b.p11
  have A:=ueR q b.p17
  have B:=ueE q r.r6
  have C:=umC q cut
  have D:=uk5 q r.r7
  have BI:=u3r q ri
  have E:=uej q band.cc
  have F:=udW q r.dn
  have BK:=ujr q ab
  have BL:=uf5 q r.tn
  have K:=ugu q r.ht
  have G:=udy q r.un
  have AA:=ujs q r.ixn
  have H:=ueb q band.cap
  have L:=udX q b.p9
  have I:=udY q b.p16
  have _X:=ujf q b.p13
  have J:=uhS q b.p13
  have BT:=ug5 q rfl
  have M:=ueh q b.n1
  have N:=udt q b.n3
  have AB:=JjU q gate.extra376
  have AN:=JrL q gate.extra400
  have AC:=kCF q prices
  have AO:=kCG q prices
  have CA:=kDj q prices
  have CB:=kDk q prices
  have AQ:=kDl q prices
  have CC:=kDK q prices
  have AR:=kDm q prices
  have CD:=kDL q prices
  have AS:=kDn q prices
  have AE:=JQR q band
  have O:=JQL q fst
  have BB:=wlG q band
  have AI:=JZS q band
  have BC:=JZT q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kr9 (z:=q) AD Q BH _Z AT P R U A B C D BI E F BK BL K G AA H L I _X J BT M N AB AN AC AO CA CB AQ CC AR CD AS O BB AE AI BC (JXV q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have Q:=JsB q gate.cross3
   have AK:=Jli q failB
   have _Z:=JXJ q fit.volume
   have AH:=ue8 q r.r3
   have P:=udr q b.p10
   have AJ:=JZQ q r.r1
   have R:=ug9 q b.p12
   have S:=ud8 q r.r0
   have T:=uen q r.r4
   have U:=ueo q b.p11
   have A:=ueR q b.p17
   have B:=ueE q r.r6
   have C:=umC q cut
   have BG:=uon q mn
   have D:=uk5 q r.r7
   have AL:=uft q a7
   have E:=uej q band.cc
   have F:=udW q r.dn
   have BJ:=uid q gm
   have G:=udy q r.un
   have V:=ufd q r.ha
   have BO:=ug3 q jn
   have H:=ueb q band.cap
   have BP:=umJ q ln
   have W:=ufe q r.sn
   have L:=udX q b.p9
   have I:=udY q b.p16
   have _X:=ujf q b.p13
   have J:=uhS q b.p13
   have _Y:=udh q b.n0
   have M:=ueh q b.n1
   have N:=udt q b.n3
   have AM:=Jos q gate.extra359
   have AN:=JrL q gate.extra400
   have AP:=kDi q prices
   have AQ:=kDl q prices
   have AR:=kDm q prices
   have AS:=kDn q prices
   have CE:=kDM q prices
   have CF:=kDN q prices
   have CG:=kDO q prices
   have CH:=kDP q prices
   have AE:=JQR q band
   have O:=JQL q fst
   have AF:=JR7 q shift
   have AG:=JY5 q band
   have AI:=JZS q band
   have BD:=yAO q band
   have BE:=yAP q band
   by_contra! bad
   obtain ⟨a8,bad1,a9,al,bad4,am,aj,ak⟩:=bad
   exact kra (z:=q) (JQM q am) (JQJ q al) (JXI q a9) (JXA q a8) (Jss q aj) (Jsw q ak) Q AK _Z AH P AJ R S T U A B C BG D AL E F BJ G V BO H BP W L I _X J _Y M N AM AN AP AQ AR AS CE CF CG CH O AF AG AE AI BD BE
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have CI:=JXH q gate.cross15
   have CJ:=JQP q gate.crossPlus73
   have AK:=Jli q failB
   have _Z:=JXJ q fit.volume
   have BV:=JsC q fit.area
   have S:=ud8 q r.r0
   have T:=uen q r.r4
   have A:=ueR q b.p17
   have B:=ueE q r.r6
   have C:=umC q cut
   have D:=uk5 q r.r7
   have AL:=uft q a7
   have E:=uej q band.cc
   have F:=udW q r.dn
   have BM:=ulq q jt
   have K:=ugu q r.ht
   have G:=udy q r.un
   have BN:=uiE q gn
   have V:=ufd q r.ha
   have H:=ueb q band.cap
   have BQ:=uge q lm
   have W:=ufe q r.sn
   have I:=udY q b.p16
   have J:=uhS q b.p13
   have _Y:=udh q b.n0
   have BW:=kDH q prices
   by_contra! bad
   exact kr7 (z:=q) CI CJ AK _Z BV S T A B C D (ugM q bad) AL E F BM K G BN V H BQ W I J _Y BW
theorem kQR {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have AJ:=JQP q gate.crossPlus73
 have AM:=JrN q gate.crossFour68
 have AA:=JsB q gate.cross3
 have AG:=JsA q gate.crossEven73
 have AU:=Jg3 q gate.short41b
 have V:=Jst q gate.wr72
 have P:=Jsq q fine512
 have AN:=udf q b.p15
 have AQ:=udr q b.p10
 have AF:=ug9 q b.p12
 have F:=ueo q b.p11
 have A:=ueR q b.p17
 have G:=uiy q b.r0
 have U:=uoP q b.r1
 have K:=uiz q b.r3
 have H:=um3 q cut
 have N:=un3 q mn
 have O:=uej q band.cc
 have B:=udW q (le_refl 0)
 have C:=ui6 q ht
 have D:=udy q (le_refl 0)
 have W:=ueb q band.cap
 have L:=udX q b.p9
 have E:=udY q b.p16
 have J:=uhS q b.p13
 have Q:=ueC q b.p14
 have T:=uuE q rfl
 have _X:=ug5 q rfl
 have AV:=uqA q b.hz
 have I:=udh q b.n0
 have AW:=ueh q b.n1
 have R:=udt q b.n3
 have AH:=Jos q gate.extra359
 have AI:=JjU q gate.extra376
 have _Y:=JrL q gate.extra400
 have AB:=koG q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have S:=kon q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=koK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AX:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have M:=kJt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AD:=kJu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AE:=kJv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AK:=kJw q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have _Z:=kJx q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AL:=kJy q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AO:=JR7 q shift
 have AP:=JR2 q geo.tr.1
 have AR:=wlM q band
 have AS:=yHv q band
 have AT:=w4w q geo.tr.1
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YW7 (z:=q) AJ V F A G K H N (ugA q bad) B C D W L E J Q T I S M
 constructor
 ·by_contra! bad
  exact YWc (z:=q) AM P F A G K H (ugS q bad) O B C D L E J I R AI S M _Z
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YWb (z:=q) V P F A G K H (uf9 q a9) O B C D L E J Q _X I AH AE AK _Z AL AR
 ·by_contra! bad
  exact YW9 (z:=q) (JoS q bad) F A G U H N B C D W E J Q R _Y AB S AC AD
 ·exact paidArea
 ·by_contra! bad
  exact YWe (z:=q) F A G K H N (ugL q bad) B C D W L E J Q T I _Y AB S M
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YWa (z:=q) AA AG F A G U K H N (ugK q a8) B C D W E J Q I R AB
 ·by_contra! bad
  exact YWh (z:=q) AA AG P F A G U K H (ugJ q bad) O B C D E J T I R M AD
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YWd (z:=q) AJ V P F A G K H (ugC q a7) O B C D L E J Q T I S M
 ·by_contra! bad
  exact YWf (z:=q) P AF F A G K H N (ugE q bad) O B C D L E _X I R _Y AC M AE AP
 ·by_contra! bad
  exact k0C (z:=q) AU P AF F A G U H N (ugB q bad) O B C D L E J _X AV I R AI _Y S M AE _Z AO AT
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YWg (z:=q) V AN AQ F A G H N (uhR q ab) B C D L E _X I AW AH S AX AK _Z AL AS
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  exact YW8 (z:=q) AA P A K (umf q aj) (ugj q ai) O B C D L E J Q T I R AC M AD
theorem kQS {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have AN:=JrI q gate.crossFour73
 have J:=Jsq q fine512
 have AQ:=ue8 q r.r3
 have _X:=JZQ q r.r1
 have M:=ud8 q r.r0
 have _Z:=uen q r.r4
 have N:=ueo q b.p11
 have A:=ueR q b.p17
 have B:=ueE q r.r6
 have C:=uk5 q r.r7
 have D:=um3 q cut
 have AM:=un3 q mn
 have AW:=u3r q ri
 have I:=uej q band.cc
 have E:=udW q r.dn
 have S:=ugu q r.ht
 have F:=udy q r.un
 have AC:=ujs q r.ixn
 have AD:=ufd q r.ha
 have AE:=ueb q band.cap
 have AF:=ufe q r.sn
 have O:=udX q b.p9
 have G:=udY q b.p16
 have T:=uhS q b.p13
 have H:=ueC q b.p14
 have P:=udh q b.n0
 have K:=udt q b.n3
 have Q:=JjU q gate.extra376
 have AI:=kDo q prices
 have U:=kDp q prices
 have BK:=kDQ q prices
 have BL:=kDR q prices
 have L:=JQL q fst
 have AO:=JR7 q shift
 have AR:=yAQ q band
 constructor
 ·by_contra! bad
  exact krd (z:=q) AN J AQ _X M _Z A B C D AM (ugD q bad) I E S F AD AF G T H P K U BK BL L AO AR
 ·by_contra! bad
  exact krb (z:=q) N A B C D AM (ugb q bad) AW E S F AC AE O G T H K Q AI U
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
   rcases mv.roof.fst with e|e
   ·left
    linear_combination e+mv.roof.low
   ·right
    linear_combination e+3*mv.roof.low
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine512:=band.fine512 (by decide)
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AV:=Jg3 q gate.short41b
  have J:=Jsq q fine512
  have W:=udr q b.p10
  have _Y:=ug9 q b.p12
  have N:=ueo q b.p11
  have A:=ueR q b.p17
  have B:=ueE q r.r6
  have C:=uk5 q r.r7
  have D:=um3 q cut
  have I:=uej q band.cc
  have E:=udW q r.dn
  have AZ:=ujr q a9
  have BA:=uf5 q r.tn
  have F:=udy q r.un
  have AC:=ujs q r.ixn
  have AE:=ueb q band.cap
  have O:=udX q b.p9
  have G:=udY q b.p16
  have H:=ueC q b.p14
  have BG:=ug5 q rfl
  have AG:=ueh q b.n1
  have K:=udt q b.n3
  have Q:=JjU q gate.extra376
  have BI:=kon q prices
  have AH:=kp0 q prices
  have AI:=kDo q prices
  have R:=kCI q prices
  have AJ:=kDq q prices
  have BM:=kDS q prices
  have AK:=kDr q prices
  have AL:=kDs q prices
  have BN:=kDT q prices
  have L:=JQL q fst
  have V:=wlW q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kre (z:=q) AV J W _Y N A B C D I E AZ BA F AC AE O G H BG AG K Q BI AH AI R AJ BM AK AL BN L V (JXV q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have AA:=Jli q failB
   have J:=Jsq q fine512
   have W:=udr q b.p10
   have _Y:=ug9 q b.p12
   have M:=ud8 q r.r0
   have N:=ueo q b.p11
   have A:=ueR q b.p17
   have B:=ueE q r.r6
   have C:=uk5 q r.r7
   have D:=um3 q cut
   have AB:=uft q a7
   have I:=uej q band.cc
   have E:=udW q r.dn
   have AX:=uiY q bound
   have AY:=uid q gm
   have F:=udy q r.un
   have BD:=ug3 q jn
   have BE:=umJ q ln
   have O:=udX q b.p9
   have G:=udY q b.p16
   have H:=ueC q b.p14
   have P:=udh q b.n0
   have AG:=ueh q b.n1
   have K:=udt q b.n3
   have BH:=JrL q gate.extra400
   have AH:=kp0 q prices
   have R:=kCI q prices
   have AJ:=kDq q prices
   have AK:=kDr q prices
   have AL:=kDs q prices
   have L:=JQL q fst
   have AS:=yAR q band
   have AT:=yAS q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,aj,ak,bad5,ab,ai⟩:=bad
   exact krf (z:=q) (JQJ q aj) (Jsz q ak) (Jss q ab) (Jsw q ai) AA J W _Y M N A B C D AB I E AX AY F BD BE O G H P AG K BH AH R AJ AK AL L AS AT
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have AA:=Jli q failB
   have J:=Jsq q fine512
   have BJ:=JsC q fit.area
   have _X:=JZQ q r.r1
   have AU:=uz4 q r.r5
   have M:=ud8 q r.r0
   have _Z:=uen q r.r4
   have A:=ueR q b.p17
   have B:=ueE q r.r6
   have C:=uk5 q r.r7
   have D:=um3 q cut
   have AB:=uft q a7
   have I:=uej q band.cc
   have E:=udW q r.dn
   have BB:=ulq q jt
   have S:=ugu q r.ht
   have F:=udy q r.un
   have BC:=uiE q gn
   have AD:=ufd q r.ha
   have BF:=uge q lm
   have AF:=ufe q r.sn
   have G:=udY q b.p16
   have T:=uhS q b.p13
   have H:=ueC q b.p14
   have P:=udh q b.n0
   have Q:=JjU q gate.extra376
   have U:=kDp q prices
   have R:=kCI q prices
   have AP:=JR2 q geo.tr.1
   have V:=wlW q band
   by_contra! bad
   exact krc (z:=q) AA J BJ _X AU M _Z A B C D (ugM q bad) AB I E BB S F BC AD BF AF G T H P Q U R V AP
theorem kQT {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have BG:=JQP q gate.crossPlus73
 have AS:=JrI q gate.crossFour73
 have AM:=Jg3 q gate.short41b
 have AF:=Jst q gate.wr72
 have G:=JsE q triple
 have AT:=udf q b.p15
 have AD:=udr q b.p10
 have _X:=ug9 q b.p12
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have C:=uiy q b.r0
 have AL:=uoP q b.r1
 have H:=uiz q b.r3
 have I:=ume q cut
 have _Y:=uph q mn
 have J:=uej q band.cc
 have D:=udW q (le_refl 0)
 have M:=ui6 q ht
 have E:=udy q (le_refl 0)
 have AG:=ueb q band.cap
 have K:=udX q b.p9
 have F:=udY q b.p16
 have AN:=uiN q b.p16
 have BD:=ud3 q b.p8
 have N:=uhS q b.p13
 have Q:=ueC q b.p14
 have O:=uuE q rfl
 have AO:=ug5 q rfl
 have AP:=uqA q b.hz
 have L:=udh q b.n0
 have R:=ueh q b.n1
 have AH:=udt q b.n3
 have S:=Jos q gate.extra359
 have AQ:=JjU q gate.extra376
 have T:=JrL q gate.extra400
 have U:=kDt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BE:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have BF:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have V:=kJz q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kJA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have _Z:=kJB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AA:=kJC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AB:=kJD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=ksL q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AI:=ksM q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AJ:=ksN q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AR:=ksO q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AU:=JQQ q band
 have AC:=JR7 q shift
 have AV:=JXF q geo.tr.2
 have AW:=JR2 q geo.tr.1
 have AX:=yzz q geo.tr.1
 have AY:=wlF q geo.tr.1
 have AZ:=JZY q band
 have BA:=yzX q geo.tr.2
 have AE:=v74 q band
 have AK:=vt0 q band
 have BB:=yHw q band
 have BC:=w4w q geo.tr.1
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YWi (z:=q) G A B C H I (ugA q bad) J D M E AG K F N AO AQ U V W _Z
 constructor
 ·by_contra! bad
  exact YWn (z:=q) AM G A B C H I (ugS q bad) J D M E K F N O AP L W _Z AR
 ·by_contra! bad
  have a8:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YWm (z:=q) AF G A B C H I (uf9 q a8) J D E K F N L S U BE V _Z AI
 ·by_contra! bad
  exact YWk (z:=q) (JoS q bad) G AD _X A B C H I _Y J D M E K F AN BD N Q O L R AH T P AI AJ AC AE AK BB AY BA
 ·exact paidArea
 ·by_contra! bad
  exact YWp (z:=q) AS G A B C AL H I (ugL q bad) J D M E AG F N O L S W AA
 ·by_contra! bad
  exact YWl (z:=q) G AD _X A B C H I _Y J D M E AG K F AN N Q O L R T U AA P AI AJ (yIM q bad) AC AE AK AX AV
 ·by_contra! bad
  exact YWs (z:=q) G A B C H I (ugJ q bad) J D M E K F N Q O L AH T W P AJ AE
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YWo (z:=q) AM AF G A B C H I (ugC q a7) J D M E K F N O AO L S AQ U V _Z P AR AZ AU
 ·by_contra! bad
  exact YWq (z:=q) G _X A B C H I (ugE q bad) J D E K F Q O L S U W AA AB P AW
 ·by_contra! bad
  exact k0D (z:=q) G _X A B C AL H I _Y (ugB q bad) J D M E K F N Q O AP L R AH S T BF V AB P AC BC
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YWr (z:=q) BG AF G AT AD A B C I _Y (uhR q a9) D M E K F L R V AB
 ·by_contra! bad
  obtain ⟨badL,ab⟩:=bad
  exact YWj (z:=q) G A B C H (umf q ab) J D M E K F N Q O L R T AA AB P
theorem kQU {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have AU:=JXH q gate.cross15
 have T:=JrI q gate.crossFour73
 have O:=JXJ q fit.volume
 have G:=JsE q triple
 have L:=ud8 q r.r0
 have M:=ueo q b.p11
 have I:=ueR q b.p17
 have H:=ueE q r.r6
 have A:=uk5 q r.r7
 have B:=ume q cut
 have C:=uej q band.cc
 have D:=udW q r.dn
 have R:=ugu q r.ht
 have J:=udy q r.un
 have _Z:=ujs q r.ixn
 have AA:=ufd q r.ha
 have N:=ueb q band.cap
 have AC:=ufe q r.sn
 have E:=udX q b.p9
 have F:=udY q b.p16
 have K:=uhS q b.p13
 have AD:=udh q b.n0
 have AE:=ueh q b.n1
 have AI:=udt q b.n3
 have P:=JjU q gate.extra376
 have AJ:=kDt q prices
 have S:=kDu q prices
 constructor
 ·by_contra! bad
  exact kri (z:=q) T G L I H A B (ugD q bad) C D R J AA AC E F K AD AI P AJ S
 ·by_contra! bad
  exact krg (z:=q) AU O G M I A B (ugb q bad) C D R J _Z N E F K AE AI AJ S
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
   rcases mv.roof.fst with e|e
   ·left
    linear_combination e+mv.roof.low
   ·right
    linear_combination e+3*mv.roof.low
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have triple:=band.triple64x73 rfl
  have O:=JXJ q fit.volume
  have G:=JsE q triple
  have AK:=udf q b.p15
  have V:=udr q b.p10
  have W:=ug9 q b.p12
  have M:=ueo q b.p11
  have I:=ueR q b.p17
  have H:=ueE q r.r6
  have A:=uk5 q r.r7
  have B:=ume q cut
  have C:=uej q band.cc
  have D:=udW q r.dn
  have AN:=uf5 q r.tn
  have J:=udy q r.un
  have _Z:=ujs q r.ixn
  have N:=ueb q band.cap
  have E:=udX q b.p9
  have F:=udY q b.p16
  have K:=uhS q b.p13
  have AR:=uqA q b.hz
  have AE:=ueh q b.n1
  have P:=JjU q gate.extra376
  have S:=kDu q prices
  have Q:=kCM q prices
  have AF:=kDv q prices
  have AG:=kDw q prices
  have AH:=kDx q prices
  have U:=JQL q fst
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact krj (z:=q) O G AK V W M I H A B C D AN J _Z N E F K AR AE P S Q AF AG AH U (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have T:=JrI q gate.crossFour73
   have _X:=Jli q failB
   have G:=JsE q triple
   have V:=udr q b.p10
   have W:=ug9 q b.p12
   have L:=ud8 q r.r0
   have M:=ueo q b.p11
   have I:=ueR q b.p17
   have H:=ueE q r.r6
   have A:=uk5 q r.r7
   have B:=ume q cut
   have _Y:=uft q a7
   have C:=uej q band.cc
   have D:=udW q r.dn
   have AL:=uiY q bound
   have AM:=uid q gm
   have AB:=ug3 q jn
   have N:=ueb q band.cap
   have AP:=umJ q ln
   have E:=udX q b.p9
   have F:=udY q b.p16
   have Q:=kCM q prices
   have AG:=kDw q prices
   have AH:=kDx q prices
   have U:=JQL q fst
   by_contra! bad
   obtain ⟨a8,bad1,a9,ai,bad4,bad5,ab,bad7⟩:=bad
   exact krk (z:=q) (JQJ q ai) (JXI q a9) (Jss q ab) T _X G V W L M I H A B _Y C D AL AM AB N AP E F Q AG AH U
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have _X:=Jli q failB
   have O:=JXJ q fit.volume
   have AS:=JsC q fit.area
   have G:=JsE q triple
   have L:=ud8 q r.r0
   have H:=ueE q r.r6
   have A:=uk5 q r.r7
   have B:=ume q cut
   have _Y:=uft q a7
   have C:=uej q band.cc
   have D:=udW q r.dn
   have R:=ugu q r.ht
   have J:=udy q r.un
   have AO:=uiE q gn
   have AA:=ufd q r.ha
   have AB:=ug3 q jn
   have AQ:=uge q lm
   have AC:=ufe q r.sn
   have E:=udX q b.p9
   have F:=udY q b.p16
   have K:=uhS q b.p13
   have AD:=udh q b.n0
   have P:=JjU q gate.extra376
   have Q:=kCM q prices
   have AF:=kDv q prices
   have AT:=kDU q prices
   by_contra! bad
   exact krh (z:=q) _X O AS G L H A B (ugM q bad) _Y C D R J AO AA AB AQ AC E F K AD P Q AF AT
theorem kQV {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have AH:=JrI q gate.crossFour73
 have T:=JsA q gate.crossEven73
 have AK:=Jg3 q gate.short41b
 have _Y:=Jst q gate.wr72
 have J:=Jsq q fine512
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AO:=ug9 q b.p12
 have A:=ueo q b.p11
 have P:=ueR q b.p17
 have W:=uiy q b.r0
 have AC:=uiz q b.r3
 have B:=um4 q cut
 have H:=unM q mn
 have C:=yAv q tFee
 have AD:=uej q band.cc
 have D:=udW q (le_refl 0)
 have G:=ui6 q ht
 have E:=udy q (le_refl 0)
 have AE:=ueb q band.cap
 have F:=udX q b.p9
 have _X:=udY q b.p16
 have AQ:=uiN q b.p16
 have O:=ud3 q b.p8
 have AR:=ujf q b.p13
 have AF:=uhS q b.p13
 have M:=ueC q b.p14
 have AL:=uqA q b.hz
 have I:=udh q b.n0
 have _Z:=ueh q b.n1
 have Q:=udt q b.n3
 have AM:=JjU q gate.extra376
 have AS:=JrL q gate.extra400
 have R:=kCD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have N:=kCN q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=kDy q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=kCW q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have S:=kDz q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AG:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have V:=ksP q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AT:=uyu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AU:=ksQ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AB:=yAi q band
 have AN:=wlB q geo.tr.1
 have AI:=J_8 q band
 have AJ:=y68 q band
 have AP:=yA2 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWt (z:=q) _Y J K L A B H C (ugA q bad) D G E F (ubz q pos) O M R N S
  ·exact YWu (z:=q) _Y J K L A P B H C (ugA q bad) D G E F O M R N S
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWD (z:=q) K L A B H C (ugS q bad) D G E F (ubz q pos) O AL Q AM R N AA AJ
  ·exact YWE (z:=q) K L A P B C (ugS q bad) D G E F O M AL Q AM R N AA AI
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWB (z:=q) _Y J K L A B H C (uf9 q a9) D G E F (ubz q pos) O I _Z R U S AP
  ·exact YWC (z:=q) _Y J K L A P B C (uf9 q a9) AD D G E F O M I _Z R U S AB
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWx (z:=q) T J (JoS q bad) K L A B H C D G E F (ubz q pos) O M I Q N V
  ·exact YWy (z:=q) T J (JoS q bad) K L A P W B H C D G E F _X M I Q N V
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWH (z:=q) AH T J K L A B H C (ugL q bad) D G E F (ubz q pos) O M I U S
  ·exact YWI (z:=q) AH T J K L A P B H C (ugL q bad) D G E F O M I U S
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWz (z:=q) T J K L A B H C (ugK q a8) D G E F (ubz q pos) O M I Q N V
  ·exact YWA (z:=q) T J K L A P W B H C (ugK q a8) D G E F _X M I Q N V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWN (z:=q) T J K L A B H C (ugJ q bad) D G E F (ubz q pos) O M I Q N V
  ·exact YWO (z:=q) T J K L A P W B H C (ugJ q bad) D G E F _X M I Q N V
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWF (z:=q) _Y K L A B H C (ugC q a7) D G E F (ubz q pos) O I N AA S AG AJ
  ·exact YWG (z:=q) _Y K L A P B C (ugC q a7) AD D G E F O M I N AA S AG AI
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWJ (z:=q) J A P W B H C (ugE q bad) D G E AE F (ubz q pos) _X I AS R N V
  ·exact YWK (z:=q) T J A W AC B H C (ugE q bad) D G E AE F _X AF I Q R N V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0E (z:=q) AK J A P W B H C (ugB q bad) D E F (ubz q pos) _X I Q R N U
  ·exact k0F (z:=q) AK J A P W AC B H C (ugB q bad) D E F _X AF I Q R N U
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have aj:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWL (z:=q) _Y AO A P B H C (uhR q aj) D G E F (ubz q pos) AQ O AR M I _Z R U S AB AN
  ·exact YWM (z:=q) J K L A P B C (ulD q ab) AD D G E F O M I _Z R U S AG AT AU AB
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWv (z:=q) T J A P W B H C (ugj q ai) D G E AE F (ubz q pos) _X I U S V
  ·exact YWw (z:=q) T J A W AC B H C (ugj q ai) D G E F _X AF M I Q U S V
theorem kQW {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have AM:=Jg3 q gate.short41b
 have R:=Jsq q fine512
 have E:=udf q b.p15
 have T:=ue8 q r.r3
 have N:=udr q b.p10
 have P:=ud8 q r.r0
 have AC:=uen q r.r4
 have Q:=ueo q b.p11
 have K:=ueR q b.p17
 have U:=ueE q r.r6
 have A:=um4 q cut
 have I:=unM q mn
 have B:=yAv q tFee
 have G:=udW q r.dn
 have AD:=uf5 q r.tn
 have V:=ugu q r.ht
 have L:=udy q r.un
 have W:=ufd q r.ha
 have BC:=ueb q band.cap
 have _Y:=ufe q r.sn
 have C:=udX q b.p9
 have _Z:=udY q b.p16
 have H:=ud3 q b.p8
 have D:=ueC q b.p14
 have F:=udh q b.n0
 have J:=udt q b.n3
 have AB:=JjU q gate.extra376
 have M:=kCD q prices
 have S:=kCN q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kro (z:=q) AM R E T AC A I B (ugD q bad) V L W _Y C (ubz q pos) D F J AB M S
  ·exact krp (z:=q) AM R E T P AC U A I B (ugD q bad) V L W _Y C _Z D F J AB M S
 ·by_contra! bad
  exact krl (z:=q) AM R E N Q K A B (ugb q bad) G AD L BC C H D J M S
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have tFee:=tight rfl
  norm_num at tFee
  have fine512:=band.fine512 (by decide)
  have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have R:=Jsq q fine512
  have AK:=urv q r.r2
  have E:=udf q b.p15
  have N:=udr q b.p10
  have AL:=ug9 q b.p12
  have Q:=ueo q b.p11
  have K:=ueR q b.p17
  have A:=um4 q cut
  have I:=unM q mn
  have B:=yAv q tFee
  have G:=udW q r.dn
  have AT:=ujr q ab
  have AD:=uf5 q r.tn
  have L:=udy q r.un
  have C:=udX q b.p9
  have AN:=uiN q b.p16
  have H:=ud3 q b.p8
  have AO:=ujf q b.p13
  have AE:=ueI q band.xx
  have D:=ueC q b.p14
  have AW:=ug5 q rfl
  have F:=udh q b.n0
  have AA:=ueh q b.n1
  have J:=udt q b.n3
  have M:=kCD q prices
  have O:=kCO q prices
  have AF:=kCW q prices
  have BD:=kDz q prices
  have AP:=kDA q prices
  have BE:=kDV q prices
  have AG:=kDB q prices
  have AH:=kDC q prices
  have AI:=yzw q band
  have AJ:=JQD q geo.tr.1
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact krq (z:=q) R AK E N AL Q K A I B G AT AD C (ubz q pos) AN H AO D AW F AA J O AF AJ (Joo q ⟨ht,bad⟩)
  ·exact krr (z:=q) R E N Q K A B G AT AD L C H AE D AW F AA J M AF BD AP BE AG AH AI (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have AQ:=Jli q failB
   have AK:=urv q r.r2
   have E:=udf q b.p15
   have T:=ue8 q r.r3
   have AZ:=uz4 q r.r5
   have AL:=ug9 q b.p12
   have P:=ud8 q r.r0
   have AC:=uen q r.r4
   have K:=ueR q b.p17
   have U:=ueE q r.r6
   have A:=um4 q cut
   have I:=unM q mn
   have B:=yAv q tFee
   have AR:=uft q a7
   have BA:=uej q band.cc
   have G:=udW q r.dn
   have AS:=uiY q bound
   have BB:=uid q gm
   have AU:=uiE q gn
   have W:=ufd q r.ha
   have _X:=ug3 q jn
   have AV:=uge q lm
   have _Y:=ufe q r.sn
   have C:=udX q b.p9
   have _Z:=udY q b.p16
   have AN:=uiN q b.p16
   have H:=ud3 q b.p8
   have AO:=ujf q b.p13
   have AE:=ueI q band.xx
   have D:=ueC q b.p14
   have F:=udh q b.n0
   have AA:=ueh q b.n1
   have M:=kCD q prices
   have O:=kCO q prices
   have AF:=kCW q prices
   have AP:=kDA q prices
   have AG:=kDB q prices
   have AH:=kDC q prices
   have AI:=yzw q band
   have AJ:=JQD q geo.tr.1
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,a9,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact ke9 (z:=q) (Jsz q a9) AQ AK T AZ AL K A I B AR G AS AU W _X AV _Y C (ubz q pos) AN H AO AE D F AA M O AF AG AH AJ
   ·exact ked (z:=q) (Jsz q a9) AQ E T P AC U A B AR BA G AS BB AU W _X AV _Y C _Z H AE D F AA M O AP AG AH AI
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have AX:=JsC q fit.area
   have E:=udf q b.p15
   have N:=udr q b.p10
   have P:=ud8 q r.r0
   have Q:=ueo q b.p11
   have K:=ueR q b.p17
   have U:=ueE q r.r6
   have A:=um4 q cut
   have I:=unM q mn
   have B:=yAv q tFee
   have G:=udW q r.dn
   have V:=ugu q r.ht
   have L:=udy q r.un
   have _X:=ug3 q jn
   have C:=udX q b.p9
   have _Z:=udY q b.p16
   have H:=ud3 q b.p8
   have D:=ueC q b.p14
   have F:=udh q b.n0
   have J:=udt q b.n3
   have AB:=JjU q gate.extra376
   have S:=kCN q prices
   have O:=kCO q prices
   have AY:=kDy q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact krm (z:=q) AX E N P Q A I B (ugM q bad) G V L _X C (ubz q pos) H D F J AB S O AY
   ·exact krn (z:=q) AX E N P K U A I B (ugM q bad) G V L _X C _Z H D F J AB S O AY
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kPW {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have ai:=band.fine (by decide)
 have AK:=JrN q gate.crossFour68
 have AD:=JsB q gate.cross3
 have _Y:=JsA q gate.crossEven73
 have AO:=Jg3 q gate.short41b
 have AH:=Jst q gate.wr72
 have J:=JQH q ai
 have K:=udf q b.p15
 have L:=udr q b.p10
 have BA:=ug9 q b.p12
 have A:=ueo q b.p11
 have I:=ueR q b.p17
 have U:=uiy q b.r0
 have BM:=uoP q b.r1
 have AN:=uiz q b.r3
 have B:=umS q cut
 have P:=uoQ q mn
 have F:=yAr q tFee
 have M:=uej q band.cc
 have C:=udW q (le_refl 0)
 have G:=ui6 q ht
 have D:=udy q (le_refl 0)
 have R:=ueb q band.cap
 have E:=udX q b.p9
 have V:=udY q b.p16
 have AW:=uiN q b.p16
 have N:=ud3 q b.p8
 have BN:=ujf q b.p13
 have AP:=uhS q b.p13
 have W:=ueC q b.p14
 have _X:=ug5 q rfl
 have H:=udh q b.n0
 have AE:=ueh q b.n1
 have _Z:=udt q b.n3
 have AI:=Jos q gate.extra359
 have Q:=kCE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=kDc q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=kDd q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AX:=kvE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have O:=kvo q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AJ:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have S:=ksR q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=uwz q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AB:=ksS q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have T:=ksT q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AQ:=ksU q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AR:=ksV q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AY:=JQD q geo.tr.1
 have AL:=wlX q band
 have AZ:=Jsv q geo.tr.2
 have AM:=JXM q band
 have BB:=JZV q geo.tr.1
 have AG:=JZW q band
 have BC:=y1n q band
 have BD:=yHx q band
 have BE:=yHy q band
 have BF:=yHz q band
 have BG:=yA3 q band
 have AS:=yHA q band
 have AT:=yHB q band
 have AU:=yHC q band
 have BH:=wlN q band
 have BI:=yHD q band
 have BJ:=yHE q band
 have BK:=yA4 q band
 have AV:=yHF q band
 have BL:=yHG q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWP (z:=q) AH J K L A I B P F (ugA q bad) M C G D E (ubz q pos) N W _X AI Q AF O S AA AB BD AG
  ·exact YWQ (z:=q) AH J K L A I B F (ugA q bad) M C G D E N W _X AI Q AF O S AA AB BE AG
 constructor
 ·by_contra! bad
  exact YWZ (z:=q) AK AO K L A I B F (ugS q bad) M C G D R E N _X H AC AA AB
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWX (z:=q) AH J K L BA A I U BM B P F (uf9 q a9) M C G D E (ubz q pos) AW N BN W H AE Q O S BF BG AM AY
  ·exact YWY (z:=q) AH J K L A I B F (uf9 q a9) M C G D E N W H AE Q O S AS AT AU BH AM
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWT (z:=q) AD J (JoS q bad) K L A B P F C G D R E (ubz q pos) N H _Z AC T
  ·exact YWU (z:=q) AD J (JoS q bad) K L A I U B F M C G D R E V H _Z AC T
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YX2 (z:=q) AD _Y J K L A I B F (ugL q bad) M C G D R E (ubz q pos) N W H AE Q O S AV AG
  ·exact YX3 (z:=q) AD _Y J K L A I B F (ugL q bad) M C G D R E N W H AE Q O S AV AG
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWV (z:=q) _Y J K L A B P F (ugK q a8) C G D R E (ubz q pos) N _X H AC AB T
  ·exact YWW (z:=q) _Y J K L A I U B F (ugK q a8) M C G D R E V _X H AC AB T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YX8 (z:=q) AD J K L A B P F (ugJ q bad) C G D R E (ubz q pos) N H _Z AC T
  ·exact YX9 (z:=q) AD J K L A I U B F (ugJ q bad) M C G D R E V H _Z AC T
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YX0 (z:=q) K L A I B P F (ugC q a7) M C G D E (ubz q pos) AW N _X H AI O AJ S AA AB BI BJ BK BB AZ AL
  ·exact YX1 (z:=q) K L A I B F (ugC q a7) M C G D E N W _X H AI O AJ S AA AB AS AT AU AL
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YX4 (z:=q) _Y J A I U B P (ugE q bad) C G D (ukz q fee pos) E (ubz q pos) V H _Z Q AF T
  ·exact YX5 (z:=q) _Y J A U AN B P F (ugE q bad) C G D E V AP H _Z Q AF AX T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0G (z:=q) AK AO J A I U B P (ugB q bad) C D (ukz q fee pos) E (ubz q pos) V _X H _Z Q O AA
  ·exact k0H (z:=q) AK AO J A I U AN B P F (ugB q bad) C D E V AP _X H _Z Q O AA
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YX6 (z:=q) K L A I B F (ulD q ab) M C G D R E (ubz q pos) N W H AE O AJ S AQ AR BC AM
  ·exact YX7 (z:=q) K L A I B F (ulD q ab) M C G D R E N W H AE O AJ S AQ AR BL AL
 ·by_contra! bad
  obtain ⟨aj,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YWR (z:=q) _Y J A I U B P F (ugj q aj) C G D E (ubz q pos) V H Q AF O T
  ·exact YWS (z:=q) _Y J A U AN B P F (ugj q aj) C G D E V AP H Q AF AX O T
theorem kQK {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have a7:=band.fine (by decide)
 have AS:=JrN q gate.crossFour68
 have AO:=Jg3 q gate.short41b
 have J:=JQH q a7
 have A:=udf q b.p15
 have W:=ue8 q r.r3
 have P:=udr q b.p10
 have Q:=ud8 q r.r0
 have _X:=uen q r.r4
 have T:=ueo q b.p11
 have N:=ueR q b.p17
 have U:=ueE q r.r6
 have B:=umS q cut
 have R:=uoQ q mn
 have C:=yAr q tFee
 have G:=uej q band.cc
 have H:=udW q r.dn
 have _Y:=ugu q r.ht
 have K:=udy q r.un
 have _Z:=ufd q r.ha
 have S:=ueb q band.cap
 have AB:=ufe q r.sn
 have D:=udX q b.p9
 have V:=udY q b.p16
 have I:=ud3 q b.p8
 have F:=udh q b.n0
 have L:=ueh q b.n1
 have E:=udt q b.n3
 have M:=kCE q prices
 have AI:=kDc q prices
 have BE:=kvE q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ken (z:=q) AS AO J A W _X B R C (ugD q bad) _Y K _Z AB D (ubz q pos) F L E M BE
  ·exact keA (z:=q) AS AO J A W Q _X U B C (ugD q bad) G _Y K _Z AB D V F L E M BE
 ·by_contra! bad
  exact kek (z:=q) AO J A P T N B C (ugb q bad) G H K S D I L E M AI
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have tFee:=tight rfl
  norm_num at tFee
  have a7:=band.fine (by decide)
  have ai:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have J:=JQH q a7
  have AL:=urv q r.r2
  have A:=udf q b.p15
  have P:=udr q b.p10
  have AN:=ug9 q b.p12
  have T:=ueo q b.p11
  have N:=ueR q b.p17
  have B:=umS q cut
  have R:=uoQ q mn
  have C:=yAr q tFee
  have G:=uej q band.cc
  have H:=udW q r.dn
  have AX:=ujr q ai
  have AY:=uf5 q r.tn
  have K:=udy q r.un
  have S:=ueb q band.cap
  have D:=udX q b.p9
  have AP:=uiN q b.p16
  have I:=ud3 q b.p8
  have AQ:=ujf q b.p13
  have AC:=ueI q band.xx
  have AR:=ueC q b.p14
  have BB:=ug5 q rfl
  have F:=udh q b.n0
  have L:=ueh q b.n1
  have E:=udt q b.n3
  have BT:=JrL q gate.extra400
  have M:=kCE q prices
  have AI:=kDc q prices
  have AD:=kDd q prices
  have O:=kvn q prices
  have AJ:=kvD q prices
  have AE:=kvF q prices
  have AK:=kvo q prices
  have AF:=kvG q prices
  have AG:=kvH q prices
  have BF:=JQD q geo.tr.1
  have BG:=wlS q band
  have AH:=wlR q band
  have BI:=yAT q band
  have BJ:=yzB q band
  have BK:=yAU q band
  have AM:=yzC q band
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact keB (z:=q) J AL A P AN T N B R C G H AX AY K S D (ubz q pos) AP I AQ AC BB F L E M AI AD O AE AK AF AG BI AH BF (Joo q ⟨ht,bad⟩) BJ BG
  ·exact keC (z:=q) J A P T N B C G H AX AY K S D I AC AR BB F L E BT M AI AD O AJ AE AK AF AG BK AM AH (Joo q ⟨ht,bad⟩)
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
   have tFee:=tight rfl
   norm_num at tFee
   have a7:=band.fine (by decide)
   have AT:=Jli q failB
   have J:=JQH q a7
   have AL:=urv q r.r2
   have A:=udf q b.p15
   have W:=ue8 q r.r3
   have BR:=uz4 q r.r5
   have AN:=ug9 q b.p12
   have Q:=ud8 q r.r0
   have _X:=uen q r.r4
   have N:=ueR q b.p17
   have U:=ueE q r.r6
   have BS:=uk5 q r.r7
   have B:=umS q cut
   have R:=uoQ q mn
   have C:=yAr q tFee
   have AU:=uft q a8
   have G:=uej q band.cc
   have H:=udW q r.dn
   have AV:=uiY q bound
   have AW:=uid q gm
   have AZ:=uiE q gn
   have _Z:=ufd q r.ha
   have AA:=ug3 q jn
   have BA:=uge q lm
   have AB:=ufe q r.sn
   have D:=udX q b.p9
   have V:=udY q b.p16
   have AP:=uiN q b.p16
   have I:=ud3 q b.p8
   have AQ:=ujf q b.p13
   have AC:=ueI q band.xx
   have AR:=ueC q b.p14
   have F:=udh q b.n0
   have L:=ueh q b.n1
   have E:=udt q b.n3
   have M:=kCE q prices
   have O:=kvn q prices
   have AE:=kvF q prices
   have AK:=kvo q prices
   have AF:=kvG q prices
   have AG:=kvH q prices
   have AH:=wlR q band
   have BH:=wlB q geo.tr.1
   have AM:=yzC q band
   have BL:=yAV q band
   have BM:=yAW q band
   have BN:=yAX q band
   have BO:=JXG q env
   have BP:=yAY q band
   have BQ:=wlX q band
   by_contra! bad
   obtain ⟨a9,bad1,bad2,bad3,ab,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact keD (z:=q) (Jsz q ab) AT J AL A W BR AN Q _X N U BS B R C AU G H AV AW AZ _Z AA BA AB D (ubz q pos) V AP I AQ AC F L E M O AE AK AF AG BL BM AH BH
   ·exact keE (z:=q) (Jsz q ab) AT J A W Q _X U B C AU G H AV AW AZ _Z AA BA AB D V I AC AR F L E M O AE AF AG BN AM BO BP BQ
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have A:=udf q b.p15
   have P:=udr q b.p10
   have Q:=ud8 q r.r0
   have T:=ueo q b.p11
   have N:=ueR q b.p17
   have U:=ueE q r.r6
   have B:=umS q cut
   have R:=uoQ q mn
   have C:=yAr q tFee
   have G:=uej q band.cc
   have H:=udW q r.dn
   have _Y:=ugu q r.ht
   have K:=udy q r.un
   have AA:=ug3 q jn
   have S:=ueb q band.cap
   have D:=udX q b.p9
   have V:=udY q b.p16
   have I:=ud3 q b.p8
   have F:=udh q b.n0
   have E:=udt q b.n3
   have BC:=JjU q gate.extra376
   have AD:=kDd q prices
   have O:=kvn q prices
   have BD:=kvY q prices
   have AJ:=kvD q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kel (z:=q) A P Q T B R C (ugM q bad) H _Y K AA S D (ubz q pos) I F E BC AD O BD AJ
   ·exact kem (z:=q) A P Q N U B C (ugM q bad) G H _Y K AA S D V I F E BC AD O BD AJ
theorem kQL {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have AD:=JrI q gate.crossFour73
 have _Y:=JsB q gate.cross3
 have V:=Jg3 q gate.short41b
 have AL:=Jst q gate.wr72
 have A:=udf q b.p15
 have B:=udr q b.p10
 have AG:=ug9 q b.p12
 have C:=ueo q b.p11
 have D:=ueR q b.p17
 have L:=up9 q cut
 have AB:=uuD q mn
 have S:=uiy q b.r0
 have AH:=uoP q b.r1
 have AN:=uiz q b.r3
 have M:=uej q band.cc
 have E:=udW q (le_refl 0)
 have F:=uf5 q (le_refl 0)
 have G:=udy q (le_refl 0)
 have H:=ueb q band.cap
 have I:=udX q b.p9
 have T:=udY q b.p16
 have O:=ud3 q b.p8
 have AI:=ujf q b.p13
 have AO:=uhS q b.p13
 have U:=ueC q b.p14
 have AJ:=uqA q b.hz
 have N:=udh q b.n0
 have _Z:=ueh q b.n1
 have P:=udt q b.n3
 have AK:=Jos q gate.extra359
 have AA:=JjU q gate.extra376
 have AM:=JrL q gate.extra400
 have J:=kv7 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have Q:=kvp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have K:=kvi q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=yIH q b.short39
 have _X:=kvI q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AE:=JQD q geo.tr.1
 have R:=JR8 q band
 have AF:=JY6 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact keF (z:=q) V A B C D L (ugA q bad) M E F G H (ukz q fee pos) I (ubz q pos) O P J Q K W R
  ·exact keG (z:=q) V A B AG C D L S AH (ugA q bad) M E F G H (urz q fee neg) I T AI U P J Q K W R AE
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact keP (z:=q) V A B C D L (ugS q bad) M E F G H (ukz q fee pos) I (ubz q pos) O P J Q K W R
  ·exact keQ (z:=q) V A B AG C D L S AH (ugS q bad) M E F G H (urz q fee neg) I T AI U P J Q K W R AE
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact keN (z:=q) AL A B AG C D L S AH (uf9 q a9) M E F G H (ukz q fee pos) I (ubz q pos) T O AI N _Z J K _X AC R AE
  ·exact keO (z:=q) AL A B C D L (uf9 q a9) M E F G H (urz q fee neg) I O U N _Z J Q K AC R
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact keJ (z:=q) _Y (JoS q bad) A B C D L M E F G H (ukz q fee pos) I O N P J Q K
  ·exact keK (z:=q) _Y (JoS q bad) A B C D M E F G H (urz q fee neg) I O U N P J Q K
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kft (z:=q) AL A B C D L (ugL q bad) M E F G H (ukz q fee pos) I (ubz q pos) O N _Z AK AM J K _X R
  ·exact kfu (z:=q) A B C D L (ugL q bad) M E F G H (urz q fee neg) I O U N _Z AK AM J K _X AC R
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact keL (z:=q) _Y A B C D L (ugK q a8) M E F G H (ukz q fee pos) I O N P J Q K
  ·exact keM (z:=q) _Y A B C D (ugK q a8) M E F G H (urz q fee neg) I O U N P J Q K
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfB (z:=q) _Y A B C D L (ugJ q bad) M E F G H (ukz q fee pos) I O N P J Q K
  ·exact kfC (z:=q) _Y A B C D (ugJ q bad) M E F G H (urz q fee neg) I O U N P J Q K
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfr (z:=q) V A B C D L (ugC q a7) M E F G H (ukz q fee pos) I (ubz q pos) O N P J K W R
  ·exact kfs (z:=q) V A B AG C D L S AH (ugC q a7) M E F G H (urz q fee neg) I T AI U N P J K W R AE
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfv (z:=q) AD A B C D L AB S (ugE q bad) E F G H (ukz q fee pos) I T N AK AA J K
  ·exact kfw (z:=q) AD A B C D L AB S (ugE q bad) E F G H (urz q fee neg) I T N AK AA J K
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfz (z:=q) V A B C D L AB S (ugB q bad) M E F G H (ukz q fee pos) I (ubz q pos) T O AJ N P AA J K W _X AF
  ·exact kfA (z:=q) V A B C D L AB S AN (ugB q bad) M E F G H (urz q fee neg) I T O AO U AJ N P AA J K _X AF
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfx (z:=q) A B C D L (uhR q ab) M E F G H (ukz q fee pos) I (ubz q pos) O AJ N _Z AA J K _X AC AF
  ·exact kfy (z:=q) A B C D L (uhR q ab) M E F G H (urz q fee neg) I O U AJ N _Z AA J K _X AC AF
 ·by_contra! bad
  obtain ⟨badL,ai⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact keH (z:=q) AD A B C D L AB S (umf q ai) E F G H (ukz q fee pos) I T N P J Q K
  ·exact keI (z:=q) AD A B C D L S (umf q ai) M E F G H (urz q fee neg) I T N P J Q K
theorem kQH {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a9:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AI:=JrN q gate.crossFour68
 have K:=Jg3 q gate.short41b
 have AH:=JXJ q fit.volume
 have G:=JsC q fit.area
 have A:=udf q b.p15
 have AF:=ue8 q r.r3
 have H:=udr q b.p10
 have S:=ud8 q r.r0
 have _Y:=uen q r.r4
 have I:=ueo q b.p11
 have J:=ueR q b.p17
 have M:=up9 q cut
 have N:=ueE q r.r6
 have AY:=u1h q b.cor
 have B:=uej q band.cc
 have C:=udW q r.dn
 have U:=ujr q a7
 have O:=uf5 q r.tn
 have AB:=ugu q r.ht
 have L:=udy q r.un
 have AP:=ufd q r.ha
 have D:=ueb q band.cap
 have AR:=ufe q r.sn
 have E:=udX q b.p9
 have P:=udY q b.p16
 have Q:=ud3 q b.p8
 have V:=ug5 q rfl
 have AE:=udh q b.n0
 have F:=udt q b.n3
 have R:=kv7 q prices
 have W:=kvp q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfH (z:=q) AI G A AF S _Y M N (ugD q bad) B C AB L AP D AR (ukz q fee pos) E P AE F R W
  ·exact kfI (z:=q) AI G A AF S _Y M N (ugD q bad) B C AB L AP D AR (urz q fee neg) E P AE F R W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfD (z:=q) K AH G A H I J M (ugb q bad) B C U O D (ukz q fee pos) E Q V F W
  ·exact kfE (z:=q) K AH G A H I J (ugb q bad) AY B C U O D (urz q fee neg) E Q V F W
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have K:=Jg3 q gate.short41b
  have G:=JsC q fit.area
  have A:=udf q b.p15
  have H:=udr q b.p10
  have I:=ueo q b.p11
  have J:=ueR q b.p17
  have M:=up9 q cut
  have N:=ueE q r.r6
  have B:=uej q band.cc
  have C:=udW q r.dn
  have O:=uf5 q r.tn
  have L:=udy q r.un
  have AZ:=ujs q r.ixn
  have D:=ueb q band.cap
  have E:=udX q b.p9
  have P:=udY q b.p16
  have Q:=ud3 q b.p8
  have AD:=ueC q b.p14
  have F:=udt q b.n3
  have R:=kv7 q prices
  have W:=kvp q prices
  have _X:=kvi q prices
  have T:=kvq q prices
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfJ (z:=q) K G A H I J M B C O L D (ukz q fee pos) E Q F W _X T (JR3 q ⟨ht,bad⟩)
  ·exact kfK (z:=q) K G A H I J N B C O L AZ D (urz q fee neg) E P AD F R W T (JR3 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have _Z:=Jli q failB
   have K:=Jg3 q gate.short41b
   have G:=JsC q fit.area
   have A:=udf q b.p15
   have AF:=ue8 q r.r3
   have H:=udr q b.p10
   have S:=ud8 q r.r0
   have _Y:=uen q r.r4
   have I:=ueo q b.p11
   have J:=ueR q b.p17
   have M:=up9 q cut
   have N:=ueE q r.r6
   have AA:=uft q a9
   have B:=uej q band.cc
   have C:=udW q r.dn
   have AL:=uiY q bound
   have AM:=uid q gm
   have U:=ujr q a7
   have O:=uf5 q r.tn
   have AB:=ugu q r.ht
   have L:=udy q r.un
   have AC:=ug3 q jn
   have D:=ueb q band.cap
   have E:=udX q b.p9
   have P:=udY q b.p16
   have Q:=ud3 q b.p8
   have AD:=ueC q b.p14
   have V:=ug5 q rfl
   have AS:=uqA q b.hz
   have AE:=udh q b.n0
   have F:=udt q b.n3
   have AT:=Jos q gate.extra359
   have AU:=JjU q gate.extra376
   have R:=kv7 q prices
   have _X:=kvi q prices
   have AV:=kvI q prices
   have T:=kvq q prices
   have AW:=kvZ q prices
   have AG:=JR8 q band
   have AX:=wlH q band
   have AJ:=wlI q band
   by_contra! bad
   obtain ⟨a8,aj,ab,bad3,bad4,ai,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kfL (z:=q) (JQM q ai) (JY4 q aj) (JXI q ab) (JXA q a8) _Z K G A AF H S _Y I J M N AA B C AL AM U AB L AC D (ukz q fee pos) E (ubz q pos) P Q V AS AE F AT AU R _X AV T AW AX AJ
   ·exact kfM (z:=q) (JQM q ai) (JXI q ab) (JXA q a8) _Z K G A H S _Y I J N AA B C AL AM O AB L AC D (urz q fee neg) E P Q AD AS AE F AT AU R _X AV T AW AJ AG
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have _Z:=Jli q failB
   have K:=Jg3 q gate.short41b
   have AH:=JXJ q fit.volume
   have G:=JsC q fit.area
   have A:=udf q b.p15
   have H:=udr q b.p10
   have S:=ud8 q r.r0
   have I:=ueo q b.p11
   have J:=ueR q b.p17
   have M:=up9 q cut
   have N:=ueE q r.r6
   have AK:=unh q r.bn
   have AA:=uft q a9
   have B:=uej q band.cc
   have C:=udW q r.dn
   have U:=ujr q a7
   have O:=uf5 q r.tn
   have AN:=ulq q jt
   have L:=udy q r.un
   have AO:=uiE q gn
   have AC:=ug3 q jn
   have D:=ueb q band.cap
   have AQ:=uge q lm
   have E:=udX q b.p9
   have P:=udY q b.p16
   have Q:=ud3 q b.p8
   have AD:=ueC q b.p14
   have V:=ug5 q rfl
   have F:=udt q b.n3
   have R:=kv7 q prices
   have _X:=kvi q prices
   have T:=kvq q prices
   have AG:=JR8 q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kfF (z:=q) _Z K AH A H S I J M N (ugM q bad) AK AA B C U O AN L AO AC D AQ (ukz q fee pos) E (ubz q pos) P Q V F R _X T AG
   ·exact kfG (z:=q) _Z K G A H S I J M N (ugM q bad) AK AA B C U O AN L AO AC D AQ (urz q fee neg) E P Q AD V F R _X T AG
theorem kQX {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine2048:=band.fine2048 (by decide)
 have AJ:=JQP q gate.crossPlus73
 have AG:=JrI q gate.crossFour73
 have Q:=JsA q gate.crossEven73
 have _X:=Jg3 q gate.short41b
 have AC:=Jst q gate.wr72
 have F:=JQE q fine2048
 have M:=udf q b.p15
 have N:=udr q b.p10
 have AM:=ug9 q b.p12
 have H:=ueo q b.p11
 have P:=ueR q b.p17
 have U:=uiy q b.r0
 have AB:=uiz q b.r3
 have A:=um5 q cut
 have I:=unN q mn
 have B:=yAw q tFee
 have AH:=uej q band.cc
 have C:=udW q (le_refl 0)
 have D:=ui6 q ht
 have E:=udy q (le_refl 0)
 have G:=udX q b.p9
 have V:=udY q b.p16
 have AO:=uiN q b.p16
 have O:=ud3 q b.p8
 have AP:=ujf q b.p13
 have AD:=uhS q b.p13
 have _Y:=ueI q band.xx
 have K:=ueC q b.p14
 have _Z:=ug5 q rfl
 have AE:=uqA q b.hz
 have L:=udh q b.n0
 have R:=ueh q b.n1
 have S:=udt q b.n3
 have AI:=Jos q gate.extra359
 have AF:=JjU q gate.extra376
 have AQ:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AA:=kv9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have J:=kva q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=ksW q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have T:=ksX q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AK:=JQD q geo.tr.1
 have AL:=JXD q band
 have AN:=y1p q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXa (z:=q) AJ _X F M N H A I (ugA q bad) B C D E G (ubz q pos) O _Y K _Z AA J W
  ·exact YXb (z:=q) AJ _X F M N H P A I (ugA q bad) B C D E G O _Y K _Z AA J W
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXk (z:=q) F M N H A I (ugS q bad) B C D E G (ubz q pos) O _Y K _Z AE S AF AA W
  ·exact YXl (z:=q) F M N H P A (ugS q bad) B AH C D E G O _Y K _Z AE S AF AA W
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXi (z:=q) AC F M N H A I (uf9 q a9) B C D E G (ubz q pos) O K L R J
  ·exact YXj (z:=q) AC F M N H P A I (uf9 q a9) B C D E G O K L R J
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXe (z:=q) Q F (JoS q bad) M N H A I B C D E G (ubz q pos) O K L S J T
  ·exact YXf (z:=q) Q F (JoS q bad) M N H P U A I B C D E G V K L S J T
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXo (z:=q) AG Q F M N H A I B (ugL q bad) C D E G (ubz q pos) O K L R J
  ·exact YXp (z:=q) AG Q F M N H P A I B (ugL q bad) C D E G O K L R J
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXg (z:=q) Q F M N H A I B (ugK q a8) C D E G (ubz q pos) O K L S J T
  ·exact YXh (z:=q) Q F M N H P U A I B (ugK q a8) C D E G V K L S J T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXu (z:=q) Q F M N H A I B (ugJ q bad) C D E G (ubz q pos) O K L S J T
  ·exact YXv (z:=q) Q F M N H P U A I B (ugJ q bad) C D E G V K L S J T
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXm (z:=q) _X F AM P A I B (ugC q a7) C D E G (ubz q pos) AO O AP _Y K _Z AE L AI J W AK
  ·exact YXn (z:=q) _X F M N H P A B (ugC q a7) AH C D E G O _Y K _Z L AI AF J W AL AN
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXq (z:=q) Q F H P U A I B (ugE q bad) C D E G (ubz q pos) V L R AA J T
  ·exact YXr (z:=q) Q F H U AB A I B (ugE q bad) C D E G V AD L R S AA J T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0I (z:=q) _X F H P U A I B (ugB q bad) C D E G (ubz q pos) V L R S J
  ·exact k0J (z:=q) _X F H P U AB A I B (ugB q bad) C D E G V AD L R S J
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXs (z:=q) AC F M N H A I B (uhR q ab) C D E G (ubz q pos) O K L R J
  ·exact YXt (z:=q) F M N H P A I B (uhR q ab) C D E G O K L R AQ J
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXc (z:=q) Q F H P A I B (ugj q ai) C D E G (ubz q pos) O K L R J T
  ·exact YXd (z:=q) Q F H U AB A I B (ugj q ai) C D E G V AD K L R S J T
theorem kQY {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine2048:=band.fine2048 (by decide)
 have a7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AA:=JrN q gate.crossFour68
 have N:=Jg3 q gate.short41b
 have D:=JQE q fine2048
 have A:=udf q b.p15
 have V:=ue8 q r.r3
 have I:=udr q b.p10
 have T:=ud8 q r.r0
 have AB:=uen q r.r4
 have R:=ueo q b.p11
 have U:=ueR q b.p17
 have W:=ueE q r.r6
 have B:=um5 q cut
 have H:=unN q mn
 have C:=yAw q tFee
 have O:=udW q r.dn
 have AC:=ujr q a7
 have _X:=uf5 q r.tn
 have AI:=ugu q r.ht
 have M:=udy q r.un
 have AJ:=ufd q r.ha
 have AL:=ufe q r.sn
 have E:=udX q b.p9
 have _Z:=udY q b.p16
 have K:=ud3 q b.p8
 have L:=ueC q b.p14
 have AD:=ug5 q rfl
 have P:=udh q b.n0
 have S:=ueh q b.n1
 have F:=udt q b.n3
 have AT:=Jos q gate.extra359
 have G:=kv9 q prices
 have J:=kva q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfR (z:=q) AA D A V AB B H C (ugD q bad) AI M AJ AL E (ubz q pos) L P S F G J
  ·exact kfS (z:=q) D A V T AB W B H C (ugD q bad) AI M AJ AL E _Z L P S F AT G J
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfN (z:=q) N D A I R B H (ugb q bad) C O AC _X E (ubz q pos) K L AD S F G
  ·exact kfO (z:=q) N D A I R U B H (ugb q bad) C O _X M E K L S F G
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have tFee:=tight rfl
  norm_num at tFee
  have fine2048:=band.fine2048 (by decide)
  have a7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have N:=Jg3 q gate.short41b
  have D:=JQE q fine2048
  have A:=udf q b.p15
  have I:=udr q b.p10
  have AP:=ug9 q b.p12
  have R:=ueo q b.p11
  have U:=ueR q b.p17
  have B:=um5 q cut
  have H:=unN q mn
  have C:=yAw q tFee
  have O:=udW q r.dn
  have AC:=ujr q a7
  have _X:=uf5 q r.tn
  have M:=udy q r.un
  have E:=udX q b.p9
  have AR:=uiN q b.p16
  have K:=ud3 q b.p8
  have AS:=ujf q b.p13
  have L:=ueC q b.p14
  have AD:=ug5 q rfl
  have S:=ueh q b.n1
  have F:=udt q b.n3
  have G:=kv9 q prices
  have Q:=kvr q prices
  have J:=kva q prices
  have AO:=JQD q geo.tr.1
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kfT (z:=q) N D A I AP R U B H C O AC _X M E (ubz q pos) AR K AS L AD S F G Q J AO (Joo q ⟨ht,bad⟩)
  ·exact kfU (z:=q) N D A I R U B H C O AC _X M E K L AD S F G Q J (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine2048:=band.fine2048 (by decide)
   have AE:=Jli q failB
   have D:=JQE q fine2048
   have A:=udf q b.p15
   have V:=ue8 q r.r3
   have I:=udr q b.p10
   have T:=ud8 q r.r0
   have AB:=uen q r.r4
   have W:=ueE q r.r6
   have B:=um5 q cut
   have H:=unN q mn
   have C:=yAw q tFee
   have AF:=uft q a8
   have AG:=uiY q bound
   have AH:=uid q gm
   have _Y:=ug3 q jn
   have AK:=umJ q ln
   have E:=udX q b.p9
   have _Z:=udY q b.p16
   have K:=ud3 q b.p8
   have L:=ueC q b.p14
   have P:=udh q b.n0
   have F:=udt q b.n3
   have G:=kv9 q prices
   have Q:=kvr q prices
   have J:=kva q prices
   by_contra! bad
   obtain ⟨a9,bad1,bad2,ai,bad4,bad5,ab,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kfV (z:=q) (JQJ q ai) (Jss q ab) AE D A V I AB B H C AF AG AH _Y AK E (ubz q pos) L P F G Q J
   ·exact kfW (z:=q) (JQJ q ai) (Jss q ab) AE D A V I T W B H C AF AG AH _Y AK E _Z K L P F G Q J
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine2048:=band.fine2048 (by decide)
   have AA:=JrN q gate.crossFour68
   have N:=Jg3 q gate.short41b
   have D:=JQE q fine2048
   have A:=udf q b.p15
   have I:=udr q b.p10
   have T:=ud8 q r.r0
   have R:=ueo q b.p11
   have U:=ueR q b.p17
   have W:=ueE q r.r6
   have B:=um5 q cut
   have H:=unN q mn
   have C:=yAw q tFee
   have AQ:=uej q band.cc
   have O:=udW q r.dn
   have M:=udy q r.un
   have _Y:=ug3 q jn
   have E:=udX q b.p9
   have _Z:=udY q b.p16
   have K:=ud3 q b.p8
   have AM:=ueI q band.xx
   have P:=udh q b.n0
   have F:=udt q b.n3
   have G:=kv9 q prices
   have Q:=kvr q prices
   have J:=kva q prices
   have AN:=kw5 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kfP (z:=q) AA N D A I T R B H C (ugM q bad) O M _Y E (ubz q pos) K AM P F G Q J AN
   ·exact kfQ (z:=q) AA N D A I T U W B C (ugM q bad) AQ O M _Y E _Z K AM P F G Q J AN
theorem kQI {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine256:=band.fine256 (by decide)
 have BE:=JQP q gate.crossPlus73
 have AV:=JrN q gate.crossFour68
 have AJ:=JsA q gate.crossEven73
 have AK:=Jg3 q gate.short41b
 have AS:=Jst q gate.wr72
 have H:=JQI q fine256
 have M:=udf q b.p15
 have L:=udr q b.p10
 have AO:=ug9 q b.p12
 have A:=ueo q b.p11
 have J:=ueR q b.p17
 have U:=uiy q b.r0
 have AR:=uiz q b.r3
 have B:=um2 q cut
 have P:=upi q mn
 have G:=yAs q tFee
 have R:=uej q band.cc
 have C:=udW q (le_refl 0)
 have D:=ui6 q ht
 have E:=udy q (le_refl 0)
 have N:=ueb q band.cap
 have F:=udX q b.p9
 have _Y:=udY q b.p16
 have AL:=uiN q b.p16
 have O:=ud3 q b.p8
 have AT:=ujf q b.p13
 have AU:=uhS q b.p13
 have S:=ueI q band.xx
 have AE:=ueC q b.p14
 have K:=ug5 q rfl
 have BG:=uqA q b.hz
 have I:=udh q b.n0
 have BB:=ueh q b.n1
 have AA:=udt q b.n3
 have V:=Jos q gate.extra359
 have BC:=JjU q gate.extra376
 have AB:=JrL q gate.extra400
 have AC:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AF:=kvj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kvk q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BD:=kvl q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=kvt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _X:=kvu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AD:=ksY q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AG:=ksZ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have _Z:=kt0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have Q:=kt1 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AH:=kt2 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AI:=kt3 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AW:=ksd q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AX:=ksi q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have BF:=JQD q geo.tr.1
 have AY:=JR6 q band
 have AZ:=JQO q band
 have AM:=JrF q geo.tr.1
 have AN:=Jsv q geo.tr.2
 have AP:=yzZ q band
 have BA:=yA0 q band
 have AQ:=yA1 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXw (z:=q) AS H M L A J B P G (ugA q bad) R C D E N F (ubz q pos) AL O AE K V AC AF T AD AG _Z BA AY AM AN
  ·exact YXx (z:=q) AS H M L A J B G (ugA q bad) R C D E F O AE K V AC AF T AD AG _Z BA AY
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXG (z:=q) AK M L A J B G (ugS q bad) C D E N F (ubz q pos) O K AA BC W AD _Z
  ·exact YXH (z:=q) AK M L A J B G (ugS q bad) R C D E N F O K AA BC W AD _Z
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXE (z:=q) H AO A J U B P G (uf9 q a9) C D E F (ubz q pos) AL O AT S K I V AC T Q AH AI AQ BF
  ·exact YXF (z:=q) H M L A J B G (uf9 q a9) R C D E F O S AE K I V AC T Q AH AI AP
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXA (z:=q) AJ H (JoS q bad) M L A B P G C D E N F (ubz q pos) O I AA W _X
  ·exact YXB (z:=q) AJ H (JoS q bad) M L A J U B G R C D E N F _Y I AA W _X
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXK (z:=q) H M L A J B G (ugL q bad) C D E N F (ubz q pos) O S K I V AB T Q
  ·exact YXL (z:=q) H M L A J B G (ugL q bad) R C D E N F O S K I V AB T Q
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXC (z:=q) BE H M L A B P G (ugK q a8) C D E N F (ubz q pos) O I AB W _X
  ·exact YXD (z:=q) BE H M L A J U B G (ugK q a8) R C D E N F _Y I AB W _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXQ (z:=q) AJ H M L A B P G (ugJ q bad) C D E N F (ubz q pos) O I AA W _X
  ·exact YXR (z:=q) AJ H M L A J U B G (ugJ q bad) R C D E N F _Y I AA W _X
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXI (z:=q) H M L AO A J B P G (ugC q a7) R C D E F (ubz q pos) AL O AT K BG I V AC T AD AG _Z AQ AZ AM AN
  ·exact YXJ (z:=q) AS H M L A J B G (ugC q a7) R C D E F O AE K I V AC T AD AG _Z AP
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXM (z:=q) A J U B P (ugE q bad) C D E N (ukz q fee pos) F (ubz q pos) _Y S K I AB AF _X _Z Q
  ·exact YXN (z:=q) A U AR B P G (ugE q bad) C D E N F _Y AU S K I AB AF BD _X _Z Q
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0K (z:=q) AV AK H A J U B P (ugB q bad) C D E (ukz q fee pos) F (ubz q pos) _Y S K I AA W Q
  ·exact k0L (z:=q) AV AK H A J U AR B P G (ugB q bad) C D E F _Y AU S K I AA W Q
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXO (z:=q) H L AO A J B P G (ulD q ab) R C D E N F (ubz q pos) AL O AT S K I BB V AC AF T Q AH AI AW AX AQ AZ AM AN
  ·exact YXP (z:=q) H M L A J B G (ulD q ab) R C D E F O S AE K I BB V AC T Q AH AI AW AX AP
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXy (z:=q) H A J U B P G (ugj q ai) C D E N F (ubz q pos) _Y S K I AB T _X Q
  ·exact YXz (z:=q) H A U AR B P G (ugj q ai) C D E N F _Y AU S K I AB BD T _X Q
theorem kQZ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine256:=band.fine256 (by decide)
 have AX:=JrN q gate.crossFour68
 have AT:=Jg3 q gate.short41b
 have R:=JQI q fine256
 have E:=udf q b.p15
 have V:=ue8 q r.r3
 have G:=udr q b.p10
 have P:=ud8 q r.r0
 have AK:=uen q r.r4
 have Q:=ueo q b.p11
 have N:=ueR q b.p17
 have W:=ueE q r.r6
 have A:=um2 q cut
 have _X:=upi q mn
 have B:=yAs q tFee
 have F:=uej q band.cc
 have H:=udW q r.dn
 have _Y:=ugu q r.ht
 have K:=udy q r.un
 have AL:=ufd q r.ha
 have L:=ueb q band.cap
 have AM:=ufe q r.sn
 have C:=udX q b.p9
 have AA:=udY q b.p16
 have I:=ud3 q b.p8
 have J:=udh q b.n0
 have S:=ueh q b.n1
 have D:=udt q b.n3
 have M:=kvj q prices
 have T:=kvk q prices
 have U:=kvl q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kg0 (z:=q) AX AT R E V AK A _X B (ugD q bad) _Y K AL AM C (ubz q pos) J S D M U
  ·exact kg1 (z:=q) AX AT R E V P AK W A B (ugD q bad) F _Y K AL AM C AA J S D M U
 ·by_contra! bad
  exact kfX (z:=q) AT R E G Q N A B (ugb q bad) F H K L C I S D M T
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have tFee:=tight rfl
  norm_num at tFee
  have fine256:=band.fine256 (by decide)
  have ai:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have R:=JQI q fine256
  have E:=udf q b.p15
  have G:=udr q b.p10
  have AS:=ug9 q b.p12
  have Q:=ueo q b.p11
  have N:=ueR q b.p17
  have A:=um2 q cut
  have _X:=upi q mn
  have B:=yAs q tFee
  have F:=uej q band.cc
  have H:=udW q r.dn
  have BC:=ujr q ai
  have BD:=uf5 q r.tn
  have K:=udy q r.un
  have L:=ueb q band.cap
  have C:=udX q b.p9
  have AU:=uiN q b.p16
  have I:=ud3 q b.p8
  have AV:=ujf q b.p13
  have AB:=ueI q band.xx
  have AW:=ueC q b.p14
  have BG:=ug5 q rfl
  have J:=udh q b.n0
  have S:=ueh q b.n1
  have D:=udt q b.n3
  have M:=kvj q prices
  have T:=kvk q prices
  have O:=kvs q prices
  have U:=kvl q prices
  have AE:=kvL q prices
  have AF:=kvM q prices
  have AG:=kvN q prices
  have AH:=kvt q prices
  have AI:=kvu q prices
  have AJ:=kvO q prices
  have BK:=kw9 q prices
  have BL:=kwa q prices
  have AN:=JQO q band
  have AO:=yzD q band
  have AP:=JrF q geo.tr.1
  have AQ:=Jsv q geo.tr.2
  have AR:=yzE q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kg2 (z:=q) R E G AS Q N A _X B F H BC BD K L C (ubz q pos) AU I AV AB BG J S D M T O U AE AF AG AH AI AJ BK BL AO AN AP AQ (Joo q ⟨ht,bad⟩)
  ·exact kg3 (z:=q) R E G Q N A B F H BC BD K L C I AB AW BG S D M T O AE AF AG AH AI AJ BK BL AR (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have AY:=Jli q failB
   have BN:=urv q r.r2
   have E:=udf q b.p15
   have V:=ue8 q r.r3
   have G:=udr q b.p10
   have BO:=uz4 q r.r5
   have AS:=ug9 q b.p12
   have P:=ud8 q r.r0
   have AK:=uen q r.r4
   have N:=ueR q b.p17
   have W:=ueE q r.r6
   have A:=um2 q cut
   have _X:=upi q mn
   have B:=yAs q tFee
   have AZ:=uft q a7
   have F:=uej q band.cc
   have H:=udW q r.dn
   have BA:=uiY q bound
   have BB:=uid q gm
   have AL:=ufd q r.ha
   have _Z:=ug3 q jn
   have L:=ueb q band.cap
   have BE:=umJ q ln
   have BF:=uge q lm
   have AM:=ufe q r.sn
   have C:=udX q b.p9
   have AA:=udY q b.p16
   have AU:=uiN q b.p16
   have I:=ud3 q b.p8
   have AV:=ujf q b.p13
   have AB:=ueI q band.xx
   have AW:=ueC q b.p14
   have J:=udh q b.n0
   have D:=udt q b.n3
   have BI:=JrL q gate.extra400
   have M:=kvj q prices
   have T:=kvk q prices
   have O:=kvs q prices
   have AC:=kvJ q prices
   have AD:=kvK q prices
   have U:=kvl q prices
   have AE:=kvL q prices
   have AF:=kvM q prices
   have AG:=kvN q prices
   have AH:=kvt q prices
   have AI:=kvu q prices
   have AJ:=kvO q prices
   have BM:=kwb q prices
   have AN:=JQO q band
   have AO:=yzD q band
   have AP:=JrF q geo.tr.1
   have AQ:=Jsv q geo.tr.2
   have AR:=yzE q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,ab,bad5,bad6,a9⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kg4 (z:=q) (Jsz q ab) (Jsw q a9) AY BN V G BO AS N A _X B AZ F H BA BB AL _Z L BE BF AM C (ubz q pos) AU I AV AB J D BI M T O AC AD U AE AF AG AH AI AJ BM AO AN AP AQ
   ·exact kg5 (z:=q) (Jsz q ab) (Jsw q a9) AY E V G P AK W A B AZ F H BA BB _Z BE BF C AA I AB AW J D BI M O AC AD AE AF AG AH AI AJ BM AR
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have BJ:=JsC q fit.area
   have E:=udf q b.p15
   have G:=udr q b.p10
   have P:=ud8 q r.r0
   have Q:=ueo q b.p11
   have N:=ueR q b.p17
   have W:=ueE q r.r6
   have A:=um2 q cut
   have B:=yAs q tFee
   have F:=uej q band.cc
   have H:=udW q r.dn
   have _Y:=ugu q r.ht
   have K:=udy q r.un
   have _Z:=ug3 q jn
   have L:=ueb q band.cap
   have C:=udX q b.p9
   have AA:=udY q b.p16
   have I:=ud3 q b.p8
   have J:=udh q b.n0
   have D:=udt q b.n3
   have BH:=JjU q gate.extra376
   have O:=kvs q prices
   have AC:=kvJ q prices
   have AD:=kvK q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kfY (z:=q) BJ E G P Q A B (ugM q bad) F H _Y K _Z L C (ubz q pos) I J D BH O AC AD
   ·exact kfZ (z:=q) BJ E G P N W A B (ugM q bad) F H _Y K _Z L C AA I J D BH O AC AD
theorem kQM {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases geo.degrees.first with e|e
  ·left;unfold ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall.JoU at e;linear_combination 2*e
  ·right;unfold ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall.JoV at e;linear_combination 4*e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have AR:=JQP q gate.crossPlus73
 have BE:=JrN q gate.crossFour68
 have AI:=JsB q gate.cross3
 have AM:=JsA q gate.crossEven73
 have BA:=JXw q gate.short63
 have AE:=Jg3 q gate.short41b
 have AJ:=Jst q gate.wr72
 have O:=udf q b.p15
 have K:=udr q b.p10
 have AG:=ug9 q b.p12
 have D:=ueo q b.p11
 have AS:=uwd q b.r2
 have E:=ueR q b.p17
 have Q:=uiy q b.r0
 have T:=umC q cut
 have AA:=uon q mn
 have AY:=uoP q b.r1
 have AZ:=uiz q b.r3
 have W:=upJ q cutX
 have G:=yAn q tFee
 have L:=uej q band.cc
 have A:=udW q (le_refl 0)
 have AB:=uf5 q (le_refl 0)
 have H:=ui6 q ht
 have B:=udy q (le_refl 0)
 have I:=ueb q band.cap
 have F:=udX q b.p9
 have P:=udY q b.p16
 have AT:=uiN q b.p16
 have AC:=ud3 q b.p8
 have AO:=ujf q b.p13
 have BB:=uhS q b.p13
 have M:=ueI q band.xx
 have AD:=ueC q b.p14
 have _X:=ug5 q rfl
 have AU:=uqA q b.hz
 have C:=udh q b.n0
 have R:=ueh q b.n1
 have S:=udt q b.n3
 have AK:=Jos q gate.extra359
 have AP:=JjU q gate.extra376
 have AQ:=JrL q gate.extra400
 have BC:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have BD:=kvm q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have N:=kvc q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have J:=kvd q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=kvv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=kvQ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Z:=kvz q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=ksj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have V:=ksk q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AV:=ksl q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AW:=ksm q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AL:=JQD q geo.tr.1
 have BF:=JQL q fst
 have BG:=JrF q geo.tr.1
 have AX:=JsF q geo.tr.2
 have AH:=JZO q band
 have AN:=JZP q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXS (z:=q) AR AE AJ O K AG D AS E Q T AA AY W G (ugA q bad) L A H B I (ukz q fee pos) F (ubz q pos) P AT M _X C R S N J U _Y AF V AH BG AX
  ·exact YXT (z:=q) AR AE AJ O K D E G (ugA q bad) L A H B I F AC M AD _X C R S N J U _Y AF V AH
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YY2 (z:=q) AE O K D E T G (ugS q bad) L A AB H B I (ukz q fee pos) F (ubz q pos) AC M _X AU C S AP BD N J U V AH
  ·exact YY3 (z:=q) AE O K AG D E Q G (ugS q bad) L A AB H B I F P AC AO M AD _X AU C S AP BD N J U V AH AL
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YY0 (z:=q) AR BA AJ O K AG D AS E Q T AA AY W G (uf9 q a9) L A AB H B I (ukz q fee pos) F (ubz q pos) P AT M C R N J U _Y AN AL AX
  ·exact YY1 (z:=q) AR BA AJ O K AG D E Q T AA W G (uf9 q a9) L A AB H B I F P AO M AD C R N J U _Y AN AL
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXW (z:=q) AI (JoS q bad) O K D E Q G L A H B I (ukz q fee pos) F P C S N U _Z
  ·exact YXX (z:=q) AI (JoS q bad) O K D E Q G L A H B I F P M AD C S N J _Z
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YY6 (z:=q) AG D E T AA G (ugL q bad) A H B I F (ubz q pos) AT AC AO C R AK AQ N _Y AL
  ·exact YY7 (z:=q) O K D E G (ugL q bad) L A AB H B I F AC M AD _X C R AK AQ N J U _Y V AH
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXY (z:=q) AI AM O K D E Q G (ugK q a8) L A H B I (ukz q fee pos) F P M _X C N _Z V
  ·exact YXZ (z:=q) AI AM O K D E Q G (ugK q a8) L A H B I F P M AD C J _Z AF
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYc (z:=q) AI O K D E Q G (ugJ q bad) L A H B I (ukz q fee pos) F P C S N U _Z
  ·exact YYd (z:=q) AI O K D E Q G (ugJ q bad) L A H B I F P M AD C S N J _Z
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YY4 (z:=q) AE O K D E T AA W G (ugC q a7) L A AB H B I (ukz q fee pos) F (ubz q pos) AC M _X C S AK AP N J U _Y AF V AH
  ·exact YY5 (z:=q) AE O K AG D E Q G (ugC q a7) L A AB H B I F P AC AO M AD _X C S AK AP N J U _Y AF V AH AL
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YY8 (z:=q) AM D E Q T AA W (ugE q bad) A H B I (ukz q fee pos) F (ubz q pos) P C R N J _Z
  ·exact YY9 (z:=q) AM D Q T AZ W G (ugE q bad) A H B I F P BB M C R S N J _Z
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0M (z:=q) AE D E Q T AA W (ugB q bad) A AB B (ukz q fee pos) F (ubz q pos) P C R S J
  ·exact k0N (z:=q) BE AE D E Q T AZ W G (ugB q bad) A AB B P BB M AU C R S J
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have ai:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYa (z:=q) AJ O K D E T AA W G (ulD q ab) (uhR q ai) L A H B I (ukz q fee pos) F (ubz q pos) AC M _X C R AK BC J U _Y AF V AV AW AN
  ·exact YYb (z:=q) AJ O K D E G (ulD q ab) (uhR q ai) L A H B I F AC M AD _X C R AK BC J U _Y AF V AV AW AN
 ·by_contra! bad
  obtain ⟨aj,ak⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YXU (z:=q) D E Q T AA W G (ugj q aj) A H B I F (ubz q pos) P C R AQ N J _Z
  ·exact YXV (z:=q) K AG AS E T G (umf q ak) (ugj q aj) L A H B F P M C R S AQ J _Z BF
theorem kQJ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have AT:=JrN q gate.crossFour68
 have O:=Jg3 q gate.short41b
 have A:=udf q b.p15
 have S:=ue8 q r.r3
 have G:=udr q b.p10
 have T:=ud8 q r.r0
 have U:=uen q r.r4
 have AC:=ueo q b.p11
 have N:=ueR q b.p17
 have V:=ueE q r.r6
 have AD:=umC q cut
 have AR:=upJ q cutX
 have E:=yAn q tFee
 have H:=uej q band.cc
 have I:=udW q r.dn
 have AS:=uf5 q r.tn
 have W:=ugu q r.ht
 have P:=udy q r.un
 have BD:=ufd q r.ha
 have B:=ueb q band.cap
 have BE:=ufe q r.sn
 have C:=udX q b.p9
 have _X:=udY q b.p16
 have J:=ud3 q b.p8
 have K:=ueI q band.xx
 have _Y:=ueC q b.p14
 have L:=udh q b.n0
 have Q:=ueh q b.n1
 have D:=udt q b.n3
 have AE:=kvm q prices
 have M:=kvc q prices
 have F:=kvd q prices
 have AN:=kvP q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kga (z:=q) AT O A S T U V AD AR (ugD q bad) W P BD B BE (ukz q fee pos) C (ubz q pos) _X L Q D F AN
  ·exact kgb (z:=q) AT O A S T U V AD E (ugD q bad) H W P BD B BE C _X K L Q D F AN
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kg6 (z:=q) O A G AC N E (ugb q bad) H I P B (ukz q fee pos) C J _Y Q D AE M
  ·exact kg7 (z:=q) O A G AC N E (ugb q bad) H I AS P B C J K _Y Q D M F
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have tFee:=tight rfl
  norm_num at tFee
  have am:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have O:=Jg3 q gate.short41b
  have A:=udf q b.p15
  have G:=udr q b.p10
  have AC:=ueo q b.p11
  have N:=ueR q b.p17
  have AD:=umC q cut
  have E:=yAn q tFee
  have AH:=unh q r.bn
  have H:=uej q band.cc
  have I:=udW q r.dn
  have BB:=ujr q am
  have AS:=uf5 q r.tn
  have P:=udy q r.un
  have B:=ueb q band.cap
  have C:=udX q b.p9
  have J:=ud3 q b.p8
  have K:=ueI q band.xx
  have _Y:=ueC q b.p14
  have BF:=ug5 q rfl
  have L:=udh q b.n0
  have Q:=ueh q b.n1
  have D:=udt q b.n3
  have AE:=kvm q prices
  have M:=kvc q prices
  have F:=kvd q prices
  have AM:=kvv q prices
  have _Z:=kvw q prices
  have AA:=kvx q prices
  have AB:=kvy q prices
  have AN:=kvP q prices
  have BI:=kvQ q prices
  have AO:=kvR q prices
  have AP:=kvz q prices
  have R:=JQR q band
  have AW:=wlG q band
  have AQ:=JZS q band
  have AF:=JZT q band
  intro hd ht hu hi
  by_contra a7
  obtain ⟨h1,h2⟩:=not_or.mp a7
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kgc (z:=q) O A G AC N AD E AH H I BB AS P B (ukz q fee pos) C (ubz q pos) J K BF L Q D AE M F AM _Z AA AB AN BI AO AP R AQ (Joo q ⟨ht,bad⟩) AW AF
  ·exact kgd (z:=q) O A G AC N E AH H I BB AS P B C J K _Y BF L Q D AE M F AM _Z AA AB AN BI AO AP R AQ (Joo q ⟨ht,bad⟩) AW AF
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have tFee:=tight rfl
   norm_num at tFee
   have AG:=Jli q failB
   have A:=udf q b.p15
   have S:=ue8 q r.r3
   have G:=udr q b.p10
   have BL:=JZQ q r.r1
   have BQ:=uz4 q r.r5
   have AX:=ug9 q b.p12
   have T:=ud8 q r.r0
   have U:=uen q r.r4
   have N:=ueR q b.p17
   have V:=ueE q r.r6
   have AD:=umC q cut
   have BR:=uon q mn
   have AY:=uk5 q r.r7
   have AR:=upJ q cutX
   have E:=yAn q tFee
   have AI:=uft q a8
   have H:=uej q band.cc
   have I:=udW q r.dn
   have AZ:=uiY q bound
   have BA:=uid q gm
   have W:=ugu q r.ht
   have AJ:=uiE q gn
   have AK:=ug3 q jn
   have B:=ueb q band.cap
   have AL:=uge q lm
   have C:=udX q b.p9
   have _X:=udY q b.p16
   have BS:=uiN q b.p16
   have J:=ud3 q b.p8
   have K:=ueI q band.xx
   have _Y:=ueC q b.p14
   have L:=udh q b.n0
   have Q:=ueh q b.n1
   have D:=udt q b.n3
   have BG:=Jos q gate.extra359
   have M:=kvc q prices
   have F:=kvd q prices
   have _Z:=kvw q prices
   have AA:=kvx q prices
   have AB:=kvy q prices
   have AO:=kvR q prices
   have AP:=kvz q prices
   have BJ:=JQD q geo.tr.1
   have R:=JQR q band
   have AV:=JY5 q band
   have AQ:=JZS q band
   have AF:=JZT q band
   have BK:=JrF q geo.tr.1
   have BM:=yGe q band
   have BN:=JsF q geo.tr.2
   have BO:=yzF q band
   have BP:=yzG q band
   by_contra! bad
   obtain ⟨a7,ak,a9,aj,bad4,al,ab,ai⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kge (z:=q) (JQM q al) (JY4 q ak) (JQJ q aj) (JXI q a9) (JXA q a7) (Jss q ab) (Jsw q ai) AG A S G BL BQ AX T U N V AD BR AY AR E AI I AZ BA W AJ AK B AL (ukz q fee pos) C (ubz q pos) _X BS J K L Q D BG M F _Z AA AB AO AP AV R AQ AF BM BK BN
   ·exact kj2 (z:=q) (JQM q al) (JY4 q ak) (JQJ q aj) (JXI q a9) (JXA q a7) (Jss q ab) (Jsw q ai) AG A S G AX T U V AD AY AR E AI H I AZ BA W AJ AK B AL C _X J K _Y L D BG M F _Z AA AB AO AP AV R BO AF BP BJ
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have tFee:=tight rfl
   norm_num at tFee
   have AU:=JrI q gate.crossFour73
   have AG:=Jli q failB
   have O:=Jg3 q gate.short41b
   have A:=udf q b.p15
   have S:=ue8 q r.r3
   have G:=udr q b.p10
   have T:=ud8 q r.r0
   have U:=uen q r.r4
   have AC:=ueo q b.p11
   have N:=ueR q b.p17
   have V:=ueE q r.r6
   have E:=yAn q tFee
   have AH:=unh q r.bn
   have AI:=uft q a8
   have H:=uej q band.cc
   have I:=udW q r.dn
   have BC:=ulq q jt
   have W:=ugu q r.ht
   have P:=udy q r.un
   have AJ:=uiE q gn
   have AK:=ug3 q jn
   have B:=ueb q band.cap
   have AL:=uge q lm
   have C:=udX q b.p9
   have _X:=udY q b.p16
   have J:=ud3 q b.p8
   have K:=ueI q band.xx
   have _Y:=ueC q b.p14
   have L:=udh q b.n0
   have D:=udt q b.n3
   have BH:=JjU q gate.extra376
   have AE:=kvm q prices
   have M:=kvc q prices
   have F:=kvd q prices
   have AM:=kvv q prices
   have _Z:=kvw q prices
   have AA:=kvx q prices
   have AB:=kvy q prices
   have R:=JQR q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kg8 (z:=q) AU AG O A S G T U AC N V E (ugM q bad) AH AI H I BC W P AJ AK B AL (ukz q fee pos) C (ubz q pos) _X J K L D BH AE M F AM _Z AA AB R
   ·exact kg9 (z:=q) AU AG O A S G T U N V E (ugM q bad) AH AI H I BC W P AJ AK B AL C _X J K _Y L D BH AE M F AM _Z AA AB R
end ProximityPrize.SubmissionBinaryLower.ucl
end
