import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x2
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceLift85x0
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85x13
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kRp {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have AH:=JrN q gate.crossFour68
 have AE:=JsB q gate.cross3
 have V:=JsA q gate.crossEven73
 have AK:=Jg3 q gate.short41b
 have AL:=Jst q gate.wr72
 have AN:=Jsq q fine512
 have J:=udf q b.p15
 have K:=udr q b.p10
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have AA:=uiy q b.r0
 have AF:=uiz q b.r3
 have C:=um4 q cut
 have R:=unM q mn
 have AM:=u1h q b.cor
 have P:=uej q band.cc
 have D:=udW q (le_refl 0)
 have E:=ui6 q ht
 have F:=udy q (le_refl 0)
 have G:=um6 q fee
 have H:=udX q b.p9
 have AB:=udY q b.p16
 have M:=ud3 q b.p8
 have AG:=uhS q b.p13
 have N:=ueC q b.p14
 have W:=ug5 q rfl
 have AO:=uqA q b.hz
 have L:=udh q b.n0
 have S:=ueh q b.n1
 have T:=udt q b.n3
 have _X:=khv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have I:=kht q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have Q:=khu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=Jos q gate.extra359
 have O:=khQ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AP:=JjU q gate.extra376
 have AQ:=JrL q gate.extra400
 have AC:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AD:=kBA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have U:=kBB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AR:=kBC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AI:=kME q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have _Z:=yAi q band
 have AJ:=J_8 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact k8Y (z:=q) J K A B C (ugA q bad) P D E F G H M N W _X I Q _Y O AC AD _Z
 constructor
 ·by_contra! bad
  exact k93 (z:=q) J K A B C R (ugS q bad) D E F G H M N AO T _X I Q AP
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact k92 (z:=q) AL J K A B C (uf9 q a9) P D E F G H M N W L _X I Q _Y O AD _Z
 ·by_contra! bad
  exact k90 (z:=q) AE V (JoS q bad) J K A B C P D E F G H M L T I O U
 ·exact paidArea
 ·by_contra! bad
  exact k95 (z:=q) AN J K A B C R (ugL q bad) D E F G H M N L I _Y O AQ
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact k91 (z:=q) V J K A B C (ugK q a8) P D E F G H M N L S I Q U
 ·by_contra! bad
  exact YUc (z:=q) AE J K A B C (ugJ q bad) D E F G H M N L T _X I O U
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact k94 (z:=q) J K A B C (ugC q a7) P D E F G H M N L I Q O AC AJ
 ·by_contra! bad
  exact k96 (z:=q) V A B AA AF C R AM (ugE q bad) D E F G H AB AG L S I Q U
 ·by_contra! bad
  exact k0q (z:=q) AH AK J K A B AA C R (ugB q bad) D E F G H AB W L S T I AI
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact k97 (z:=q) J K A B C (ulD q ab) P D E F G H M N W L S _Y O AC AD AR _Z
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  exact k8Z (z:=q) V A B AA AF C R (ugj q ai) D E F G H AB AG L S T I O U
theorem kRq {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have BC:=JXH q gate.cross15
 have AN:=Jg3 q gate.short41b
 have AV:=Jsq q fine512
 have AM:=JsC q fit.area
 have A:=udf q b.p15
 have _Y:=ue8 q r.r3
 have G:=udr q b.p10
 have M:=ud8 q r.r0
 have AA:=uen q r.r4
 have N:=ueo q b.p11
 have O:=ueR q b.p17
 have P:=ueE q r.r6
 have B:=um4 q cut
 have C:=unM q mn
 have H:=udW q r.dn
 have AB:=ugu q r.ht
 have K:=udy q r.un
 have AC:=ufd q r.ha
 have AE:=ufe q r.sn
 have D:=um6 q fee
 have E:=udX q b.p9
 have Q:=udY q b.p16
 have I:=ud3 q b.p8
 have F:=ueC q b.p14
 have J:=udh q b.n0
 have L:=ueh q b.n1
 have S:=udt q b.n3
 have AH:=khv q prices
 have AO:=khZ q prices
 have U:=kht q prices
 have AZ:=ki0 q prices
 have BA:=Jos q gate.extra359
 have AQ:=yAi q band
 constructor
 ·by_contra! bad
  exact kfj (z:=q) AN A _Y M AA P B C (ugD q bad) AB K AC AE D E Q F J L S AO U AZ BA AQ
 ·by_contra! bad
  exact kfh (z:=q) BC AN AV AM A G N O B C (ugb q bad) H K D E I F L AH AO
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have A:=udf q b.p15
  have G:=udr q b.p10
  have _Z:=ug9 q b.p12
  have N:=ueo q b.p11
  have O:=ueR q b.p17
  have P:=ueE q r.r6
  have B:=um4 q cut
  have C:=unM q mn
  have H:=udW q r.dn
  have K:=udy q r.un
  have AX:=ujs q r.ixn
  have D:=um6 q fee
  have E:=udX q b.p9
  have Q:=udY q b.p16
  have AF:=uiN q b.p16
  have I:=ud3 q b.p8
  have AG:=ujf q b.p13
  have R:=ueI q band.xx
  have F:=ueC q b.p14
  have J:=udh q b.n0
  have L:=ueh q b.n1
  have S:=udt q b.n3
  have AH:=khv q prices
  have T:=khw q prices
  have U:=kht q prices
  have V:=khu q prices
  have AI:=khP q prices
  have BB:=khQ q prices
  have AJ:=khR q prices
  have AK:=khS q prices
  have AL:=khx q prices
  have W:=yzw q band
  have _X:=JQD q geo.tr.1
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kfk (z:=q) A G _Z N O P B C H K AX D E Q AF I AG R F J L S AH T U V AI BB AJ AK AL W _X (JXV q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have AR:=Jli q failB
   have A:=udf q b.p15
   have _Y:=ue8 q r.r3
   have G:=udr q b.p10
   have _Z:=ug9 q b.p12
   have M:=ud8 q r.r0
   have AA:=uen q r.r4
   have P:=ueE q r.r6
   have B:=um4 q cut
   have C:=unM q mn
   have AS:=uft q a7
   have H:=udW q r.dn
   have AT:=uiY q bound
   have AU:=uid q gm
   have AW:=uiE q gn
   have AC:=ufd q r.ha
   have AD:=ug3 q jn
   have AY:=uge q lm
   have AE:=ufe q r.sn
   have D:=um6 q fee
   have E:=udX q b.p9
   have Q:=udY q b.p16
   have AF:=uiN q b.p16
   have I:=ud3 q b.p8
   have AG:=ujf q b.p13
   have R:=ueI q band.xx
   have F:=ueC q b.p14
   have J:=udh q b.n0
   have L:=ueh q b.n1
   have S:=udt q b.n3
   have T:=khw q prices
   have V:=khu q prices
   have AJ:=khR q prices
   have AK:=khS q prices
   have AL:=khx q prices
   have W:=yzw q band
   have _X:=JQD q geo.tr.1
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,ai,bad5,a9,ab⟩:=bad
   exact kfl (z:=q) (Jsz q ai) (Jss q a9) (Jsw q ab) AR A _Y G _Z M AA P B C AS H AT AU AW AC AD AY AE D E Q AF I AG R F J L S T V AJ AK AL W _X
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have AP:=JrN q gate.crossFour68
   have AM:=JsC q fit.area
   have A:=udf q b.p15
   have G:=udr q b.p10
   have M:=ud8 q r.r0
   have N:=ueo q b.p11
   have O:=ueR q b.p17
   have B:=um4 q cut
   have C:=unM q mn
   have H:=udW q r.dn
   have AB:=ugu q r.ht
   have K:=udy q r.un
   have AD:=ug3 q jn
   have D:=um6 q fee
   have E:=udX q b.p9
   have I:=ud3 q b.p8
   have R:=ueI q band.xx
   have F:=ueC q b.p14
   have J:=udh q b.n0
   have T:=khw q prices
   have U:=kht q prices
   have V:=khu q prices
   have AI:=khP q prices
   by_contra! bad
   exact kfi (z:=q) AP AM A G M N O B C (ugM q bad) H AB K AD D E I R F J T U V AI
theorem kRe {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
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
 have ab:=band.fine (by decide)
 have AM:=JsB q gate.cross3
 have Q:=JsA q gate.crossEven73
 have AX:=JXw q gate.short63
 have AG:=Jg3 q gate.short41b
 have AD:=Jst q gate.wr72
 have I:=JQH q ab
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AN:=ug9 q b.p12
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have _Z:=uiy q b.r0
 have AW:=uoP q b.r1
 have AF:=uiz q b.r3
 have C:=umS q cut
 have AA:=uoQ q mn
 have M:=uej q band.cc
 have D:=udW q (le_refl 0)
 have R:=uf5 q (le_refl 0)
 have P:=ui6 q ht
 have E:=udy q (le_refl 0)
 have U:=ueb q band.cap
 have F:=um6 q fee
 have G:=udX q b.p9
 have AB:=udY q b.p16
 have AY:=uiN q b.p16
 have N:=ud3 q b.p8
 have AZ:=ujf q b.p13
 have AH:=uhS q b.p13
 have BA:=ueI q band.xx
 have V:=ueC q b.p14
 have H:=udh q b.n0
 have O:=ueh q b.n1
 have S:=udt q b.n3
 have W:=khe q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have J:=kh0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _X:=khb q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=khy q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AI:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have _Y:=kBD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BB:=u2E q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BC:=kBE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have BD:=kBF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AJ:=JXF q geo.tr.2
 have AK:=JXG q env
 have AL:=wlX q band
 have AE:=JXM q band
 have AO:=yzV q band
 have AC:=JZW q band
 have AP:=yHc q band
 have AQ:=yHd q band
 have AR:=yHe q geo.tr.1
 have AS:=yHf q band
 have AT:=yHg q band
 have AU:=yHh q band
 have AV:=y1n q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YUd (z:=q) AX AD I K L A B C (ugA q bad) M D R E F G N V H O W J _X T AO AC
 constructor
 ·by_contra! bad
  exact YUi (z:=q) AG I K L A B C (ugS q bad) M D R E U F G N H S J
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YUh (z:=q) AD I K L AN A B _Z AW C AA (uf9 q a9) M D R E F G AB AY N AZ V H O W J _X T AP AQ AC AE AR AJ
 ·by_contra! bad
  exact YUf (z:=q) Q I (JoS q bad) K L A B C M D P E U F G N H S J _Y
 ·exact paidArea
 ·by_contra! bad
  exact YUk (z:=q) AM Q I K L A B C (ugL q bad) M D R P E F G N V H O W J _X T AU
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YUg (z:=q) Q I K L A B C (ugK q a8) M D P E U F G N H O J _Y
 ·by_contra! bad
  exact YUn (z:=q) Q I K L A B C (ugJ q bad) M D P E U F G N H S J _Y
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YUj (z:=q) AD I K L A B C (ugC q a7) M D R P E F G N V H O W J _X T AI BB AS AT AK AC
 ·by_contra! bad
  exact YUl (z:=q) Q I A B _Z AF C AA (ugE q bad) D P E F G AB AH H O S J _Y
 ·by_contra! bad
  exact k0r (z:=q) AG I K L A B _Z C AA (ugB q bad) D E F G AB H O S J T
 ·by_contra! bad
  have ai:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YUm (z:=q) K L A B C (ulD q ai) M D R P E U F G N BA V H O W _X T AI BC BD AV AE AL
 ·by_contra! bad
  obtain ⟨aj,badR⟩:=bad
  exact YUe (z:=q) Q I A B _Z AF C AA (ugj q aj) D P E F G AB AH H O S J _Y
theorem kRr {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a7:=band.fine (by decide)
 have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AO:=JrI q gate.crossFour73
 have AF:=Jg3 q gate.short41b
 have C:=JQH q a7
 have A:=udf q b.p15
 have N:=ue8 q r.r3
 have O:=udr q b.p10
 have P:=ud8 q r.r0
 have Q:=uen q r.r4
 have AD:=ueo q b.p11
 have R:=ueR q b.p17
 have H:=ueE q r.r6
 have B:=umS q cut
 have D:=uej q band.cc
 have E:=udW q r.dn
 have BC:=ujr q ab
 have BF:=ugu q r.ht
 have S:=udy q r.un
 have T:=ufd q r.ha
 have U:=ueb q band.cap
 have V:=ufe q r.sn
 have F:=um6 q fee
 have G:=udX q b.p9
 have I:=udY q b.p16
 have W:=ud3 q b.p8
 have _X:=ueC q b.p14
 have BJ:=ug5 q rfl
 have J:=udh q b.n0
 have L:=ueh q b.n1
 have AA:=udt q b.n3
 have AB:=khe q prices
 have K:=kh0 q prices
 have _Z:=khb q prices
 have AP:=yIW q band
 have AQ:=wlS q band
 have M:=wlR q band
 constructor
 ·by_contra! bad
  exact kfo (z:=q) AO C A N P Q H B (ugD q bad) D E BF S T V F G I _X J L AA AB K _Z AP AQ M
 ·by_contra! bad
  exact kfm (z:=q) AF C A O AD R B (ugb q bad) D E BC U F G W BJ L AA AB
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have a7:=band.fine (by decide)
  have C:=JQH q a7
  have A:=udf q b.p15
  have O:=udr q b.p10
  have AC:=ug9 q b.p12
  have AD:=ueo q b.p11
  have R:=ueR q b.p17
  have H:=ueE q r.r6
  have B:=umS q cut
  have AG:=unh q r.bn
  have D:=uej q band.cc
  have E:=udW q r.dn
  have BD:=uf5 q r.tn
  have S:=udy q r.un
  have BH:=ujs q r.ixn
  have U:=ueb q band.cap
  have F:=um6 q fee
  have G:=udX q b.p9
  have I:=udY q b.p16
  have AJ:=uiN q b.p16
  have W:=ud3 q b.p8
  have AK:=ujf q b.p13
  have AL:=ueI q band.xx
  have _X:=ueC q b.p14
  have J:=udh q b.n0
  have L:=ueh q b.n1
  have AB:=khe q prices
  have K:=kh0 q prices
  have _Y:=khf q prices
  have _Z:=khb q prices
  have BK:=khy q prices
  have AM:=khz q prices
  have AN:=khA q prices
  have M:=wlR q band
  have AR:=yJ4 q band
  have AS:=yIX q band
  have AT:=wlB q geo.tr.1
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kfp (z:=q) C A O AC AD R H B AG D E BD S BH U F G I AJ W AK AL _X J L AB K _Y _Z BK AM AN AR AS M AT (JXV q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:=band.fine (by decide)
   have AE:=Jli q failB
   have C:=JQH q a7
   have A:=udf q b.p15
   have N:=ue8 q r.r3
   have O:=udr q b.p10
   have AC:=ug9 q b.p12
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have R:=ueR q b.p17
   have H:=ueE q r.r6
   have AY:=uk5 q r.r7
   have B:=umS q cut
   have AZ:=uoQ q mn
   have AH:=uft q a8
   have D:=uej q band.cc
   have E:=udW q r.dn
   have BA:=uiY q bound
   have BB:=uid q gm
   have T:=ufd q r.ha
   have BI:=ug3 q jn
   have AI:=uge q lm
   have V:=ufe q r.sn
   have F:=um6 q fee
   have G:=udX q b.p9
   have I:=udY q b.p16
   have AJ:=uiN q b.p16
   have W:=ud3 q b.p8
   have AK:=ujf q b.p13
   have AL:=ueI q band.xx
   have _X:=ueC q b.p14
   have J:=udh q b.n0
   have L:=ueh q b.n1
   have AA:=udt q b.n3
   have K:=kh0 q prices
   have _Y:=khf q prices
   have _Z:=khb q prices
   have AM:=khz q prices
   have AN:=khA q prices
   have M:=wlR q band
   have AU:=yJ5 q band
   have AV:=yIY q band
   have AW:=yAy q geo.tr.1
   have AX:=yzx q geo.tr.2
   by_contra! bad
   obtain ⟨a9,bad1,bad2,bad3,ai,bad5,bad6,bad7⟩:=bad
   exact kfq (z:=q) (Jsz q ai) AE C A N O AC P Q R H AY B AZ AH D E BA BB T BI AI V F G I AJ W AK AL _X J L AA K _Y _Z AM AN AU AV M AW AX
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:=band.fine (by decide)
   have AE:=Jli q failB
   have AF:=Jg3 q gate.short41b
   have C:=JQH q a7
   have A:=udf q b.p15
   have N:=ue8 q r.r3
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have H:=ueE q r.r6
   have B:=umS q cut
   have AG:=unh q r.bn
   have AH:=uft q a8
   have D:=uej q band.cc
   have E:=udW q r.dn
   have BE:=ulq q jt
   have S:=udy q r.un
   have BG:=uiE q gn
   have T:=ufd q r.ha
   have U:=ueb q band.cap
   have AI:=uge q lm
   have V:=ufe q r.sn
   have F:=um6 q fee
   have G:=udX q b.p9
   have I:=udY q b.p16
   have J:=udh q b.n0
   have K:=kh0 q prices
   have _Y:=khf q prices
   by_contra! bad
   exact kfn (z:=q) AE AF C A N P Q H B (ugM q bad) AG AH D E BE S BG T U AI V F G I J K _Y
theorem kRs {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have AI:=JQP q gate.crossPlus73
 have AJ:=JrI q gate.crossFour73
 have AG:=JsB q gate.cross3
 have T:=JsA q gate.crossEven73
 have AL:=Jg3 q gate.short41b
 have _Z:=Jst q gate.wr72
 have P:=JQE q fine2048
 have J:=udf q b.p15
 have K:=udr q b.p10
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have AB:=uiy q b.r0
 have AC:=uiz q b.r3
 have C:=um5 q cut
 have Q:=unN q mn
 have U:=uej q band.cc
 have D:=udW q (le_refl 0)
 have E:=ui6 q ht
 have F:=udy q (le_refl 0)
 have G:=um6 q fee
 have H:=udX q b.p9
 have AD:=udY q b.p16
 have L:=ud3 q b.p8
 have AE:=uhS q b.p13
 have I:=ueI q band.xx
 have O:=ueC q b.p14
 have V:=ug5 q rfl
 have AM:=uqA q b.hz
 have M:=udh q b.n0
 have R:=ueh q b.n1
 have S:=udt q b.n3
 have AN:=Jos q gate.extra359
 have N:=khh q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AO:=JjU q gate.extra376
 have W:=khD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AP:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have _X:=kBG q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=kBH q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AF:=kBI q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AQ:=kBJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AA:=JXD q band
 have AH:=y1p q band
 have AK:=yzW q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YUo (z:=q) _Z P J K A B C Q (ugA q bad) D E F G H L I O V AN N _X _Y
 constructor
 ·by_contra! bad
  exact YUt (z:=q) P J K A B C (ugS q bad) U D E F G H L I O V AM S N AO _Y AF AQ AA AH
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YUs (z:=q) AI _Z P J K A B C Q (uf9 q a9) D E F G H L I O V N _X _Y
 ·by_contra! bad
  exact YUq (z:=q) AG T (JoS q bad) J K A B C U D E F G H L I M S N W
 ·exact paidArea
 ·by_contra! bad
  exact YUv (z:=q) AJ T P J K A B C Q (ugL q bad) D E F G H L I O M N _X
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YUr (z:=q) T J K A B C (ugK q a8) U D E F G H L I O M R N W
 ·by_contra! bad
  exact YUy (z:=q) AG P J K A B C (ugJ q bad) D E F G H L I O V M S W _Y AF
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YUu (z:=q) AI _Z P J K A B C (ugC q a7) U D E F G H L I O V M R AP _X _Y AF AA AK
 ·by_contra! bad
  exact YUw (z:=q) T A B AB AC C Q (ugE q bad) D E F G H AD AE I M R S N W
 ·by_contra! bad
  exact k0s (z:=q) AL A B AB AC C Q (ugB q bad) D E F G H AD AE I M R S N
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YUx (z:=q) _Z P J K A B C (uhR q ab) U D E F G H L O M R _X AA AH
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  exact YUp (z:=q) T A B AB AC C Q (ugj q ai) D E F G H AD AE I M R S N W
theorem kRt {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have V:=Jg3 q gate.short41b
 have H:=JQE q fine2048
 have A:=udf q b.p15
 have _X:=ue8 q r.r3
 have F:=udr q b.p10
 have L:=ud8 q r.r0
 have _Y:=uen q r.r4
 have M:=ueo q b.p11
 have N:=ueR q b.p17
 have _Z:=ueE q r.r6
 have B:=um5 q cut
 have O:=unN q mn
 have AA:=uej q band.cc
 have G:=udW q r.dn
 have P:=ugu q r.ht
 have J:=udy q r.un
 have AS:=ufd q r.ha
 have AU:=ufe q r.sn
 have C:=um6 q fee
 have D:=udX q b.p9
 have AC:=udY q b.p16
 have I:=ud3 q b.p8
 have E:=ueI q band.xx
 have W:=ueC q b.p14
 have Q:=udh q b.n0
 have K:=ueh q b.n1
 have R:=udt q b.n3
 have AD:=Jos q gate.extra359
 have S:=khg q prices
 have AE:=khh q prices
 have T:=khi q prices
 have U:=khj q prices
 have AZ:=khT q prices
 have AI:=wlC q band
 constructor
 ·by_contra! bad
  exact keU (z:=q) V H A _X L _Y _Z B (ugD q bad) AA P J AS AU C D AC E W Q K AD T U AZ AI
 ·by_contra! bad
  exact keS (z:=q) V A F M N B O (ugb q bad) G J C D I E W K R S AE
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine2048:=band.fine2048 (by decide)
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have V:=Jg3 q gate.short41b
  have H:=JQE q fine2048
  have A:=udf q b.p15
  have F:=udr q b.p10
  have M:=ueo q b.p11
  have N:=ueR q b.p17
  have B:=um5 q cut
  have O:=unN q mn
  have G:=udW q r.dn
  have AR:=ujr q a9
  have J:=udy q r.un
  have C:=um6 q fee
  have D:=udX q b.p9
  have I:=ud3 q b.p8
  have E:=ueI q band.xx
  have W:=ueC q b.p14
  have AX:=ug5 q rfl
  have K:=ueh q b.n1
  have R:=udt q b.n3
  have S:=khg q prices
  have AE:=khh q prices
  have AG:=khC q prices
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact keV (z:=q) V H A F M N B O G AR J C D I E W AX K R S AE AG (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have AM:=Jli q failB
   have AN:=yAk q fit.size
   have H:=JQE q fine2048
   have A:=udf q b.p15
   have _X:=ue8 q r.r3
   have F:=udr q b.p10
   have AL:=ug9 q b.p12
   have L:=ud8 q r.r0
   have _Y:=uen q r.r4
   have _Z:=ueE q r.r6
   have B:=um5 q cut
   have O:=unN q mn
   have AO:=uft q a7
   have G:=udW q r.dn
   have AP:=uiY q bound
   have AQ:=uid q gm
   have P:=ugu q r.ht
   have AB:=ug3 q jn
   have AT:=umJ q ln
   have C:=um6 q fee
   have D:=udX q b.p9
   have AC:=udY q b.p16
   have AV:=uiN q b.p16
   have I:=ud3 q b.p8
   have AW:=ujf q b.p13
   have E:=ueI q band.xx
   have Q:=udh q b.n0
   have K:=ueh q b.n1
   have R:=udt q b.n3
   have AD:=Jos q gate.extra359
   have T:=khi q prices
   have U:=khj q prices
   have AF:=khB q prices
   have AG:=khC q prices
   have BA:=khU q prices
   have BB:=khD q prices
   have AH:=wlB q geo.tr.1
   have AJ:=JXD q band
   have AK:=yAz q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,aj,bad4,bad5,ab,ai⟩:=bad
   exact keW (z:=q) (JQJ q aj) (Jss q ab) (Jsw q ai) AM AN H A _X F AL L _Y _Z B O AO G AP AQ P AB AT C D AC AV I AW E Q K R AD T U AF AG BA BB AJ AK AH
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have H:=JQE q fine2048
   have BC:=JsC q fit.area
   have A:=udf q b.p15
   have F:=udr q b.p10
   have L:=ud8 q r.r0
   have M:=ueo q b.p11
   have N:=ueR q b.p17
   have B:=um5 q cut
   have AA:=uej q band.cc
   have G:=udW q r.dn
   have P:=ugu q r.ht
   have J:=udy q r.un
   have AB:=ug3 q jn
   have C:=um6 q fee
   have D:=udX q b.p9
   have I:=ud3 q b.p8
   have E:=ueI q band.xx
   have Q:=udh q b.n0
   have S:=khg q prices
   have T:=khi q prices
   have U:=khj q prices
   have AF:=khB q prices
   have AY:=JjU q gate.extra376
   by_contra! bad
   exact keT (z:=q) H BC A F L M N B (ugM q bad) AA G P J AB C D I E Q S T U AF AY
theorem kRj {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have AI:=JrI q gate.crossFour73
 have R:=JsA q gate.crossEven73
 have AD:=Jg3 q gate.short41b
 have AE:=Jst q gate.wr72
 have K:=JQI q fine256
 have I:=udf q b.p15
 have J:=udr q b.p10
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have _X:=uiy q b.r0
 have AC:=uiz q b.r3
 have C:=um2 q cut
 have _Y:=upi q mn
 have L:=uej q band.cc
 have D:=udW q (le_refl 0)
 have O:=uf5 q (le_refl 0)
 have P:=ui6 q ht
 have E:=udy q (le_refl 0)
 have W:=ueb q band.cap
 have F:=um6 q fee
 have G:=udX q b.p9
 have _Z:=udY q b.p16
 have M:=ud3 q b.p8
 have AF:=uhS q b.p13
 have T:=ueC q b.p14
 have H:=udh q b.n0
 have Q:=ueh q b.n1
 have S:=udt q b.n3
 have N:=khc q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=khE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AG:=khI q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AH:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have V:=kBK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AJ:=uwy q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AK:=kIt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AA:=JR6 q band
 have AB:=yHi q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YUz (z:=q) AE K I J A B C (ugA q bad) L D O E W F G M H N U
 constructor
 ·by_contra! bad
  exact YUE (z:=q) AD I J A B C (ugS q bad) L D O E F G M T H S U
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YUD (z:=q) K I J A B C (uf9 q a9) L D O P E F G M T H Q N AG AH AB AA
 ·by_contra! bad
  exact YUB (z:=q) R (JoS q bad) I J A B C L D P E F G M T H S U V
 ·exact paidArea
 ·by_contra! bad
  exact YUG (z:=q) AI R K I J A B C (ugL q bad) L D O E W F G M H Q N
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YUC (z:=q) R K I J A B C (ugK q a8) L D P E W F G M H Q N V
 ·by_contra! bad
  exact YUJ (z:=q) R I J A B C (ugJ q bad) L D P E F G M T H S U V
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YUF (z:=q) AE K I J A B C (ugC q a7) L D O E W F G M H N U
 ·by_contra! bad
  exact YUH (z:=q) R K A B _X AC C _Y (ugE q bad) D P E F G _Z AF H Q S N V
 ·by_contra! bad
  exact k0t (z:=q) AD K I J A B _X C _Y (ugB q bad) D O E F G _Z H Q S N
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YUI (z:=q) K I J A B C (ulD q ab) L D O P E F G M T H Q N AG AH AJ AK AB AA
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  exact YUA (z:=q) R K A B _X AC C _Y (ugj q ai) D P E F G _Z AF H Q S N V
theorem kRu {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have AR:=JrI q gate.crossFour73
 have AH:=Jg3 q gate.short41b
 have AA:=JQI q fine256
 have A:=udf q b.p15
 have O:=ue8 q r.r3
 have AD:=udr q b.p10
 have P:=ud8 q r.r0
 have Q:=uen q r.r4
 have AF:=ueo q b.p11
 have R:=ueR q b.p17
 have F:=ueE q r.r6
 have B:=um2 q cut
 have G:=upi q mn
 have J:=uej q band.cc
 have C:=udW q r.dn
 have S:=uf5 q r.tn
 have BD:=ugu q r.ht
 have K:=udy q r.un
 have T:=ufd q r.ha
 have AK:=ueb q band.cap
 have U:=ufe q r.sn
 have D:=um6 q fee
 have E:=udX q b.p9
 have H:=udY q b.p16
 have V:=ud3 q b.p8
 have _X:=ueC q b.p14
 have I:=udh q b.n0
 have L:=ueh q b.n1
 have M:=udt q b.n3
 have N:=khc q prices
 have AT:=yAA q band
 have AC:=JR6 q band
 constructor
 ·by_contra! bad
  exact keZ (z:=q) AR AA A O P Q F B G (ugD q bad) J C BD K T U D E H _X I L M N AT AC
 ·by_contra! bad
  exact keX (z:=q) AH AA A AD AF R B (ugb q bad) J C S K AK D E V L M N
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine256:=band.fine256 (by decide)
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AA:=JQI q fine256
  have A:=udf q b.p15
  have AD:=udr q b.p10
  have AE:=ug9 q b.p12
  have AF:=ueo q b.p11
  have R:=ueR q b.p17
  have F:=ueE q r.r6
  have B:=um2 q cut
  have G:=upi q mn
  have J:=uej q band.cc
  have C:=udW q r.dn
  have BB:=ujr q a9
  have S:=uf5 q r.tn
  have K:=udy q r.un
  have BE:=ujs q r.ixn
  have AK:=ueb q band.cap
  have D:=um6 q fee
  have E:=udX q b.p9
  have H:=udY q b.p16
  have AM:=uiN q b.p16
  have V:=ud3 q b.p8
  have AN:=ujf q b.p13
  have W:=ueI q band.xx
  have _X:=ueC q b.p14
  have BG:=ug5 q rfl
  have I:=udh q b.n0
  have L:=ueh q b.n1
  have M:=udt q b.n3
  have N:=khc q prices
  have _Y:=khk q prices
  have _Z:=khl q prices
  have AO:=khF q prices
  have AP:=khG q prices
  have AQ:=khH q prices
  have BI:=khI q prices
  have AS:=yAy q geo.tr.1
  have AB:=yzx q geo.tr.2
  have AC:=JR6 q band
  have AU:=yzy q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kf0 (z:=q) AA A AD AE AF R F B G J C BB S K BE AK D E H AM V AN W _X BG I L M N _Y _Z AO AP AQ BI AU AC AS AB (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have AG:=Jli q failB
   have A:=udf q b.p15
   have O:=ue8 q r.r3
   have AY:=uz4 q r.r5
   have AE:=ug9 q b.p12
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have R:=ueR q b.p17
   have F:=ueE q r.r6
   have B:=um2 q cut
   have G:=upi q mn
   have AI:=uft q a7
   have J:=uej q band.cc
   have C:=udW q r.dn
   have AZ:=uiY q bound
   have BA:=uid q gm
   have S:=uf5 q r.tn
   have AJ:=uiE q gn
   have T:=ufd q r.ha
   have BF:=ug3 q jn
   have AL:=uge q lm
   have U:=ufe q r.sn
   have D:=um6 q fee
   have E:=udX q b.p9
   have H:=udY q b.p16
   have AM:=uiN q b.p16
   have V:=ud3 q b.p8
   have AN:=ujf q b.p13
   have W:=ueI q band.xx
   have I:=udh q b.n0
   have L:=ueh q b.n1
   have N:=khc q prices
   have _Y:=khk q prices
   have _Z:=khl q prices
   have AO:=khF q prices
   have AP:=khG q prices
   have AQ:=khH q prices
   have BJ:=khV q prices
   have BK:=khW q prices
   have AB:=yzx q geo.tr.2
   have AV:=yAB q band
   have AW:=JQO q band
   have AX:=yAC q geo.tr.1
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,ai,bad5,bad6,ab⟩:=bad
   exact kf1 (z:=q) (Jsz q ai) (Jsw q ab) AG A O AY AE P Q R F B G AI J C AZ BA S AJ T BF AL U D E H AM V AN W I L N _Y _Z AO AP AQ BJ BK AV AW AX AB
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have AG:=Jli q failB
   have AH:=Jg3 q gate.short41b
   have A:=udf q b.p15
   have O:=ue8 q r.r3
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have F:=ueE q r.r6
   have B:=um2 q cut
   have G:=upi q mn
   have AI:=uft q a7
   have C:=udW q r.dn
   have BC:=ulq q jt
   have K:=udy q r.un
   have AJ:=uiE q gn
   have T:=ufd q r.ha
   have AL:=uge q lm
   have U:=ufe q r.sn
   have D:=um6 q fee
   have E:=udX q b.p9
   have H:=udY q b.p16
   have W:=ueI q band.xx
   have _X:=ueC q b.p14
   have I:=udh q b.n0
   have M:=udt q b.n3
   have _Y:=khk q prices
   have _Z:=khl q prices
   have BH:=khE q prices
   by_contra! bad
   exact keY (z:=q) AG AH A O P Q F B G (ugM q bad) AI C BC K AJ T AL U D E H W _X I M _Y _Z BH
theorem kRn {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have BA:=JQP q gate.crossPlus73
 have AN:=JrN q gate.crossFour68
 have AI:=JrI q gate.crossFour73
 have V:=JsB q gate.cross3
 have AQ:=JsA q gate.crossEven73
 have AV:=JXw q gate.short63
 have AG:=Jg3 q gate.short41b
 have AW:=Jst q gate.wr72
 have O:=udf q b.p15
 have P:=udr q b.p10
 have AP:=ug9 q b.p12
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have _Z:=uiy q b.r0
 have C:=umC q cut
 have AE:=uon q mn
 have AU:=uoP q b.r1
 have AF:=uiz q b.r3
 have AK:=upJ q cutX
 have Q:=uej q band.cc
 have D:=udW q (le_refl 0)
 have U:=uf5 q (le_refl 0)
 have E:=ui6 q ht
 have F:=udy q (le_refl 0)
 have L:=ueb q band.cap
 have G:=um6 q fee
 have H:=udX q b.p9
 have AA:=udY q b.p16
 have R:=ud3 q b.p8
 have AH:=uhS q b.p13
 have M:=ueI q band.xx
 have W:=ueC q b.p14
 have I:=ug5 q rfl
 have AX:=uqA q b.hz
 have J:=udh q b.n0
 have S:=ueh q b.n1
 have T:=udt q b.n3
 have AB:=Jos q gate.extra359
 have AL:=JjU q gate.extra376
 have N:=kh9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AY:=khm q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _X:=khJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=khK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AM:=JrL q gate.extra400
 have AZ:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have K:=kIv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have BB:=kIE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AO:=JQD q geo.tr.1
 have AC:=JZO q band
 have AD:=JZP q band
 have AJ:=JZX q band
 have AR:=wlL q band
 have AS:=y5p q band
 have AT:=v4q q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YUK (z:=q) AI V AG O P A B C (ugA q bad) Q D U E F L G H R M W I J S AB AL N _X K AC
 constructor
 ·by_contra! bad
  exact YUP (z:=q) V O P A B C (ugS q bad) Q D U E F L G H R M W I AX J T AL N _X K AJ AC AR
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YUO (z:=q) BA AV O P A B C (uf9 q a9) Q D U E F L G H R M W I J S N _X K AC
 ·by_contra! bad
  exact YUM (z:=q) V (JoS q bad) O P A B C Q D E F L G H R M I J T N _Y K
 ·exact paidArea
 ·by_contra! bad
  exact YUR (z:=q) O P A B C AK (ugL q bad) Q D U E F L G H R M W I J S AB N AM K AT
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YUN (z:=q) V O P A B C (ugK q a8) Q D E F L G H R M I J T N _Y K
 ·by_contra! bad
  exact YUU (z:=q) V O P A B C (ugJ q bad) Q D E F L G H R M I J T N _Y K
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YUQ (z:=q) AI AG AW O P AP A B _Z C AU (ugC q a7) Q D U E F L G H AA R M I J AB N _X K AS AD AO
 ·by_contra! bad
  exact YUS (z:=q) AQ A B _Z C AE AF (ugE q bad) D E F G H AA AH I J S T _Y K
 ·by_contra! bad
  exact k0u (z:=q) AN AG A B _Z C AE AF (ugB q bad) D E F G H AA AH I J S T K
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have ai:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YUT (z:=q) O P A B C (ulD q ab) (uhR q ai) Q D U E F L G H R M W I J S AB N _X AZ K BB AJ AD
 ·by_contra! bad
  obtain ⟨aj,ak⟩:=bad
  exact YUL (z:=q) A B _Z C AE AF AK (umf q ak) (ugj q aj) D E F L G H AA AH M I J S T N AY _Y AM K AD
theorem kRk {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have BJ:=JXH q gate.cross15
 have _Z:=JrN q gate.crossFour68
 have AP:=Jg3 q gate.short41b
 have A:=udf q b.p15
 have Q:=ue8 q r.r3
 have H:=udr q b.p10
 have R:=ud8 q r.r0
 have AC:=uen q r.r4
 have S:=ueo q b.p11
 have I:=ueR q b.p17
 have T:=ueE q r.r6
 have J:=umC q cut
 have B:=uej q band.cc
 have K:=udW q r.dn
 have U:=ugu q r.ht
 have P:=udy q r.un
 have AG:=ufd q r.ha
 have C:=ueb q band.cap
 have AJ:=ufe q r.sn
 have D:=um6 q fee
 have E:=udX q b.p9
 have V:=udY q b.p16
 have L:=ud3 q b.p8
 have M:=ueI q band.xx
 have N:=udh q b.n0
 have _Y:=ueh q b.n1
 have F:=udt q b.n3
 have AQ:=khX q prices
 have O:=kh9 q prices
 have AN:=khm q prices
 have G:=khd q prices
 constructor
 ·by_contra! bad
  exact kf4 (z:=q) _Z AP A Q R AC T J (ugD q bad) B U P AG C AJ D E V N _Y F AQ G
 ·by_contra! bad
  exact kf2 (z:=q) BJ AP A H S I (ugb q bad) B K P C D E L M _Y F AQ O AN G
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AB:=JsB q gate.cross3
  have A:=udf q b.p15
  have H:=udr q b.p10
  have S:=ueo q b.p11
  have I:=ueR q b.p17
  have J:=umC q cut
  have AZ:=unh q r.bn
  have B:=uej q band.cc
  have K:=udW q r.dn
  have BC:=ujr q a9
  have BD:=uf5 q r.tn
  have P:=udy q r.un
  have C:=ueb q band.cap
  have D:=um6 q fee
  have E:=udX q b.p9
  have L:=ud3 q b.p8
  have M:=ueI q band.xx
  have AK:=ueC q b.p14
  have BF:=ug5 q rfl
  have N:=udh q b.n0
  have _Y:=ueh q b.n1
  have F:=udt q b.n3
  have AL:=Jos q gate.extra359
  have AM:=JjU q gate.extra376
  have O:=kh9 q prices
  have AN:=khm q prices
  have G:=khd q prices
  have W:=khn q prices
  have _X:=kho q prices
  have BH:=khK q prices
  have AO:=khL q prices
  have BI:=JrL q gate.extra400
  have AA:=JQR q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kf5 (z:=q) AB A H S I J AZ B K BC BD P C D E L M AK BF N _Y F AL AM O AN G W _X BH AO BI AA (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have AD:=Jli q failB
   have A:=udf q b.p15
   have Q:=ue8 q r.r3
   have H:=udr q b.p10
   have AV:=JZQ q r.r1
   have AW:=ug9 q b.p12
   have R:=ud8 q r.r0
   have AC:=uen q r.r4
   have I:=ueR q b.p17
   have T:=ueE q r.r6
   have J:=umC q cut
   have AX:=uk5 q r.r7
   have AY:=upJ q cutX
   have AE:=uft q a7
   have B:=uej q band.cc
   have K:=udW q r.dn
   have BA:=uiY q bound
   have BB:=uid q gm
   have U:=ugu q r.ht
   have AF:=uiE q gn
   have AG:=ufd q r.ha
   have AH:=ug3 q jn
   have C:=ueb q band.cap
   have AI:=uge q lm
   have AJ:=ufe q r.sn
   have D:=um6 q fee
   have E:=udX q b.p9
   have V:=udY q b.p16
   have L:=ud3 q b.p8
   have M:=ueI q band.xx
   have AK:=ueC q b.p14
   have N:=udh q b.n0
   have F:=udt q b.n3
   have AL:=Jos q gate.extra359
   have O:=kh9 q prices
   have G:=khd q prices
   have W:=khn q prices
   have _X:=kho q prices
   have AO:=khL q prices
   have AS:=JQD q geo.tr.1
   have AA:=JQR q band
   have AU:=wlD q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,ab,bad4,ai,bad6,bad7⟩:=bad
   exact kf6 (z:=q) (JQM q ai) (JQJ q ab) (JXA q a8) AD A Q H AV AW R AC I T J AX AY AE B K BA BB U AF AG AH C AI AJ D E V L M AK N F AL O G W _X AO AA AU AS
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have _Z:=JrN q gate.crossFour68
   have AR:=JrI q gate.crossFour73
   have AB:=JsB q gate.cross3
   have AD:=Jli q failB
   have A:=udf q b.p15
   have Q:=ue8 q r.r3
   have H:=udr q b.p10
   have R:=ud8 q r.r0
   have S:=ueo q b.p11
   have I:=ueR q b.p17
   have T:=ueE q r.r6
   have J:=umC q cut
   have AE:=uft q a7
   have B:=uej q band.cc
   have K:=udW q r.dn
   have BE:=ulq q jt
   have U:=ugu q r.ht
   have P:=udy q r.un
   have AF:=uiE q gn
   have AH:=ug3 q jn
   have C:=ueb q band.cap
   have AI:=uge q lm
   have D:=um6 q fee
   have E:=udX q b.p9
   have V:=udY q b.p16
   have L:=ud3 q b.p8
   have M:=ueI q band.xx
   have N:=udh q b.n0
   have F:=udt q b.n3
   have AM:=JjU q gate.extra376
   have O:=kh9 q prices
   have G:=khd q prices
   have W:=khn q prices
   have _X:=kho q prices
   have BG:=khJ q prices
   have AT:=wlT q band
   by_contra! bad
   exact kf3 (z:=q) _Z AR AB AD A Q H R S I T J (ugM q bad) AE B K BE U P AF AH C AI D E V L M N F AM O G W _X BG AT
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kRl {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have _Z:=JsA q gate.crossEven73
 have AH:=Jg3 q gate.short41b
 have AI:=Jsq q fine512
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AE:=ug9 q b.p12
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have U:=uiy q b.r0
 have AA:=uiz q b.r3
 have C:=um3 q cut
 have P:=un3 q mn
 have V:=uej q band.cc
 have D:=udW q (le_refl 0)
 have Q:=uf5 q (le_refl 0)
 have R:=ui6 q ht
 have E:=udy q (le_refl 0)
 have AJ:=ueb q band.cap
 have F:=um6 q fee
 have G:=udX q b.p9
 have W:=udY q b.p16
 have M:=ud3 q b.p8
 have AK:=ujf q b.p13
 have AB:=uhS q b.p13
 have N:=ueC q b.p14
 have H:=udh q b.n0
 have O:=ueh q b.n1
 have S:=udt q b.n3
 have AL:=Jos q gate.extra359
 have _X:=JrL q gate.extra400
 have I:=kha q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have J:=khM q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AM:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have T:=kIF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AN:=kIG q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AC:=yAy q geo.tr.1
 have AD:=yzx q geo.tr.2
 have AF:=yHj q band
 have AG:=wlM q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YUV (z:=q) K L A B C P (ugA q bad) D Q E F G M N H O I J _Y
 constructor
 ·by_contra! bad
  exact YV0 (z:=q) AH K L A B C P (ugS q bad) D Q E F G M N H S I J
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YUZ (z:=q) K L AE A B U C P (uf9 q a9) V D Q R E F G W M AK N H O I J _Y AF AC AD
 ·by_contra! bad
  exact YUX (z:=q) (JoS q bad) K L A B C V D R E F G M N H S _X I J T
 ·exact paidArea
 ·by_contra! bad
  exact YV2 (z:=q) K L A B C (ugL q bad) D Q E AJ F G M N H O AL _X I J
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YUY (z:=q) _Z K L A B C (ugK q a8) V D R E F G M N H O I J T
 ·by_contra! bad
  exact YV5 (z:=q) K L A B C P (ugJ q bad) D R E F G M N H S _X I J T
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YV1 (z:=q) K L A B C P (ugC q a7) D Q E F G M N H O I J _Y
 ·by_contra! bad
  exact YV3 (z:=q) _Z A B U AA C P (ugE q bad) D R E F G W AB H O S I J T
 ·by_contra! bad
  exact k0v (z:=q) K L A B U C P (ugB q bad) D Q E F G W H O S I J AM
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YV4 (z:=q) AI K L A B C (ulD q ab) V D Q R E F G M N H O I J _Y AN AG
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  exact YUW (z:=q) A B U AA C P (ugj q ai) D R E F G W AB H O S _X I J T
theorem kRv {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have AA:=Jg3 q gate.short41b
 have A:=udf q b.p15
 have M:=ue8 q r.r3
 have N:=udr q b.p10
 have O:=ud8 q r.r0
 have P:=uen q r.r4
 have _Y:=ueo q b.p11
 have Q:=ueR q b.p17
 have R:=ueE q r.r6
 have B:=um3 q cut
 have C:=un3 q mn
 have G:=udW q r.dn
 have AD:=uf5 q r.tn
 have AY:=ugu q r.ht
 have J:=udy q r.un
 have S:=ufd q r.ha
 have T:=ufe q r.sn
 have D:=um6 q fee
 have E:=udX q b.p9
 have H:=udY q b.p16
 have U:=ud3 q b.p8
 have K:=ueC q b.p14
 have I:=udh q b.n0
 have L:=ueh q b.n1
 have AN:=udt q b.n3
 have BC:=Jos q gate.extra359
 have F:=kha q prices
 have AO:=khM q prices
 have BD:=khY q prices
 constructor
 ·by_contra! bad
  exact kf9 (z:=q) A M O P R B C (ugD q bad) AY J S T D E H K I L AN BC F AO BD
 ·by_contra! bad
  exact kf7 (z:=q) AA A N _Y Q B C (ugb q bad) G AD J D E U K L AN F AO
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine512:=band.fine512 (by decide)
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AE:=Jsq q fine512
  have A:=udf q b.p15
  have N:=udr q b.p10
  have _X:=ug9 q b.p12
  have _Y:=ueo q b.p11
  have Q:=ueR q b.p17
  have R:=ueE q r.r6
  have B:=um3 q cut
  have C:=un3 q mn
  have AC:=uej q band.cc
  have G:=udW q r.dn
  have AW:=ujr q a9
  have AD:=uf5 q r.tn
  have J:=udy q r.un
  have AZ:=ujs q r.ixn
  have AG:=ueb q band.cap
  have D:=um6 q fee
  have E:=udX q b.p9
  have H:=udY q b.p16
  have AI:=uiN q b.p16
  have U:=ud3 q b.p8
  have AJ:=ujf q b.p13
  have AK:=ueI q band.xx
  have K:=ueC q b.p14
  have BB:=ug5 q rfl
  have I:=udh q b.n0
  have L:=ueh q b.n1
  have F:=kha q prices
  have V:=khp q prices
  have W:=khq q prices
  have AL:=khN q prices
  have AM:=khO q prices
  have AP:=JQD q geo.tr.1
  have AS:=yAD q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kfa (z:=q) AE A N _X _Y Q R B C AC G AW AD J AZ AG D E H AI U AJ AK K BB I L F V W AL AM AS AP (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have _Z:=Jli q failB
   have AE:=Jsq q fine512
   have A:=udf q b.p15
   have M:=ue8 q r.r3
   have N:=udr q b.p10
   have _X:=ug9 q b.p12
   have O:=ud8 q r.r0
   have P:=uen q r.r4
   have Q:=ueR q b.p17
   have B:=um3 q cut
   have C:=un3 q mn
   have AB:=uft q a7
   have AC:=uej q band.cc
   have G:=udW q r.dn
   have AU:=uiY q bound
   have AV:=uid q gm
   have AF:=uiE q gn
   have S:=ufd q r.ha
   have BA:=ug3 q jn
   have AH:=uge q lm
   have T:=ufe q r.sn
   have D:=um6 q fee
   have E:=udX q b.p9
   have H:=udY q b.p16
   have AI:=uiN q b.p16
   have U:=ud3 q b.p8
   have AJ:=ujf q b.p13
   have AK:=ueI q band.xx
   have I:=udh q b.n0
   have L:=ueh q b.n1
   have F:=kha q prices
   have V:=khp q prices
   have W:=khq q prices
   have AL:=khN q prices
   have AM:=khO q prices
   have AQ:=yAy q geo.tr.1
   have AR:=yzx q geo.tr.2
   have AT:=JXE q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,aj,bad5,ab,ai⟩:=bad
   exact kfb (z:=q) (Jsz q aj) (Jss q ab) (Jsw q ai) _Z AE A M N _X O P Q B C AB AC G AU AV AF S BA AH T D E H AI U AJ AK I L F V W AL AM AT AQ AR
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have _Z:=Jli q failB
   have AA:=Jg3 q gate.short41b
   have A:=udf q b.p15
   have M:=ue8 q r.r3
   have O:=ud8 q r.r0
   have P:=uen q r.r4
   have R:=ueE q r.r6
   have B:=um3 q cut
   have C:=un3 q mn
   have AB:=uft q a7
   have G:=udW q r.dn
   have AX:=ulq q jt
   have J:=udy q r.un
   have AF:=uiE q gn
   have S:=ufd q r.ha
   have AG:=ueb q band.cap
   have AH:=uge q lm
   have T:=ufe q r.sn
   have D:=um6 q fee
   have E:=udX q b.p9
   have H:=udY q b.p16
   have K:=ueC q b.p14
   have I:=udh q b.n0
   have F:=kha q prices
   have V:=khp q prices
   have W:=khq q prices
   by_contra! bad
   exact kf8 (z:=q) _Z AA A M O P R B C (ugM q bad) AB G AX J AF S AG AH T D E H K I F V W
theorem kRo {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have AH:=JQP q gate.crossPlus73
 have U:=JsB q gate.cross3
 have R:=JsA q gate.crossEven73
 have AA:=Jg3 q gate.short41b
 have AK:=Jst q gate.wr72
 have O:=JsE q triple
 have J:=udf q b.p15
 have K:=udr q b.p10
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have _X:=uiy q b.r0
 have _Y:=uiz q b.r3
 have C:=ume q cut
 have _Z:=uph q mn
 have AE:=usm q cutX
 have AL:=u1h q b.cor
 have L:=uej q band.cc
 have D:=udW q (le_refl 0)
 have H:=ui6 q ht
 have E:=udy q (le_refl 0)
 have S:=ueb q band.cap
 have F:=um6 q fee
 have I:=udX q b.p9
 have AB:=udY q b.p16
 have M:=ud3 q b.p8
 have AC:=uhS q b.p13
 have AD:=ueI q band.xx
 have AM:=ueC q b.p14
 have AN:=ug5 q rfl
 have AO:=uqA q b.hz
 have G:=udh q b.n0
 have AP:=ueh q b.n1
 have P:=udt q b.n3
 have AF:=Jos q gate.extra359
 have AQ:=JjU q gate.extra376
 have V:=khr q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=khs q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AR:=koe q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have N:=knU q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kof q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AG:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have Q:=kIH q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AS:=kII q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AI:=JQQ q band
 have AJ:=JZY q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YV6 (z:=q) AH AK O J K A B C (ugA q bad) L D H E S F I M G V Q
 constructor
 ·by_contra! bad
  exact YVb (z:=q) AA O J K A B C (ugS q bad) L D H E S F I M G P Q
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YVa (z:=q) AH O J K A B C (uf9 q a9) L D H E S F I M AD G V N W
 ·by_contra! bad
  exact YV8 (z:=q) U R (JoS q bad) J K A B C L D H E F I M G P T N
 ·exact paidArea
 ·by_contra! bad
  exact YVd (z:=q) U R O J K A B C (ugL q bad) L D H E S F I M AD G W Q
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YV9 (z:=q) U R J K A B C (ugK q a8) L D H E F I M AM G T N
 ·by_contra! bad
  exact YVg (z:=q) U J K A B C (ugJ q bad) L D H E S F I M G P T N Q
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YVc (z:=q) AA O J K A B C (ugC q a7) L D H E F I M G P AF V N AG Q AJ AI
 ·by_contra! bad
  exact YVe (z:=q) R A B _X _Y C _Z AL (ugE q bad) D H E F I AB AC G AP T N
 ·by_contra! bad
  exact k0w (z:=q) AA O A B _X _Y C _Z AE (ugB q bad) D E F AB AC AO G P AQ AR N Q
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YVf (z:=q) O J K A B C (ulD q ab) L D H E F I M AD AN G AF V N W AG AS
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  exact YV7 (z:=q) R O A B _X _Y C _Z AE (ugj q ai) D H E F I AB AC G P T N W
theorem kRm {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have AI:=JrI q gate.crossFour73
 have AQ:=Jg3 q gate.short41b
 have H:=JsE q triple
 have A:=udf q b.p15
 have O:=ue8 q r.r3
 have J:=udr q b.p10
 have P:=ud8 q r.r0
 have Q:=uen q r.r4
 have _Z:=ueo q b.p11
 have V:=ueR q b.p17
 have R:=ueE q r.r6
 have B:=ume q cut
 have C:=uej q band.cc
 have D:=udW q r.dn
 have K:=udy q r.un
 have S:=ufd q r.ha
 have AC:=ueb q band.cap
 have T:=ufe q r.sn
 have E:=um6 q fee
 have F:=udX q b.p9
 have U:=udY q b.p16
 have L:=ud3 q b.p8
 have M:=ueI q band.xx
 have BB:=ueC q b.p14
 have BC:=uqA q b.hz
 have I:=udh q b.n0
 have N:=ueh q b.n1
 have G:=udt q b.n3
 have BE:=Jos q gate.extra359
 have W:=JjU q gate.extra376
 have AE:=khr q prices
 have _X:=khs q prices
 have _Y:=kod q prices
 have BG:=koe q prices
 have AF:=knU q prices
 have AK:=yAE q band
 have AL:=JQQ q band
 constructor
 ·by_contra! bad
  exact kfe (z:=q) AI AQ H A O J P Q V R B (ugD q bad) C D K S T E F U L M BB BC I N G BE W _X _Y BG AF AK AL
 ·by_contra! bad
  exact kfc (z:=q) H A J _Z V B (ugb q bad) C D K AC E F L M N G W AE _X _Y
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have triple:=band.triple64x73 rfl
  have H:=JsE q triple
  have A:=udf q b.p15
  have J:=udr q b.p10
  have _Z:=ueo q b.p11
  have V:=ueR q b.p17
  have B:=ume q cut
  have C:=uej q band.cc
  have D:=udW q r.dn
  have K:=udy q r.un
  have AC:=ueb q band.cap
  have E:=um6 q fee
  have F:=udX q b.p9
  have L:=ud3 q b.p8
  have M:=ueI q band.xx
  have I:=udh q b.n0
  have N:=ueh q b.n1
  have G:=udt q b.n3
  have W:=JjU q gate.extra376
  have AE:=khr q prices
  have _X:=khs q prices
  have _Y:=kod q prices
  have AF:=knU q prices
  have BH:=kof q prices
  have AG:=koh q prices
  have AH:=koi q prices
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kff (z:=q) H A J _Z V B C D K AC E F L M I N G W AE _X _Y AF BH AG AH (JXV q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have AA:=Jli q failB
   have H:=JsE q triple
   have A:=udf q b.p15
   have O:=ue8 q r.r3
   have J:=udr q b.p10
   have AN:=ug9 q b.p12
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have R:=ueE q r.r6
   have B:=ume q cut
   have AO:=uph q mn
   have AP:=usm q cutX
   have AR:=ury q ri
   have AB:=uft q a7
   have C:=uej q band.cc
   have D:=udW q r.dn
   have AS:=uiY q bound
   have AT:=uid q gm
   have S:=ufd q r.ha
   have AX:=ug3 q jn
   have AY:=umJ q ln
   have AD:=uge q lm
   have T:=ufe q r.sn
   have E:=um6 q fee
   have F:=udX q b.p9
   have U:=udY q b.p16
   have AZ:=uiN q b.p16
   have L:=ud3 q b.p8
   have BA:=ujf q b.p13
   have M:=ueI q band.xx
   have I:=udh q b.n0
   have N:=ueh q b.n1
   have G:=udt q b.n3
   have AG:=koh q prices
   have AH:=koi q prices
   have BI:=koA q prices
   have AJ:=JQD q geo.tr.1
   have AM:=yAF q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,ai,bad4,bad5,a9,ab⟩:=bad
   exact kqA (z:=q) (JQJ q ai) (Jss q a9) (Jsw q ab) AA H A O J AN P Q R B AO AP AR AB C D AS AT S AX AY AD T E F U AZ L BA M I N G AG AH BI AM AJ
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have BK:=JXH q gate.cross15
   have AA:=Jli q failB
   have BD:=JXJ q fit.volume
   have BJ:=JsC q fit.area
   have H:=JsE q triple
   have A:=udf q b.p15
   have O:=ue8 q r.r3
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have R:=ueE q r.r6
   have B:=ume q cut
   have AB:=uft q a7
   have C:=uej q band.cc
   have D:=udW q r.dn
   have AU:=ulq q jt
   have AV:=ugu q r.ht
   have K:=udy q r.un
   have AW:=uiE q gn
   have S:=ufd q r.ha
   have AD:=uge q lm
   have T:=ufe q r.sn
   have E:=um6 q fee
   have F:=udX q b.p9
   have U:=udY q b.p16
   have I:=udh q b.n0
   have G:=udt q b.n3
   have BF:=koz q prices
   by_contra! bad
   exact kfd (z:=q) BK AA BD BJ H A O P Q R B (ugM q bad) AB C D AU AV K AW S AD T E F U I G BF
theorem kRw {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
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
 have AP:=JrN q gate.crossFour68
 have AQ:=JrI q gate.crossFour73
 have T:=JsB q gate.cross3
 have AW:=JsA q gate.crossEven73
 have P:=Jsq q fine512
 have AS:=udf q b.p15
 have AJ:=udr q b.p10
 have AK:=ug9 q b.p12
 have F:=ueo q b.p11
 have AV:=uwd q b.r2
 have A:=ueR q b.p17
 have J:=uiy q b.r0
 have Q:=uoP q b.r1
 have G:=uiz q b.r3
 have H:=um4 q cut
 have O:=unM q mn
 have AZ:=yIQ q le
 have _X:=uej q band.cc
 have B:=udW q (le_refl 0)
 have C:=ui6 q ht
 have D:=udy q (le_refl 0)
 have N:=udX q b.p9
 have E:=udY q b.p16
 have K:=uhS q b.p13
 have L:=ueC q b.p14
 have AL:=uuE q rfl
 have M:=ug5 q rfl
 have BA:=uqA q b.hz
 have I:=udh q b.n0
 have AC:=ueh q b.n1
 have U:=udt q b.n3
 have R:=Jos q gate.extra359
 have AM:=JjU q gate.extra376
 have _Y:=JrL q gate.extra400
 have AD:=kok q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have V:=kol q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kom q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AE:=koo q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Z:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have BB:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have S:=kIJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AA:=kIK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AB:=kIL q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AN:=kIM q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AF:=kIN q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AG:=kIO q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AO:=kIP q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AR:=yAi q band
 have AH:=JR7 q shift
 have AI:=J_8 q band
 have AT:=JR2 q geo.tr.1
 have AU:=JZU q geo.tr.2
 have AX:=y68 q band
 have AY:=w4w q geo.tr.1
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YVh (z:=q) F A J G H O (ugA q bad) B C D N E K L M I R W _Z S AA
 constructor
 ·by_contra! bad
  exact YVm (z:=q) AP P F A J G H (ugS q bad) _X B C D N E K M I U AM W AB
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YVl (z:=q) F A J G H (uf9 q a9) B C D N E K L M I AC R _Z S AA AF AI
 ·by_contra! bad
  exact YVj (z:=q) T P (JoS q bad) F A J Q G H O B C D E K L U V AE AB AN
 ·exact paidArea
 ·by_contra! bad
  exact YVo (z:=q) F A J Q G H (ugL q bad) _X B C D N E K L AL M I AC R _Y V S AF AO AI
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YVk (z:=q) T AW P F A J Q G H O (ugK q a8) B C D E K L I U V
 ·by_contra! bad
  exact YVr (z:=q) T P AJ F AV A J Q G H O (ugJ q bad) B C D N E K L AL M I U _Y V W AB AN AH AR AU
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YVn (z:=q) P F A J G H O (ugC q a7) B C D N E K L M I R W _Z AG
 ·by_contra! bad
  exact YVp (z:=q) P AK F A J Q G H O (ugE q bad) _X B C D N E L M I _Y AD AE S AO AT
 ·by_contra! bad
  exact k0x (z:=q) AQ T AK F A Q G H O (ugB q bad) AZ B C D E K L M BA I U R AM _Y AD BB S AA AG AH AY
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YVq (z:=q) AS AJ F A J H O (uhR q ab) B C D N E M I AC R W _Z S AA AF AG AX
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  exact YVi (z:=q) T P A G (umf q aj) (ugj q ai) _X B C D N E K L M I AD V AE AB
theorem kRx {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have BP:=JXH q gate.cross15
 have AL:=JrN q gate.crossFour68
 have AM:=JrI q gate.crossFour73
 have AU:=Jg3 q gate.short41b
 have O:=Jsq q fine512
 have M:=ud8 q r.r0
 have AB:=uen q r.r4
 have N:=ueo q b.p11
 have H:=ueR q b.p17
 have A:=ueE q r.r6
 have I:=uk5 q r.r7
 have B:=um4 q cut
 have J:=unM q mn
 have AW:=u3r q ri
 have C:=udW q r.dn
 have V:=ugu q r.ht
 have D:=udy q r.un
 have AF:=ujs q r.ixn
 have P:=ufd q r.ha
 have Q:=ufe q r.sn
 have R:=udX q b.p9
 have E:=udY q b.p16
 have K:=uhS q b.p13
 have F:=ueC q b.p14
 have G:=udh q b.n0
 have T:=udt q b.n3
 have AH:=JjU q gate.extra376
 have AI:=koj q prices
 have BG:=koB q prices
 have BJ:=kok q prices
 constructor
 ·by_contra! bad
  exact kqE (z:=q) AL AM O M AB H A I B J (ugD q bad) C V D P Q E K F G AH BJ
 ·by_contra! bad
  exact kqC (z:=q) BP AU N H A I B J (ugb q bad) AW C V D AF R E K F T AI BG
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
  have _Y:=JsB q gate.cross3
  have AV:=yAj q fit.spread
  have O:=Jsq q fine512
  have BE:=JXJ q fit.volume
  have _X:=udr q b.p10
  have AA:=ug9 q b.p12
  have N:=ueo q b.p11
  have H:=ueR q b.p17
  have A:=ueE q r.r6
  have I:=uk5 q r.r7
  have B:=um4 q cut
  have J:=unM q mn
  have C:=udW q r.dn
  have D:=udy q r.un
  have AF:=ujs q r.ixn
  have R:=udX q b.p9
  have E:=udY q b.p16
  have S:=ujf q b.p13
  have K:=uhS q b.p13
  have F:=ueC q b.p14
  have G:=udh q b.n0
  have AG:=ueh q b.n1
  have T:=udt q b.n3
  have BF:=JrL q gate.extra400
  have U:=knV q prices
  have BK:=kol q prices
  have BL:=kom q prices
  have BM:=koo q prices
  have BO:=koL q prices
  have AJ:=koq q prices
  have AK:=kor q prices
  have L:=JQL q fst
  have AP:=yAG q band
  have AQ:=JXF q geo.tr.2
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kqG (z:=q) _Y AV O BE _X AA N H A I B J C D AF R E S K F G AG T BF U BK BL BM BO AJ AK L AP AQ (JXV q ⟨ht,bad⟩)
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
   have _Y:=JsB q gate.cross3
   have AT:=JsA q gate.crossEven73
   have AC:=Jli q failB
   have W:=ue8 q r.r3
   have _X:=udr q b.p10
   have _Z:=JZQ q r.r1
   have AA:=ug9 q b.p12
   have M:=ud8 q r.r0
   have N:=ueo q b.p11
   have H:=ueR q b.p17
   have A:=ueE q r.r6
   have I:=uk5 q r.r7
   have B:=um4 q cut
   have AD:=uft q a7
   have AE:=uej q band.cc
   have C:=udW q r.dn
   have AX:=uiY q bound
   have AY:=uid q gm
   have D:=udy q r.un
   have P:=ufd q r.ha
   have BB:=ug3 q jn
   have BC:=umJ q ln
   have Q:=ufe q r.sn
   have R:=udX q b.p9
   have E:=udY q b.p16
   have S:=ujf q b.p13
   have F:=ueC q b.p14
   have G:=udh q b.n0
   have AG:=ueh q b.n1
   have T:=udt q b.n3
   have U:=knV q prices
   have AJ:=koq q prices
   have AK:=kor q prices
   have L:=JQL q fst
   have AR:=J_8 q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,ai,bad5,a9,ab⟩:=bad
   exact kqQ (z:=q) (Jsz q ai) (Jss q a9) (Jsw q ab) _Y AT AC W _X _Z AA M N H A I B AD AE C AX AY D P BB BC Q R E S F G AG T U AJ AK L AR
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
   have fine512:=band.fine512 (by decide)
   have AC:=Jli q failB
   have O:=Jsq q fine512
   have BN:=JsC q fit.area
   have W:=ue8 q r.r3
   have _Z:=JZQ q r.r1
   have AS:=uz4 q r.r5
   have M:=ud8 q r.r0
   have AB:=uen q r.r4
   have A:=ueE q r.r6
   have B:=um4 q cut
   have J:=unM q mn
   have AD:=uft q a7
   have AE:=uej q band.cc
   have C:=udW q r.dn
   have AZ:=ulq q jt
   have V:=ugu q r.ht
   have D:=udy q r.un
   have BA:=uiE q gn
   have P:=ufd q r.ha
   have BD:=uge q lm
   have Q:=ufe q r.sn
   have E:=udY q b.p16
   have S:=ujf q b.p13
   have K:=uhS q b.p13
   have F:=ueC q b.p14
   have G:=udh q b.n0
   have AH:=JjU q gate.extra376
   have AI:=koj q prices
   have U:=knV q prices
   have BH:=koC q prices
   have BI:=koD q prices
   have AN:=yAi q band
   have L:=JQL q fst
   have AO:=JR7 q shift
   by_contra! bad
   exact kqD (z:=q) AC O BN W _Z AS M AB A B J (ugM q bad) AD AE C AZ V D BA P BD Q E S K F G AH AI U BH BI L AO AN
theorem kRy {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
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
 have ab:=band.fine (by decide)
 have BH:=JQP q gate.crossPlus73
 have AQ:=JrN q gate.crossFour68
 have AJ:=JrI q gate.crossFour73
 have AM:=JsB q gate.cross3
 have BC:=Jg3 q gate.short41b
 have BD:=Jst q gate.wr72
 have M:=JQH q ab
 have AS:=udf q b.p15
 have AL:=udr q b.p10
 have AB:=ug9 q b.p12
 have G:=ueo q b.p11
 have A:=ueR q b.p17
 have J:=uiy q b.r0
 have AC:=uoP q b.r1
 have L:=uiz q b.r3
 have H:=umS q cut
 have V:=uoQ q mn
 have BE:=u3r q ri
 have I:=uej q band.cc
 have B:=udW q (le_refl 0)
 have C:=ui6 q ht
 have D:=udy q (le_refl 0)
 have S:=ueb q band.cap
 have N:=udX q b.p9
 have E:=udY q b.p16
 have BF:=uiN q b.p16
 have K:=uhS q b.p13
 have O:=ueC q b.p14
 have AD:=uuE q rfl
 have AE:=ug5 q rfl
 have BG:=uqA q b.hz
 have F:=udh q b.n0
 have W:=ueh q b.n1
 have T:=udt q b.n3
 have _X:=Jos q gate.extra359
 have AO:=JjU q gate.extra376
 have R:=JrL q gate.extra400
 have AF:=kos q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have Q:=kou q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=kp2 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AG:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have _Y:=kIQ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BI:=kIR q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have U:=kIS q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AH:=kIT q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Z:=kIU q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AI:=kIV q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AA:=kIW q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AP:=kIX q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have BJ:=kIY q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have BK:=kIZ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AR:=kMF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AT:=JR7 q shift
 have AK:=JR2 q geo.tr.1
 have AU:=wlF q geo.tr.1
 have AN:=JXM q band
 have AV:=yHk q band
 have AW:=yHl q band
 have AX:=yzX q geo.tr.2
 have AY:=yHm q band
 have AZ:=yHn q band
 have BA:=yHo q band
 have BB:=yHp q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YVs (z:=q) BH BD G A J L H (ugA q bad) I B C D S N E K F AF P _Y
 constructor
 ·by_contra! bad
  exact YVx (z:=q) AQ BC M G A J L H (ugS q bad) I B C D N E K F T AF P
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YVw (z:=q) M G A J L H (uf9 q a9) I B C D N E K O AE F W _X Q P AG _Y AI AA AP AY
 ·by_contra! bad
  exact YVu (z:=q) (JoS q bad) G A J AC L H I B C D S E K AD F T R Q U AH
 ·exact paidArea
 ·by_contra! bad
  exact YVz (z:=q) AJ AM G A J L H V (ugL q bad) B C D S N E K O F Q P
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YVv (z:=q) M AL AB G A J H V (ugK q a8) I B C D S N E BF K O AD F W T R Q U AH _Z AT AV AW AU AX
 ·by_contra! bad
  exact YVC (z:=q) AM M G A J AC L H (ugJ q bad) I B C D E K F T R AH _Z BK
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YVy (z:=q) M G A J L H (ugC q a7) I B C D S N E K O AE F _X AO AF Q P AG _Y AI AA BJ AZ AN
 ·by_contra! bad
  exact YVA (z:=q) M AB G A J L H V (ugE q bad) BE I B C D N E O F R P U _Z AI AK
 ·by_contra! bad
  exact k0y (z:=q) M AB G A AC H (ugB q bad) I B C D E K O BG F T _X AO R P U _Z AA AR AK
 ·by_contra! bad
  have ai:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YVB (z:=q) M AS AL G A J H V (uhR q ai) I B C D N E O AE F W _X Q P AG _Y AA AP BA BB AN
 ·by_contra! bad
  obtain ⟨badL,aj⟩:=bad
  exact YVt (z:=q) AJ M A L (umf q aj) I B C D N E K O AD F W R Q BI U
theorem kRz {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a7:=band.fine (by decide)
 have N:=JrI q gate.crossFour73
 have AC:=Jg3 q gate.short41b
 have D:=JQH q a7
 have AK:=JsC q fit.area
 have AZ:=uz4 q r.r5
 have O:=ud8 q r.r0
 have BA:=uen q r.r4
 have P:=ueo q b.p11
 have J:=ueR q b.p17
 have K:=ueE q r.r6
 have A:=uk5 q r.r7
 have C:=umS q cut
 have BB:=uoQ q mn
 have BC:=u3r q ri
 have E:=uej q band.cc
 have F:=udW q r.dn
 have Q:=ugu q r.ht
 have G:=udy q r.un
 have AE:=ujs q r.ixn
 have R:=ufd q r.ha
 have S:=ufe q r.sn
 have H:=udX q b.p9
 have B:=udY q b.p16
 have L:=uhS q b.p13
 have T:=ueC q b.p14
 have I:=udh q b.n0
 have U:=ueh q b.n1
 have M:=udt q b.n3
 have BM:=koO q prices
 have BN:=koP q prices
 have BO:=koQ q prices
 have BP:=koR q prices
 have _X:=wlR q band
 have AR:=yAH q band
 have AS:=yAI q band
 have AT:=JR2 q geo.tr.1
 constructor
 ·by_contra! bad
  exact kqT (z:=q) N D AZ O BA J K A C (ugD q bad) E F Q G R S B L T I U M BM BN BO BP AR AS _X AT
 ·by_contra! bad
  exact kqR (z:=q) AC AK P J K A BB (ugb q bad) BC AE H B L M
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
   rcases mv.roof.fst with e|e
   ·left
    linear_combination e+mv.roof.low
   ·right
    linear_combination e+3*mv.roof.low
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have a7:=band.fine (by decide)
  have N:=JrI q gate.crossFour73
  have AC:=Jg3 q gate.short41b
  have D:=JQH q a7
  have AH:=JXJ q fit.volume
  have AQ:=udf q b.p15
  have _Z:=udr q b.p10
  have AA:=ug9 q b.p12
  have P:=ueo q b.p11
  have J:=ueR q b.p17
  have K:=ueE q r.r6
  have A:=uk5 q r.r7
  have C:=umS q cut
  have E:=uej q band.cc
  have F:=udW q r.dn
  have BF:=uf5 q r.tn
  have Q:=ugu q r.ht
  have G:=udy q r.un
  have AE:=ujs q r.ixn
  have AG:=ueb q band.cap
  have H:=udX q b.p9
  have B:=udY q b.p16
  have L:=uhS q b.p13
  have T:=ueC q b.p14
  have I:=udh q b.n0
  have U:=ueh q b.n1
  have M:=udt q b.n3
  have AJ:=JrL q gate.extra400
  have V:=knZ q prices
  have BQ:=kos q prices
  have AL:=kot q prices
  have BR:=kou q prices
  have AM:=kov q prices
  have AN:=kow q prices
  have BS:=koS q prices
  have BT:=koT q prices
  have AO:=yIW q band
  have W:=wlS q band
  have _Y:=JQL q fst
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kqU (z:=q) N AC D AH AQ _Z AA P J K A C E F BF Q G AE AG H B L T I U M AJ V BQ AL BR AM AN BS BT _Y AO W (JXV q ⟨ht,bad⟩)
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
   have a7:=band.fine (by decide)
   have N:=JrI q gate.crossFour73
   have AX:=JsB q gate.cross3
   have AB:=Jli q failB
   have D:=JQH q a7
   have AW:=ue8 q r.r3
   have _Z:=udr q b.p10
   have AY:=JZQ q r.r1
   have AA:=ug9 q b.p12
   have O:=ud8 q r.r0
   have P:=ueo q b.p11
   have J:=ueR q b.p17
   have K:=ueE q r.r6
   have A:=uk5 q r.r7
   have C:=umS q cut
   have AD:=uft q a8
   have E:=uej q band.cc
   have F:=udW q r.dn
   have BD:=uiY q bound
   have BE:=uid q gm
   have G:=udy q r.un
   have R:=ufd q r.ha
   have AF:=ug3 q jn
   have BH:=umJ q ln
   have S:=ufe q r.sn
   have H:=udX q b.p9
   have B:=udY q b.p16
   have T:=ueC q b.p14
   have I:=udh q b.n0
   have U:=ueh q b.n1
   have M:=udt q b.n3
   have BJ:=Jos q gate.extra359
   have AI:=JjU q gate.extra376
   have AJ:=JrL q gate.extra400
   have V:=knZ q prices
   have AL:=kot q prices
   have AM:=kov q prices
   have AN:=kow q prices
   have W:=wlS q band
   have _X:=wlR q band
   have AP:=yIX q band
   have _Y:=JQL q fst
   have AU:=yAJ q band
   have AV:=yAK q band
   by_contra! bad
   obtain ⟨a9,bad1,ab,ak,bad4,al,ai,aj⟩:=bad
   exact kqV (z:=q) (JQM q al) (JQJ q ak) (JXI q ab) (Jss q ai) (Jsw q aj) N AX AB D AW _Z AY AA O P J K A C AD E F BD BE G R AF BH S H B T I U M BJ AI AJ V AL AM AN _Y AU AP AV W _X
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:=band.fine (by decide)
   have AB:=Jli q failB
   have D:=JQH q a7
   have AH:=JXJ q fit.volume
   have AK:=JsC q fit.area
   have O:=ud8 q r.r0
   have A:=uk5 q r.r7
   have C:=umS q cut
   have AD:=uft q a8
   have E:=uej q band.cc
   have F:=udW q r.dn
   have Q:=ugu q r.ht
   have G:=udy q r.un
   have BG:=uiE q gn
   have R:=ufd q r.ha
   have AF:=ug3 q jn
   have AG:=ueb q band.cap
   have BI:=uge q lm
   have S:=ufe q r.sn
   have H:=udX q b.p9
   have B:=udY q b.p16
   have L:=uhS q b.p13
   have I:=udh q b.n0
   have AI:=JjU q gate.extra376
   have V:=knZ q prices
   have BK:=koM q prices
   have BL:=koN q prices
   by_contra! bad
   exact kqS (z:=q) AB D AH AK O A C (ugM q bad) AD E F Q G BG R AF AG BI S H B L I AI V BK BL
theorem kRA {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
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
 have fine2048:=band.fine2048 (by decide)
 have AJ:=JQP q gate.crossPlus73
 have AK:=JrN q gate.crossFour68
 have AC:=JrI q gate.crossFour73
 have S:=JsB q gate.cross3
 have _Z:=JsA q gate.crossEven73
 have AE:=Jg3 q gate.short41b
 have AF:=Jst q gate.wr72
 have F:=JQE q fine2048
 have AL:=udf q b.p15
 have AN:=udr q b.p10
 have AO:=ug9 q b.p12
 have J:=ueo q b.p11
 have A:=ueR q b.p17
 have K:=uiy q b.r0
 have U:=uoP q b.r1
 have H:=uiz q b.r3
 have B:=um5 q cut
 have O:=unN q mn
 have V:=uej q band.cc
 have C:=udW q (le_refl 0)
 have D:=ui6 q ht
 have E:=udy q (le_refl 0)
 have L:=udX q b.p9
 have G:=udY q b.p16
 have I:=uhS q b.p13
 have M:=ueC q b.p14
 have AS:=uuE q rfl
 have W:=ug5 q rfl
 have AT:=uqA q b.hz
 have N:=udh q b.n0
 have AG:=ueh q b.n1
 have P:=udt q b.n3
 have AA:=Jos q gate.extra359
 have AU:=JjU q gate.extra376
 have AV:=JrL q gate.extra400
 have Q:=koE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have R:=koH q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AH:=koJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=kox q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AI:=koY q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _X:=kp1 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AW:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AX:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have _Y:=kJa q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AB:=kJb q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AY:=kJc q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have AD:=JXD q band
 have AM:=JR7 q shift
 have AP:=yzW q band
 have AQ:=yzY q band
 have AR:=w4w q geo.tr.1
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  exact YVD (z:=q) AJ AE F J A K H B O (ugA q bad) C D E L G I M R T _X
 constructor
 ·by_contra! bad
  exact YVI (z:=q) AK AE F J A K H B (ugS q bad) V C D E L G I N P R T
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  exact YVH (z:=q) F J A K H B (uf9 q a9) C D E L G I M W N AA Q T _Y AB
 ·by_contra! bad
  exact YVF (z:=q) S F (JoS q bad) J A K U H B O C D E G I M P Q R AH
 ·exact paidArea
 ·by_contra! bad
  exact YVK (z:=q) AC S _Z F J A K U H B (ugL q bad) V C D E L G I M AS N AG Q _X AY AP
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  exact YVG (z:=q) S _Z F J A K U H B O (ugK q a8) C D E G I M N P Q
 ·by_contra! bad
  exact YVN (z:=q) S F J A K H B O (ugJ q bad) C D E L G I M P Q R AH
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  exact YVJ (z:=q) AJ AF F J A K H B O (ugC q a7) C D E L G I M W N R _Y
 ·by_contra! bad
  exact YVL (z:=q) AC F A H B O (ugE q bad) C D E L G I M N AG P Q _X
 ·by_contra! bad
  exact k0z (z:=q) F AO J A K U H B O (ugB q bad) V C D E L G I M W AT N P AA AU AV T AI _X AX _Y AB AM AD AR
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact YVM (z:=q) AF F AL AN J A K B O (uhR q ab) C D E L G W N AA R T AW _Y AB AD AQ
 ·by_contra! bad
  obtain ⟨badL,ai⟩:=bad
  exact YVE (z:=q) S _Z F A H B (umf q ai) V C D E L G I M N P Q AI
theorem kRB {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have AL:=JrN q gate.crossFour68
 have R:=JrI q gate.crossFour73
 have AS:=Jg3 q gate.short41b
 have F:=JQE q fine2048
 have Q:=JsC q fit.area
 have J:=ud8 q r.r0
 have W:=uen q r.r4
 have K:=ueo q b.p11
 have H:=ueR q b.p17
 have A:=ueE q r.r6
 have I:=uk5 q r.r7
 have C:=um5 q cut
 have P:=unN q mn
 have _Y:=u3r q ri
 have D:=udW q r.dn
 have AB:=ugu q r.ht
 have E:=udy q r.un
 have AC:=ujs q r.ixn
 have AD:=ufd q r.ha
 have AG:=ufe q r.sn
 have L:=udX q b.p9
 have B:=udY q b.p16
 have AK:=uhS q b.p13
 have G:=ueC q b.p14
 have M:=udh q b.n0
 have N:=udt q b.n3
 have BD:=koY q prices
 constructor
 ·by_contra! bad
  exact kqY (z:=q) AL R F Q J W H A I C P (ugD q bad) D AB E AD AG B AK G M BD
 ·by_contra! bad
  exact kqW (z:=q) AS Q K H A I P (ugb q bad) _Y AC L B AK N
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
   rcases mv.roof.fst with e|e
   ·left
    linear_combination e+mv.roof.low
   ·right
    linear_combination e+3*mv.roof.low
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine2048:=band.fine2048 (by decide)
  have F:=JQE q fine2048
  have U:=udr q b.p10
  have V:=ug9 q b.p12
  have K:=ueo q b.p11
  have H:=ueR q b.p17
  have A:=ueE q r.r6
  have I:=uk5 q r.r7
  have C:=um5 q cut
  have _Y:=u3r q ri
  have AA:=uej q band.cc
  have D:=udW q r.dn
  have AB:=ugu q r.ht
  have E:=udy q r.un
  have AC:=ujs q r.ixn
  have L:=udX q b.p9
  have B:=udY q b.p16
  have G:=ueC q b.p14
  have AZ:=uqA q b.hz
  have BA:=ueh q b.n1
  have N:=udt q b.n3
  have AH:=JjU q gate.extra376
  have AI:=koX q prices
  have O:=koU q prices
  have AJ:=koZ q prices
  have BE:=kp1 q prices
  have S:=wlC q band
  have T:=JQL q fst
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact kqZ (z:=q) F U V K H A I C _Y AA D AB E AC L B G AZ BA N AH AI O AJ BE (Joo q ⟨ht,bad⟩) T S (JXV q ⟨ht,bad⟩)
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
   have fine2048:=band.fine2048 (by decide)
   have AQ:=JsB q gate.cross3
   have _X:=Jli q failB
   have F:=JQE q fine2048
   have U:=udr q b.p10
   have V:=ug9 q b.p12
   have J:=ud8 q r.r0
   have K:=ueo q b.p11
   have H:=ueR q b.p17
   have A:=ueE q r.r6
   have I:=uk5 q r.r7
   have C:=um5 q cut
   have _Z:=uft q a7
   have AA:=uej q band.cc
   have D:=udW q r.dn
   have AT:=uid q gm
   have E:=udy q r.un
   have AE:=ug3 q jn
   have AW:=umJ q ln
   have AF:=uge q lm
   have L:=udX q b.p9
   have B:=udY q b.p16
   have G:=ueC q b.p14
   have M:=udh q b.n0
   have N:=udt q b.n3
   have BB:=JrL q gate.extra400
   have O:=koU q prices
   have AJ:=koZ q prices
   have S:=wlC q band
   have T:=JQL q fst
   by_contra! bad
   obtain ⟨a8,bad1,bad2,a9,bad4,ab,bad6,bad7⟩:=bad
   exact kr0 (z:=q) (JQM q ab) (JQJ q a9) AQ _X F U V J K H A I C _Z AA D AT E AE AW AF L B G M N BB O AJ T S
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have R:=JrI q gate.crossFour73
   have _X:=Jli q failB
   have F:=JQE q fine2048
   have Q:=JsC q fit.area
   have AM:=udf q b.p15
   have AP:=ue8 q r.r3
   have AR:=uz4 q r.r5
   have J:=ud8 q r.r0
   have W:=uen q r.r4
   have A:=ueE q r.r6
   have C:=um5 q cut
   have P:=unN q mn
   have _Z:=uft q a7
   have D:=udW q r.dn
   have AU:=ulq q jt
   have E:=udy q r.un
   have AV:=uiE q gn
   have AD:=ufd q r.ha
   have AE:=ug3 q jn
   have AF:=uge q lm
   have AG:=ufe q r.sn
   have B:=udY q b.p16
   have AX:=uiN q b.p16
   have AY:=ujf q b.p13
   have G:=ueC q b.p14
   have M:=udh q b.n0
   have AH:=JjU q gate.extra376
   have BC:=kox q prices
   have AI:=koX q prices
   have O:=koU q prices
   have AN:=JXF q geo.tr.2
   have AO:=yzz q geo.tr.1
   by_contra! bad
   exact kqX (z:=q) R _X F Q AM AP AR J W A C P (ugM q bad) _Z D AU E AV AD AE AF AG B AX AY G M AH BC AI O AO AN
end ProximityPrize.SubmissionBinaryLower.ucl
end
