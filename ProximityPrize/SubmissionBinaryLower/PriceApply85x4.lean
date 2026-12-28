import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x8
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x3
import ProximityPrize.SubmissionBinaryLower.PriceLift85x4
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kTg {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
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
 have AP:=JrI q gate.crossFour73
 have Q:=JsA q gate.crossEven73
 have AT:=Jg3 q gate.short41b
 have AJ:=Jst q gate.wr72
 have N:=Jsq q fine512
 have P:=udf q b.p15
 have K:=udr q b.p10
 have AS:=ug9 q b.p12
 have H:=ueo q b.p11
 have I:=ueR q b.p17
 have _X:=uiy q b.r0
 have AI:=uiz q b.r3
 have A:=um3 q cut
 have J:=un3 q mn
 have F:=yAt q tFee
 have AC:=uej q band.cc
 have B:=udW q (le_refl 0)
 have C:=ui6 q ht
 have D:=udy q (le_refl 0)
 have R:=ueb q band.cap
 have E:=udX q b.p9
 have _Y:=udY q b.p16
 have AD:=uiN q b.p16
 have S:=ud3 q b.p8
 have AU:=ujf q b.p13
 have AK:=uhS q b.p13
 have O:=ueI q band.xx
 have L:=ueC q b.p14
 have AV:=ug5 q rfl
 have AL:=uqA q b.hz
 have G:=udh q b.n0
 have AE:=ueh q b.n1
 have V:=udt q b.n3
 have AM:=Jos q gate.extra359
 have AW:=JjU q gate.extra376
 have _Z:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AA:=kvh q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=kvS q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AX:=kvB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have M:=kvU q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=kvV q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=kvW q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AB:=ksn q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kso q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AN:=ksp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AO:=ksq q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AQ:=JQD q geo.tr.1
 have AG:=JrF q geo.tr.1
 have AR:=Jsv q geo.tr.2
 have AY:=JsF q geo.tr.2
 have AZ:=wlM q band
 have BA:=yHH q band
 have BB:=yHI q band
 have AH:=yHJ q band
 have BC:=yHK q band
 have BD:=yA5 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYe (z:=q) N AS I A J F (ugA q bad) B C D R E (ubz q pos) AD S AU AL AM _Z AA T M AQ
  ·exact YYf (z:=q) AJ N P K H I A F (ugA q bad) AC B C D E S L AA T M AB BA
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYo (z:=q) AS I A J F (ugS q bad) B C D E (ubz q pos) AD S AU L AL V AW AA T AB AQ
  ·exact YYp (z:=q) P K H I A F (ugS q bad) AC B C D E S O L AL V AW AA T AB AN AH
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYm (z:=q) N K I A J F (uf9 q a9) B C D E (ubz q pos) AD O G AE _Z M U AF BB AG AY
  ·exact YYn (z:=q) N P K H I A F (uf9 q a9) AC B C D E S O L G AE _Z M U AF AZ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYi (z:=q) Q (JoS q bad) P K H A J F B C D R E (ubz q pos) S L G V T W
  ·exact YYj (z:=q) Q (JoS q bad) P K H I _X A J F B C D R E _Y L G V T W
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYs (z:=q) AP Q N P K H A J F (ugL q bad) B C D R E (ubz q pos) S O G M U
  ·exact YYt (z:=q) AP Q N P K H I A F (ugL q bad) B C D R E S O L G M U
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYk (z:=q) Q P K H A J F (ugK q a8) B C D R E (ubz q pos) S L G V T W
  ·exact YYl (z:=q) Q P K H I _X A J F (ugK q a8) B C D R E _Y L G V T W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYy (z:=q) Q P K H A J F (ugJ q bad) B C D R E (ubz q pos) S L G V T W
  ·exact YYz (z:=q) Q P K H I _X A J F (ugJ q bad) B C D R E _Y L G V T W
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYq (z:=q) AJ K I A J F (ugC q a7) B C D E (ubz q pos) AD L G _Z T M AB BC AG AR
  ·exact YYr (z:=q) AJ P K H I A F (ugC q a7) AC B C D E S O L G _Z T M AB AN AH
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYu (z:=q) Q N H I _X A J (ugE q bad) B C D (ukz q fee pos) E (ubz q pos) _Y O G AA M U W
  ·exact YYv (z:=q) Q N H _X AI A J F (ugE q bad) B C D E _Y AK O G V AA AX U W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0O (z:=q) AT N H I _X A J (ugB q bad) B C D (ukz q fee pos) E (ubz q pos) _Y O G V M U
  ·exact k0P (z:=q) AT N H I _X AI A J F (ugB q bad) B C D E _Y AK O G V M U
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYw (z:=q) N K I A J F (ulD q ab) B C D R E (ubz q pos) AD O L AV G AE AM _Z M U AF AO BD AG AR
  ·exact YYx (z:=q) N P K H I A F (ulD q ab) AC B C D E S O L AV G AE AM _Z M U AF AO AH
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYg (z:=q) Q N H I _X A J F (ugj q ai) B C D R E (ubz q pos) _Y O G M U W
  ·exact YYh (z:=q) Q N H _X AI A J F (ugj q ai) B C D R E _Y AK O G AX M U W
theorem kTj {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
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
 have AA:=JrN q gate.crossFour68
 have Q:=Jg3 q gate.short41b
 have K:=Jsq q fine512
 have E:=udf q b.p15
 have AI:=yIZ q r.hb
 have F:=udr q b.p10
 have U:=uen q r.r4
 have V:=ueo q b.p11
 have I:=ueR q b.p17
 have W:=ueE q r.r6
 have A:=um3 q cut
 have J:=un3 q mn
 have B:=yAt q tFee
 have _X:=uej q band.cc
 have R:=udW q r.dn
 have AB:=uf5 q r.tn
 have S:=ugu q r.ht
 have L:=udy q r.un
 have AC:=ufd q r.ha
 have M:=ueb q band.cap
 have AE:=ufe q r.sn
 have C:=udX q b.p9
 have _Y:=udY q b.p16
 have T:=ud3 q b.p8
 have N:=ueC q b.p14
 have G:=udh q b.n0
 have H:=ueh q b.n1
 have O:=udt q b.n3
 have D:=kvh q prices
 have AF:=kvB q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kj5 (z:=q) AA Q K E AI U A J B (ugD q bad) S L AC AE C (ubz q pos) G H O D AF
  ·exact kj6 (z:=q) AA Q K E AI U V W A B (ugD q bad) _X S L AC AE C _Y G H O D AF
 ·by_contra! bad
  exact kj3 (z:=q) Q K E F V I A B (ugb q bad) R AB L M C T N H O D
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have tFee:=tight rfl
  norm_num at tFee
  have fine512:=band.fine512 (by decide)
  have ai:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have Q:=Jg3 q gate.short41b
  have K:=Jsq q fine512
  have AS:=urv q r.r2
  have E:=udf q b.p15
  have F:=udr q b.p10
  have AY:=ug9 q b.p12
  have V:=ueo q b.p11
  have I:=ueR q b.p17
  have A:=um3 q cut
  have J:=un3 q mn
  have B:=yAt q tFee
  have _X:=uej q band.cc
  have R:=udW q r.dn
  have AO:=ujr q ai
  have AB:=uf5 q r.tn
  have L:=udy q r.un
  have M:=ueb q band.cap
  have C:=udX q b.p9
  have AH:=uiN q b.p16
  have T:=ud3 q b.p8
  have AZ:=ujf q b.p13
  have BA:=ueI q band.xx
  have N:=ueC q b.p14
  have AQ:=ug5 q rfl
  have G:=udh q b.n0
  have H:=ueh q b.n1
  have O:=udt q b.n3
  have D:=kvh q prices
  have P:=kvA q prices
  have AF:=kvB q prices
  have _Z:=kvT q prices
  have BD:=kvU q prices
  have BE:=kvV q prices
  have BF:=kvW q prices
  have AR:=JQD q geo.tr.1
  have AW:=yGf q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kj7 (z:=q) Q AS E F AY V I A J B R AO AB L M C (ubz q pos) AH T AZ N AQ H D P AF _Z AR (Joo q ⟨ht,bad⟩)
  ·exact kj8 (z:=q) Q K E F V I A J B _X R AO AB L M C T BA N AQ G H O D P _Z BD BE BF AW (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine512:=band.fine512 (by decide)
   have AK:=Jli q failB
   have K:=Jsq q fine512
   have E:=udf q b.p15
   have AJ:=ue8 q r.r3
   have F:=udr q b.p10
   have AG:=ud8 q r.r0
   have U:=uen q r.r4
   have I:=ueR q b.p17
   have W:=ueE q r.r6
   have A:=um3 q cut
   have J:=un3 q mn
   have B:=yAt q tFee
   have AL:=uft q a7
   have _X:=uej q band.cc
   have AM:=uiY q bound
   have AN:=uid q gm
   have S:=ugu q r.ht
   have AC:=ufd q r.ha
   have AD:=ug3 q jn
   have M:=ueb q band.cap
   have AP:=umJ q ln
   have AE:=ufe q r.sn
   have C:=udX q b.p9
   have _Y:=udY q b.p16
   have AH:=uiN q b.p16
   have N:=ueC q b.p14
   have G:=udh q b.n0
   have H:=ueh q b.n1
   have BB:=Jos q gate.extra359
   have D:=kvh q prices
   have P:=kvA q prices
   have _Z:=kvT q prices
   have AT:=wlW q band
   have AU:=JrF q geo.tr.1
   have AV:=Jsv q geo.tr.2
   have AX:=yGg q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,ab,bad4,bad5,a9,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kj9 (z:=q) (JQJ q ab) (Jss q a9) AK K AJ F U I A J B AL AM AN S AC AD M AP AE C (ubz q pos) AH G H BB D P _Z AX AU AV
   ·exact kja (z:=q) (JQJ q ab) (Jss q a9) AK K E AJ F AG U W A B AL _X AM AN AD AP C _Y N G H D P _Z AT
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have AA:=JrN q gate.crossFour68
   have E:=udf q b.p15
   have F:=udr q b.p10
   have AG:=ud8 q r.r0
   have I:=ueR q b.p17
   have W:=ueE q r.r6
   have A:=um3 q cut
   have J:=un3 q mn
   have B:=yAt q tFee
   have R:=udW q r.dn
   have S:=ugu q r.ht
   have L:=udy q r.un
   have AD:=ug3 q jn
   have M:=ueb q band.cap
   have C:=udX q b.p9
   have _Y:=udY q b.p16
   have T:=ud3 q b.p8
   have N:=ueC q b.p14
   have G:=udh q b.n0
   have O:=udt q b.n3
   have D:=kvh q prices
   have P:=kvA q prices
   have BC:=kvS q prices
   by_contra! bad
   exact kj4 (z:=q) AA E F AG I W A J B (ugM q bad) R S L AD M C _Y T N G O D P BC
theorem kTi {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have triple:=band.triple64x73 rfl
 have AO:=JQP q gate.crossPlus73
 have AY:=JrI q gate.crossFour73
 have AR:=JsB q gate.cross3
 have T:=JsA q gate.crossEven73
 have AB:=Jg3 q gate.short41b
 have AG:=Jst q gate.wr72
 have E:=JsE q triple
 have J:=udf q b.p15
 have K:=udr q b.p10
 have AJ:=ug9 q b.p12
 have A:=ueo q b.p11
 have AK:=uwd q b.r2
 have F:=ueR q b.p17
 have O:=uiy q b.r0
 have AU:=uoP q b.r1
 have AL:=uiz q b.r3
 have G:=ume q cut
 have V:=uph q mn
 have _Z:=usm q cutX
 have H:=yAp q tFee
 have W:=uej q band.cc
 have B:=udW q (le_refl 0)
 have AV:=uf5 q (le_refl 0)
 have I:=ui6 q ht
 have C:=udy q (le_refl 0)
 have P:=ueb q band.cap
 have D:=udX q b.p9
 have Q:=udY q b.p16
 have AM:=uiN q b.p16
 have R:=ud3 q b.p8
 have BD:=ujf q b.p13
 have AN:=uhS q b.p13
 have AC:=ueI q band.xx
 have AD:=ueC q b.p14
 have AA:=ug5 q rfl
 have M:=udh q b.n0
 have BE:=ueh q b.n1
 have N:=udt q b.n3
 have AE:=Jos q gate.extra359
 have AW:=JjU q gate.extra376
 have AH:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have S:=kvC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have L:=kvX q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=ktk q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AX:=ktl q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _X:=ksr q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have _Y:=kss q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AI:=kst q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AP:=ksu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AZ:=JQD q geo.tr.1
 have AQ:=JQQ q band
 have BA:=JXF q geo.tr.2
 have BB:=JrF q geo.tr.1
 have AS:=JsF q geo.tr.2
 have AF:=v74 q band
 have AT:=vt0 q band
 have BC:=yHL q geo.tr.1
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYA (z:=q) AO AG E J K A F G _Z H (ugA q bad) B I C P D (ubz q pos) R AA S L _X
  ·exact YYB (z:=q) AO AG E J K A F G H (ugA q bad) W B I C P D R AC AA S L _X
 constructor
 ·by_contra! bad
  exact YYK (z:=q) AB E J K A F G H (ugS q bad) W B I C P D R N S AI
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYI (z:=q) E J K AJ A AK F O G V _Z H (uf9 q a9) W B I C P (ukz q fee pos) D (ubz q pos) Q AM R AC AD AA M AE AH S U _X AF AT AZ AS
  ·exact YYJ (z:=q) E J K A F G _Z H (uf9 q a9) W B I C P D R AC AD AA M AE AH S U _X AF AT
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYE (z:=q) T (JoS q bad) E J K A F G H B I C P D (ubz q pos) R M N L _Y
  ·exact YYF (z:=q) T (JoS q bad) E J K A F O G H W B I C P D Q M N L _Y
 ·exact paidArea
 ·by_contra! bad
  exact k1i (z:=q) AY T E J K A F G H (ugL q bad) W B C P D R M S L U
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYG (z:=q) T E J K A F G H (ugK q a8) B I C P D (ubz q pos) R M N L _Y
  ·exact YYH (z:=q) T E J K A F O G H (ugK q a8) W B I C P D Q M N L _Y
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1n (z:=q) T E J K A F G H (ugJ q bad) B I C P D (ubz q pos) R M N L _Y
  ·exact k1o (z:=q) T E J K A F O G H (ugJ q bad) W B I C P D Q M N L _Y
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYL (z:=q) AB AG E J K AJ A AK F O AU G V _Z H (ugC q a7) B I C D (ubz q pos) Q AM AD AA AE AW S L U _X AF AQ BB AS
  ·exact k1h (z:=q) AB AG E J K AJ A AK F O AU G V _Z H (ugC q a7) W B I C D Q AM R BD AC AD AA AE AW S L U _X AF AQ BC BA
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1j (z:=q) AR T E A F O G V (ugE q bad) B C (ukz q fee pos) D (ubz q pos) Q M N S L U
  ·exact k1k (z:=q) AR T E A F O AL G V H (ugE q bad) B C D Q AN M N S L U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0Q (z:=q) AB E A F O G V _Z (ugB q bad) B AV C (ukz q fee pos) D (ubz q pos) Q N S AX AI
  ·exact k0R (z:=q) AB E A F O AL G V _Z H (ugB q bad) B AV C D Q AN N S AX AI
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1l (z:=q) E J K A G V _Z H (ulD q ab) B I C D (ubz q pos) R AA M AE AH L U _X AP
  ·exact k1m (z:=q) AO E J K A F H (ulD q ab) W B I C D R AC AD AA M BE AH U _X AP
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYC (z:=q) T E A F O G V H (ugj q ai) B I C D (ubz q pos) Q M N L U _Y
  ·exact YYD (z:=q) T E A F O AL G V H (ugj q ai) B I C D Q AN M N L U _Y
theorem kTh {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have triple:=band.triple64x73 rfl
 have BI:=JXH q gate.cross15
 have V:=Jg3 q gate.short41b
 have F:=JsE q triple
 have A:=udf q b.p15
 have L:=ue8 q r.r3
 have S:=udr q b.p10
 have N:=ud8 q r.r0
 have O:=uen q r.r4
 have AL:=ueo q b.p11
 have T:=ueR q b.p17
 have U:=ueE q r.r6
 have B:=ume q cut
 have AD:=uph q mn
 have AE:=usm q cutX
 have C:=yAp q tFee
 have D:=uej q band.cc
 have W:=udW q r.dn
 have _X:=uf5 q r.tn
 have AH:=ugu q r.ht
 have H:=udy q r.un
 have _Y:=ufd q r.ha
 have AA:=ufe q r.sn
 have E:=udX q b.p9
 have AB:=udY q b.p16
 have P:=ud3 q b.p8
 have G:=ueI q band.xx
 have Q:=udh q b.n0
 have I:=ueh q b.n1
 have J:=udt q b.n3
 have AW:=Jos q gate.extra359
 have AC:=kvC q prices
 have AN:=kwc q prices
 have AJ:=ktk q prices
 have BB:=ktK q prices
 have K:=JQQ q band
 have M:=JY7 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kje (z:=q) F A L N O U B AD AE C (ugD q bad) D AH H _Y AA (ukz q fee pos) E (ubz q pos) AB Q I J AW AC AN AJ BB M K
  ·exact kjf (z:=q) F A L N O U B C (ugD q bad) D AH H _Y AA E AB G Q I J AW AC AN AJ BB M K
 ·by_contra! bad
  exact kjb (z:=q) BI V F A S AL T B C (ugb q bad) D W _X H E P G I J AC AN
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have cutX:=(band.cut64x73 rfl).2
  have tFee:=tight rfl
  norm_num at tFee
  have triple:=band.triple64x73 rfl
  have aj:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have V:=Jg3 q gate.short41b
  have F:=JsE q triple
  have A:=udf q b.p15
  have S:=udr q b.p10
  have AL:=ueo q b.p11
  have T:=ueR q b.p17
  have B:=ume q cut
  have AD:=uph q mn
  have AE:=usm q cutX
  have C:=yAp q tFee
  have D:=uej q band.cc
  have W:=udW q r.dn
  have AR:=ujr q aj
  have _X:=uf5 q r.tn
  have H:=udy q r.un
  have _Z:=ueb q band.cap
  have E:=udX q b.p9
  have AM:=uiN q b.p16
  have P:=ud3 q b.p8
  have G:=ueI q band.xx
  have AV:=ug5 q rfl
  have Q:=udh q b.n0
  have I:=ueh q b.n1
  have J:=udt q b.n3
  have AC:=kvC q prices
  have AK:=ktl q prices
  have R:=ktm q prices
  have BC:=ktL q prices
  have BD:=JQD q geo.tr.1
  have K:=JQQ q band
  have BG:=JsF q geo.tr.2
  have M:=JY7 q band
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjg (z:=q) V F A S AL T B AD AE C D W AR _X H _Z (ukz q fee pos) E (ubz q pos) AM P G AV Q I J AC AK R BC M K BD BG (Joo q ⟨ht,bad⟩)
  ·exact kjh (z:=q) V F A S AL T B C D W AR _X H _Z E P G AV Q I J AC AK R BC M K (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have triple:=band.triple64x73 rfl
   have AF:=Jli q failB
   have F:=JsE q triple
   have A:=udf q b.p15
   have L:=ue8 q r.r3
   have N:=ud8 q r.r0
   have O:=uen q r.r4
   have U:=ueE q r.r6
   have B:=ume q cut
   have C:=yAp q tFee
   have AG:=uft q a7
   have D:=uej q band.cc
   have AP:=uiY q bound
   have AQ:=uid q gm
   have _X:=uf5 q r.tn
   have _Y:=ufd q r.ha
   have AU:=ug3 q jn
   have _Z:=ueb q band.cap
   have AI:=uge q lm
   have AA:=ufe q r.sn
   have E:=udX q b.p9
   have AB:=udY q b.p16
   have P:=ud3 q b.p8
   have G:=ueI q band.xx
   have I:=ueh q b.n1
   have J:=udt q b.n3
   have R:=ktm q prices
   by_contra! bad
   obtain ⟨a8,bad1,bad2,ai,bad4,bad5,a9,ab⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kji (z:=q) (JQJ q ai) (Jss q a9) (Jsw q ab) AF F A L N O B C AG D AP AQ _X AU _Z AI E (ubz q pos) P G I J R
   ·exact kjj (z:=q) (JQJ q ai) (Jss q a9) (Jsw q ab) AF F A L N O U B C AG D AP AQ _X _Y AU _Z AI AA E AB G I J R
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have tFee:=tight rfl
   norm_num at tFee
   have triple:=band.triple64x73 rfl
   have AF:=Jli q failB
   have V:=Jg3 q gate.short41b
   have AY:=JsC q fit.area
   have F:=JsE q triple
   have A:=udf q b.p15
   have L:=ue8 q r.r3
   have S:=udr q b.p10
   have N:=ud8 q r.r0
   have O:=uen q r.r4
   have T:=ueR q b.p17
   have U:=ueE q r.r6
   have B:=ume q cut
   have AD:=uph q mn
   have AE:=usm q cutX
   have C:=yAp q tFee
   have AO:=unh q r.bn
   have AG:=uft q a7
   have D:=uej q band.cc
   have W:=udW q r.dn
   have AS:=ulq q jt
   have AH:=ugu q r.ht
   have H:=udy q r.un
   have AT:=uiE q gn
   have _Y:=ufd q r.ha
   have _Z:=ueb q band.cap
   have AI:=uge q lm
   have AA:=ufe q r.sn
   have E:=udX q b.p9
   have AB:=udY q b.p16
   have AM:=uiN q b.p16
   have P:=ud3 q b.p8
   have G:=ueI q band.xx
   have BH:=ueC q b.p14
   have Q:=udh q b.n0
   have AX:=JjU q gate.extra376
   have AZ:=kvX q prices
   have AJ:=ktk q prices
   have AK:=ktl q prices
   have BA:=ktJ q prices
   have R:=ktm q prices
   have K:=JQQ q band
   have BE:=JrF q geo.tr.1
   have BF:=Jsv q geo.tr.2
   have M:=JY7 q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjc (z:=q) AF V AY F A L S N O T U B AD AE C (ugM q bad) AO AG D W AS AH H AT _Y _Z AI AA E (ubz q pos) AB AM G Q AX AZ AJ AK BA R M K BE BF
   ·exact kjd (z:=q) AF V AY F A L S N O T U B C (ugM q bad) AO AG D W AS AH H AT _Y AI AA E AB P G BH Q AX AZ AJ AK BA R M K
theorem kTk {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have _Y:=JsA q gate.crossEven73
 have AC:=Jg3 q gate.short41b
 have AM:=Jst q gate.wr72
 have I:=Jsq q fine512
 have J:=udf q b.p15
 have K:=udr q b.p10
 have A:=ueo q b.p11
 have M:=ueR q b.p17
 have Q:=uiy q b.r0
 have AF:=uiz q b.r3
 have B:=um4 q cut
 have D:=unM q mn
 have _Z:=yIB q mFee
 have E:=udW q (le_refl 0)
 have V:=uf5 q (le_refl 0)
 have W:=ui6 q ht
 have F:=udy q (le_refl 0)
 have AN:=ueb q band.cap
 have G:=udX q b.p9
 have R:=udY q b.p16
 have S:=ud3 q b.p8
 have AG:=uhS q b.p13
 have _X:=ueI q band.xx
 have L:=ueC q b.p14
 have AO:=ug5 q rfl
 have H:=udh q b.n0
 have T:=ueh q b.n1
 have O:=udt q b.n3
 have AD:=Jos q gate.extra359
 have AE:=JrL q gate.extra400
 have AA:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have N:=kt6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=kt4 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AB:=kto q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AP:=kt8 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=ks0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AH:=ks1 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AI:=ksv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AJ:=ksw q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AK:=J_8 q band
 have AL:=y68 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ8 (z:=q) I J K A B D (ugA q bad) (ujP q gFee pos) E V F G (ubz q pos) S L H AA N P
  ·exact YZ9 (z:=q) I J K A M Q B D (ugA q bad) (ujQ q gFee neg) E V F G R L H AA N P
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZg (z:=q) AC J K A M B D (ugS q bad) (ujP q gFee pos) E F AN G S L H O N AH
  ·exact YZh (z:=q) AC J K A M Q B D (ugS q bad) (ujQ q gFee neg) E F AN G R L H O N AH
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1p (z:=q) AM I J K A B D _Z (uf9 q a9) (ujP q gFee pos) E V W F G (ubz q pos) S H T P AB AL
  ·exact k1q (z:=q) I J K A M Q B D _Z (uf9 q a9) (ujQ q gFee neg) E V W F G R S L H T AA N P AB AK
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZc (z:=q) _Y I (JoS q bad) J K A B D (ujP q gFee pos) E W F G (ubz q pos) S _X L H O N U
  ·exact YZd (z:=q) _Y I (JoS q bad) J K A M Q B D (ujQ q gFee neg) E W F G R _X L H O N U
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZi (z:=q) I J K A B D (ujP q gFee pos) (ugL q bad) E V F G (ubz q pos) S L H T AD AE P
  ·exact YZj (z:=q) I J K A M Q B D (ujQ q gFee neg) (ugL q bad) E V F G R L H T AD AE P
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZe (z:=q) _Y I J K A B D (ujP q gFee pos) (ugK q a8) E W F G (ubz q pos) S _X L H O N U
  ·exact YZf (z:=q) _Y I J K A M Q B D (ujQ q gFee neg) (ugK q a8) E W F G R _X L H O N U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZk (z:=q) _Y I J K A B D (ugJ q bad) (ujP q gFee pos) E W F G (ubz q pos) S _X L H O N U
  ·exact YZl (z:=q) _Y I J K A M Q B D (ugJ q bad) (ujQ q gFee neg) E W F G R _X L H O N U
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZo (z:=q) I J K A B D (ujP q gFee pos) (ugC q a7) E V F G (ubz q pos) S L H AA N P
  ·exact YZp (z:=q) I J K A M Q B D (ujQ q gFee neg) (ugC q a7) E V F G R L H AA N P
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1r (z:=q) _Y I A M Q B D _Z (ujP q gFee pos) (ugE q bad) E F G (ubz q pos) R _X H T O P AB U
  ·exact k1s (z:=q) _Y I A M Q AF B D _Z (ujQ q gFee neg) (ugE q bad) E F G R AG _X H T O P AB U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZm (z:=q) AC I J K A M Q B D (ujP q gFee pos) (ugB q bad) E F G R H T O N AP
  ·exact YZn (z:=q) AC I A M Q AF B D (ujQ q gFee neg) (ugB q bad) E F G R AG H T O N AP
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1t (z:=q) AM I J K A B D _Z (ujP q gFee pos) (ulD q ab) E V W F G (ubz q pos) S AO H T AD P AB AI AJ AL
  ·exact k1u (z:=q) I J K A M B D _Z (ujQ q gFee neg) (ulD q ab) E V W F G S L AO H T AD AA P AB AI AJ AK
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZa (z:=q) I A M B D (ujP q gFee pos) (ugj q ai) E F G (ubz q pos) S _X L H T O AE P U
  ·exact YZb (z:=q) I A M Q AF B D (ujQ q gFee neg) (ugj q ai) E F G R AG _X L H T O AE P U
theorem kTl {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have AP:=JrN q gate.crossFour68
 have AH:=Jg3 q gate.short41b
 have O:=Jsq q fine512
 have E:=udf q b.p15
 have M:=ue8 q r.r3
 have S:=udr q b.p10
 have AB:=ud8 q r.r0
 have T:=uen q r.r4
 have AC:=ueo q b.p11
 have U:=ueR q b.p17
 have _X:=ueE q r.r6
 have A:=um4 q cut
 have F:=unM q mn
 have G:=udW q r.dn
 have I:=uf5 q r.tn
 have AT:=ugu q r.ht
 have J:=udy q r.un
 have BC:=ujs q r.ixn
 have _Y:=ufd q r.ha
 have V:=ueb q band.cap
 have _Z:=ufe q r.sn
 have B:=udX q b.p9
 have AA:=udY q b.p16
 have W:=ud3 q b.p8
 have D:=ueC q b.p14
 have H:=udh q b.n0
 have K:=ueh q b.n1
 have L:=udt q b.n3
 have AG:=kt6 q prices
 have R:=kt4 q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kij (z:=q) AP AH O E M T A F (ujP q gFee pos) (ugD q bad) AT J _Y _Z B (ubz q pos) D H K L R
  ·exact kik (z:=q) AP AH O E M AB T _X A F (ujQ q gFee neg) (ugD q bad) AT J _Y _Z B AA D H K L R
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kit (z:=q) AH E S AC U A F (ugb q bad) (ujP q gFee pos) G I J V B W D K L AG
  ·exact kiu (z:=q) AH E S AC U _X A F (ugb q bad) (ujQ q gFee neg) G I J BC V B AA D K L AG
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine512:=band.fine512 (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have O:=Jsq q fine512
  have AL:=urv q r.r2
  have E:=udf q b.p15
  have S:=udr q b.p10
  have AM:=ug9 q b.p12
  have AC:=ueo q b.p11
  have U:=ueR q b.p17
  have A:=um4 q cut
  have F:=unM q mn
  have N:=yIB q mFee
  have G:=udW q r.dn
  have BB:=ujr q ab
  have I:=uf5 q r.tn
  have J:=udy q r.un
  have V:=ueb q band.cap
  have B:=udX q b.p9
  have AN:=uiN q b.p16
  have W:=ud3 q b.p8
  have AO:=ujf q b.p13
  have P:=ueI q band.xx
  have D:=ueC q b.p14
  have BE:=ug5 q rfl
  have H:=udh q b.n0
  have K:=ueh q b.n1
  have L:=udt q b.n3
  have Q:=ktn q duo
  have R:=kt4 q prices
  have AI:=kto q duo
  have BF:=kt8 q prices
  have AJ:=yzw q band
  have AK:=JQD q geo.tr.1
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjm (z:=q) O AL E S AM AC U A F N (ujP q gFee pos) G I J V B (ubz q pos) AN W AO P D H K L Q R AI AK (Joo q ⟨ht,bad⟩)
  ·exact kjn (z:=q) O E S AC U A F N (ujQ q gFee neg) G BB I J B W P D BE H K L Q R AI BF AJ (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AD:=Jli q failB
   have O:=Jsq q fine512
   have AL:=urv q r.r2
   have E:=udf q b.p15
   have M:=ue8 q r.r3
   have S:=udr q b.p10
   have AX:=uz4 q r.r5
   have AM:=ug9 q b.p12
   have AB:=ud8 q r.r0
   have T:=uen q r.r4
   have U:=ueR q b.p17
   have _X:=ueE q r.r6
   have A:=um4 q cut
   have F:=unM q mn
   have N:=yIB q mFee
   have AE:=uft q a7
   have AZ:=uej q band.cc
   have G:=udW q r.dn
   have AR:=uiY q bound
   have BA:=uid q gm
   have I:=uf5 q r.tn
   have _Y:=ufd q r.ha
   have AV:=ug3 q jn
   have BD:=umJ q ln
   have AF:=uge q lm
   have _Z:=ufe q r.sn
   have B:=udX q b.p9
   have AA:=udY q b.p16
   have AN:=uiN q b.p16
   have W:=ud3 q b.p8
   have AO:=ujf q b.p13
   have P:=ueI q band.xx
   have D:=ueC q b.p14
   have H:=udh q b.n0
   have K:=ueh q b.n1
   have L:=udt q b.n3
   have Q:=ktn q duo
   have R:=kt4 q prices
   have AI:=kto q duo
   have AJ:=yzw q band
   have AK:=JQD q geo.tr.1
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,a9,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjo (z:=q) (Jsz q a9) AD O AL M AX AM U A F N (ujP q gFee pos) AE G AR I _Y AV AF _Z B (ubz q pos) AN W AO P D H K L Q R AK
   ·exact kjp (z:=q) (Jsz q a9) AD O E M S AB T _X A N (ujQ q gFee neg) AE AZ G AR BA I AV BD AF B AA W P D H K L Q R AI AJ
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AD:=Jli q failB
   have AQ:=Jst q gate.wr72
   have AW:=JsC q fit.area
   have E:=udf q b.p15
   have M:=ue8 q r.r3
   have AB:=ud8 q r.r0
   have T:=uen q r.r4
   have _X:=ueE q r.r6
   have A:=um4 q cut
   have F:=unM q mn
   have N:=yIB q mFee
   have AY:=unh q r.bn
   have AE:=uft q a7
   have G:=udW q r.dn
   have I:=uf5 q r.tn
   have AS:=ulq q jt
   have J:=udy q r.un
   have AU:=uiE q gn
   have _Y:=ufd q r.ha
   have V:=ueb q band.cap
   have AF:=uge q lm
   have _Z:=ufe q r.sn
   have B:=udX q b.p9
   have AA:=udY q b.p16
   have P:=ueI q band.xx
   have D:=ueC q b.p14
   have H:=udh q b.n0
   have AG:=kt6 q prices
   have Q:=ktn q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjk (z:=q) AD AQ AW E M T A F N (ujP q gFee pos) (ugM q bad) AY AE G I AS J AU V AF B P D H AG Q
   ·exact kjl (z:=q) AD AQ AW E M AB T _X A F N (ujQ q gFee neg) (ugM q bad) AE G AS J AU _Y V AF _Z B AA P D H AG Q
theorem kTm {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have _X:=JsA q gate.crossEven73
 have AI:=JXw q gate.short63
 have AJ:=Jg3 q gate.short41b
 have I:=Jsq q fine512
 have K:=udf q b.p15
 have J:=udr q b.p10
 have AS:=ug9 q b.p12
 have H:=ueo q b.p11
 have L:=ueR q b.p17
 have P:=uiy q b.r0
 have AD:=uiz q b.r3
 have A:=um4 q cut
 have B:=unM q mn
 have AK:=ury q ri
 have D:=udW q (le_refl 0)
 have U:=uf5 q (le_refl 0)
 have _Y:=ui6 q ht
 have E:=udy q (le_refl 0)
 have AE:=ueb q band.cap
 have F:=udX q b.p9
 have Q:=udY q b.p16
 have AL:=uiN q b.p16
 have V:=ud3 q b.p8
 have AV:=ujf q b.p13
 have AF:=uhS q b.p13
 have S:=ueI q band.xx
 have M:=ueC q b.p14
 have AW:=ug5 q rfl
 have AX:=uqA q b.hz
 have G:=udh q b.n0
 have W:=ueh q b.n1
 have O:=udt q b.n3
 have AB:=Jos q gate.extra359
 have AC:=JrL q gate.extra400
 have _Z:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have R:=kt6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have N:=kt4 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=kt8 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AM:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have T:=ks0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AG:=ks1 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AN:=ksx q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AO:=ksy q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AP:=yAi q band
 have AQ:=JQD q geo.tr.1
 have AR:=Jsv q geo.tr.2
 have AT:=y1g q band
 have AU:=JZV q geo.tr.1
 have AH:=yA2 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ8 (z:=q) I K J H A B (ugA q bad) (ujP q gFee pos) D U E F (ubz q pos) V M G _Z R N
  ·exact YZ9 (z:=q) I K J H L P A B (ugA q bad) (ujQ q gFee neg) D U E F Q M G _Z R N
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZg (z:=q) AJ K J H L A B (ugS q bad) (ujP q gFee pos) D E AE F V M G O R AG
  ·exact YZh (z:=q) AJ K J H L P A B (ugS q bad) (ujQ q gFee neg) D E AE F Q M G O R AG
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1v (z:=q) I K J AS H L A B (uf9 q a9) (ujP q gFee pos) D U E F (ubz q pos) AL V AV AX G W AB _Z N AA AH AQ
  ·exact k1w (z:=q) I K J H L P A B (ujQ q gFee neg) D U E F Q G W _Z N AA (JXC q bad) AH
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZc (z:=q) _X I (JoS q bad) K J H A B (ujP q gFee pos) D _Y E F (ubz q pos) V S M G O R T
  ·exact YZd (z:=q) _X I (JoS q bad) K J H L P A B (ujQ q gFee neg) D _Y E F Q S M G O R T
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZi (z:=q) I K J H A B (ujP q gFee pos) (ugL q bad) D U E F (ubz q pos) V M G W AB AC N
  ·exact YZj (z:=q) I K J H L P A B (ujQ q gFee neg) (ugL q bad) D U E F Q M G W AB AC N
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZe (z:=q) _X I K J H A B (ujP q gFee pos) (ugK q a8) D _Y E F (ubz q pos) V S M G O R T
  ·exact YZf (z:=q) _X I K J H L P A B (ujQ q gFee neg) (ugK q a8) D _Y E F Q S M G O R T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZk (z:=q) _X I K J H A B (ugJ q bad) (ujP q gFee pos) D _Y E F (ubz q pos) V S M G O R T
  ·exact YZl (z:=q) _X I K J H L P A B (ugJ q bad) (ujQ q gFee neg) D _Y E F Q S M G O R T
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1x (z:=q) AI I K J H A B (ujP q gFee pos) (ugC q a7) D U E F (ubz q pos) V M G R N
  ·exact k1y (z:=q) AI I K J H L P A B (ujQ q gFee neg) (ugC q a7) D U E F Q M G R N
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1z (z:=q) _X I H L P A B (ujP q gFee pos) (ugE q bad) AK D E F (ubz q pos) Q S G O R N T
  ·exact k1A (z:=q) _X I H L P AD A B (ujQ q gFee neg) (ugE q bad) AK D E AE F Q AF S G O N T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0S (z:=q) I K J H L P A B (ujP q gFee pos) (ugB q bad) D E F Q G W O N AA AM
  ·exact k0T (z:=q) I H L P AD A B (ujQ q gFee neg) (ugB q bad) D E F Q AF G W O N AA AM
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have aj:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1B (z:=q) I J L A B (ujP q gFee pos) (uhR q aj) D U E F (ubz q pos) AL M G W _Z N AA AP AU AR
  ·exact k1C (z:=q) I K J H L A B (yAu q mFee neg) (ujQ q gFee neg) (ulD q ab) D U _Y E F V S AW G W AB _Z N AA AN AO AT
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZa (z:=q) I H L A B (ujP q gFee pos) (ugj q ai) D E F (ubz q pos) V S M G W O AC N T
  ·exact YZb (z:=q) I H L P AD A B (ujQ q gFee neg) (ugj q ai) D E F Q AF S M G W O AC N T
theorem kTn {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a9:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have AZ:=JrN q gate.crossFour68
 have AF:=Jg3 q gate.short41b
 have N:=Jsq q fine512
 have E:=udf q b.p15
 have _Z:=ue8 q r.r3
 have K:=udr q b.p10
 have AQ:=ud8 q r.r0
 have AE:=uen q r.r4
 have S:=ueo q b.p11
 have M:=ueR q b.p17
 have Q:=ueE q r.r6
 have A:=um4 q cut
 have B:=unM q mn
 have F:=udW q r.dn
 have V:=uf5 q r.tn
 have BC:=ugu q r.ht
 have H:=udy q r.un
 have AG:=ujs q r.ixn
 have AH:=ufd q r.ha
 have AW:=ueb q band.cap
 have AI:=ufe q r.sn
 have D:=udX q b.p9
 have R:=udY q b.p16
 have _Y:=ud3 q b.p8
 have T:=ueC q b.p14
 have G:=udh q b.n0
 have I:=ueh q b.n1
 have O:=udt q b.n3
 have J:=kt4 q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kij (z:=q) AZ AF N E _Z AE A B (ujP q gFee pos) (ugD q bad) BC H AH AI D (ubz q pos) T G I O J
  ·exact kik (z:=q) AZ AF N E _Z AQ AE Q A B (ujQ q gFee neg) (ugD q bad) BC H AH AI D R T G I O J
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjq (z:=q) AF E K S M A B (ugb q bad) (ujP q gFee pos) F V H AW D _Y T I O J
  ·exact kjr (z:=q) AF E K S M Q A B (ugb q bad) (ujQ q gFee neg) F V H AG AW D R T I O J
 ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
  cases mode with
  | e =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ak,ab,aj⟩:=js
   norm_num at cashmin
   have boundJB:JB+4096<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have N:=Jsq q fine512
   have AC:=urv q r.r2
   have E:=udf q b.p15
   have K:=udr q b.p10
   have AD:=ug9 q b.p12
   have S:=ueo q b.p11
   have M:=ueR q b.p17
   have Q:=ueE q r.r6
   have A:=um4 q cut
   have B:=unM q mn
   have AS:=ury q ri
   have AU:=u3s q boostT
   have F:=udW q r.dn
   have AM:=ujr q a8
   have V:=uf5 q r.tn
   have H:=udy q r.un
   have AG:=ujs q r.ixn
   have D:=udX q b.p9
   have R:=udY q b.p16
   have AJ:=uiN q b.p16
   have _Y:=ud3 q b.p8
   have AK:=ujf q b.p13
   have L:=ueI q band.xx
   have AN:=ug5 q rfl
   have G:=udh q b.n0
   have I:=ueh q b.n1
   have O:=udt q b.n3
   have J:=kt4 q prices
   have AA:=kt8 q prices
   have P:=kt7 q prices
   have W:=ktb q duo
   have _X:=ktc q duo
   have U:=ktd q duo
   have AB:=kte q duo
   have BO:=yIJ q boundJB
   have BP:=ktO q jetPay
   have AO:=JrF q geo.tr.1
   have AL:=wlY q band
   have AP:=JZU q geo.tr.2
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kil (z:=q) N AC E K AD S M A B (yIA q mFee pos) (ujP q gFee pos) AS F AM V H D (ubz q pos) AJ _Y AK L AN G I J AA P W _X U AB AL AO AP (Joo q ⟨ht,bad⟩)
   ·exact kjw (z:=q) N E K S M Q A B (yAu q mFee neg) (ujQ q gFee neg) AU F AM H AG D R L AN G I O J AA P W _X U BO BP AL (JXV q ⟨ht,bad⟩)
  | d =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ak,ab,aj⟩:=js
   norm_num at cashmin
   have boundJB:JB+2048<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+1*cashmin
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have N:=Jsq q fine512
   have AC:=urv q r.r2
   have E:=udf q b.p15
   have K:=udr q b.p10
   have AD:=ug9 q b.p12
   have S:=ueo q b.p11
   have M:=ueR q b.p17
   have Q:=ueE q r.r6
   have A:=um4 q cut
   have B:=unM q mn
   have AS:=ury q ri
   have AU:=u3s q boostT
   have F:=udW q r.dn
   have AM:=ujr q a8
   have V:=uf5 q r.tn
   have H:=udy q r.un
   have AG:=ujs q r.ixn
   have D:=udX q b.p9
   have R:=udY q b.p16
   have AJ:=uiN q b.p16
   have _Y:=ud3 q b.p8
   have AK:=ujf q b.p13
   have L:=ueI q band.xx
   have T:=ueC q b.p14
   have AN:=ug5 q rfl
   have G:=udh q b.n0
   have I:=ueh q b.n1
   have J:=kt4 q prices
   have AA:=kt8 q prices
   have P:=kt7 q prices
   have W:=ktb q duo
   have _X:=ktc q duo
   have U:=ktd q duo
   have AB:=kte q duo
   have BM:=yII q boundJB
   have BN:=ktN q jetPay
   have AY:=yzw q band
   have AO:=JrF q geo.tr.1
   have AL:=wlY q band
   have AP:=JZU q geo.tr.2
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kil (z:=q) N AC E K AD S M A B (yIA q mFee pos) (ujP q gFee pos) AS F AM V H D (ubz q pos) AJ _Y AK L AN G I J AA P W _X U AB AL AO AP (Joo q ⟨ht,bad⟩)
   ·exact kjv (z:=q) N E K S M Q A B (yAu q mFee neg) (ujQ q gFee neg) AU F V H AG D R L T G I J AA P W _X U BM BN AY (JXV q ⟨ht,bad⟩)
  | z =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ak,ab,aj⟩:=js
   norm_num at cashmin
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have N:=Jsq q fine512
   have AC:=urv q r.r2
   have E:=udf q b.p15
   have K:=udr q b.p10
   have AD:=ug9 q b.p12
   have S:=ueo q b.p11
   have M:=ueR q b.p17
   have Q:=ueE q r.r6
   have A:=um4 q cut
   have B:=unM q mn
   have AS:=ury q ri
   have AU:=u3s q boostT
   have F:=udW q r.dn
   have AM:=ujr q a8
   have V:=uf5 q r.tn
   have H:=udy q r.un
   have AG:=ujs q r.ixn
   have D:=udX q b.p9
   have R:=udY q b.p16
   have AJ:=uiN q b.p16
   have _Y:=ud3 q b.p8
   have AK:=ujf q b.p13
   have L:=ueI q band.xx
   have T:=ueC q b.p14
   have AN:=ug5 q rfl
   have G:=udh q b.n0
   have I:=ueh q b.n1
   have O:=udt q b.n3
   have J:=kt4 q prices
   have AA:=kt8 q prices
   have P:=kt7 q prices
   have W:=ktb q duo
   have _X:=ktc q duo
   have U:=ktd q duo
   have AB:=kte q duo
   have BQ:=ktP q jetPay
   have AY:=yzw q band
   have AO:=JrF q geo.tr.1
   have AL:=wlY q band
   have AP:=JZU q geo.tr.2
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kil (z:=q) N AC E K AD S M A B (yIA q mFee pos) (ujP q gFee pos) AS F AM V H D (ubz q pos) AJ _Y AK L AN G I J AA P W _X U AB AL AO AP (Joo q ⟨ht,bad⟩)
   ·exact kjx (z:=q) N E K S M Q A B (yAu q mFee neg) (ujQ q gFee neg) AU F V H AG D R L T G I O J AA P W _X U BQ AY (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AR:=Jli q failB
   have N:=Jsq q fine512
   have AC:=urv q r.r2
   have E:=udf q b.p15
   have _Z:=ue8 q r.r3
   have K:=udr q b.p10
   have BH:=uz4 q r.r5
   have AD:=ug9 q b.p12
   have AQ:=ud8 q r.r0
   have AE:=uen q r.r4
   have M:=ueR q b.p17
   have Q:=ueE q r.r6
   have A:=um4 q cut
   have B:=unM q mn
   have AT:=uft q a9
   have F:=udW q r.dn
   have BA:=uiY q bound
   have BK:=uid q gm
   have AV:=uiE q gn
   have AH:=ufd q r.ha
   have BD:=ug3 q jn
   have BL:=umJ q ln
   have AX:=uge q lm
   have AI:=ufe q r.sn
   have D:=udX q b.p9
   have R:=udY q b.p16
   have AJ:=uiN q b.p16
   have _Y:=ud3 q b.p8
   have AK:=ujf q b.p13
   have L:=ueI q band.xx
   have G:=udh q b.n0
   have I:=ueh q b.n1
   have O:=udt q b.n3
   have J:=kt4 q prices
   have P:=kt7 q prices
   have W:=ktb q duo
   have _X:=ktc q duo
   have U:=ktd q duo
   have AB:=kte q duo
   have BF:=ktM q duo
   have BG:=JQD q geo.tr.1
   have BI:=yzH q band
   by_contra! bad
   obtain ⟨a7,bad1,bad2,bad3,ai,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjt (z:=q) (Jsz q ai) AR AC _Z BH AD M A B (yIA q mFee pos) (ujP q gFee pos) AT F BA AV AH BD AX AI D (ubz q pos) AJ _Y AK L G I J P U AB BF BG
   ·exact kju (z:=q) (Jsz q ai) AR N E _Z K AQ AE Q A B (yAu q mFee neg) (ujQ q gFee neg) AT F BA BK AV AH BD BL AX AI D R L G I O J W _X U AB BF BI
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have AR:=Jli q failB
   have AF:=Jg3 q gate.short41b
   have E:=udf q b.p15
   have _Z:=ue8 q r.r3
   have K:=udr q b.p10
   have AQ:=ud8 q r.r0
   have AE:=uen q r.r4
   have Q:=ueE q r.r6
   have A:=um4 q cut
   have B:=unM q mn
   have BJ:=unh q r.bn
   have AT:=uft q a9
   have F:=udW q r.dn
   have BB:=ulq q jt
   have H:=udy q r.un
   have AV:=uiE q gn
   have AH:=ufd q r.ha
   have AW:=ueb q band.cap
   have AX:=uge q lm
   have AI:=ufe q r.sn
   have D:=udX q b.p9
   have R:=udY q b.p16
   have L:=ueI q band.xx
   have T:=ueC q b.p14
   have G:=udh q b.n0
   have O:=udt q b.n3
   have BE:=kt6 q prices
   have P:=kt7 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjs (z:=q) AR AF E _Z K AE A B (ujP q gFee pos) (ugM q bad) BJ AT F BB H AV AW AX D L T G O BE P
   ·exact kiv (z:=q) AR AF E _Z AQ AE Q A B (ujQ q gFee neg) (ugM q bad) AT F BB H AV AH AW AX AI D R L T G O BE P
theorem kTo {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have _Y:=JsA q gate.crossEven73
 have AB:=Jg3 q gate.short41b
 have AK:=Jst q gate.wr72
 have I:=Jsq q fine512
 have J:=udf q b.p15
 have K:=udr q b.p10
 have A:=ueo q b.p11
 have L:=ueR q b.p17
 have Q:=uiy q b.r0
 have AF:=uiz q b.r3
 have B:=um4 q cut
 have D:=unM q mn
 have E:=udW q (le_refl 0)
 have W:=uf5 q (le_refl 0)
 have _X:=ui6 q ht
 have F:=udy q (le_refl 0)
 have AL:=ueb q band.cap
 have G:=udX q b.p9
 have R:=udY q b.p16
 have U:=ud3 q b.p8
 have AG:=uhS q b.p13
 have S:=ueI q band.xx
 have M:=ueC q b.p14
 have AM:=ug5 q rfl
 have H:=udh q b.n0
 have T:=ueh q b.n1
 have O:=udt q b.n3
 have AC:=Jos q gate.extra359
 have AD:=JrL q gate.extra400
 have _Z:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have N:=kt6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=kt4 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AN:=kt8 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=ktu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have V:=ks0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AH:=ks1 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AI:=ksz q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AJ:=ksA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AE:=yzH q band
 have AO:=yHM q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ8 (z:=q) I J K A B D (ugA q bad) (ujP q gFee pos) E W F G (ubz q pos) U M H _Z N P
  ·exact YZ9 (z:=q) I J K A L Q B D (ugA q bad) (ujQ q gFee neg) E W F G R M H _Z N P
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZg (z:=q) AB J K A L B D (ugS q bad) (ujP q gFee pos) E F AL G U M H O N AH
  ·exact YZh (z:=q) AB J K A L Q B D (ugS q bad) (ujQ q gFee neg) E F AL G R M H O N AH
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1D (z:=q) AK I J K A B D (uf9 q a9) (ujP q gFee pos) E W _X F G (ubz q pos) U H T P AA AE
  ·exact k1E (z:=q) I J K A L Q B D (uf9 q a9) (ujQ q gFee neg) E W _X F G R H T _Z N P AA AE
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZc (z:=q) _Y I (JoS q bad) J K A B D (ujP q gFee pos) E _X F G (ubz q pos) U S M H O N V
  ·exact YZd (z:=q) _Y I (JoS q bad) J K A L Q B D (ujQ q gFee neg) E _X F G R S M H O N V
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZi (z:=q) I J K A B D (ujP q gFee pos) (ugL q bad) E W F G (ubz q pos) U M H T AC AD P
  ·exact YZj (z:=q) I J K A L Q B D (ujQ q gFee neg) (ugL q bad) E W F G R M H T AC AD P
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZe (z:=q) _Y I J K A B D (ujP q gFee pos) (ugK q a8) E _X F G (ubz q pos) U S M H O N V
  ·exact YZf (z:=q) _Y I J K A L Q B D (ujQ q gFee neg) (ugK q a8) E _X F G R S M H O N V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZk (z:=q) _Y I J K A B D (ugJ q bad) (ujP q gFee pos) E _X F G (ubz q pos) U S M H O N V
  ·exact YZl (z:=q) _Y I J K A L Q B D (ugJ q bad) (ujQ q gFee neg) E _X F G R S M H O N V
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZo (z:=q) I J K A B D (ujP q gFee pos) (ugC q a7) E W F G (ubz q pos) U M H _Z N P
  ·exact YZp (z:=q) I J K A L Q B D (ujQ q gFee neg) (ugC q a7) E W F G R M H _Z N P
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1F (z:=q) _Y I A L Q B D (ujP q gFee pos) (ugE q bad) E F G (ubz q pos) R S H T O P AA V
  ·exact k1G (z:=q) _Y I A L Q AF B D (ujQ q gFee neg) (ugE q bad) E F G R AG S H T O P AA V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZm (z:=q) AB I J K A L Q B D (ujP q gFee pos) (ugB q bad) E F G R H T O N AN
  ·exact YZn (z:=q) AB I A L Q AF B D (ujQ q gFee neg) (ugB q bad) E F G R AG H T O N AN
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1H (z:=q) AK I J K A B D (ujP q gFee pos) (ulD q ab) E W _X F G (ubz q pos) U S AM H T AC P AA AI AJ AE
  ·exact k1I (z:=q) I J K A L B D (ujQ q gFee neg) (ulD q ab) E W _X F G U S AM H T AC _Z P AA AI AJ AO
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZa (z:=q) I A L B D (ujP q gFee pos) (ugj q ai) E F G (ubz q pos) U S M H T O AD P V
  ·exact YZb (z:=q) I A L Q AF B D (ujQ q gFee neg) (ugj q ai) E F G R AG S M H T O AD P V
theorem kTp {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have AK:=JrN q gate.crossFour68
 have T:=Jg3 q gate.short41b
 have N:=Jsq q fine512
 have A:=udf q b.p15
 have K:=ue8 q r.r3
 have L:=udr q b.p10
 have R:=ud8 q r.r0
 have S:=uen q r.r4
 have _Y:=ueo q b.p11
 have AG:=ueR q b.p17
 have M:=ueE q r.r6
 have B:=um4 q cut
 have D:=unM q mn
 have G:=udW q r.dn
 have AB:=uf5 q r.tn
 have AO:=ugu q r.ht
 have I:=udy q r.un
 have AJ:=ujs q r.ixn
 have AH:=ufd q r.ha
 have U:=ueb q band.cap
 have AI:=ufe q r.sn
 have E:=udX q b.p9
 have O:=udY q b.p16
 have V:=ud3 q b.p8
 have F:=ueC q b.p14
 have H:=udh q b.n0
 have J:=ueh q b.n1
 have W:=udt q b.n3
 have AD:=kt6 q prices
 have Q:=kt4 q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kij (z:=q) AK T N A K S B D (ujP q gFee pos) (ugD q bad) AO I AH AI E (ubz q pos) F H J W Q
  ·exact kik (z:=q) AK T N A K R S M B D (ujQ q gFee neg) (ugD q bad) AO I AH AI E O F H J W Q
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kit (z:=q) T A L _Y AG B D (ugb q bad) (ujP q gFee pos) G AB I U E V F J W AD
  ·exact kiu (z:=q) T A L _Y AG M B D (ugb q bad) (ujQ q gFee neg) G AB I AJ U E O F J W AD
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine512:=band.fine512 (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have N:=Jsq q fine512
  have A:=udf q b.p15
  have L:=udr q b.p10
  have _Y:=ueo q b.p11
  have AG:=ueR q b.p17
  have M:=ueE q r.r6
  have B:=um4 q cut
  have D:=unM q mn
  have G:=udW q r.dn
  have AT:=ujr q ab
  have AB:=uf5 q r.tn
  have I:=udy q r.un
  have AJ:=ujs q r.ixn
  have U:=ueb q band.cap
  have E:=udX q b.p9
  have O:=udY q b.p16
  have V:=ud3 q b.p8
  have P:=ueI q band.xx
  have F:=ueC q b.p14
  have AU:=ug5 q rfl
  have H:=udh q b.n0
  have J:=ueh q b.n1
  have Q:=kt4 q prices
  have _X:=kt7 q prices
  have AE:=ktt q duo
  have AR:=ktu q duo
  have AF:=ktv q duo
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjz (z:=q) N A L _Y B D (ujP q gFee pos) G AT AB I E (ubz q pos) V P F AU H J Q _X AE AR AF (Joo q ⟨ht,bad⟩)
  ·exact kjA (z:=q) N A L _Y AG M B D (ujQ q gFee neg) G AB I AJ U E O P F H J Q _X AE AR AF (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have _Z:=Jli q failB
   have N:=Jsq q fine512
   have A:=udf q b.p15
   have K:=ue8 q r.r3
   have L:=udr q b.p10
   have R:=ud8 q r.r0
   have S:=uen q r.r4
   have M:=ueE q r.r6
   have B:=um4 q cut
   have D:=unM q mn
   have AA:=uft q a7
   have G:=udW q r.dn
   have AL:=uiY q bound
   have AM:=uid q gm
   have AQ:=ug3 q jn
   have AC:=uge q lm
   have E:=udX q b.p9
   have O:=udY q b.p16
   have V:=ud3 q b.p8
   have P:=ueI q band.xx
   have F:=ueC q b.p14
   have H:=udh q b.n0
   have J:=ueh q b.n1
   have Q:=kt4 q prices
   have _X:=kt7 q prices
   have AE:=ktt q duo
   have AF:=ktv q duo
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,a9,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjB (z:=q) (Jsz q a9) _Z N A K L R B D (ujP q gFee pos) AA G AL AM AQ AC E V P F H J Q _X AE AF
   ·exact kjC (z:=q) (Jsz q a9) _Z N A K L R S M B D (ujQ q gFee neg) AA G AL AM AQ AC E O P F H J Q AE AF
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have _Z:=Jli q failB
   have T:=Jg3 q gate.short41b
   have A:=udf q b.p15
   have K:=ue8 q r.r3
   have R:=ud8 q r.r0
   have S:=uen q r.r4
   have M:=ueE q r.r6
   have B:=um4 q cut
   have D:=unM q mn
   have AS:=unh q r.bn
   have AA:=uft q a7
   have G:=udW q r.dn
   have AN:=ulq q jt
   have I:=udy q r.un
   have AP:=uiE q gn
   have AH:=ufd q r.ha
   have U:=ueb q band.cap
   have AC:=uge q lm
   have AI:=ufe q r.sn
   have E:=udX q b.p9
   have O:=udY q b.p16
   have V:=ud3 q b.p8
   have P:=ueI q band.xx
   have F:=ueC q b.p14
   have H:=udh q b.n0
   have W:=udt q b.n3
   have AD:=kt6 q prices
   have _X:=kt7 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjy (z:=q) _Z T A K R S B D (ujP q gFee pos) (ugM q bad) AS AA G AN I AP U AC E V P F H W AD _X
   ·exact kiv (z:=q) _Z T A K R S M B D (ujQ q gFee neg) (ugM q bad) AA G AN I AP AH U AC AI E O P F H W AD _X
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kTq {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have _Z:=JsA q gate.crossEven73
 have AD:=Jg3 q gate.short41b
 have AF:=Jst q gate.wr72
 have AA:=JQH q ai
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AL:=ug9 q b.p12
 have A:=ueo q b.p11
 have BB:=uwd q b.r2
 have J:=ueR q b.p17
 have S:=uiy q b.r0
 have AS:=uoP q b.r1
 have AM:=uiz q b.r3
 have B:=umS q cut
 have M:=uoQ q mn
 have D:=yAq q mFee
 have AB:=uej q band.cc
 have E:=udW q (le_refl 0)
 have T:=uf5 q (le_refl 0)
 have _Y:=ui6 q ht
 have F:=udy q (le_refl 0)
 have O:=ueb q band.cap
 have G:=udX q b.p9
 have U:=udY q b.p16
 have AT:=uiN q b.p16
 have R:=ud3 q b.p8
 have AU:=ujf q b.p13
 have AN:=uhS q b.p13
 have H:=ueI q band.xx
 have V:=ueC q b.p14
 have AI:=ug5 q rfl
 have I:=udh q b.n0
 have AC:=ueh q b.n1
 have P:=udt q b.n3
 have AE:=Jos q gate.extra359
 have AJ:=JrL q gate.extra400
 have AG:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have N:=ktf q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have Q:=ktg q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have W:=kth q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AK:=kt9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _X:=ktj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AH:=ksB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AO:=ks6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AP:=ksC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AV:=ksD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AW:=JQD q geo.tr.1
 have AX:=wlB q geo.tr.1
 have AQ:=JXG q env
 have AY:=JrF q geo.tr.1
 have AZ:=Jsv q geo.tr.2
 have BA:=JsF q geo.tr.2
 have AR:=JXM q band
 have BC:=JZW q band
 have BD:=y1n q band
 have BE:=wlN q band
 have BF:=yA6 q band
 have BG:=yfU q band
 have BH:=yHN q band
 have BI:=yHO q band
 have BJ:=yA7 q band
 have BK:=yA8 q band
 have BL:=yHP q band
 have BM:=yHQ q band
 have BN:=yfV q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1J (z:=q) AF AA K L A J B M D (ui4 q gFee pos) (ugA q bad) AB E T F G (ubz q pos) R H V AI I AE AG N Q W AH BF
  ·exact k1K (z:=q) AF AA K L A J B D (ui5 q gFee neg) (ugA q bad) AB E T F G R H V AI I AE AG N Q W AH BG
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1T (z:=q) AD AA K L A J B M D (ui4 q gFee pos) (ugS q bad) E F O G R H I P W AO
  ·exact k1U (z:=q) AD AA K L A J B D (ui5 q gFee neg) (ugS q bad) AB E F O G R H I P W AO
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1R (z:=q) AF K L AL A BB J S AS B M D (ui4 q gFee pos) (uf9 q a9) E T F G (ubz q pos) U AT H I AC N Q BH AX BA
  ·exact k1S (z:=q) K L AL A J S AS B M D (ui5 q gFee neg) (uf9 q a9) AB E T F G U AU H V I AC AG N Q BI BC AW
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1N (z:=q) _Z (JoS q bad) K L A B M D (ui4 q gFee pos) E _Y F O G (ubz q pos) R H V I P N _X
  ·exact k1O (z:=q) _Z (JoS q bad) K L A J S B M D (ui5 q gFee neg) E _Y F O G U H V I P N _X
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1X (z:=q) K L A J B M D (ui4 q gFee pos) (ugL q bad) E T F O G R H I AC AE AJ N Q
  ·exact k1Y (z:=q) K L A J B D (ui5 q gFee neg) (ugL q bad) AB E T F O G R H I AC AE AJ N Q
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1P (z:=q) K L A B M D (ui4 q gFee pos) (ugK q a8) E _Y F O G (ubz q pos) R H V I P AJ N _X
  ·exact k1Q (z:=q) K L A J S B M D (ui5 q gFee neg) (ugK q a8) E _Y F O G U H V I P AJ N _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2d (z:=q) _Z K L A B M D (ui4 q gFee pos) (ugJ q bad) E _Y F O G (ubz q pos) R H I P N W _X
  ·exact k2e (z:=q) _Z K L A J S B M D (ui5 q gFee neg) (ugJ q bad) E _Y F O G U H I P N W _X
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1V (z:=q) AD AF AA K L AL A J S B M D (ui4 q gFee pos) (ugC q a7) E T _Y F G (ubz q pos) AT R AU H AI I AE N W AH BJ BK AQ AY AZ
  ·exact k1W (z:=q) AD AF AA K L A J B D (ui5 q gFee neg) (ugC q a7) AB E T _Y F G R H V AI I AE N W AH BL BM AQ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1Z (z:=q) _Z A J S B M D (ui4 q gFee pos) (ugE q bad) E F O G (ubz q pos) U H I P Q W AK _X
  ·exact k2a (z:=q) _Z A J S AM B M D (ui5 q gFee neg) (ugE q bad) E F O G U AN H I P Q W AK _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0U (z:=q) AD K L A J S B M D (ui4 q gFee pos) (ugB q bad) E T F G U H I AC P Q
  ·exact k0V (z:=q) AD A J S AM B M D (ui5 q gFee neg) (ugB q bad) E T F G U AN H I AC P Q
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have ak:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2b (z:=q) AA K L A J B M D (ui4 q gFee pos) (ulD q ab) (uhR q ak) AB E T F O G (ubz q pos) R H V I AC AG N Q AP BN AR
  ·exact k2c (z:=q) AA K L A J B D (ui5 q gFee neg) (ulD q ab) AB E T _Y F O G R H V I AC AG N Q AP AV BD BE AR
 ·by_contra! bad
  obtain ⟨aj,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1L (z:=q) _Z A J S B M D (ui4 q gFee pos) (ugj q aj) E F O G (ubz q pos) U H I P N Q AK _X
  ·exact k1M (z:=q) _Z A J S AM B M D (ui5 q gFee neg) (ugj q aj) E F O G U AN H I P N Q AK _X
theorem kTr {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AU:=JrN q gate.crossFour68
 have M:=Jg3 q gate.short41b
 have A:=udf q b.p15
 have P:=ue8 q r.r3
 have Q:=udr q b.p10
 have _X:=ud8 q r.r0
 have R:=uen q r.r4
 have _Y:=ueo q b.p11
 have _Z:=ueR q b.p17
 have AD:=ueE q r.r6
 have B:=umS q cut
 have S:=uoQ q mn
 have D:=yAq q mFee
 have N:=uej q band.cc
 have G:=udW q r.dn
 have AS:=ujr q a9
 have AN:=uf5 q r.tn
 have AY:=ugu q r.ht
 have O:=udy q r.un
 have AA:=ufd q r.ha
 have J:=ueb q band.cap
 have AB:=ufe q r.sn
 have E:=udX q b.p9
 have AE:=udY q b.p16
 have U:=ud3 q b.p8
 have F:=ueI q band.xx
 have AT:=ug5 q rfl
 have H:=udh q b.n0
 have V:=ueh q b.n1
 have I:=udt q b.n3
 have K:=ktf q duo
 have L:=ktg q duo
 have AC:=kth q duo
 have BC:=kt9 q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjH (z:=q) AU M A P R B S D (ui4 q gFee pos) (ugD q bad) AY O AA J AB E (ubz q pos) F H K L AC BC
  ·exact kjI (z:=q) AU M A P _X R AD B S D (ui5 q gFee neg) (ugD q bad) AY O AA J AB E AE F H K L AC BC
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjD (z:=q) M A Q _Y _Z B S D (ui4 q gFee pos) (ugb q bad) G AS J E U F AT V I K L
  ·exact kjE (z:=q) M A Q _Y _Z B D (ui5 q gFee neg) (ugb q bad) N G AN O J E U F V I K L
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have a7:=band.fine (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have M:=Jg3 q gate.short41b
  have BP:=Jst q gate.wr72
  have T:=JQH q a7
  have A:=udf q b.p15
  have Q:=udr q b.p10
  have AM:=ug9 q b.p12
  have _Y:=ueo q b.p11
  have _Z:=ueR q b.p17
  have B:=umS q cut
  have S:=uoQ q mn
  have D:=yAq q mFee
  have BQ:=ury q ri
  have N:=uej q band.cc
  have G:=udW q r.dn
  have AS:=ujr q a9
  have AN:=uf5 q r.tn
  have O:=udy q r.un
  have J:=ueb q band.cap
  have E:=udX q b.p9
  have AO:=uiN q b.p16
  have U:=ud3 q b.p8
  have AP:=ujf q b.p13
  have F:=ueI q band.xx
  have AQ:=ueC q b.p14
  have AT:=ug5 q rfl
  have H:=udh q b.n0
  have V:=ueh q b.n1
  have I:=udt q b.n3
  have K:=ktf q duo
  have L:=ktg q duo
  have AC:=kth q duo
  have W:=ktp q duo
  have AJ:=ktw q duo
  have AK:=ktx q duo
  have AL:=kty q duo
  have AR:=JQD q geo.tr.1
  have AF:=wlS q band
  have BJ:=yGh q band
  have BK:=yGi q band
  intro hd ht hu hi
  by_contra ab
  obtain ⟨h1,h2⟩:=not_or.mp ab
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjJ (z:=q) BP T A Q AM _Y _Z B S D (ui4 q gFee pos) BQ N G AS AN O J E (ubz q pos) AO U AP F AQ AT H V I K L AC W AJ AK AL BJ AF AR (Joo q ⟨ht,bad⟩)
  ·exact kjK (z:=q) M T A Q _Y _Z B D (ui5 q gFee neg) N G AN O J E U F AQ H V I K L W AJ AK AL BK AF (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AG:=Jli q failB
   have T:=JQH q a7
   have BG:=urv q r.r2
   have A:=udf q b.p15
   have P:=ue8 q r.r3
   have Q:=udr q b.p10
   have BH:=JZQ q r.r1
   have BI:=uz4 q r.r5
   have AM:=ug9 q b.p12
   have _X:=ud8 q r.r0
   have R:=uen q r.r4
   have _Y:=ueo q b.p11
   have _Z:=ueR q b.p17
   have AD:=ueE q r.r6
   have BO:=uk5 q r.r7
   have B:=umS q cut
   have S:=uoQ q mn
   have D:=yAq q mFee
   have AH:=uft q a8
   have N:=uej q band.cc
   have G:=udW q r.dn
   have AV:=uiY q bound
   have AW:=uid q gm
   have AA:=ufd q r.ha
   have BA:=ug3 q jn
   have BB:=umJ q ln
   have AI:=uge q lm
   have AB:=ufe q r.sn
   have E:=udX q b.p9
   have AE:=udY q b.p16
   have AO:=uiN q b.p16
   have U:=ud3 q b.p8
   have AP:=ujf q b.p13
   have F:=ueI q band.xx
   have AQ:=ueC q b.p14
   have H:=udh q b.n0
   have V:=ueh q b.n1
   have I:=udt q b.n3
   have K:=ktf q duo
   have L:=ktg q duo
   have W:=ktp q duo
   have AJ:=ktw q duo
   have AK:=ktx q duo
   have AL:=kty q duo
   have AR:=JQD q geo.tr.1
   have AF:=wlS q band
   have BD:=wlR q band
   have BE:=wlB q geo.tr.1
   have BF:=yIY q band
   have BL:=yzI q band
   have BM:=yGj q band
   have BN:=yzJ q band
   by_contra! bad
   obtain ⟨ab,bad1,bad2,bad3,aj,bad5,ai,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjL (z:=q) (Jsz q aj) (Jss q ai) AG T BG A P Q BH BI AM _X R _Z BO B S D (ui4 q gFee pos) AH N G AV AW AA BA BB AI AB E (ubz q pos) AO U AP F H V I K L W AJ AK AL BL BM AF BD BE
   ·exact kjM (z:=q) (Jsz q aj) (Jss q ai) AG T A P Q AM _X R _Y AD B S D (ui5 q gFee neg) AH N G AV AW BA BB AI E AE AO U AP F AQ H V I K L W AJ AK AL BN BF AF AR
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AG:=Jli q failB
   have M:=Jg3 q gate.short41b
   have T:=JQH q a7
   have A:=udf q b.p15
   have P:=ue8 q r.r3
   have _X:=ud8 q r.r0
   have R:=uen q r.r4
   have AD:=ueE q r.r6
   have B:=umS q cut
   have D:=yAq q mFee
   have AH:=uft q a8
   have N:=uej q band.cc
   have G:=udW q r.dn
   have AX:=ulq q jt
   have O:=udy q r.un
   have AZ:=uiE q gn
   have AA:=ufd q r.ha
   have J:=ueb q band.cap
   have AI:=uge q lm
   have AB:=ufe q r.sn
   have E:=udX q b.p9
   have AE:=udY q b.p16
   have F:=ueI q band.xx
   have H:=udh q b.n0
   have I:=udt q b.n3
   have AC:=kth q duo
   have W:=ktp q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjF (z:=q) AG M T A P _X R AD B D (ui4 q gFee pos) (ugM q bad) AH G AX O AZ AA J AI AB E (ubz q pos) AE F H I AC W
   ·exact kjG (z:=q) AG M T A P _X R AD B D (ui5 q gFee neg) (ugM q bad) AH N G AX O AZ AA J AI AB E AE F H I AC W
theorem kTs {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have ab:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have AK:=JsA q gate.crossEven73
 have AL:=Jg3 q gate.short41b
 have O:=JQH q ab
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AF:=ug9 q b.p12
 have A:=ueo q b.p11
 have AP:=uwd q b.r2
 have J:=ueR q b.p17
 have M:=uiy q b.r0
 have AH:=uoP q b.r1
 have AQ:=uiz q b.r3
 have B:=umS q cut
 have D:=uoQ q mn
 have AB:=uej q band.cc
 have E:=udW q (le_refl 0)
 have V:=uf5 q (le_refl 0)
 have P:=ui6 q ht
 have F:=udy q (le_refl 0)
 have Q:=ueb q band.cap
 have G:=udX q b.p9
 have N:=udY q b.p16
 have AM:=uiN q b.p16
 have W:=ud3 q b.p8
 have BI:=ujf q b.p13
 have AR:=uhS q b.p13
 have H:=ueI q band.xx
 have T:=ueC q b.p14
 have AW:=ug5 q rfl
 have BJ:=uqA q b.hz
 have I:=udh q b.n0
 have _X:=ueh q b.n1
 have _Y:=udt q b.n3
 have AI:=Jos q gate.extra359
 have AC:=JrL q gate.extra400
 have AD:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have U:=kt5 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have R:=kta q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AN:=kti q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have S:=ktr q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=kts q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Z:=ktj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AS:=ks6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AT:=ksE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AU:=ksF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AJ:=JQD q geo.tr.1
 have AX:=JrF q geo.tr.1
 have AO:=JsF q geo.tr.2
 have AE:=JXM q band
 have AV:=yzV q band
 have AG:=JZW q band
 have AY:=yfU q band
 have AZ:=yfV q band
 have BA:=yHR q band
 have BB:=yHS q band
 have BC:=yHT q band
 have BD:=yHU q band
 have BE:=yHV q band
 have BF:=yHW q band
 have BG:=yHX q band
 have BH:=yzn q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2f (z:=q) O K L AF A AP J M AH B D (ui4 q gFee pos) (ugA q bad) E V F G (ubz q pos) N AM W H I AD U R S AA AV AG AJ AO
  ·exact k2g (z:=q) O K L A J M B D (ui5 q gFee neg) (ugA q bad) AB E V F G N H T I AD U R S AA AV AG
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2p (z:=q) AL O K L A J B D (ui4 q gFee pos) (ugS q bad) E F Q G W I _Y R AS
  ·exact k2q (z:=q) AL O K L A J M B D (ui5 q gFee neg) (ugS q bad) E F Q G N I _Y R AS
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2n (z:=q) O K L AF A J M AH B D (ui4 q gFee pos) AB E V P F G (ubz q pos) N AM W BI H T BJ I _X AI AD U S AA (JXC q bad) BA BB AE AJ
  ·exact k2o (z:=q) O K L A J M B D (ui5 q gFee neg) AB E V P F G N H T I _X AD U S AA (JXC q bad) BC BD AG AE
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2j (z:=q) (JoS q bad) K L A B D (ui4 q gFee pos) E P F Q G (ubz q pos) W H T I _Y AC R _Z
  ·exact k2k (z:=q) (JoS q bad) K L A J M B D (ui5 q gFee neg) E P F Q G N H T I _Y AC R _Z
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2t (z:=q) O K L AF A AP J M AH B D (ui4 q gFee pos) (ugL q bad) E V P F G (ubz q pos) N AM W H I _X AI AC U S AA BG AJ AO
  ·exact k2u (z:=q) O K L A J M B D (ui5 q gFee neg) (ugL q bad) AB E V P F G N H T I _X AI AC U S AA AY
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2l (z:=q) K L A B D (ui4 q gFee pos) (ugK q a8) E P F Q G (ubz q pos) W H T I _Y AC R _Z
  ·exact k2m (z:=q) K L A J M B D (ui5 q gFee neg) (ugK q a8) E P F Q G N H T I _Y AC R _Z
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2z (z:=q) K L A B D (ui4 q gFee pos) (ugJ q bad) E P F Q G (ubz q pos) W H T I _Y AC R _Z
  ·exact k2A (z:=q) K L A J M B D (ui5 q gFee neg) (ugJ q bad) E P F Q G N H T I _Y AC R _Z
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2r (z:=q) O K L AF A AP J M AH B D (ui4 q gFee pos) (ugC q a7) AB E V F G (ubz q pos) N AM W H I AD U R S AA BE AG AE AX AO
  ·exact k2s (z:=q) O K L AF A J M AH B D (ui5 q gFee neg) (ugC q a7) AB E V F G N H T I AD U R S AA BF AG AE AJ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2v (z:=q) AK O A J M B D (ui4 q gFee pos) (ugE q bad) E F Q G (ubz q pos) N H I _X AN S _Z
  ·exact k2w (z:=q) AK O A J M AQ B D (ui5 q gFee neg) (ugE q bad) E F Q G N AR H I _X AN S _Z
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0W (z:=q) AL O K L A J M B D (ui4 q gFee pos) (ugB q bad) E V F G N H _Y U R AN
  ·exact k0X (z:=q) AL O A J M AQ B D (ui5 q gFee neg) (ugB q bad) E V F G N AR H _Y U R AN
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2x (z:=q) K L A J B D (ui4 q gFee pos) (ulD q a9) AB E P F Q G (ubz q pos) W H AW I _X AI AD U S AT AU BH AE
  ·exact k2y (z:=q) K L A J B D (ui5 q gFee neg) (ulD q a9) AB E P F Q G W H T AW I _X AI AD U S AA AT AU AZ AE
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2h (z:=q) AK O A J M B D (ui4 q gFee pos) (ugj q ai) E P F Q G (ubz q pos) N H I _X S _Z
  ·exact k2i (z:=q) AK O A M AQ B D (ui5 q gFee neg) (umf q aj) (ugj q ai) E P F Q G N AR H I _X S _Z
theorem kTt {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (al:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a7:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have ap:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have CI:=JQP q gate.crossPlus73
 have BV:=JrN q gate.crossFour68
 have AQ:=Jg3 q gate.short41b
 have E:=JQH q a7
 have D:=udf q b.p15
 have S:=ue8 q r.r3
 have Q:=udr q b.p10
 have AD:=ud8 q r.r0
 have T:=uen q r.r4
 have AE:=ueo q b.p11
 have R:=ueR q b.p17
 have J:=ueE q r.r6
 have A:=umS q cut
 have F:=uoQ q mn
 have G:=udW q r.dn
 have BN:=ujr q ap
 have AH:=uf5 q r.tn
 have BZ:=ugu q r.ht
 have V:=udy q r.un
 have AR:=ujs q r.ixn
 have W:=ufd q r.ha
 have P:=ueb q band.cap
 have _X:=ufe q r.sn
 have B:=udX q b.p9
 have K:=udY q b.p16
 have AB:=ud3 q b.p8
 have L:=ueI q band.xx
 have BO:=ug5 q rfl
 have H:=udh q b.n0
 have M:=ueh q b.n1
 have I:=udt q b.n3
 have AZ:=kt9 q prices
 have N:=kt5 q prices
 have AC:=kta q duo
 have AL:=kti q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjR (z:=q) CI BV AQ D S T A F (ui4 q gFee pos) (ugD q bad) BZ V W P _X B (ubz q pos) L H AZ AC AL
  ·exact kjS (z:=q) CI BV AQ D S AD T J A F (ui5 q gFee neg) (ugD q bad) BZ V W P _X B K L H AZ AC AL
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjN (z:=q) AQ E D Q AE R A F (ui4 q gFee pos) (ugb q bad) G BN AH P B AB BO M I N
  ·exact kjO (z:=q) AQ E D Q AE R J A F (ui5 q gFee neg) (ugb q bad) G BN AH AR P B K BO M I N
 ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
  cases mode with
  | e =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,a8,aq⟩:=js
   norm_num at cashmin
   have shape:=a8 rfl
   have jetE:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
   have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
   have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have ap:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have E:=JQH q a7
   have AN:=urv q r.r2
   have D:=udf q b.p15
   have Q:=udr q b.p10
   have AP:=ug9 q b.p12
   have AE:=ueo q b.p11
   have R:=ueR q b.p17
   have J:=ueE q r.r6
   have _Y:=yIw q cashmin
   have A:=umS q cut
   have F:=uoQ q mn
   have AW:=yIE q jetE
   have U:=u3s q boostT
   have O:=uej q band.cc
   have G:=udW q r.dn
   have BN:=ujr q ap
   have AH:=uf5 q r.tn
   have V:=udy q r.un
   have AR:=ujs q r.ixn
   have B:=udX q b.p9
   have K:=udY q b.p16
   have AS:=uiN q b.p16
   have AB:=ud3 q b.p8
   have AT:=ujf q b.p13
   have L:=ueI q band.xx
   have AF:=ueC q b.p14
   have BO:=ug5 q rfl
   have H:=udh q b.n0
   have M:=ueh q b.n1
   have I:=udt q b.n3
   have AK:=Jos q gate.extra359
   have DH:=JrL q gate.extra400
   have N:=kt5 q prices
   have AC:=kta q duo
   have AM:=ktq q prices
   have BQ:=ktE q duo
   have BE:=ktF q duo
   have BR:=ktr q prices
   have BF:=kts q prices
   have BG:=ktG q duo
   have CC:=ktj q prices
   have CD:=ktS q duo
   have CE:=ktT q jetPay
   have CF:=ktU q jetPay
   have CG:=ktV q jetPay
   have BH:=ktH q jetPay
   have CH:=ktW q jetPay
   have BI:=ktI q jetPay
   have BJ:=kq2 q jetPay
   have BS:=wlS q band
   have BL:=wlR q band
   have AO:=JXG q env
   have AU:=JrF q geo.tr.1
   have BT:=Jsv q geo.tr.2
   have CV:=yGs q band
   have CW:=yGt q band
   have CX:=yGu q band
   have CY:=yzM q band
   intro hd ht hu hi
   by_contra a9
   obtain ⟨h1,h2⟩:=not_or.mp a9
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact krv (z:=q) E AN D Q AP AE R _Y A F (u1g q mFee pos) (ui4 q gFee pos) AW U O G BN AH V B (ubz q pos) AS AB AT L BO H M I AK DH N AC AM BQ BE BR BF BG CC CD CE CF CG BH CH BI BJ CV CW AO BS BL AU BT (JXV q ⟨ht,bad⟩)
   ·exact krw (z:=q) E D Q AE R J _Y A F (uz5 q mFee neg) (ui5 q gFee neg) AW U O G AH V AR B K L AF H M I AK N AC AM BQ BE BR BF BG CC CD CE CF CG BH CH BI BJ CX CY AO BL (JXV q ⟨ht,bad⟩)
  | d =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,a8,aq⟩:=js
   norm_num at cashmin
   have shape:=a8 rfl
   have jetD:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
   have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
   have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have E:=JQH q a7
   have AN:=urv q r.r2
   have D:=udf q b.p15
   have Q:=udr q b.p10
   have AP:=ug9 q b.p12
   have AE:=ueo q b.p11
   have R:=ueR q b.p17
   have J:=ueE q r.r6
   have _Y:=yIw q cashmin
   have A:=umS q cut
   have F:=uoQ q mn
   have AV:=yID q jetD
   have U:=u3s q boostT
   have O:=uej q band.cc
   have G:=udW q r.dn
   have V:=udy q r.un
   have AR:=ujs q r.ixn
   have P:=ueb q band.cap
   have B:=udX q b.p9
   have K:=udY q b.p16
   have AS:=uiN q b.p16
   have AB:=ud3 q b.p8
   have AT:=ujf q b.p13
   have L:=ueI q band.xx
   have AF:=ueC q b.p14
   have H:=udh q b.n0
   have M:=ueh q b.n1
   have I:=udt q b.n3
   have AK:=Jos q gate.extra359
   have N:=kt5 q prices
   have AL:=kti q prices
   have CA:=ktQ q prices
   have AM:=ktq q prices
   have CB:=ktR q jetPay
   have BP:=ktz q jetPay
   have BA:=ktA q jetPay
   have BB:=ktB q jetPay
   have BC:=ktC q jetPay
   have BD:=ktD q jetPay
   have BQ:=ktE q duo
   have BS:=wlS q band
   have BL:=wlR q band
   have AO:=JXG q env
   have AU:=JrF q geo.tr.1
   have CK:=JsF q geo.tr.2
   have CL:=yGk q band
   have CM:=yGl q band
   have CN:=wlZ q band
   have CO:=yzK q band
   have CP:=yzL q band
   intro hd ht hu hi
   by_contra a9
   obtain ⟨h1,h2⟩:=not_or.mp a9
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjT (z:=q) E AN Q AP R _Y A F (u1g q mFee pos) (ui4 q gFee pos) AV U O G V P B (ubz q pos) AS AB AT L H M I AK N AL CA AM CB BP BA BB BC BD CL CM AO CN BS AU CK (JXV q ⟨ht,bad⟩)
   ·exact krs (z:=q) E D Q AE R J _Y A F (uz5 q mFee neg) (ui5 q gFee neg) AV U O G V AR P B K L AF H M I AK N AL CA AM CB BP BA BB BC BD BQ CO CP AO BL (JXV q ⟨ht,bad⟩)
  | z =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,a8,aq⟩:=js
   norm_num at cashmin
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have E:=JQH q a7
   have D:=udf q b.p15
   have Q:=udr q b.p10
   have AE:=ueo q b.p11
   have R:=ueR q b.p17
   have J:=ueE q r.r6
   have A:=umS q cut
   have F:=uoQ q mn
   have U:=u3s q boostT
   have O:=uej q band.cc
   have G:=udW q r.dn
   have AH:=uf5 q r.tn
   have V:=udy q r.un
   have AR:=ujs q r.ixn
   have P:=ueb q band.cap
   have B:=udX q b.p9
   have K:=udY q b.p16
   have AB:=ud3 q b.p8
   have L:=ueI q band.xx
   have AF:=ueC q b.p14
   have H:=udh q b.n0
   have M:=ueh q b.n1
   have I:=udt q b.n3
   have AZ:=kt9 q prices
   have N:=kt5 q prices
   have AL:=kti q prices
   have BF:=kts q prices
   have BK:=kq3 q jetPay
   have DF:=yGB q band
   have DG:=yGC q band
   intro hd ht hu hi
   by_contra a9
   obtain ⟨h1,h2⟩:=not_or.mp a9
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact krz (z:=q) E D Q AE R A F (u1g q mFee pos) (ui4 q gFee pos) U O G AH V P B (ubz q pos) AB L AF H M I AZ N AL BF BK DF (Joo q ⟨ht,bad⟩)
   ·exact krA (z:=q) E D Q AE R J A (uz5 q mFee neg) (ui5 q gFee neg) U O G AH V AR P B K L AF H M I AZ N AL BF BK DG (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,a8,aq⟩:=js
    norm_num at cashmin
    have shape:=a8 rfl
    have jetE:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have _Z:=Jli q failB
    have E:=JQH q a7
    have AN:=urv q r.r2
    have D:=udf q b.p15
    have S:=ue8 q r.r3
    have BU:=uz4 q r.r5
    have AP:=ug9 q b.p12
    have AD:=ud8 q r.r0
    have T:=uen q r.r4
    have R:=ueR q b.p17
    have J:=ueE q r.r6
    have _Y:=yIw q cashmin
    have A:=umS q cut
    have F:=uoQ q mn
    have AW:=yIE q jetE
    have AX:=uft q al
    have U:=u3s q boostT
    have O:=uej q band.cc
    have G:=udW q r.dn
    have AG:=uiY q bound
    have AY:=uid q gm
    have AI:=uiE q gn
    have W:=ufd q r.ha
    have AJ:=ug3 q jn
    have AA:=uge q lm
    have _X:=ufe q r.sn
    have B:=udX q b.p9
    have K:=udY q b.p16
    have AS:=uiN q b.p16
    have AB:=ud3 q b.p8
    have AT:=ujf q b.p13
    have AF:=ueC q b.p14
    have H:=udh q b.n0
    have M:=ueh q b.n1
    have I:=udt q b.n3
    have N:=kt5 q prices
    have BE:=ktF q duo
    have BR:=ktr q prices
    have BG:=ktG q duo
    have BH:=ktH q jetPay
    have BI:=ktI q jetPay
    have BJ:=kq2 q jetPay
    have CJ:=JQD q geo.tr.1
    have AO:=JXG q env
    have BM:=JXM q band
    have CZ:=yGv q band
    have DA:=yGw q band
    have DB:=yGx q band
    have DC:=yGy q band
    have DD:=yGz q shape
    have DE:=yGA q band
    by_contra! bad
    obtain ⟨a9,ak,aw,am,aj,ao,ai,ab⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact krx (z:=q) (JQJ q am) (Jsz q aj) (Jss q ai) (Jsw q ab) _Z E AN S BU AP T R _Y A F (u1g q mFee pos) (ui4 q gFee pos) AW AX U O G AG AY AI W AJ AA _X B (ubz q pos) AS AB AT H M I N BE BG BH BI BJ CZ DA BM CJ
    ·exact kry (z:=q) (JQJ q am) (Jsz q aj) (Jss q ai) (Jsw q ab) _Z E D S AD T J _Y A F (uz5 q mFee neg) (ui5 q gFee neg) AW AX U (yIF q mCash neg) (yIG q gCash neg) O G AG AY AI W AJ AA _X B K AF H M I N BE BR BG BH BI BJ DB DC AO BM DD DE
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,a8,aq⟩:=js
    norm_num at cashmin
    have shape:=a8 rfl
    have jetD:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have a7:=band.fine (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have _Z:=Jli q failB
    have E:=JQH q a7
    have AN:=urv q r.r2
    have D:=udf q b.p15
    have S:=ue8 q r.r3
    have Q:=udr q b.p10
    have BU:=uz4 q r.r5
    have AP:=ug9 q b.p12
    have AD:=ud8 q r.r0
    have T:=uen q r.r4
    have R:=ueR q b.p17
    have J:=ueE q r.r6
    have _Y:=yIw q cashmin
    have A:=umS q cut
    have F:=uoQ q mn
    have AV:=yID q jetD
    have U:=u3s q boostT
    have O:=uej q band.cc
    have G:=udW q r.dn
    have AG:=uiY q bound
    have AY:=uid q gm
    have AI:=uiE q gn
    have W:=ufd q r.ha
    have AJ:=ug3 q jn
    have AA:=uge q lm
    have _X:=ufe q r.sn
    have B:=udX q b.p9
    have K:=udY q b.p16
    have AS:=uiN q b.p16
    have AB:=ud3 q b.p8
    have AT:=ujf q b.p13
    have L:=ueI q band.xx
    have AF:=ueC q b.p14
    have H:=udh q b.n0
    have M:=ueh q b.n1
    have I:=udt q b.n3
    have AK:=Jos q gate.extra359
    have N:=kt5 q prices
    have AC:=kta q duo
    have AM:=ktq q prices
    have BP:=ktz q jetPay
    have BA:=ktA q jetPay
    have BB:=ktB q jetPay
    have BC:=ktC q jetPay
    have BD:=ktD q jetPay
    have AU:=JrF q geo.tr.1
    have BT:=Jsv q geo.tr.2
    have CQ:=yGm q band
    have CR:=yGn q band
    have BW:=yGo q band
    have BM:=JXM q band
    have CS:=yGp q band
    have CT:=yGq q band
    have CU:=yGr q shape
    by_contra! bad
    obtain ⟨a9,ak,aw,am,aj,ao,ai,ab⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact krt (z:=q) (JQM q ao) (JY4 q ak) (Jsz q aj) (Jss q ai) (Jsw q ab) _Z E AN D S Q BU AP T R _Y A F (u1g q mFee pos) (ui4 q gFee pos) AV U O G AG AY AI W AJ AA _X B (ubz q pos) AS AB AT L H M I AK N AC AM BP BA BB BC BD CQ CR BW BM AU BT
    ·exact kru (z:=q) (JQM q ao) (JY4 q ak) (Jsz q aj) (Jss q ai) (Jsw q ab) _Z E D S AD T J _Y A (uz5 q mFee neg) (ui5 q gFee neg) AV U (yIF q mCash neg) (yIG q gCash neg) O G AG AY AI W AJ AA _X B K L AF H M I AK N AC AM BA BB BC BD CS CT BW CU
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,a8,aq⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have a7:=band.fine (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have _Z:=Jli q failB
    have E:=JQH q a7
    have D:=udf q b.p15
    have S:=ue8 q r.r3
    have AD:=ud8 q r.r0
    have T:=uen q r.r4
    have J:=ueE q r.r6
    have A:=umS q cut
    have F:=uoQ q mn
    have O:=uej q band.cc
    have AG:=uiY q bound
    have W:=ufd q r.ha
    have AJ:=ug3 q jn
    have P:=ueb q band.cap
    have AA:=uge q lm
    have _X:=ufe q r.sn
    have B:=udX q b.p9
    have K:=udY q b.p16
    have L:=ueI q band.xx
    have BK:=kq3 q jetPay
    by_contra! bad
    obtain ⟨a9,ak,aw,am,aj,ao,ai,ab⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact krB (z:=q) (Jsw q ab) _Z E D S T A F (u1g q mFee pos) (ui4 q gFee pos) AG W AJ P AA _X B L BK
    ·exact krC (z:=q) (Jsw q ab) _Z E D S AD T J A (uz5 q mFee neg) (ui5 q gFee neg) O AG W AJ P AA _X B K L BK
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a7:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have _Z:=Jli q failB
   have AQ:=Jg3 q gate.short41b
   have E:=JQH q a7
   have D:=udf q b.p15
   have S:=ue8 q r.r3
   have Q:=udr q b.p10
   have AD:=ud8 q r.r0
   have T:=uen q r.r4
   have J:=ueE q r.r6
   have A:=umS q cut
   have F:=uoQ q mn
   have BX:=unh q r.bn
   have AX:=uft q al
   have G:=udW q r.dn
   have BY:=ulq q jt
   have V:=udy q r.un
   have AI:=uiE q gn
   have W:=ufd q r.ha
   have P:=ueb q band.cap
   have AA:=uge q lm
   have _X:=ufe q r.sn
   have B:=udX q b.p9
   have K:=udY q b.p16
   have H:=udh q b.n0
   have I:=udt q b.n3
   have AC:=kta q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjP (z:=q) _Z AQ E D S Q AD T J A F (ui4 q gFee pos) (ugM q bad) BX AX G BY V AI P AA B K H I AC
   ·exact kjQ (z:=q) _Z AQ E D S AD T J A F (ui5 q gFee neg) (ugM q bad) BX AX G BY V AI W P AA _X B K H I AC
theorem kTu {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have ai:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have BC:=JQP q gate.crossPlus73
 have AN:=JrN q gate.crossFour68
 have AB:=JsA q gate.crossEven73
 have AX:=JXw q gate.short63
 have AH:=Jg3 q gate.short41b
 have AY:=Jst q gate.wr72
 have M:=JQH q ai
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AT:=ug9 q b.p12
 have A:=ueo q b.p11
 have BE:=uwd q b.r2
 have J:=ueR q b.p17
 have O:=uiy q b.r0
 have AW:=uoP q b.r1
 have AK:=uiz q b.r3
 have B:=umS q cut
 have D:=uoQ q mn
 have AA:=uej q band.cc
 have E:=udW q (le_refl 0)
 have AI:=uf5 q (le_refl 0)
 have T:=ui6 q ht
 have F:=udy q (le_refl 0)
 have U:=ueb q band.cap
 have H:=udX q b.p9
 have P:=udY q b.p16
 have AZ:=uiN q b.p16
 have _X:=ud3 q b.p8
 have BN:=ujf q b.p13
 have AL:=uhS q b.p13
 have I:=ueI q band.xx
 have V:=ueC q b.p14
 have S:=ug5 q rfl
 have AM:=uqA q b.hz
 have G:=udh q b.n0
 have AD:=ueh q b.n1
 have _Y:=udt q b.n3
 have AC:=Jos q gate.extra359
 have AJ:=JrL q gate.extra400
 have AE:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have BA:=kt9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BB:=kt5 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Z:=ktj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have Q:=kpF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have N:=kpP q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AO:=ks6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=ksG q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have R:=ksH q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AP:=ksI q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AQ:=ksJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AR:=ksK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AS:=wlB q geo.tr.1
 have BD:=JsF q geo.tr.2
 have AF:=JXM q band
 have AU:=JZW q band
 have BF:=wlN q band
 have AV:=yA6 q band
 have BG:=yfV q band
 have BH:=yzn q band
 have AG:=yHY q band
 have BI:=yHZ q band
 have BJ:=yI0 q band
 have BK:=yI1 q band
 have BL:=yI2 q band
 have BM:=yI3 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2B (z:=q) M K L A J B D (ui4 q gFee pos) (ugA q bad) AA E AI F H (ubz q pos) _X I V S G AC AE Q N W R AG
  ·exact k2C (z:=q) M K L A J O B D (ui5 q gFee neg) (ugA q bad) AA E AI F H P I V S G AC AE Q N W R AG
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2L (z:=q) AH M K L A J B D (ui4 q gFee pos) (ugS q bad) E F U H _X G _Y N AO
  ·exact k2M (z:=q) AH M K L A J O B D (ui5 q gFee neg) (ugS q bad) E F U H P G _Y N AO
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2J (z:=q) M K L AT A J O AW B D (ui4 q gFee pos) (uf9 q a9) AA E T F H (ubz q pos) P AZ _X BN I S AM G AD AC AE Q N W R BI BJ AF AS
  ·exact k2K (z:=q) M K L A J O B D (ui5 q gFee neg) (uf9 q a9) AA E T F H P I V S G AD AC AE Q N W R BK BL AF
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2F (z:=q) AB (JoS q bad) K L A B D (ui4 q gFee pos) E T F U H (ubz q pos) _X I V G _Y _Z N
  ·exact k2G (z:=q) AB (JoS q bad) K L A J O B D (ui5 q gFee neg) E T F U H P I V G _Y _Z N
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2P (z:=q) M K L A J B D (ui4 q gFee pos) (ugL q bad) AA E T F H (ubz q pos) _X I V S G AC AJ BB Q N W R AV
  ·exact k2Q (z:=q) M K L A J O B D (ui5 q gFee neg) (ugL q bad) AA E T F H P I V S G AC AJ BB Q N W R AV
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2H (z:=q) K L A B D (ui4 q gFee pos) (ugK q a8) E T F U H (ubz q pos) _X I V G _Y AJ _Z N
  ·exact k2I (z:=q) K L A J O B D (ui5 q gFee neg) (ugK q a8) E T F U H P I V G _Y AJ _Z N
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2V (z:=q) AB K L A B D (ui4 q gFee pos) (ugJ q bad) E T F U H (ubz q pos) _X I V G _Y _Z N
  ·exact k2W (z:=q) AB K L A J O B D (ui5 q gFee neg) (ugJ q bad) E T F U H P I V G _Y _Z N
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2N (z:=q) BC AX AY M K L AT A BE J O AW B D (ui4 q gFee pos) (ugC q a7) E AI F H (ubz q pos) P AZ _X I S G Q N W R AG AU AS BD
  ·exact k2O (z:=q) BC AX AY M K L A J O B D (ui5 q gFee neg) (ugC q a7) AA E AI F H P I V S G Q N W R AG AU
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2R (z:=q) AB M A J O B D (ui4 q gFee pos) (ugE q bad) E F U H (ubz q pos) P I S G BA _Z Q R
  ·exact k2S (z:=q) AB M A J O AK B D (ui5 q gFee neg) (ugE q bad) E F U H P AL I S G BA _Z Q R
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0Y (z:=q) AN AH M A J O B D (ui4 q gFee pos) (ugB q bad) E F (ubz q pos) P I S AM G AD _Y Q R
  ·exact k0Z (z:=q) AN AH M A J O AK B D (ui5 q gFee neg) (ugB q bad) E F P AL I S AM G AD _Y Q R
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2T (z:=q) M K L A J B D (ui4 q gFee pos) (ulD q ab) AA E T F U H (ubz q pos) _X I S G AC AE Q N W R AP AQ AR BM BH AF
  ·exact k2U (z:=q) M K L A J B D (ui5 q gFee neg) (ulD q ab) AA E T F U H _X I V S G AD AC AE Q N W R AP AQ AR BG BF AF
 ·by_contra! bad
  obtain ⟨aj,ak⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2D (z:=q) AB M A J O B D (ui4 q gFee pos) (ugj q aj) E T F U H (ubz q pos) P I G AD _Z Q
  ·exact k2E (z:=q) AB M A O AK B D (ui5 q gFee neg) (umf q ak) (ugj q aj) E T F U H P AL I S G _Z Q R
theorem kTv {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a7:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have BA:=JQP q gate.crossPlus73
 have AR:=JrN q gate.crossFour68
 have J:=Jg3 q gate.short41b
 have Q:=JQH q a7
 have A:=udf q b.p15
 have N:=ue8 q r.r3
 have O:=udr q b.p10
 have T:=ud8 q r.r0
 have P:=uen q r.r4
 have _Z:=ueo q b.p11
 have U:=ueR q b.p17
 have I:=ueE q r.r6
 have B:=umS q cut
 have D:=uoQ q mn
 have H:=udW q r.dn
 have AD:=uf5 q r.tn
 have AV:=ugu q r.ht
 have K:=udy q r.un
 have AO:=ujs q r.ixn
 have V:=ufd q r.ha
 have L:=ueb q band.cap
 have W:=ufe q r.sn
 have E:=udX q b.p9
 have M:=udY q b.p16
 have _Y:=ud3 q b.p8
 have F:=ueI q band.xx
 have R:=udh q b.n0
 have S:=ueh q b.n1
 have AF:=udt q b.n3
 have AZ:=kt9 q prices
 have G:=kpF q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact krH (z:=q) BA AR J Q A N P B D (ui4 q gFee pos) (ugD q bad) AV K V L W E (ubz q pos) F R AZ G
  ·exact krI (z:=q) BA AR J Q A N T P I B D (ui5 q gFee neg) (ugD q bad) AV K V L W E M F R AZ G
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact krD (z:=q) J A O _Z U B D (ui4 q gFee pos) (ugb q bad) H AD K L E _Y F S AF G
  ·exact krE (z:=q) J A O _Z U I B D (ui5 q gFee neg) (ugb q bad) H AD K AO L E M F S AF G
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have a7:=band.fine (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have aj:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have J:=Jg3 q gate.short41b
  have Q:=JQH q a7
  have A:=udf q b.p15
  have O:=udr q b.p10
  have AN:=ug9 q b.p12
  have _Z:=ueo q b.p11
  have U:=ueR q b.p17
  have I:=ueE q r.r6
  have B:=umS q cut
  have D:=uoQ q mn
  have AC:=uej q band.cc
  have H:=udW q r.dn
  have BQ:=ujr q aj
  have AD:=uf5 q r.tn
  have K:=udy q r.un
  have AO:=ujs q r.ixn
  have L:=ueb q band.cap
  have E:=udX q b.p9
  have M:=udY q b.p16
  have AP:=uiN q b.p16
  have _Y:=ud3 q b.p8
  have AQ:=ujf q b.p13
  have F:=ueI q band.xx
  have BS:=ug5 q rfl
  have S:=ueh q b.n1
  have AF:=udt q b.n3
  have AK:=kt5 q prices
  have G:=kpF q duo
  have AL:=kpP q duo
  have _X:=kpQ q duo
  have AG:=kq4 q duo
  have AH:=kq5 q duo
  have AI:=kq6 q duo
  have AM:=JQD q geo.tr.1
  have BB:=wlS q band
  have AJ:=wlR q band
  have BI:=wlZ q band
  have BJ:=yGD q band
  have BK:=yGE q band
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact krJ (z:=q) J Q A O AN _Z U B D (ui4 q gFee pos) AC H BQ AD K L E (ubz q pos) AP _Y AQ F BS S AF G AL AG AH AI BJ AJ AM (Joo q ⟨ht,bad⟩)
  ·exact krK (z:=q) J Q A O _Z U I B D (ui5 q gFee neg) AC H AD K AO L E M F S AF AK G _X AG AH AI BK BI BB (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
   have gFee:=rebate.1.1
   norm_num at gFee
   have AA:=Jli q failB
   have Q:=JQH q a7
   have BC:=urv q r.r2
   have A:=udf q b.p15
   have N:=ue8 q r.r3
   have O:=udr q b.p10
   have BE:=JZQ q r.r1
   have BF:=uz4 q r.r5
   have AN:=ug9 q b.p12
   have T:=ud8 q r.r0
   have P:=uen q r.r4
   have U:=ueR q b.p17
   have I:=ueE q r.r6
   have BP:=uk5 q r.r7
   have B:=umS q cut
   have D:=uoQ q mn
   have AB:=uft q a8
   have AC:=uej q band.cc
   have H:=udW q r.dn
   have AS:=uiY q bound
   have AT:=uid q gm
   have V:=ufd q r.ha
   have AX:=ug3 q jn
   have AE:=uge q lm
   have W:=ufe q r.sn
   have E:=udX q b.p9
   have M:=udY q b.p16
   have AP:=uiN q b.p16
   have _Y:=ud3 q b.p8
   have AQ:=ujf q b.p13
   have F:=ueI q band.xx
   have BR:=ueC q b.p14
   have R:=udh q b.n0
   have S:=ueh q b.n1
   have AK:=kt5 q prices
   have G:=kpF q duo
   have _X:=kpQ q duo
   have AG:=kq4 q duo
   have AH:=kq5 q duo
   have AI:=kq6 q duo
   have AM:=JQD q geo.tr.1
   have AJ:=wlR q band
   have BD:=JXG q env
   have BG:=yzI q band
   have BH:=yzJ q band
   have BL:=yGF q band
   have BM:=yGG q band
   have BN:=yGH q band
   have BO:=yGI q band
   by_contra! bad
   obtain ⟨a9,bad1,bad2,bad3,ai,bad5,ab,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjU (z:=q) (Jsz q ai) (Jss q ab) AA Q BC A N O BE BF AN T P U I BP B D (ui4 q gFee pos) AB AC H AS AT V AX AE W E (ubz q pos) M AP _Y AQ F R S AK G _X AG AH AI BG BL AJ AM
   ·exact kjV (z:=q) (Jsz q ai) (Jss q ab) AA Q A N O T P I B D (ui5 q gFee neg) AB AC H AS AT AX AE E M _Y F BR R S AK G _X AG AH AI BH BM BD BN BO AJ
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have AA:=Jli q failB
   have J:=Jg3 q gate.short41b
   have AY:=JsC q fit.area
   have A:=udf q b.p15
   have N:=ue8 q r.r3
   have T:=ud8 q r.r0
   have P:=uen q r.r4
   have I:=ueE q r.r6
   have B:=umS q cut
   have D:=uoQ q mn
   have AB:=uft q a8
   have H:=udW q r.dn
   have AU:=ulq q jt
   have K:=udy q r.un
   have AW:=uiE q gn
   have V:=ufd q r.ha
   have L:=ueb q band.cap
   have AE:=uge q lm
   have W:=ufe q r.sn
   have E:=udX q b.p9
   have M:=udY q b.p16
   have F:=ueI q band.xx
   have R:=udh q b.n0
   have G:=kpF q duo
   have AL:=kpP q duo
   have _X:=kpQ q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact krF (z:=q) AA J AY A N T P I B D (ui4 q gFee pos) (ugM q bad) AB H AU K AW V L AE W E M F R G AL _X
   ·exact krG (z:=q) AA J AY A N T P I B D (ui5 q gFee neg) (ugM q bad) AB H AU K AW V L AE W E M F R G AL _X
theorem kTw {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have AM:=JrI q gate.crossFour73
 have _Z:=JsB q gate.cross3
 have AO:=JXw q gate.short63
 have _X:=Jg3 q gate.short41b
 have AF:=Jst q gate.wr72
 have A:=udf q b.p15
 have B:=udr q b.p10
 have AI:=ug9 q b.p12
 have D:=ueo q b.p11
 have E:=ueR q b.p17
 have F:=up9 q cut
 have W:=uuD q mn
 have AA:=uiy q b.r0
 have AJ:=uoP q b.r1
 have AR:=uiz q b.r3
 have G:=yAl q mFee
 have R:=uej q band.cc
 have H:=udW q (le_refl 0)
 have I:=uf5 q (le_refl 0)
 have T:=ui6 q ht
 have J:=udy q (le_refl 0)
 have K:=ueb q band.cap
 have L:=udX q b.p9
 have AB:=udY q b.p16
 have S:=ud3 q b.p8
 have AK:=ujf q b.p13
 have AS:=uhS q b.p13
 have M:=ueI q band.xx
 have AE:=ueC q b.p14
 have AC:=uqA q b.hz
 have N:=udh q b.n0
 have AD:=ueh q b.n1
 have U:=udt q b.n3
 have AG:=Jos q gate.extra359
 have _Y:=JjU q gate.extra376
 have AP:=JrL q gate.extra400
 have AQ:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have O:=kpK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have Q:=kpG q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have P:=kpH q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AL:=yAx q gate.highPeak72
 have AH:=JQD q geo.tr.1
 have V:=JY6 q band
 have AN:=wts q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2X (z:=q) _X AF A B D E F W G (ujJ q gFee pos) (ugA q bad) R H I T J K L S M N U O Q P AN
  ·exact k2Y (z:=q) _X AF A B D E F G (ujK q gFee neg) (ugA q bad) R H I T J K L S M AE N U O Q P V
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k39 (z:=q) _X A B AI D E F W AA AJ G (ujJ q gFee pos) (ugS q bad) R H I T J K L (ubz q pos) AB S AK M AC N U _Y O Q P V AH
  ·exact k3a (z:=q) _X A B D E F G (ujK q gFee neg) (ugS q bad) R H I T J K L S M AE AC N U _Y O Q P V
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k37 (z:=q) AO AF A B D E F W G (ujJ q gFee pos) (uf9 q a9) R H I T J K L S M N AD O Q P V
  ·exact k38 (z:=q) AO AF A B D E F G (ujK q gFee neg) (uf9 q a9) R H I T J K L S M AE N AD O Q P V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k33 (z:=q) _Z (JoS q bad) A B D E F G (ujJ q gFee pos) R H I J K L S M N U O Q P
  ·exact k34 (z:=q) _Z (JoS q bad) A B D E F G (ujK q gFee neg) R H I J K L S M N U O Q P
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3d (z:=q) AF A B D E F W G (ujJ q gFee pos) (ugL q bad) R H I T J K L S M N AD AG _Y AP O Q P V
  ·exact k3e (z:=q) AF A B D E F G (ujK q gFee neg) (ugL q bad) R H I T J K L S M AE N AD AG _Y AP O Q P V
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k35 (z:=q) _Z A B D E F G (ujJ q gFee pos) (ugK q a8) R H I J K L S M N U O Q P
  ·exact k36 (z:=q) _Z A B D E F G (ujK q gFee neg) (ugK q a8) R H I J K L S M N U O Q P
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3j (z:=q) _Z A B D E F G (ujJ q gFee pos) (ugJ q bad) R H I J K L S M N U O Q P
  ·exact k3k (z:=q) _Z A B D E F G (ujK q gFee neg) (ugJ q bad) R H I J K L S M N U O Q P
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3b (z:=q) _X A B AI D E F W AA AJ G (ujJ q gFee pos) (ugC q a7) R H I T J K L (ubz q pos) AB S AK M AC N U _Y O Q P V AH
  ·exact k3c (z:=q) _X A B AI D E F AA AJ G (ujK q gFee neg) (ugC q a7) R H I T J K L AB AK M AE AC N U _Y O Q P V AH
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3f (z:=q) A B D E F W AA G (ujJ q gFee pos) (ugE q bad) H I J K L AB M N AD AG O P AL
  ·exact k3g (z:=q) A B D E F W AA G (ujK q gFee neg) (ugE q bad) H I J K L AB M N AD AG O P AL
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1a (z:=q) _X A B D E F W AA G (ujJ q gFee pos) (ugB q bad) R H I T J K L (ubz q pos) AB S M AC N U _Y O Q P V
  ·exact k1b (z:=q) _X A B D E F W AA AR G (ujK q gFee neg) (ugB q bad) R H I T J K L AB S AS M AE AC N U _Y O Q P V
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3h (z:=q) _X A B D E F W G (ujJ q gFee pos) (uhR q ab) R H I T J K L S M AC N AD _Y AQ O Q P AN
  ·exact k3i (z:=q) _X A B D E F G (ujK q gFee neg) (uhR q ab) R H I T J K L S M AE AC N AD _Y AQ O Q P V
 ·by_contra! bad
  obtain ⟨badL,ai⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k2Z (z:=q) AM _Z A B D E F W G (ujJ q gFee pos) (umf q ai) H I J K L S M N O Q P
  ·exact k32 (z:=q) AM _Z A B D E F W AA G (ujK q gFee neg) (umf q ai) H I J K L AB M N O Q P
theorem kTx {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have AU:=JQP q gate.crossPlus73
 have _Z:=JrN q gate.crossFour68
 have AK:=JrI q gate.crossFour73
 have AC:=Jg3 q gate.short41b
 have AS:=JXJ q fit.volume
 have A:=udf q b.p15
 have AA:=ue8 q r.r3
 have M:=udr q b.p10
 have R:=ud8 q r.r0
 have S:=uen q r.r4
 have N:=ueo q b.p11
 have O:=ueR q b.p17
 have B:=up9 q cut
 have T:=ueE q r.r6
 have D:=yAl q mFee
 have E:=uej q band.cc
 have F:=udW q r.dn
 have _Y:=uf5 q r.tn
 have U:=ugu q r.ht
 have G:=udy q r.un
 have BD:=ufd q r.ha
 have H:=ueb q band.cap
 have BE:=ufe q r.sn
 have I:=udX q b.p9
 have V:=udY q b.p16
 have P:=ud3 q b.p8
 have J:=ueI q band.xx
 have Q:=udh q b.n0
 have W:=udt q b.n3
 have _X:=kpK q duo
 have K:=kpG q duo
 have L:=kpH q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kk0 (z:=q) AU _Z AK AS A AA R S B T D (ujJ q gFee pos) (ugD q bad) E F U G H I V J Q K L
  ·exact kk1 (z:=q) AU _Z AS A AA R S B T D (ujK q gFee neg) (ugD q bad) E F U G BD H BE I V J Q K L
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kjW (z:=q) AC A M N O B D (ujJ q gFee pos) (ugb q bad) E F _Y G H I P J W _X K L
  ·exact kjX (z:=q) AC A M N O B D (ujK q gFee neg) (ugb q bad) E F _Y G H I P J W _X K L
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have AI:=JsC q fit.area
  have A:=udf q b.p15
  have M:=udr q b.p10
  have N:=ueo q b.p11
  have O:=ueR q b.p17
  have B:=up9 q cut
  have D:=yAl q mFee
  have E:=uej q band.cc
  have F:=udW q r.dn
  have _Y:=uf5 q r.tn
  have G:=udy q r.un
  have H:=ueb q band.cap
  have I:=udX q b.p9
  have P:=ud3 q b.p8
  have J:=ueI q band.xx
  have Q:=udh q b.n0
  have AG:=Jos q gate.extra359
  have AH:=JjU q gate.extra376
  have K:=kpG q duo
  have L:=kpH q duo
  have AJ:=kq7 q duo
  intro hd ht hu hi
  by_contra a7
  obtain ⟨h1,h2⟩:=not_or.mp a7
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kk2 (z:=q) AI A M N O B D (ujJ q gFee pos) E F _Y G H I P J Q AG AH K L AJ (JR3 q ⟨ht,bad⟩)
  ·exact kk3 (z:=q) AI A M N O B D (ujK q gFee neg) E F _Y G H I P J Q AG AH K L AJ (JR3 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have ai:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have AK:=JrI q gate.crossFour73
   have AB:=Jli q failB
   have AI:=JsC q fit.area
   have A:=udf q b.p15
   have M:=udr q b.p10
   have R:=ud8 q r.r0
   have S:=uen q r.r4
   have N:=ueo q b.p11
   have O:=ueR q b.p17
   have B:=up9 q cut
   have T:=ueE q r.r6
   have D:=yAl q mFee
   have AD:=uft q a8
   have E:=uej q band.cc
   have F:=udW q r.dn
   have AO:=uid q gm
   have BB:=ujr q ai
   have _Y:=uf5 q r.tn
   have U:=ugu q r.ht
   have G:=udy q r.un
   have AE:=uiE q gn
   have BC:=ujs q r.ixn
   have AQ:=ug3 q jn
   have H:=ueb q band.cap
   have AR:=umJ q ln
   have AF:=uge q lm
   have I:=udX q b.p9
   have V:=udY q b.p16
   have P:=ud3 q b.p8
   have J:=ueI q band.xx
   have AL:=ueC q b.p14
   have BF:=ug5 q rfl
   have Q:=udh q b.n0
   have W:=udt q b.n3
   have AG:=Jos q gate.extra359
   have AH:=JjU q gate.extra376
   have _X:=kpK q duo
   have K:=kpG q duo
   have L:=kpH q duo
   have AJ:=kq7 q duo
   have AV:=JR8 q band
   have AW:=wlH q band
   by_contra! bad
   obtain ⟨a7,bad1,a9,bad3,bad4,ab,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kk4 (z:=q) (JQM q ab) (JXI q a9) (JXA q a7) AK AB AI A M R S N O B T D (ujJ q gFee pos) AD E F AO _Y U G AE AQ H AR AF I V P J Q W AG AH _X K L AJ AV
   ·exact kk5 (z:=q) (JQM q ab) (JXI q a9) (JXA q a7) AK AB AI A M R S N O B T D (ujK q gFee neg) AD E F AO BB U G AE BC AQ H AR AF I V P J AL BF Q W AG AH _X K L AJ AW
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AT:=JXH q gate.cross15
   have _Z:=JrN q gate.crossFour68
   have AB:=Jli q failB
   have AC:=Jg3 q gate.short41b
   have A:=udf q b.p15
   have AA:=ue8 q r.r3
   have M:=udr q b.p10
   have AX:=JZQ q r.r1
   have R:=ud8 q r.r0
   have S:=uen q r.r4
   have N:=ueo q b.p11
   have O:=ueR q b.p17
   have B:=up9 q cut
   have AZ:=uuD q mn
   have T:=ueE q r.r6
   have BA:=uk5 q r.r7
   have D:=yAl q mFee
   have AN:=unh q r.bn
   have AD:=uft q a8
   have E:=uej q band.cc
   have F:=udW q r.dn
   have AP:=ulq q jt
   have U:=ugu q r.ht
   have G:=udy q r.un
   have AE:=uiE q gn
   have H:=ueb q band.cap
   have AF:=uge q lm
   have I:=udX q b.p9
   have V:=udY q b.p16
   have P:=ud3 q b.p8
   have J:=ueI q band.xx
   have AL:=ueC q b.p14
   have Q:=udh q b.n0
   have W:=udt q b.n3
   have _X:=kpK q duo
   have K:=kpG q duo
   have L:=kpH q duo
   have AM:=JY6 q band
   have AY:=yGJ q
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kjY (z:=q) AT _Z AB AC A AA M AX R S N O B AZ T BA D (ujJ q gFee pos) (ugM q bad) AN AD E F AP U G AE H AF I V P J Q W _X K L AM AY
   ·exact kjZ (z:=q) AT _Z AB AC A AA M R S N O B T D (ujK q gFee neg) (ugM q bad) AN AD E F AP U G AE H AF I V P J AL Q W _X K L AM
theorem kTy {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have AT:=JXH q gate.cross15
 have AU:=JQP q gate.crossPlus73
 have AI:=JrI q gate.crossFour73
 have _Z:=Jg3 q gate.short41b
 have AC:=Jst q gate.wr72
 have I:=udf q b.p15
 have J:=udr q b.p10
 have AK:=ug9 q b.p12
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have M:=up9 q cut
 have S:=uuD q mn
 have Q:=uiy q b.r0
 have AM:=uoP q b.r1
 have AF:=uiz q b.r3
 have P:=uej q band.cc
 have D:=udW q (le_refl 0)
 have E:=uf5 q (le_refl 0)
 have F:=udy q (le_refl 0)
 have L:=ueb q band.cap
 have G:=udX q b.p9
 have R:=udY q b.p16
 have U:=ud3 q b.p8
 have AN:=ujf q b.p13
 have AG:=uhS q b.p13
 have N:=ueI q band.xx
 have AH:=ueC q b.p14
 have AO:=uqA q b.hz
 have H:=udh q b.n0
 have AP:=ueh q b.n1
 have V:=udt q b.n3
 have T:=Jos q gate.extra359
 have _X:=JjU q gate.extra376
 have AA:=JrL q gate.extra400
 have AQ:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have _Y:=kpR q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have K:=kpL q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have W:=kpM q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AD:=kpN q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have O:=kpT q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AR:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have AJ:=JQD q geo.tr.1
 have AB:=JR8 q band
 have AE:=JY6 q band
 have AL:=wts q band
 have AS:=yI4 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3l (z:=q) AT AU _Z AC I J A B M S (urw q mFee pos) (ujJ q gFee pos) (ugA q bad) P D E F L G (ubz q pos) U N H K W O AB
  ·exact k3m (z:=q) _Z AC I J A B M Q (urx q mFee neg) (ujK q gFee neg) (ugA q bad) P D E F L G R N H T K AD O AB
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9I (z:=q) _Z AC I J A B M S (urw q mFee pos) (ujJ q gFee pos) (ugS q bad) P D E F L G (ubz q pos) U H V T _X K W AB
  ·exact k9J (z:=q) _Z I J A B M Q (urx q mFee neg) (ujK q gFee neg) (ugS q bad) P D E F L G R H V _X K AD AB
 ·by_contra! bad
  have a8:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9G (z:=q) AC I J AK A B M S Q AM (urw q mFee pos) (ujJ q gFee pos) (uf9 q a8) P D E F L G (ubz q pos) R U AN N H T _X K W O AB AJ
  ·exact k9H (z:=q) AC I J A B M Q (urx q mFee neg) (ujK q gFee neg) (uf9 q a8) P D E F L G R N H T _X K W AD O AB
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3p (z:=q) (JoS q bad) I J A B M S (urw q mFee pos) (ujJ q gFee pos) D E F L G U N H V AA _Y K O
  ·exact k3q (z:=q) (JoS q bad) I J A B Q (urx q mFee neg) (ujK q gFee neg) P D E F L G R N AH H V AA _Y K O
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9M (z:=q) AI AC I J A B M S (urw q mFee pos) (ujJ q gFee pos) (ugL q bad) P D E F L G (ubz q pos) U N H T _X AA K W O AB
  ·exact k9N (z:=q) AI _Z I J A B M Q (urx q mFee neg) (ujK q gFee neg) (ugL q bad) P D E F L G R N H AA K AD O AB
 ·by_contra! bad
  have a7:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3r (z:=q) I J A B M S (urw q mFee pos) (ujJ q gFee pos) (ugK q a7) D E F L G U N H V AA _Y K O
  ·exact k3s (z:=q) I J A B Q (urx q mFee neg) (ujK q gFee neg) (ugK q a7) P D E F L G R N AH H V AA _Y K O
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9S (z:=q) I J A B M S (urw q mFee pos) (ujJ q gFee pos) (ugJ q bad) D E F L G U N H V AA _Y K O
  ·exact k9T (z:=q) I J A B Q (urx q mFee neg) (ujK q gFee neg) (ugJ q bad) P D E F L G R N AH H V AA _Y K O
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9K (z:=q) _Z AC I J AK A B M S Q AM (urw q mFee pos) (ujJ q gFee pos) P D E F L G (ubz q pos) R U AN N H T _X K W O (wle q bad) AB AJ
  ·exact k9L (z:=q) _Z I J A B M Q (urx q mFee neg) (ujK q gFee neg) P D E F L G R N H T K AD O (wle q bad) AS
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9O (z:=q) I J A B M S Q (urw q mFee pos) (ujJ q gFee pos) (ugE q bad) D E F L G R N H T _Y K W O
  ·exact k9P (z:=q) A B M S Q AF (urx q mFee neg) (ujK q gFee neg) (ugE q bad) D E F L G R AG N H T _Y K W O
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1c (z:=q) _Z AC I J A B M S Q (urw q mFee pos) (ujJ q gFee pos) (ugB q bad) P D E F L G (ubz q pos) R U AO H V T _X K W AE
  ·exact k1d (z:=q) _Z I J A B M S Q AF (urx q mFee neg) (ujK q gFee neg) (ugB q bad) P D E F G R AG AO H V _X K W AD AE
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9Q (z:=q) AC I J A B M S (urw q mFee pos) (ujJ q gFee pos) (uhR q a9) P D E F L G (ubz q pos) U N H AP T _X AQ K W O AR AE
  ·exact k9R (z:=q) _Z I J A B M Q (urx q mFee neg) (ujK q gFee neg) (uhR q a9) P D E F G R U N H AP T AQ _Y W AD O AR AE
 ·by_contra! bad
  obtain ⟨ab,ai⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k3n (z:=q) I J A B M S Q (urw q mFee pos) (ujJ q gFee pos) (umf q ai) (ugj q ab) D E F L G (ubz q pos) R U N H V T _X AA _Y K O AL
  ·exact k3o (z:=q) I J A B M S Q AF (urx q mFee neg) (ujK q gFee neg) (umf q ai) (ugj q ab) P D E F L G R AG N H V T _X AA _Y K O AL
theorem kTz {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AQ:=JXH q gate.cross15
 have BC:=JrI q gate.crossFour73
 have W:=Jg3 q gate.short41b
 have A:=udf q b.p15
 have AN:=ue8 q r.r3
 have G:=udr q b.p10
 have P:=ud8 q r.r0
 have Q:=uen q r.r4
 have R:=ueo q b.p11
 have N:=ueR q b.p17
 have H:=up9 q cut
 have I:=uuD q mn
 have J:=ueE q r.r6
 have T:=uej q band.cc
 have B:=udW q r.dn
 have AW:=ujr q ab
 have AG:=ugu q r.ht
 have D:=udy q r.un
 have AR:=ujs q r.ixn
 have AY:=ufd q r.ha
 have E:=ueb q band.cap
 have AZ:=ufe q r.sn
 have F:=udX q b.p9
 have K:=udY q b.p16
 have L:=ud3 q b.p8
 have M:=ueI q band.xx
 have BE:=ueC q b.p14
 have BA:=ug5 q rfl
 have U:=udh q b.n0
 have AP:=ueh q b.n1
 have _Z:=udt q b.n3
 have AA:=Jos q gate.extra359
 have AB:=JjU q gate.extra376
 have AK:=kpR q duo
 have O:=kpL q duo
 have AC:=kpN q duo
 have AL:=kpT q duo
 have BB:=kqk q duo
 have AT:=wlI q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kka (z:=q) A AN G P Q H I J (urw q mFee pos) (ujJ q gFee pos) (ugD q bad) B AG D AY E AZ F (ubz q pos) K L M U AP _Z AA AB AC AL BB AT
  ·exact kkb (z:=q) BC A AN P Q N H I J (urx q mFee neg) (ujK q gFee neg) (ugD q bad) T B AG D AY E AZ F K L M U AP O AC AL BB AT
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kk6 (z:=q) AQ W A G R N H I (urw q mFee pos) (ujJ q gFee pos) (ugb q bad) B AW D E F L M BA AP _Z AK O
  ·exact kk7 (z:=q) AQ W A G R N J (urx q mFee neg) (ujK q gFee neg) (ugb q bad) T B AW D AR E F K M BE BA AP _Z AK O
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have _X:=JsC q fit.area
  have A:=udf q b.p15
  have G:=udr q b.p10
  have R:=ueo q b.p11
  have N:=ueR q b.p17
  have H:=up9 q cut
  have I:=uuD q mn
  have J:=ueE q r.r6
  have S:=unh q r.bn
  have B:=udW q r.dn
  have AX:=uf5 q r.tn
  have D:=udy q r.un
  have AR:=ujs q r.ixn
  have E:=ueb q band.cap
  have F:=udX q b.p9
  have K:=udY q b.p16
  have L:=ud3 q b.p8
  have M:=ueI q band.xx
  have AA:=Jos q gate.extra359
  have AB:=JjU q gate.extra376
  have AK:=kpR q duo
  have V:=kpS q duo
  have _Y:=kpM q duo
  intro hd ht hu hi
  by_contra a7
  obtain ⟨h1,h2⟩:=not_or.mp a7
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kkc (z:=q) _X A G R N H I (urw q mFee pos) (ujJ q gFee pos) S B AX D E F L M AA AB AK V _Y (JR3 q ⟨ht,bad⟩)
  ·exact kkd (z:=q) _X A G R N H I J (urx q mFee neg) (ujK q gFee neg) S B AX D AR E F K M AA AB AK V _Y (JR3 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AS:=JQP q gate.crossPlus73
   have AM:=JrN q gate.crossFour68
   have AE:=Jli q failB
   have W:=Jg3 q gate.short41b
   have BD:=Jst q gate.wr72
   have _X:=JsC q fit.area
   have A:=udf q b.p15
   have AN:=ue8 q r.r3
   have G:=udr q b.p10
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have H:=up9 q cut
   have I:=uuD q mn
   have J:=ueE q r.r6
   have S:=unh q r.bn
   have AF:=uft q a8
   have T:=uej q band.cc
   have B:=udW q r.dn
   have AU:=uiY q bound
   have AV:=uid q gm
   have AO:=ulq q jt
   have AG:=ugu q r.ht
   have D:=udy q r.un
   have AH:=uiE q gn
   have AI:=ug3 q jn
   have E:=ueb q band.cap
   have AJ:=uge q lm
   have F:=udX q b.p9
   have K:=udY q b.p16
   have L:=ud3 q b.p8
   have M:=ueI q band.xx
   have U:=udh q b.n0
   have AA:=Jos q gate.extra359
   have AB:=JjU q gate.extra376
   have O:=kpL q duo
   have V:=kpS q duo
   have _Y:=kpM q duo
   have AC:=kpN q duo
   have AL:=kpT q duo
   have AD:=JR8 q band
   by_contra! bad
   obtain ⟨a7,bad1,a9,bad3,bad4,ai,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kke (z:=q) (JXI q a9) (JXA q a7) AE _X A G P Q H I J (urw q mFee pos) (ujJ q gFee pos) S AF T B AU AV AO AG D AH AI E AJ F (ubz q pos) K L M U AA AB O V _Y AL AD
   ·exact kkf (z:=q) (JQM q ai) (JXI q a9) (JXA q a7) AS AM AE W BD A AN G P Q H I J (urx q mFee neg) (ujK q gFee neg) S AF T B AU AV AG D AH AI E AJ F K L M U O V _Y AC AL AD
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AQ:=JXH q gate.cross15
   have AS:=JQP q gate.crossPlus73
   have AM:=JrN q gate.crossFour68
   have AE:=Jli q failB
   have W:=Jg3 q gate.short41b
   have _X:=JsC q fit.area
   have A:=udf q b.p15
   have G:=udr q b.p10
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have R:=ueo q b.p11
   have N:=ueR q b.p17
   have H:=up9 q cut
   have I:=uuD q mn
   have J:=ueE q r.r6
   have S:=unh q r.bn
   have AF:=uft q a8
   have T:=uej q band.cc
   have B:=udW q r.dn
   have AO:=ulq q jt
   have D:=udy q r.un
   have AH:=uiE q gn
   have AI:=ug3 q jn
   have E:=ueb q band.cap
   have AJ:=uge q lm
   have F:=udX q b.p9
   have K:=udY q b.p16
   have L:=ud3 q b.p8
   have U:=udh q b.n0
   have _Z:=udt q b.n3
   have O:=kpL q duo
   have V:=kpS q duo
   have _Y:=kpM q duo
   have AC:=kpN q duo
   have AD:=JR8 q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kk8 (z:=q) AQ AS AM AE W _X A G P Q R N H I J (urw q mFee pos) (ujJ q gFee pos) (ugM q bad) S AF T B AO D AH AI E AJ F (ubz q pos) K L U _Z O V _Y AD
   ·exact kk9 (z:=q) AM AE W _X A G P Q R N H J (urx q mFee neg) (ujK q gFee neg) (ugM q bad) S AF T B AO D AH AI E AJ F K L U _Z O V AC AD
end ProximityPrize.SubmissionBinaryLower.ucl
end
