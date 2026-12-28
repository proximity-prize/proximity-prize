import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x2
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x8
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x12
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.PriceLift85x6
import ProximityPrize.SubmissionBinaryLower.PriceLift85x7
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kUp {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have AL:=JQP q gate.crossPlus73
 have AJ:=JrI q gate.crossFour73
 have AE:=JsB q gate.cross3
 have AB:=Jg3 q gate.short41b
 have N:=udf q b.p15
 have O:=udr q b.p10
 have A:=ueo q b.p11
 have B:=ueR q b.p17
 have D:=up9 q cut
 have M:=uuD q mn
 have P:=uiy q b.r0
 have AH:=uiz q b.r3
 have _Z:=uej q band.cc
 have E:=udW q (le_refl 0)
 have T:=uf5 q (le_refl 0)
 have AC:=ui6 q ht
 have F:=udy q (le_refl 0)
 have G:=ueb q band.cap
 have H:=udX q b.p9
 have Q:=udY q b.p16
 have AA:=ud3 q b.p8
 have AI:=uhS q b.p13
 have I:=ueI q band.xx
 have _X:=uqA q b.hz
 have J:=udh q b.n0
 have V:=ueh q b.n1
 have R:=udt q b.n3
 have AF:=Jos q gate.extra359
 have U:=JjU q gate.extra376
 have _Y:=JrL q gate.extra400
 have AG:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have K:=kpO q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have L:=kpI q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have S:=kpU q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AK:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have W:=JR8 q band
 have AD:=JY6 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9U (z:=q) AB N O A B D M (ujJ q gFee pos) (ugA q bad) E T AC F G H (ubz q pos) AA I _X J R U K L S W
  ·exact k9V (z:=q) AB N O A B D M P (ujK q gFee neg) (ugA q bad) E T AC F G H Q I _X J R U K L S W
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ka4 (z:=q) N O A B D M (ujJ q gFee pos) (ugS q bad) E T AC F G H (ubz q pos) AA I _X J R U K L S W
  ·exact ka5 (z:=q) N O A B D M P (ujK q gFee neg) (ugS q bad) E T AC F G H Q I _X J R U K L S W
 ·by_contra! bad
  have a8:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ka2 (z:=q) N O A B D M P (ujJ q gFee pos) (uf9 q a8) _Z E T F G H Q AA I J V AF AG K L W
  ·exact ka3 (z:=q) N O A B D M P (ujK q gFee neg) (uf9 q a8) _Z E T F G H Q I J V AF AG K L W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9Y (z:=q) (JoS q bad) N O A B D M P (ujJ q gFee pos) E F G H Q I J V R _Y K L S
  ·exact k9Z (z:=q) (JoS q bad) N O A B D M P (ujK q gFee neg) E F G H Q I J V R _Y K L S
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ka8 (z:=q) AL AJ N O A B D M P (ujJ q gFee pos) (ugL q bad) E T F G H Q I J V K L
  ·exact ka9 (z:=q) AL AJ N O A B D P (ujK q gFee neg) (ugL q bad) _Z E T F G H Q I J V K L
 ·by_contra! bad
  have a7:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ka0 (z:=q) N O A B D M P (ujJ q gFee pos) (ugK q a7) E F G H Q I J V R _Y K L S
  ·exact ka1 (z:=q) N O A B D M P (ujK q gFee neg) (ugK q a7) E F G H Q I J V R _Y K L S
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kae (z:=q) AE N O A B D M P (ujJ q gFee pos) (ugJ q bad) E F G H Q I J R _Y K L S
  ·exact kaf (z:=q) AE N O A B D M P (ujK q gFee neg) (ugJ q bad) E F G H Q I J R _Y K L S
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ka6 (z:=q) AB N O A B D M (ujJ q gFee pos) E T AC F G H (ubz q pos) AA I _X J R U K L S (wle q bad) W
  ·exact ka7 (z:=q) AB N O A B D M P (ujK q gFee neg) E T AC F G H Q I _X J R U K L S (wle q bad) W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaa (z:=q) AE A B D M P (ujJ q gFee pos) (ugE q bad) E F G H (ubz q pos) Q I J R U K L S
  ·exact kab (z:=q) AE A B D M P AH (ujK q gFee neg) (ugE q bad) E F G H Q AI I J R U K L S
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1e (z:=q) AB N O A B D M P (ujJ q gFee pos) (ugB q bad) E T F G H (ubz q pos) Q AA I _X J R U K L S AD
  ·exact k1f (z:=q) AB N O A B D M P AH (ujK q gFee neg) (ugB q bad) _Z E T F G H Q AI I _X J R U K L S AD
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kac (z:=q) N O A B D M P (ujJ q gFee pos) (uhR q a9) _Z E T F G H (ubz q pos) Q AA I _X J V AF U AG K L AK W
  ·exact kad (z:=q) N O A B D M P (ujK q gFee neg) (uhR q a9) _Z E T F G H Q AA I _X J V AF U AG K L AK W
 ·by_contra! bad
  obtain ⟨ab,ai⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9W (z:=q) N O A B D M P (ujJ q gFee pos) (umf q ai) (ugj q ab) E T F G H (ubz q pos) Q I J V R U _Y K L S AD
  ·exact k9X (z:=q) N O A B D M P AH (ujK q gFee neg) (umf q ai) (ugj q ab) _Z E T F G H Q AI I J V R U _Y K L S AD
theorem kUs {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have BA:=JXH q gate.cross15
 have AQ:=JrI q gate.crossFour73
 have _Z:=Jg3 q gate.short41b
 have J:=udf q b.p15
 have K:=udr q b.p10
 have T:=ud8 q r.r0
 have _X:=uen q r.r4
 have R:=ueo q b.p11
 have A:=ueR q b.p17
 have B:=up9 q cut
 have L:=uuD q mn
 have M:=ueE q r.r6
 have AT:=uej q band.cc
 have D:=udW q r.dn
 have AM:=ujr q a9
 have AK:=uf5 q r.tn
 have U:=ugu q r.ht
 have I:=udy q r.un
 have W:=ujs q r.ixn
 have AN:=ufd q r.ha
 have E:=ueb q band.cap
 have AO:=ufe q r.sn
 have F:=udX q b.p9
 have N:=udY q b.p16
 have S:=ud3 q b.p8
 have G:=ueI q band.xx
 have AP:=ug5 q rfl
 have O:=udh q b.n0
 have AL:=ueh q b.n1
 have P:=udt q b.n3
 have Q:=kpO q duo
 have H:=kpI q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kkk (z:=q) AQ T _X A B L M (ujJ q gFee pos) (ugD q bad) D U I E F N S G O AL P Q H
  ·exact kkl (z:=q) AQ T _X A B M (ujK q gFee neg) (ugD q bad) AT D U I AN E AO F N G O AL P Q H
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kkg (z:=q) BA _Z J K A B L (ujJ q gFee pos) (ugb q bad) D AK I E F (ubz q pos) G AL P Q H
  ·exact kkh (z:=q) BA _Z J K R A B M (ujK q gFee neg) (ugb q bad) AT D AM I W E F N G AP AL P Q H
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have gFee:=rebate.1.1
  norm_num at gFee
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AS:=JsB q gate.cross3
  have V:=JsC q fit.area
  have J:=udf q b.p15
  have K:=udr q b.p10
  have BE:=ug9 q b.p12
  have R:=ueo q b.p11
  have A:=ueR q b.p17
  have B:=up9 q cut
  have L:=uuD q mn
  have M:=ueE q r.r6
  have BH:=uk5 q r.r7
  have D:=udW q r.dn
  have AM:=ujr q a9
  have AK:=uf5 q r.tn
  have I:=udy q r.un
  have W:=ujs q r.ixn
  have E:=ueb q band.cap
  have F:=udX q b.p9
  have N:=udY q b.p16
  have S:=ud3 q b.p8
  have G:=ueI q band.xx
  have AP:=ug5 q rfl
  have O:=udh q b.n0
  have P:=udt q b.n3
  have H:=kpI q duo
  have AG:=kpU q duo
  have AI:=kqa q duo
  have BB:=JR2 q geo.tr.1
  have BF:=yGK q geo.tr.2
  intro hd ht hu hi
  by_contra a7
  obtain ⟨h1,h2⟩:=not_or.mp a7
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kkm (z:=q) AS V J K R A B L (ujJ q gFee pos) D AM AK E F S G AP O P H AG AI (JR3 q ⟨ht,bad⟩)
  ·exact kkn (z:=q) AS V J K BE R A B L M BH (ujK q gFee neg) D AK I W E F N G O P H AG AI BB BF (JR3 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have _Y:=Jli q failB
   have V:=JsC q fit.area
   have J:=udf q b.p15
   have K:=udr q b.p10
   have T:=ud8 q r.r0
   have R:=ueo q b.p11
   have A:=ueR q b.p17
   have B:=up9 q cut
   have L:=uuD q mn
   have M:=ueE q r.r6
   have AA:=unh q r.bn
   have AB:=uft q a8
   have D:=udW q r.dn
   have AU:=uiY q bound
   have AV:=uid q gm
   have U:=ugu q r.ht
   have I:=udy q r.un
   have AC:=uiE q gn
   have W:=ujs q r.ixn
   have AX:=ug3 q jn
   have E:=ueb q band.cap
   have BI:=umJ q ln
   have AD:=uge q lm
   have F:=udX q b.p9
   have N:=udY q b.p16
   have S:=ud3 q b.p8
   have G:=ueI q band.xx
   have O:=udh q b.n0
   have P:=udt q b.n3
   have AY:=Jos q gate.extra359
   have AE:=JjU q gate.extra376
   have Q:=kpO q duo
   have H:=kpI q duo
   have AF:=kq8 q duo
   have AH:=kq9 q duo
   have AI:=kqa q duo
   have AZ:=kql q duo
   have AJ:=JR8 q band
   have BD:=JY6 q band
   have AR:=wlI q band
   have BG:=wts q band
   by_contra! bad
   obtain ⟨a7,bad1,ab,bad3,bad4,ai,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kko (z:=q) (JXI q ab) (JXA q a7) _Y V J K T R A B L M (ujJ q gFee pos) AA AB D AU AV U I AC AX E AD F (ubz q pos) N S G O P AY AE Q H AF AH AI AZ AR AJ
   ·exact kkp (z:=q) (JQM q ai) (JXI q ab) (JXA q a7) _Y V J K T R A B L M (ujK q gFee neg) AA AB D AU AV U I AC W AX E BI AD F N S G O P AY AE Q H AF AH AI AZ BG AR BD
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have _Y:=Jli q failB
   have _Z:=Jg3 q gate.short41b
   have V:=JsC q fit.area
   have J:=udf q b.p15
   have BC:=ue8 q r.r3
   have K:=udr q b.p10
   have T:=ud8 q r.r0
   have _X:=uen q r.r4
   have R:=ueo q b.p11
   have A:=ueR q b.p17
   have B:=up9 q cut
   have L:=uuD q mn
   have M:=ueE q r.r6
   have AA:=unh q r.bn
   have AB:=uft q a8
   have D:=udW q r.dn
   have AW:=ulq q jt
   have U:=ugu q r.ht
   have I:=udy q r.un
   have AC:=uiE q gn
   have W:=ujs q r.ixn
   have AN:=ufd q r.ha
   have E:=ueb q band.cap
   have AD:=uge q lm
   have AO:=ufe q r.sn
   have F:=udX q b.p9
   have N:=udY q b.p16
   have S:=ud3 q b.p8
   have G:=ueI q band.xx
   have O:=udh q b.n0
   have AE:=JjU q gate.extra376
   have Q:=kpO q duo
   have H:=kpI q duo
   have AF:=kq8 q duo
   have AG:=kpU q duo
   have AH:=kq9 q duo
   have AJ:=JR8 q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kki (z:=q) _Y _Z V J K T _X A B L M (ujJ q gFee pos) (ugM q bad) AA AB D AW U I AC E AD F N S G O AE Q H AF AG AH AJ
   ·exact kkj (z:=q) _Y _Z V J BC K T _X R A B L M (ujK q gFee neg) (ugM q bad) AA AB D AW U I AC W AN E AD AO F N S G O AE Q H AF AG AH AJ
theorem kUt {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have AV:=JXH q gate.cross15
 have AL:=JrI q gate.crossFour73
 have Q:=JsA q gate.crossEven73
 have AS:=JXw q gate.short63
 have _Y:=Jg3 q gate.short41b
 have AD:=Jst q gate.wr72
 have G:=JQE q fine2048
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AQ:=ug9 q b.p12
 have A:=ueo q b.p11
 have N:=ueR q b.p17
 have O:=uiy q b.r0
 have AH:=uiz q b.r3
 have B:=um5 q cut
 have D:=unN q mn
 have AE:=yIC q mFee
 have E:=udW q (le_refl 0)
 have _Z:=uf5 q (le_refl 0)
 have _X:=ui6 q ht
 have F:=udy q (le_refl 0)
 have H:=udX q b.p9
 have P:=udY q b.p16
 have AT:=uiN q b.p16
 have R:=ud3 q b.p8
 have AU:=ujf q b.p13
 have AI:=uhS q b.p13
 have U:=ueI q band.xx
 have M:=ueC q b.p14
 have AA:=ug5 q rfl
 have AN:=uqA q b.hz
 have J:=udh q b.n0
 have V:=ueh q b.n1
 have S:=udt q b.n3
 have AF:=Jos q gate.extra359
 have AJ:=JjU q gate.extra376
 have AO:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AB:=kpC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have I:=kpu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kpJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=ks7 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=kmN q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AK:=kmO q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AP:=JQD q geo.tr.1
 have AG:=JXD q band
 have AR:=yzY q band
 have AM:=yzo q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9b (z:=q) AD G K L A B D (ugA q bad) (ujR q gFee pos) E _Z F H (ubz q pos) R M J I W
  ·exact k9e (z:=q) AS AD G K L A N O B D (ugA q bad) (ujS q gFee neg) E _Z F H P M J I
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kag (z:=q) AV _Y G K L A B D (ugS q bad) AE (ujR q gFee pos) E _Z F H (ubz q pos) R M AA S I AC
  ·exact kah (z:=q) _Y G K L A N O B D (ugS q bad) AE (ujS q gFee neg) E _Z F H P AA AN J S AJ I AC AG AM
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9p (z:=q) AD G K L A B D (uf9 q a9) (ujR q gFee pos) E F H (ubz q pos) R M J V I W
  ·exact k9q (z:=q) AD G K L A N O B D (uf9 q a9) (ujS q gFee neg) E F H P M J V I W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9l (z:=q) Q G (JoS q bad) K L A B D (ujR q gFee pos) E _X F H (ubz q pos) R U M J S I T
  ·exact k9m (z:=q) Q G (JoS q bad) K L A N O B D (ujS q gFee neg) E _X F H P U M J S I T
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9r (z:=q) AL Q G K L A B D (ujR q gFee pos) (ugL q bad) E F H (ubz q pos) R M J V I W
  ·exact k9s (z:=q) AL Q G K L A N O B D (ujS q gFee neg) (ugL q bad) E F H P M J V I W
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9n (z:=q) Q G K L A B D (ujR q gFee pos) (ugK q a8) E _X F H (ubz q pos) R U M J S I T
  ·exact k9o (z:=q) Q G K L A N O B D (ujS q gFee neg) (ugK q a8) E _X F H P U M J S I T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9v (z:=q) Q G K L A B D (ugJ q bad) (ujR q gFee pos) E _X F H (ubz q pos) R U M J S I T
  ·exact k9w (z:=q) Q G K L A N O B D (ugJ q bad) (ujS q gFee neg) E _X F H P U M J S I T
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kai (z:=q) _Y G K L AQ A N B D AE (ujR q gFee pos) (ugC q a7) E _Z _X F H (ubz q pos) AT R AU AA AN J S AF AJ I AC AG AP
  ·exact kaj (z:=q) _Y G K L A N O B D AE (ujS q gFee neg) (ugC q a7) E _Z _X F H P R AA J S AF AJ I AC AG AR
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9t (z:=q) Q G A N O B D (ujR q gFee pos) (ugE q bad) E F H (ubz q pos) P U M J V AB I T
  ·exact k9u (z:=q) Q G A N O AH B D (ujS q gFee neg) (ugE q bad) E F H P AI U M J V AB I T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ6 (z:=q) _Y G K L A N O B D (ujR q gFee pos) (ugB q bad) E F H P J S AB I W
  ·exact YZ7 (z:=q) _Y G A N O AH B D (ujS q gFee neg) (ugB q bad) E F H P AI J S AB I W
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kak (z:=q) G K L A B D (ujR q gFee pos) (ulD q ab) E F H (ubz q pos) R M AA J V AF AO I W AK
  ·exact kal (z:=q) G K L A N B D (ujS q gFee neg) (ulD q ab) E F H R AA J V AF AO I W AK AM
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9j (z:=q) Q G A N B D (ujR q gFee pos) (ugj q ai) E F H (ubz q pos) R U M J V AB I T
  ·exact k9k (z:=q) Q G A N O AH B D (ujS q gFee neg) (ugj q ai) E F H P AI U M J V AB I T
theorem kUu {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have _Y:=JrN q gate.crossFour68
 have S:=Jg3 q gate.short41b
 have D:=JQE q fine2048
 have F:=udf q b.p15
 have _Z:=ue8 q r.r3
 have I:=udr q b.p10
 have U:=ud8 q r.r0
 have AF:=uen q r.r4
 have V:=ueo q b.p11
 have M:=ueR q b.p17
 have W:=ueE q r.r6
 have A:=um5 q cut
 have B:=unN q mn
 have G:=udW q r.dn
 have AC:=uf5 q r.tn
 have AM:=ugu q r.ht
 have J:=udy q r.un
 have AX:=ujs q r.ixn
 have AG:=ufd q r.ha
 have AH:=ufe q r.sn
 have E:=udX q b.p9
 have _X:=udY q b.p16
 have O:=ud3 q b.p8
 have K:=ueC q b.p14
 have H:=udh q b.n0
 have L:=ueh q b.n1
 have T:=udt q b.n3
 have AI:=kpC q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kin (z:=q) _Y S D F _Z AF A B (ujR q gFee pos) (ugD q bad) AM J AG AH E (ubz q pos) K H L T AI
  ·exact kio (z:=q) _Y S D F _Z U AF W A B (ujS q gFee neg) (ugD q bad) AM J AG AH E _X K H L T AI
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kim (z:=q) S D F I V A B (ugb q bad) (ujR q gFee pos) G AC J E (ubz q pos) O K L T AI
  ·exact kiw (z:=q) S D F I V M W A B (ugb q bad) (ujS q gFee neg) G AC J AX E _X K L T AI
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine2048:=band.fine2048 (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have D:=JQE q fine2048
  have F:=udf q b.p15
  have I:=udr q b.p10
  have V:=ueo q b.p11
  have M:=ueR q b.p17
  have A:=um5 q cut
  have B:=unN q mn
  have N:=yIC q mFee
  have G:=udW q r.dn
  have AC:=uf5 q r.tn
  have J:=udy q r.un
  have E:=udX q b.p9
  have AJ:=uiN q b.p16
  have O:=ud3 q b.p8
  have P:=ueI q band.xx
  have K:=ueC q b.p14
  have H:=udh q b.n0
  have L:=ueh q b.n1
  have Q:=kpu q prices
  have R:=kpV q prices
  have AE:=kqb q duo
  have AQ:=kpJ q prices
  have AR:=JQD q geo.tr.1
  have AW:=JXv q geo.tr.2
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kks (z:=q) D I M A B N (ujR q gFee pos) G AC J E (ubz q pos) AJ P K H L Q R AE AQ AR AW (Joo q ⟨ht,bad⟩)
  ·exact kkt (z:=q) D F I V M A B N (ujS q gFee neg) G AC J E O P K H L Q R AE AQ (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AA:=Jli q failB
   have D:=JQE q fine2048
   have AT:=urv q r.r2
   have F:=udf q b.p15
   have _Z:=ue8 q r.r3
   have I:=udr q b.p10
   have AU:=uz4 q r.r5
   have AV:=ug9 q b.p12
   have U:=ud8 q r.r0
   have AF:=uen q r.r4
   have M:=ueR q b.p17
   have W:=ueE q r.r6
   have A:=um5 q cut
   have B:=unN q mn
   have N:=yIC q mFee
   have AB:=uft q a7
   have G:=udW q r.dn
   have AK:=uiY q bound
   have AG:=ufd q r.ha
   have AO:=ug3 q jn
   have AD:=uge q lm
   have AH:=ufe q r.sn
   have E:=udX q b.p9
   have _X:=udY q b.p16
   have AJ:=uiN q b.p16
   have O:=ud3 q b.p8
   have AY:=ujf q b.p13
   have P:=ueI q band.xx
   have K:=ueC q b.p14
   have H:=udh q b.n0
   have L:=ueh q b.n1
   have Q:=kpu q prices
   have R:=kpV q prices
   have AE:=kqb q duo
   have AS:=wlB q geo.tr.1
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,bad4,bad5,a9,ab⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kku (z:=q) (Jss q a9) (Jsw q ab) AA D AT _Z AU AV M A B N (ujR q gFee pos) AB G AK AG AO AD AH E (ubz q pos) AJ O AY P K H L Q R AE AS
   ·exact kkv (z:=q) (Jss q a9) (Jsw q ab) AA D F _Z I U AF W A B N (ujS q gFee neg) AB G AK AO AD E _X P K H L Q R AE
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have _Y:=JrN q gate.crossFour68
   have AA:=Jli q failB
   have S:=Jg3 q gate.short41b
   have D:=JQE q fine2048
   have F:=udf q b.p15
   have I:=udr q b.p10
   have U:=ud8 q r.r0
   have V:=ueo q b.p11
   have M:=ueR q b.p17
   have W:=ueE q r.r6
   have A:=um5 q cut
   have B:=unN q mn
   have N:=yIC q mFee
   have AB:=uft q a7
   have G:=udW q r.dn
   have AL:=ulq q jt
   have J:=udy q r.un
   have AN:=uiE q gn
   have AD:=uge q lm
   have E:=udX q b.p9
   have _X:=udY q b.p16
   have O:=ud3 q b.p8
   have P:=ueI q band.xx
   have H:=udh q b.n0
   have T:=udt q b.n3
   have Q:=kpu q prices
   have R:=kpV q prices
   have AP:=kqm q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kkq (z:=q) _Y AA S D F I U V A B N (ujR q gFee pos) (ugM q bad) AB G AL J AN AD E (ubz q pos) O P H T Q R AP
   ·exact kkr (z:=q) _Y AA S D F I U M W A B N (ujS q gFee neg) (ugM q bad) AB G AL J AN AD E _X O P H T Q R AP
theorem kUv {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have AU:=JXH q gate.cross15
 have AK:=JrI q gate.crossFour73
 have Q:=JsA q gate.crossEven73
 have AR:=JXw q gate.short63
 have _Y:=Jg3 q gate.short41b
 have AE:=Jst q gate.wr72
 have G:=JQE q fine2048
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AP:=ug9 q b.p12
 have A:=ueo q b.p11
 have N:=ueR q b.p17
 have O:=uiy q b.r0
 have AG:=uiz q b.r3
 have B:=um5 q cut
 have D:=unN q mn
 have E:=udW q (le_refl 0)
 have _Z:=uf5 q (le_refl 0)
 have U:=ui6 q ht
 have F:=udy q (le_refl 0)
 have H:=udX q b.p9
 have P:=udY q b.p16
 have AS:=uiN q b.p16
 have S:=ud3 q b.p8
 have AT:=ujf q b.p13
 have AH:=uhS q b.p13
 have V:=ueI q band.xx
 have M:=ueC q b.p14
 have AA:=ug5 q rfl
 have AM:=uqA q b.hz
 have J:=udh q b.n0
 have W:=ueh q b.n1
 have R:=udt q b.n3
 have AF:=Jos q gate.extra359
 have AI:=JjU q gate.extra376
 have AN:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AB:=kpC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have I:=kpu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _X:=kpJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=ks7 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=kmQ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AJ:=kn1 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AO:=JQD q geo.tr.1
 have AD:=JXD q band
 have AL:=yzo q band
 have AQ:=yI5 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9b (z:=q) AE G K L A B D (ugA q bad) (ujR q gFee pos) E _Z F H (ubz q pos) S M J I _X
  ·exact k9e (z:=q) AR AE G K L A N O B D (ugA q bad) (ujS q gFee neg) E _Z F H P M J I
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kam (z:=q) AU _Y G K L A B D (ugS q bad) (ujR q gFee pos) E _Z F H (ubz q pos) S M AA R I AC
  ·exact kan (z:=q) _Y G K L A N O B D (ugS q bad) (ujS q gFee neg) E _Z F H P AA AM J R AI I AC AD AL
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9p (z:=q) AE G K L A B D (uf9 q a9) (ujR q gFee pos) E F H (ubz q pos) S M J W I _X
  ·exact k9q (z:=q) AE G K L A N O B D (uf9 q a9) (ujS q gFee neg) E F H P M J W I _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9l (z:=q) Q G (JoS q bad) K L A B D (ujR q gFee pos) E U F H (ubz q pos) S V M J R I T
  ·exact k9m (z:=q) Q G (JoS q bad) K L A N O B D (ujS q gFee neg) E U F H P V M J R I T
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9r (z:=q) AK Q G K L A B D (ujR q gFee pos) (ugL q bad) E F H (ubz q pos) S M J W I _X
  ·exact k9s (z:=q) AK Q G K L A N O B D (ujS q gFee neg) (ugL q bad) E F H P M J W I _X
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9n (z:=q) Q G K L A B D (ujR q gFee pos) (ugK q a8) E U F H (ubz q pos) S V M J R I T
  ·exact k9o (z:=q) Q G K L A N O B D (ujS q gFee neg) (ugK q a8) E U F H P V M J R I T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9v (z:=q) Q G K L A B D (ugJ q bad) (ujR q gFee pos) E U F H (ubz q pos) S V M J R I T
  ·exact k9w (z:=q) Q G K L A N O B D (ugJ q bad) (ujS q gFee neg) E U F H P V M J R I T
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kao (z:=q) _Y G K L AP A N B D (ujR q gFee pos) (ugC q a7) E _Z U F H (ubz q pos) AS S AT AA AM J R AF AI I AC AD AO
  ·exact kap (z:=q) _Y G K L A N O B D (ujS q gFee neg) (ugC q a7) E _Z U F H P AA J R AF AI I AC AD AQ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9t (z:=q) Q G A N O B D (ujR q gFee pos) (ugE q bad) E F H (ubz q pos) P V M J W AB I T
  ·exact k9u (z:=q) Q G A N O AG B D (ujS q gFee neg) (ugE q bad) E F H P AH V M J W AB I T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ6 (z:=q) _Y G K L A N O B D (ujR q gFee pos) (ugB q bad) E F H P J R AB I _X
  ·exact YZ7 (z:=q) _Y G A N O AG B D (ujS q gFee neg) (ugB q bad) E F H P AH J R AB I _X
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaq (z:=q) G K L A B D (ujR q gFee pos) (ulD q ab) E U F H (ubz q pos) S M AA J AF AN I _X AJ
  ·exact kar (z:=q) G K L A N B D (ujS q gFee neg) (ulD q ab) E U F H S AA J W AF AN I _X AJ AD AL
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9j (z:=q) Q G A N B D (ujR q gFee pos) (ugj q ai) E F H (ubz q pos) S V M J W AB I T
  ·exact k9k (z:=q) Q G A N O AG B D (ujS q gFee neg) (ugj q ai) E F H P AH V M J W AB I T
theorem kUw {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have AO:=JrN q gate.crossFour68
 have W:=Jg3 q gate.short41b
 have D:=JQE q fine2048
 have F:=udf q b.p15
 have _X:=ue8 q r.r3
 have H:=udr q b.p10
 have U:=ud8 q r.r0
 have AD:=uen q r.r4
 have V:=ueo q b.p11
 have N:=ueR q b.p17
 have O:=ueE q r.r6
 have A:=um5 q cut
 have B:=unN q mn
 have G:=udW q r.dn
 have P:=uf5 q r.tn
 have AA:=ugu q r.ht
 have I:=udy q r.un
 have AM:=ujs q r.ixn
 have AE:=ufd q r.ha
 have AF:=ufe q r.sn
 have E:=udX q b.p9
 have Q:=udY q b.p16
 have R:=ud3 q b.p8
 have L:=ueC q b.p14
 have AC:=udh q b.n0
 have M:=ueh q b.n1
 have J:=udt q b.n3
 have K:=kpC q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kin (z:=q) AO W D F _X AD A B (ujR q gFee pos) (ugD q bad) AA I AE AF E (ubz q pos) L AC M J K
  ·exact kio (z:=q) AO W D F _X U AD O A B (ujS q gFee neg) (ugD q bad) AA I AE AF E Q L AC M J K
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kim (z:=q) W D F H V A B (ugb q bad) (ujR q gFee pos) G P I E (ubz q pos) R L M J K
  ·exact kiw (z:=q) W D F H V N O A B (ugb q bad) (ujS q gFee neg) G P I AM E Q L M J K
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have W:=Jg3 q gate.short41b
  have D:=JQE q fine2048
  have AK:=urv q r.r2
  have F:=udf q b.p15
  have H:=udr q b.p10
  have AL:=ug9 q b.p12
  have V:=ueo q b.p11
  have N:=ueR q b.p17
  have O:=ueE q r.r6
  have A:=um5 q cut
  have B:=unN q mn
  have G:=udW q r.dn
  have AR:=ujr q ab
  have P:=uf5 q r.tn
  have I:=udy q r.un
  have AM:=ujs q r.ixn
  have E:=udX q b.p9
  have Q:=udY q b.p16
  have AG:=uiN q b.p16
  have R:=ud3 q b.p8
  have AN:=ujf q b.p13
  have BD:=uhS q b.p13
  have L:=ueC q b.p14
  have AV:=ug5 q rfl
  have BE:=uqA q b.hz
  have M:=ueh q b.n1
  have AH:=JjU q gate.extra376
  have K:=kpC q prices
  have S:=kpu q prices
  have T:=kpW q duo
  have BG:=kqo q duo
  have AI:=JQD q geo.tr.1
  have AX:=wlC q band
  have AJ:=JXD q band
  have AY:=JR7 q shift
  have AZ:=JXF q geo.tr.2
  have BA:=wlF q geo.tr.1
  intro hd ht hu hi
  by_contra a8
  obtain ⟨h1,h2⟩:=not_or.mp a8
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kky (z:=q) D AK H AL N A B (yIO q mFee pos) (ujR q gFee pos) G AR P I E (ubz q pos) AG R AN L AV M K S T AI (Joo q ⟨ht,bad⟩)
  ·exact kkz (z:=q) W D F H V N O A B (yIP q mFee neg) (ujS q gFee neg) G AR P I AM E Q AG BD L AV BE M AH K S T BG AY AJ AX BA AZ (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have _Y:=Jli q failB
   have D:=JQE q fine2048
   have AK:=urv q r.r2
   have F:=udf q b.p15
   have _X:=ue8 q r.r3
   have H:=udr q b.p10
   have BB:=uz4 q r.r5
   have AL:=ug9 q b.p12
   have U:=ud8 q r.r0
   have AD:=uen q r.r4
   have N:=ueR q b.p17
   have O:=ueE q r.r6
   have A:=um5 q cut
   have B:=unN q mn
   have _Z:=uft q a7
   have G:=udW q r.dn
   have AP:=uiY q bound
   have AQ:=uid q gm
   have P:=uf5 q r.tn
   have AE:=ufd q r.ha
   have AU:=ug3 q jn
   have AB:=uge q lm
   have AF:=ufe q r.sn
   have E:=udX q b.p9
   have Q:=udY q b.p16
   have AG:=uiN q b.p16
   have R:=ud3 q b.p8
   have AN:=ujf q b.p13
   have L:=ueC q b.p14
   have M:=ueh q b.n1
   have J:=udt q b.n3
   have K:=kpC q prices
   have S:=kpu q prices
   have BF:=kpJ q prices
   have T:=kpW q duo
   have AI:=JQD q geo.tr.1
   have AJ:=JXD q band
   have BC:=yGL q band
   by_contra! bad
   obtain ⟨a8,bad1,bad2,bad3,a9,bad5,ai,aj⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kkA (z:=q) (Jsz q a9) _Y D AK _X BB AL N A B (yIO q mFee pos) (ujR q gFee pos) _Z G AP AQ P AE AU AB AF E (ubz q pos) AG R AN L J K S T AI
   ·exact kkB (z:=q) (Jsz q a9) (Jss q ai) (Jsw q aj) _Y D F _X H U AD O A B (yIP q mFee neg) (ujS q gFee neg) _Z G AP AQ P AU AB E Q M J K S BF T AJ BC
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have _Y:=Jli q failB
   have D:=JQE q fine2048
   have F:=udf q b.p15
   have H:=udr q b.p10
   have U:=ud8 q r.r0
   have V:=ueo q b.p11
   have N:=ueR q b.p17
   have O:=ueE q r.r6
   have A:=um5 q cut
   have B:=unN q mn
   have _Z:=uft q a7
   have G:=udW q r.dn
   have AS:=ulq q jt
   have AA:=ugu q r.ht
   have I:=udy q r.un
   have AT:=uiE q gn
   have AB:=uge q lm
   have E:=udX q b.p9
   have Q:=udY q b.p16
   have R:=ud3 q b.p8
   have AC:=udh q b.n0
   have J:=udt q b.n3
   have AH:=JjU q gate.extra376
   have S:=kpu q prices
   have T:=kpW q duo
   have AW:=kqn q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kkw (z:=q) _Y D F H U V A B (yIO q mFee pos) (ujR q gFee pos) (ugM q bad) _Z G AS AA I AT AB E (ubz q pos) R AC J AH S T AW
   ·exact kkx (z:=q) _Y D F H U N O A B (yIP q mFee neg) (ujS q gFee neg) (ugM q bad) _Z G AS AA I AT AB E Q R AC J AH S T AW
theorem kUx {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have AK:=JrI q gate.crossFour73
 have R:=JsA q gate.crossEven73
 have AQ:=JXw q gate.short63
 have AA:=Jg3 q gate.short41b
 have AB:=Jst q gate.wr72
 have F:=JQE q fine2048
 have L:=udf q b.p15
 have M:=udr q b.p10
 have AP:=ug9 q b.p12
 have I:=ueo q b.p11
 have N:=ueR q b.p17
 have P:=uiy q b.r0
 have AF:=uiz q b.r3
 have A:=um5 q cut
 have B:=unN q mn
 have D:=udW q (le_refl 0)
 have _Y:=uf5 q (le_refl 0)
 have _X:=ui6 q ht
 have E:=udy q (le_refl 0)
 have G:=udX q b.p9
 have Q:=udY q b.p16
 have AR:=uiN q b.p16
 have S:=ud3 q b.p8
 have AS:=ujf q b.p13
 have AG:=uhS q b.p13
 have O:=ueI q band.xx
 have K:=ueC q b.p14
 have AL:=ug5 q rfl
 have AH:=uqA q b.hz
 have J:=udh q b.n0
 have V:=ueh q b.n1
 have T:=udt q b.n3
 have AI:=Jos q gate.extra359
 have AM:=JjU q gate.extra376
 have AN:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have _Z:=kpC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have H:=kpu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kpJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=kqc q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have U:=ks7 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AJ:=kn6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AO:=JQD q geo.tr.1
 have AD:=JXD q band
 have AE:=yzo q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9b (z:=q) AB F L M I A B (ugA q bad) (ujR q gFee pos) D _Y E G (ubz q pos) S K J H W
  ·exact k9e (z:=q) AQ AB F L M I N P A B (ugA q bad) (ujS q gFee neg) D _Y E G Q K J H
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kas (z:=q) F L M I A B (ugS q bad) (ujR q gFee pos) D _Y E G (ubz q pos) S O K AH T AM H AC
  ·exact kat (z:=q) AA F L M I N P A B (ugS q bad) (ujS q gFee neg) D _Y E G Q O AH T AM H AC AD AE
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9p (z:=q) AB F L M I A B (uf9 q a9) (ujR q gFee pos) D E G (ubz q pos) S K J V H W
  ·exact k9q (z:=q) AB F L M I N P A B (uf9 q a9) (ujS q gFee neg) D E G Q K J V H W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9l (z:=q) R F (JoS q bad) L M I A B (ujR q gFee pos) D _X E G (ubz q pos) S O K J T H U
  ·exact k9m (z:=q) R F (JoS q bad) L M I N P A B (ujS q gFee neg) D _X E G Q O K J T H U
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9r (z:=q) AK R F L M I A B (ujR q gFee pos) (ugL q bad) D E G (ubz q pos) S K J V H W
  ·exact k9s (z:=q) AK R F L M I N P A B (ujS q gFee neg) (ugL q bad) D E G Q K J V H W
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9n (z:=q) R F L M I A B (ujR q gFee pos) (ugK q a8) D _X E G (ubz q pos) S O K J T H U
  ·exact k9o (z:=q) R F L M I N P A B (ujS q gFee neg) (ugK q a8) D _X E G Q O K J T H U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9v (z:=q) R F L M I A B (ugJ q bad) (ujR q gFee pos) D _X E G (ubz q pos) S O K J T H U
  ·exact k9w (z:=q) R F L M I N P A B (ugJ q bad) (ujS q gFee neg) D _X E G Q O K J T H U
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kau (z:=q) AA F AP N A B (ujR q gFee pos) (ugC q a7) D _Y E G (ubz q pos) AR S AS O K AH J AI H AC AO
  ·exact kav (z:=q) AA F L M I N P A B (ujS q gFee neg) (ugC q a7) D _Y E G Q O J T H AC AD AE
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9t (z:=q) R F I N P A B (ujR q gFee pos) (ugE q bad) D E G (ubz q pos) Q O K J V _Z H U
  ·exact k9u (z:=q) R F I N P AF A B (ujS q gFee neg) (ugE q bad) D E G Q AG O K J V _Z H U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YZ6 (z:=q) AA F L M I N P A B (ujR q gFee pos) (ugB q bad) D E G Q J T _Z H W
  ·exact YZ7 (z:=q) AA F I N P AF A B (ujS q gFee neg) (ugB q bad) D E G Q AG J T _Z H W
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaw (z:=q) F L M I A B (ujR q gFee pos) (ulD q ab) D _X E G (ubz q pos) S O K AL J AI AN H W AJ
  ·exact kax (z:=q) F L M I N A B (ujS q gFee neg) (ulD q ab) D _X E G S O AL J V AI AN H W AJ AD AE
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9j (z:=q) R F I N A B (ujR q gFee pos) (ugj q ai) D E G (ubz q pos) S O K J V _Z H U
  ·exact k9k (z:=q) R F I N P AF A B (ujS q gFee neg) (ugj q ai) D E G Q AG O K J V _Z H U
theorem kUy {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AK:=JrN q gate.crossFour68
 have I:=Jg3 q gate.short41b
 have D:=JQE q fine2048
 have G:=udf q b.p15
 have V:=ue8 q r.r3
 have K:=udr q b.p10
 have S:=ud8 q r.r0
 have W:=uen q r.r4
 have R:=ueo q b.p11
 have T:=ueR q b.p17
 have M:=ueE q r.r6
 have A:=um5 q cut
 have B:=unN q mn
 have H:=udW q r.dn
 have AH:=ujr q a8
 have _Z:=uf5 q r.tn
 have AN:=ugu q r.ht
 have L:=udy q r.un
 have AI:=ujs q r.ixn
 have AD:=ufd q r.ha
 have AE:=ufe q r.sn
 have E:=udX q b.p9
 have N:=udY q b.p16
 have U:=ud3 q b.p8
 have F:=ueC q b.p14
 have AJ:=ug5 q rfl
 have AB:=udh q b.n0
 have J:=ueh q b.n1
 have AF:=udt q b.n3
 have AG:=kpC q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kin (z:=q) AK I D G V W A B (ujR q gFee pos) (ugD q bad) AN L AD AE E (ubz q pos) F AB J AF AG
  ·exact kio (z:=q) AK I D G V S W M A B (ujS q gFee neg) (ugD q bad) AN L AD AE E N F AB J AF AG
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kim (z:=q) I D G K R A B (ugb q bad) (ujR q gFee pos) H _Z L E (ubz q pos) U F J AF AG
  ·exact kkC (z:=q) I D G K R T M A B (ugb q bad) (ujS q gFee neg) H AH _Z AI E N F AJ J AF AG
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine2048:=band.fine2048 (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have I:=Jg3 q gate.short41b
  have D:=JQE q fine2048
  have G:=udf q b.p15
  have K:=udr q b.p10
  have AT:=ug9 q b.p12
  have R:=ueo q b.p11
  have T:=ueR q b.p17
  have M:=ueE q r.r6
  have A:=um5 q cut
  have B:=unN q mn
  have H:=udW q r.dn
  have AH:=ujr q a8
  have _Z:=uf5 q r.tn
  have L:=udy q r.un
  have AI:=ujs q r.ixn
  have E:=udX q b.p9
  have N:=udY q b.p16
  have AU:=uiN q b.p16
  have U:=ud3 q b.p8
  have AV:=ujf q b.p13
  have O:=ueI q band.xx
  have F:=ueC q b.p14
  have AJ:=ug5 q rfl
  have J:=ueh q b.n1
  have P:=kpu q prices
  have Q:=kpX q duo
  have AC:=kqd q duo
  have AS:=JQD q geo.tr.1
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kkF (z:=q) I D AT R T A B (ujR q gFee pos) H AH _Z L E (ubz q pos) AU U AV O F AJ J P Q AC AS (JR3 q ⟨ht,bad⟩)
  ·exact kkG (z:=q) I D G K R T M A B (ujS q gFee neg) H _Z L AI E N O F J P Q AC (JR3 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have _X:=Jli q failB
   have D:=JQE q fine2048
   have G:=udf q b.p15
   have V:=ue8 q r.r3
   have K:=udr q b.p10
   have S:=ud8 q r.r0
   have W:=uen q r.r4
   have M:=ueE q r.r6
   have A:=um5 q cut
   have B:=unN q mn
   have _Y:=uft q a7
   have H:=udW q r.dn
   have AL:=uiY q bound
   have AM:=uid q gm
   have AD:=ufd q r.ha
   have AP:=ug3 q jn
   have AA:=uge q lm
   have AE:=ufe q r.sn
   have E:=udX q b.p9
   have N:=udY q b.p16
   have O:=ueI q band.xx
   have F:=ueC q b.p14
   have J:=ueh q b.n1
   have P:=kpu q prices
   have Q:=kpX q duo
   have AC:=kqd q duo
   by_contra! bad
   obtain ⟨a9,bad1,bad2,aj,ak,bad5,ai,ab⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kkH (z:=q) (JQJ q aj) (Jss q ai) (Jsw q ab) _X D G V K W A B (ujR q gFee pos) _Y H AL AM AP AA E O F J P Q AC
   ·exact kkI (z:=q) (Jsz q ak) (Jsw q ab) _X D G V S W M A B (ujS q gFee neg) _Y H AL AM AD AP AA AE E N O F J P Q AC
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have _X:=Jli q failB
   have I:=Jg3 q gate.short41b
   have D:=JQE q fine2048
   have AQ:=JsC q fit.area
   have G:=udf q b.p15
   have K:=udr q b.p10
   have S:=ud8 q r.r0
   have R:=ueo q b.p11
   have T:=ueR q b.p17
   have M:=ueE q r.r6
   have A:=um5 q cut
   have B:=unN q mn
   have _Y:=uft q a7
   have H:=udW q r.dn
   have L:=udy q r.un
   have AO:=uiE q gn
   have AA:=uge q lm
   have E:=udX q b.p9
   have N:=udY q b.p16
   have U:=ud3 q b.p8
   have O:=ueI q band.xx
   have F:=ueC q b.p14
   have AB:=udh q b.n0
   have P:=kpu q prices
   have Q:=kpX q duo
   have AR:=kqc q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kkD (z:=q) _X I D AQ G K S R A B (ujR q gFee pos) (ugM q bad) _Y H L AO AA E (ubz q pos) U O F AB P Q AR
   ·exact kkE (z:=q) _X I D AQ G K S T M A B (ujS q gFee neg) (ugM q bad) _Y H L AO AA E N U O F AB P Q AR
theorem kUz {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have BI:=JQP q gate.crossPlus73
 have AW:=JsB q gate.cross3
 have AB:=JsA q gate.crossEven73
 have AZ:=Jg3 q gate.short41b
 have AK:=Jst q gate.wr72
 have Q:=JQI q fine256
 have M:=udf q b.p15
 have L:=udr q b.p10
 have AX:=ug9 q b.p12
 have H:=ueo q b.p11
 have K:=ueR q b.p17
 have V:=uiy q b.r0
 have BH:=uoP q b.r1
 have AQ:=uiz q b.r3
 have A:=um2 q cut
 have I:=upi q mn
 have B:=yIy q mFee
 have AL:=uej q band.cc
 have D:=udW q (le_refl 0)
 have AA:=uf5 q (le_refl 0)
 have P:=ui6 q ht
 have E:=udy q (le_refl 0)
 have O:=ueb q band.cap
 have F:=udX q b.p9
 have W:=udY q b.p16
 have AR:=uiN q b.p16
 have T:=ud3 q b.p8
 have BA:=ujf q b.p13
 have AS:=uhS q b.p13
 have G:=ueI q band.xx
 have _X:=ueC q b.p14
 have R:=ug5 q rfl
 have J:=udh q b.n0
 have AM:=ueh q b.n1
 have S:=udt q b.n3
 have AH:=Jos q gate.extra359
 have BB:=JjU q gate.extra376
 have AC:=JrL q gate.extra400
 have AD:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have N:=kpA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AN:=kqe q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AE:=kpv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=kpp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=kpD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=kpZ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AG:=kq0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have BC:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have _Z:=kn7 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AI:=kn8 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AJ:=kn9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AT:=kna q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AU:=knb q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have BD:=JQD q geo.tr.1
 have AO:=JR6 q band
 have AV:=JrF q geo.tr.1
 have BE:=Jsv q geo.tr.2
 have BF:=JsF q geo.tr.2
 have AY:=wlO q band
 have BG:=yA9 q band
 have AP:=yI6 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kay (z:=q) AK M L H A I B (ujL q gFee pos) (ugA q bad) D AA E O F (ubz q pos) T G J N _Y U
  ·exact kaz (z:=q) AK M L H K V A I B (ujM q gFee neg) (ugA q bad) D AA E O F W G J N _Y U
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaI (z:=q) AZ Q M L H K A I B (ujL q gFee pos) (ugS q bad) D AA E O F T G R S BB N AJ
  ·exact kaJ (z:=q) AZ Q M L H K A I B (ujM q gFee neg) (ugS q bad) D AA E O F T G R S BB N AJ
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaG (z:=q) Q L K A I B (ujL q gFee pos) (uf9 q a9) D P E F (ubz q pos) AR G R J AM AH AD N AE _Y U AG AI AY AV BF
  ·exact kaH (z:=q) Q M L H K A I B (ujM q gFee neg) (uf9 q a9) AL D P E F T G _X R J AM AH AD N AE _Y U AG AI BG
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaC (z:=q) (JoS q bad) M L H A I B (ujL q gFee pos) D P E O F (ubz q pos) T G _X R J S AC AF _Z
  ·exact kaD (z:=q) (JoS q bad) M L H K V A I B (ujM q gFee neg) D P E O F W G _X R J S AC AF _Z
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaM (z:=q) AW AB M L H K A I B (ujL q gFee pos) (ugL q bad) D P E O F T G J N _Y U
  ·exact kaN (z:=q) AW AB M L H K A I B (ujM q gFee neg) (ugL q bad) D P E O F T G J N _Y U
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaE (z:=q) M L H A I B (ujL q gFee pos) (ugK q a8) D P E O F (ubz q pos) T G _X R J S AC AF _Z
  ·exact kaF (z:=q) M L H K V A I B (ujM q gFee neg) (ugK q a8) D P E O F W G _X R J S AC AF _Z
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaS (z:=q) M L H A I B (ujL q gFee pos) (ugJ q bad) D P E O F (ubz q pos) T G _X R J S AC AF _Z
  ·exact kaT (z:=q) M L H K V A I B (ujM q gFee neg) (ugJ q bad) D P E O F W G _X R J S AC AF _Z
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaK (z:=q) AK Q M L AX H K BH A I B (ujL q gFee pos) (ugC q a7) D AA P E F (ubz q pos) AR T BA G R J AH AD N AE _Y _Z AJ AY BD
  ·exact kaL (z:=q) BI AK Q M L H K V A I B (ujM q gFee neg) (ugC q a7) AL D AA P E F W T G _X R J AD N AE _Y _Z AJ AP AO
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaO (z:=q) AB Q H K V A I B (ujL q gFee pos) (ugE q bad) D E O F (ubz q pos) W G J S N AN U
  ·exact kaP (z:=q) AB Q H K V AQ A I B (ujM q gFee neg) (ugE q bad) D E O F W AS G J S N AN U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k1g (z:=q) Q M L H K V A I B (ujL q gFee pos) (ugB q bad) D E F W G J S N AN AG BC
  ·exact YYM (z:=q) Q H K V AQ A I B (ujM q gFee neg) (ugB q bad) D E F W AS G J S N AN AG BC
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaQ (z:=q) Q M L AX H K A I B (ujL q gFee pos) (ulD q ab) AL D P E O F (ubz q pos) AR T BA G _X R J AM AH AD N AE _Y U AG AI AT AU AP AO AV BE
  ·exact kaR (z:=q) Q M L H K A B (ujM q gFee neg) (ulD q ab) AL D AA P E F T G _X R J AM AH AD N AE _Y U AG AI AT AU AP AO
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaA (z:=q) AB Q H K V A I B (ujL q gFee pos) (ugj q ai) D P E O F (ubz q pos) W G J S N U
  ·exact kaB (z:=q) AB Q H K V AQ A I B (ujM q gFee neg) (ugj q ai) D P E O F W AS G J S N U
theorem kUA {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AZ:=JrN q gate.crossFour68
 have I:=Jg3 q gate.short41b
 have Q:=JQI q fine256
 have D:=udf q b.p15
 have U:=ue8 q r.r3
 have M:=udr q b.p10
 have _Y:=ud8 q r.r0
 have O:=uen q r.r4
 have _Z:=ueo q b.p11
 have V:=ueR q b.p17
 have W:=ueE q r.r6
 have A:=um2 q cut
 have E:=upi q mn
 have G:=udW q r.dn
 have AK:=ujr q a8
 have R:=uf5 q r.tn
 have BD:=ugu q r.ht
 have N:=udy q r.un
 have BR:=ujs q r.ixn
 have AL:=ufd q r.ha
 have J:=ueb q band.cap
 have AM:=ufe q r.sn
 have B:=udX q b.p9
 have _X:=udY q b.p16
 have K:=ud3 q b.p8
 have H:=ueI q band.xx
 have AN:=ug5 q rfl
 have S:=udh q b.n0
 have L:=ueh q b.n1
 have F:=udt q b.n3
 have AE:=kpA q prices
 have BJ:=kqe q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kkN (z:=q) AZ I Q D U O A E (ujL q gFee pos) (ugD q bad) BD N AL J AM B (ubz q pos) S L F BJ
  ·exact kkO (z:=q) AZ I Q D U _Y O W A E (ujM q gFee neg) (ugD q bad) BD N AL J AM B _X S L F BJ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kkJ (z:=q) I D M _Z V A E (ujL q gFee pos) (ugb q bad) G AK R J B K H AN L F AE
  ·exact kkK (z:=q) I D M _Z V W A E (ujM q gFee neg) (ugb q bad) G R N BR J B _X H L F AE
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine256:=band.fine256 (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have I:=Jg3 q gate.short41b
  have Q:=JQI q fine256
  have AR:=urv q r.r2
  have D:=udf q b.p15
  have M:=udr q b.p10
  have AT:=ug9 q b.p12
  have _Z:=ueo q b.p11
  have V:=ueR q b.p17
  have A:=um2 q cut
  have E:=upi q mn
  have P:=yIy q mFee
  have AC:=uej q band.cc
  have G:=udW q r.dn
  have AK:=ujr q a8
  have R:=uf5 q r.tn
  have N:=udy q r.un
  have J:=ueb q band.cap
  have B:=udX q b.p9
  have AV:=uiN q b.p16
  have K:=ud3 q b.p8
  have AW:=ujf q b.p13
  have H:=ueI q band.xx
  have AX:=ueC q b.p14
  have AN:=ug5 q rfl
  have L:=ueh q b.n1
  have F:=udt q b.n3
  have T:=kpY q duo
  have AF:=kqf q duo
  have AG:=kqg q duo
  have AO:=kpv q prices
  have AH:=kpp q prices
  have AY:=kpD q prices
  have AP:=kqh q duo
  have AI:=kpZ q duo
  have AJ:=kq0 q duo
  have AQ:=kqi q duo
  have BL:=JR6 q band
  have AS:=JQO q band
  have BN:=JrF q geo.tr.1
  have BO:=Jsv q geo.tr.2
  have AU:=JY8 q band
  have BQ:=yGM q band
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kkP (z:=q) I Q AR D M AT _Z V A E P (ujL q gFee pos) AC G AK R N J B (ubz q pos) AV K AW H AN L F T AF AG AO AH AY AP AI AJ AQ AU AS BN BO (Joo q ⟨ht,bad⟩)
  ·exact kkQ (z:=q) I Q D M _Z V A E P (ujM q gFee neg) AC G AK R N J B K H AX AN L F T AF AG AO AH AP AI AJ BQ BL (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AA:=Jli q failB
   have Q:=JQI q fine256
   have AR:=urv q r.r2
   have D:=udf q b.p15
   have U:=ue8 q r.r3
   have M:=udr q b.p10
   have BP:=uz4 q r.r5
   have AT:=ug9 q b.p12
   have _Y:=ud8 q r.r0
   have O:=uen q r.r4
   have V:=ueR q b.p17
   have W:=ueE q r.r6
   have A:=um2 q cut
   have E:=upi q mn
   have P:=yIy q mFee
   have AB:=uft q a7
   have AC:=uej q band.cc
   have G:=udW q r.dn
   have BA:=uiY q bound
   have BB:=uid q gm
   have R:=uf5 q r.tn
   have AL:=ufd q r.ha
   have BF:=ug3 q jn
   have BG:=umJ q ln
   have AD:=uge q lm
   have AM:=ufe q r.sn
   have B:=udX q b.p9
   have _X:=udY q b.p16
   have AV:=uiN q b.p16
   have K:=ud3 q b.p8
   have AW:=ujf q b.p13
   have H:=ueI q band.xx
   have AX:=ueC q b.p14
   have S:=udh q b.n0
   have L:=ueh q b.n1
   have F:=udt q b.n3
   have BS:=JrL q gate.extra400
   have T:=kpY q duo
   have AF:=kqf q duo
   have AG:=kqg q duo
   have AO:=kpv q prices
   have AH:=kpp q prices
   have AY:=kpD q prices
   have AP:=kqh q duo
   have AI:=kpZ q duo
   have AJ:=kq0 q duo
   have AQ:=kqi q duo
   have BK:=JQD q geo.tr.1
   have BM:=yzy q band
   have AS:=JQO q band
   have AU:=JY8 q band
   by_contra! bad
   obtain ⟨a9,bad1,bad2,bad3,ab,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kkR (z:=q) (Jsz q ab) AA Q AR U BP AT O V A E P (ujL q gFee pos) AB AC G BA BB R AL BF BG AD AM B (ubz q pos) AV K AW H S L BS T AF AG AO AH AP AI AJ AQ AU AS BK
   ·exact kkS (z:=q) (Jsz q ab) AA Q D U M _Y O W A P (ujM q gFee neg) AB AC G BA BB R BF BG AD B _X K H AX S L F T AF AG AH AY AI AJ AQ BM
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AA:=Jli q failB
   have I:=Jg3 q gate.short41b
   have D:=udf q b.p15
   have U:=ue8 q r.r3
   have M:=udr q b.p10
   have _Y:=ud8 q r.r0
   have O:=uen q r.r4
   have W:=ueE q r.r6
   have A:=um2 q cut
   have E:=upi q mn
   have P:=yIy q mFee
   have AB:=uft q a7
   have G:=udW q r.dn
   have BC:=ulq q jt
   have N:=udy q r.un
   have BE:=uiE q gn
   have J:=ueb q band.cap
   have AD:=uge q lm
   have B:=udX q b.p9
   have _X:=udY q b.p16
   have K:=ud3 q b.p8
   have H:=ueI q band.xx
   have S:=udh q b.n0
   have F:=udt q b.n3
   have BH:=JjU q gate.extra376
   have AE:=kpA q prices
   have BI:=kqp q duo
   have T:=kpY q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kkL (z:=q) AA I D M _Y O W A E P (ujL q gFee pos) (ugM q bad) AB G BC N BE J AD B _X K H S F BH AE BI T
   ·exact kkM (z:=q) AA I D U _Y O W A E P (ujM q gFee neg) (ugM q bad) AB G BC N BE J AD B _X K H S F BH AE BI T
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kUB {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have BF:=JQP q gate.crossPlus73
 have AR:=JrI q gate.crossFour73
 have S:=JsA q gate.crossEven73
 have AF:=Jg3 q gate.short41b
 have AV:=Jst q gate.wr72
 have M:=JQI q fine256
 have K:=udf q b.p15
 have L:=udr q b.p10
 have AZ:=ug9 q b.p12
 have A:=ueo q b.p11
 have J:=ueR q b.p17
 have O:=uiy q b.r0
 have AL:=uiz q b.r3
 have B:=um2 q cut
 have D:=upi q mn
 have AW:=ury q ri
 have AG:=uej q band.cc
 have E:=udW q (le_refl 0)
 have _Y:=uf5 q (le_refl 0)
 have _Z:=ui6 q ht
 have F:=udy q (le_refl 0)
 have N:=ueb q band.cap
 have G:=udX q b.p9
 have P:=udY q b.p16
 have BC:=uiN q b.p16
 have U:=ud3 q b.p8
 have BD:=ujf q b.p13
 have AM:=uhS q b.p13
 have H:=ueI q band.xx
 have _X:=ueC q b.p14
 have AH:=ug5 q rfl
 have BE:=uqA q b.hz
 have I:=udh q b.n0
 have V:=ueh q b.n1
 have Q:=udt q b.n3
 have AI:=Jos q gate.extra359
 have AA:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have T:=kpA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=kpv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AB:=kpp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kpD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have R:=kpB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AD:=kq1 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AE:=knc q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AJ:=knd q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AN:=kne q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AO:=knf q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AP:=kng q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AQ:=knh q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AK:=JR6 q band
 have AX:=JQO q band
 have AY:=Jsv q geo.tr.2
 have BA:=JZV q geo.tr.1
 have AS:=wlO q band
 have AT:=yzp q band
 have AU:=yAa q band
 have BB:=yI7 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaU (z:=q) M K L A J B D (yzs q mFee pos) (ujL q gFee pos) (ugA q bad) AG E _Y F N G (ubz q pos) U H _X AH I AI AA T AB R AE AK
  ·exact kaV (z:=q) M K L A J O B D (yzt q mFee neg) (ujM q gFee neg) (ugA q bad) AG E _Y F G P H _X AH I AI AA T AC AB R AE AJ AT AK
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kb4 (z:=q) AF M K L A J B D (ujL q gFee pos) (ugS q bad) E F N G U H I Q T AN
  ·exact kb5 (z:=q) AF M K L A J O B D (ujM q gFee neg) (ugS q bad) E F N G P H I Q T AN
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kb2 (z:=q) M K L A J B D (ujL q gFee pos) E _Y F G (ubz q pos) U H I V AA AC AB R AD (JXC q bad) AU
  ·exact kb3 (z:=q) M K L A J O B D (ujM q gFee neg) E _Y F G P H I V AA AC AB R AD (JXC q bad) AU
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaY (z:=q) S (JoS q bad) K L A B D (ujL q gFee pos) E _Z F N G (ubz q pos) U H _X I Q T W
  ·exact kaZ (z:=q) S (JoS q bad) K L A J O B D (ujM q gFee neg) E _Z F N G P H _X I Q T W
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kb8 (z:=q) AR S M K L A J B D (ujL q gFee pos) (ugL q bad) E F N G U H I V R AD
  ·exact kb9 (z:=q) AR S M K L A J O B D (ujM q gFee neg) (ugL q bad) E F N G P H I V R AD
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kb0 (z:=q) S K L A B D (ujL q gFee pos) (ugK q a8) E _Z F N G (ubz q pos) U H _X I Q T W
  ·exact kb1 (z:=q) S K L A J O B D (ujM q gFee neg) (ugK q a8) E _Z F N G P H _X I Q T W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbe (z:=q) S K L A B D (ujL q gFee pos) (ugJ q bad) E _Z F N G (ubz q pos) U H _X I Q T W
  ·exact kbf (z:=q) S K L A J O B D (ujM q gFee neg) (ugJ q bad) E _Z F N G P H _X I Q T W
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kb6 (z:=q) AV M K L A B D (yzs q mFee pos) (ujL q gFee pos) (ugC q a7) E _Y _Z F G (ubz q pos) U H AH I AI AA T AC AB AE AJ AS
  ·exact kb7 (z:=q) BF AV M K L A J O B D (yzt q mFee neg) (ujM q gFee neg) (ugC q a7) E _Y _Z F G P H AH I AA T AC AB AE AJ AS
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kba (z:=q) S M A J O B D (ujL q gFee pos) (ugE q bad) AW E F N G (ubz q pos) P H I Q W R
  ·exact kbb (z:=q) S M A J O AL B D (ujM q gFee neg) (ugE q bad) AW E F N G P AM H I Q W R
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYN (z:=q) AF M K L A J O B D (ujL q gFee pos) (ugB q bad) E F G P H I V Q R AD
  ·exact YYO (z:=q) AF M A J O AL B D (ujM q gFee neg) (ugB q bad) E F G P AM H I V Q R AD
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have ai:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbc (z:=q) M K L AZ A J B D (yzs q mFee pos) (ujL q gFee pos) (ulD q a9) (uhR q ai) AG E _Y F G (ubz q pos) BC U BD H _X BE I V AI AA AC AB R AD AO AP AQ AT AK BA AY
  ·exact kbd (z:=q) K L A J B D (yzt q mFee neg) (ujM q gFee neg) (ulD q a9) AG E _Y F G U H I V AA AC AB R AO AP AQ BB AX
 ·by_contra! bad
  obtain ⟨ab,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kaW (z:=q) S M A J O B D (ujL q gFee pos) (ugj q ab) E F N G (ubz q pos) P H I V Q W R
  ·exact kaX (z:=q) S M A J O AL B D (ujM q gFee neg) (ugj q ab) E F N G P AM H I V Q W R
theorem kUC {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (am:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have ai:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have BS:=JrN q gate.crossFour68
 have O:=Jg3 q gate.short41b
 have G:=JQI q fine256
 have F:=udf q b.p15
 have V:=ue8 q r.r3
 have M:=udr q b.p10
 have AG:=ud8 q r.r0
 have W:=uen q r.r4
 have AC:=ueo q b.p11
 have S:=ueR q b.p17
 have N:=ueE q r.r6
 have A:=um2 q cut
 have H:=upi q mn
 have I:=udW q r.dn
 have AS:=ujr q ai
 have AH:=uf5 q r.tn
 have BV:=ugu q r.ht
 have U:=udy q r.un
 have AQ:=ujs q r.ixn
 have AA:=ufd q r.ha
 have L:=ueb q band.cap
 have AB:=ufe q r.sn
 have B:=udX q b.p9
 have P:=udY q b.p16
 have _Y:=ud3 q b.p8
 have D:=ueI q band.xx
 have AT:=ug5 q rfl
 have J:=udh q b.n0
 have Q:=ueh q b.n1
 have E:=udt q b.n3
 have K:=kpB q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kiz (z:=q) BS O G F V W A H (ujL q gFee pos) (ugD q bad) BV U AA L AB B (ubz q pos) D J Q E K
  ·exact kiA (z:=q) BS O G F V AG W N A H (ujM q gFee neg) (ugD q bad) BV U AA L AB B P D J Q E K
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kix (z:=q) O G F M AC S A H (ujL q gFee pos) (ugb q bad) I AH U L B _Y D Q E K
  ·exact kiy (z:=q) O G F M AC S N A H (ujM q gFee neg) (ugb q bad) I AS AH AQ L B P D AT Q E K
 ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
  cases mode with
  | e =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,al,aj,ak⟩:=js
   norm_num at cashmin
   have boundJB:JB+1024<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have ai:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have O:=Jg3 q gate.short41b
   have CK:=Jst q gate.wr72
   have G:=JQI q fine256
   have AP:=urv q r.r2
   have F:=udf q b.p15
   have M:=udr q b.p10
   have AJ:=ug9 q b.p12
   have AC:=ueo q b.p11
   have S:=ueR q b.p17
   have N:=ueE q r.r6
   have CJ:=uk5 q r.r7
   have A:=um2 q cut
   have H:=upi q mn
   have BQ:=unh q r.bn
   have _X:=u3s q boostT
   have T:=uej q band.cc
   have I:=udW q r.dn
   have AS:=ujr q ai
   have AH:=uf5 q r.tn
   have U:=udy q r.un
   have AQ:=ujs q r.ixn
   have L:=ueb q band.cap
   have B:=udX q b.p9
   have P:=udY q b.p16
   have AN:=uiN q b.p16
   have _Y:=ud3 q b.p8
   have AR:=ujf q b.p13
   have D:=ueI q band.xx
   have AT:=ug5 q rfl
   have J:=udh q b.n0
   have Q:=ueh q b.n1
   have E:=udt q b.n3
   have _Z:=kpA q prices
   have AO:=kpv q prices
   have AF:=kpp q prices
   have K:=kpB q prices
   have R:=kpE q duo
   have AX:=kqj q duo
   have BE:=yzv q boundJB
   have BN:=kwA q jetPay
   have BO:=kwB q jetPay
   have BF:=kwC q jetPay
   have BG:=kwD q jetPay
   have BH:=kwE q jetPay
   have BI:=kwF q jetPay
   have AI:=JQO q band
   have CC:=JXF q geo.tr.2
   have CD:=wlU q geo.tr.1
   have CE:=JsF q geo.tr.2
   have BL:=yzN q band
   have CH:=v4h q geo.tr.1
   have CI:=yGO q geo.tr.1
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact krP (z:=q) O CK G AP F M AJ AC S A H (yzs q mFee pos) (ujL q gFee pos) BQ _X T I AS AH U L B (ubz q pos) AN _Y AR D AT J Q E _Z AO AF K R AX BE BN BO BF BG BH BI BL AI CH CE (JXV q ⟨ht,bad⟩)
   ·exact krQ (z:=q) O G F M AJ AC S N CJ A H (yzt q mFee neg) (ujM q gFee neg) _X T I AS AH U AQ L B P AN D AT J Q E _Z AO AF K R AX BE BN BO BF BG BH BI CD BL AI CI CC (JXV q ⟨ht,bad⟩)
  | d =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,al,aj,ak⟩:=js
   norm_num at cashmin
   have boundJB:JB+512<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+1*cashmin
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have O:=Jg3 q gate.short41b
   have G:=JQI q fine256
   have AP:=urv q r.r2
   have F:=udf q b.p15
   have M:=udr q b.p10
   have AJ:=ug9 q b.p12
   have AC:=ueo q b.p11
   have S:=ueR q b.p17
   have N:=ueE q r.r6
   have A:=um2 q cut
   have H:=upi q mn
   have _X:=u3s q boostT
   have T:=uej q band.cc
   have I:=udW q r.dn
   have AH:=uf5 q r.tn
   have U:=udy q r.un
   have AQ:=ujs q r.ixn
   have L:=ueb q band.cap
   have B:=udX q b.p9
   have P:=udY q b.p16
   have AN:=uiN q b.p16
   have _Y:=ud3 q b.p8
   have AR:=ujf q b.p13
   have D:=ueI q band.xx
   have BR:=ueC q b.p14
   have J:=udh q b.n0
   have Q:=ueh q b.n1
   have E:=udt q b.n3
   have _Z:=kpA q prices
   have AO:=kpv q prices
   have AF:=kpp q prices
   have K:=kpB q prices
   have R:=kpE q duo
   have AX:=kqj q duo
   have BM:=kq1 q prices
   have AY:=kwu q jetPay
   have AZ:=yzu q boundJB
   have BX:=kwO q jetPay
   have BA:=kwv q jetPay
   have BB:=kww q jetPay
   have BC:=kwx q jetPay
   have BD:=kwy q jetPay
   have CB:=JR6 q band
   have AI:=JQO q band
   have AU:=JrF q geo.tr.1
   have AV:=Jsv q geo.tr.2
   have BL:=yzN q band
   have CF:=wlJ q band
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact krL (z:=q) O G AP F M AJ AC S A H (yzs q mFee pos) (ujL q gFee pos) _X T I AH U B (ubz q pos) AN _Y AR D J Q E _Z AO AF K R AX BM AY AZ BX BA BB BC BD BL AI AU AV (JXV q ⟨ht,bad⟩)
   ·exact krM (z:=q) O G F M AC S N A H (yzt q mFee neg) (ujM q gFee neg) _X T I AH U AQ L B P D BR J Q E _Z AO AF K R AX AY AZ BX BA BB BC BD CF CB (JXV q ⟨ht,bad⟩)
  | z =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,al,aj,ak⟩:=js
   norm_num at cashmin
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have ai:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have O:=Jg3 q gate.short41b
   have G:=JQI q fine256
   have F:=udf q b.p15
   have M:=udr q b.p10
   have AC:=ueo q b.p11
   have S:=ueR q b.p17
   have N:=ueE q r.r6
   have A:=um2 q cut
   have H:=upi q mn
   have _X:=u3s q boostT
   have T:=uej q band.cc
   have I:=udW q r.dn
   have AS:=ujr q ai
   have AH:=uf5 q r.tn
   have U:=udy q r.un
   have AQ:=ujs q r.ixn
   have L:=ueb q band.cap
   have B:=udX q b.p9
   have P:=udY q b.p16
   have _Y:=ud3 q b.p8
   have D:=ueI q band.xx
   have AT:=ug5 q rfl
   have J:=udh q b.n0
   have Q:=ueh q b.n1
   have E:=udt q b.n3
   have _Z:=kpA q prices
   have K:=kpB q prices
   have R:=kpE q duo
   have BM:=kq1 q prices
   have BJ:=kwG q jetPay
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact krT (z:=q) O G F M AC A H (yzs q mFee pos) (ujL q gFee pos) _X I AS U L B (ubz q pos) _Y D AT J Q E _Z K R BM BJ (Joo q ⟨ht,bad⟩)
   ·exact krU (z:=q) O G F M AC S N A (yzt q mFee neg) (ujM q gFee neg) _X T I AH U AQ L B P D J Q E _Z K R BM BJ (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,al,aj,ak⟩:=js
    norm_num at cashmin
    have boundJB:JB+1024<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine256:=band.fine256 (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AD:=Jli q failB
    have G:=JQI q fine256
    have AP:=urv q r.r2
    have F:=udf q b.p15
    have V:=ue8 q r.r3
    have M:=udr q b.p10
    have BP:=uz4 q r.r5
    have AJ:=ug9 q b.p12
    have AG:=ud8 q r.r0
    have W:=uen q r.r4
    have S:=ueR q b.p17
    have N:=ueE q r.r6
    have A:=um2 q cut
    have H:=upi q mn
    have _X:=u3s q boostT
    have T:=uej q band.cc
    have I:=udW q r.dn
    have AK:=uiY q bound
    have AW:=uid q gm
    have AL:=uiE q gn
    have AA:=ufd q r.ha
    have AM:=ug3 q jn
    have AE:=uge q lm
    have AB:=ufe q r.sn
    have B:=udX q b.p9
    have P:=udY q b.p16
    have AN:=uiN q b.p16
    have _Y:=ud3 q b.p8
    have AR:=ujf q b.p13
    have D:=ueI q band.xx
    have J:=udh q b.n0
    have E:=udt q b.n3
    have _Z:=kpA q prices
    have AO:=kpv q prices
    have AF:=kpp q prices
    have K:=kpB q prices
    have R:=kpE q duo
    have BE:=yzv q boundJB
    have BN:=kwA q jetPay
    have BO:=kwB q jetPay
    have BF:=kwC q jetPay
    have BG:=kwD q jetPay
    have BH:=kwE q jetPay
    have BI:=kwF q jetPay
    have AI:=JQO q band
    have AU:=JrF q geo.tr.1
    have AV:=Jsv q geo.tr.2
    have BK:=JY8 q band
    by_contra! bad
    obtain ⟨a7,ap,ao,aq,ab,av,a8,a9⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact krR (z:=q) (Jsz q ab) (Jss q a8) (Jsw q a9) AD G AP V M BP AJ W S A H (yzs q mFee pos) (ujL q gFee pos) _X T I AK AW AL AA AM AE AB B (ubz q pos) AN _Y AR D J E _Z AO AF K R BE BN BO BF BG BH BI BK AI AU AV
    ·exact krS (z:=q) (Jsz q ab) (Jss q a8) (Jsw q a9) AD G F V M AG W N A H (yzt q mFee neg) (ujM q gFee neg) _X I AK AW AL AA AM AE AB B P D J E AO AF K R BE BF BG BH BI BK
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,al,aj,ak⟩:=js
    norm_num at cashmin
    have boundJB:JB+512<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+1*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AD:=Jli q failB
    have AP:=urv q r.r2
    have F:=udf q b.p15
    have V:=ue8 q r.r3
    have M:=udr q b.p10
    have BP:=uz4 q r.r5
    have AJ:=ug9 q b.p12
    have AG:=ud8 q r.r0
    have W:=uen q r.r4
    have S:=ueR q b.p17
    have N:=ueE q r.r6
    have A:=um2 q cut
    have H:=upi q mn
    have _X:=u3s q boostT
    have T:=uej q band.cc
    have I:=udW q r.dn
    have AK:=uiY q bound
    have AW:=uid q gm
    have AA:=ufd q r.ha
    have AM:=ug3 q jn
    have BW:=umJ q ln
    have AE:=uge q lm
    have AB:=ufe q r.sn
    have B:=udX q b.p9
    have P:=udY q b.p16
    have AN:=uiN q b.p16
    have _Y:=ud3 q b.p8
    have AR:=ujf q b.p13
    have D:=ueI q band.xx
    have BR:=ueC q b.p14
    have J:=udh q b.n0
    have Q:=ueh q b.n1
    have E:=udt q b.n3
    have AF:=kpp q prices
    have K:=kpB q prices
    have R:=kpE q duo
    have AY:=kwu q jetPay
    have AZ:=yzu q boundJB
    have BA:=kwv q jetPay
    have BB:=kww q jetPay
    have BC:=kwx q jetPay
    have BD:=kwy q jetPay
    have BY:=kwP q jetPay
    have BZ:=kwQ q jetPay
    have CA:=kwR q jetPay
    have AI:=JQO q band
    have AU:=JrF q geo.tr.1
    have AV:=Jsv q geo.tr.2
    have BK:=JY8 q band
    have CG:=yGN q band
    by_contra! bad
    obtain ⟨a7,ap,ao,aq,ab,av,a8,a9⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact krN (z:=q) (Jsz q ab) (Jss q a8) AD AP V M BP AJ W S A H (yzs q mFee pos) (ujL q gFee pos) _X T I AK AW AA AM BW AE AB B (ubz q pos) AN _Y AR D J Q E AF K R AY AZ BA BB BC BD BY BZ CA BK AI AU AV
    ·exact krO (z:=q) (Jsz q ab) (Jss q a8) AD F V M AG W S N A (yzt q mFee neg) (ujM q gFee neg) _X T I AK AW AM BW AE B P _Y D BR J Q E AF K AY AZ BA BB BC BD BY BZ CA CG
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,al,aj,ak⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine256:=band.fine256 (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AD:=Jli q failB
    have G:=JQI q fine256
    have F:=udf q b.p15
    have V:=ue8 q r.r3
    have AG:=ud8 q r.r0
    have W:=uen q r.r4
    have N:=ueE q r.r6
    have A:=um2 q cut
    have T:=uej q band.cc
    have AK:=uiY q bound
    have AL:=uiE q gn
    have AA:=ufd q r.ha
    have AM:=ug3 q jn
    have L:=ueb q band.cap
    have AE:=uge q lm
    have AB:=ufe q r.sn
    have B:=udX q b.p9
    have P:=udY q b.p16
    have D:=ueI q band.xx
    have E:=udt q b.n3
    have BJ:=kwG q jetPay
    by_contra! bad
    obtain ⟨a7,ap,ao,aq,ab,av,a8,a9⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact krV (z:=q) (Jss q a8) (Jsw q a9) AD G F V W A (yzs q mFee pos) (ujL q gFee pos) T AK AL AA AM L AE AB B D E BJ
    ·exact krW (z:=q) (Jss q a8) (Jsw q a9) AD G F V AG W N A (yzt q mFee neg) (ujM q gFee neg) T AK AL AA AM L AE AB B P D E BJ
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AD:=Jli q failB
   have O:=Jg3 q gate.short41b
   have G:=JQI q fine256
   have F:=udf q b.p15
   have V:=ue8 q r.r3
   have AG:=ud8 q r.r0
   have W:=uen q r.r4
   have N:=ueE q r.r6
   have A:=um2 q cut
   have H:=upi q mn
   have BQ:=unh q r.bn
   have BT:=uft q am
   have I:=udW q r.dn
   have BU:=ulq q jt
   have U:=udy q r.un
   have AL:=uiE q gn
   have AA:=ufd q r.ha
   have L:=ueb q band.cap
   have AE:=uge q lm
   have AB:=ufe q r.sn
   have B:=udX q b.p9
   have P:=udY q b.p16
   have _Y:=ud3 q b.p8
   have D:=ueI q band.xx
   have J:=udh q b.n0
   have E:=udt q b.n3
   have _Z:=kpA q prices
   have R:=kpE q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kkT (z:=q) AD O G F V AG W A H (yzs q mFee pos) (ujL q gFee pos) (ugM q bad) BQ BT I BU U AL L AE B _Y D J E _Z R
   ·exact kkU (z:=q) AD O G F V AG W N A H (yzt q mFee neg) (ujM q gFee neg) (ugM q bad) BT I BU U AL AA L AE AB B P D J E _Z R
theorem kUD {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have BF:=JQP q gate.crossPlus73
 have AU:=JrN q gate.crossFour68
 have AX:=JsB q gate.cross3
 have AE:=JsA q gate.crossEven73
 have AK:=Jg3 q gate.short41b
 have AN:=Jst q gate.wr72
 have N:=JQI q fine256
 have L:=udf q b.p15
 have K:=udr q b.p10
 have AZ:=ug9 q b.p12
 have A:=ueo q b.p11
 have J:=ueR q b.p17
 have P:=uiy q b.r0
 have AR:=uiz q b.r3
 have B:=um2 q cut
 have D:=upi q mn
 have AC:=uej q band.cc
 have E:=udW q (le_refl 0)
 have V:=uf5 q (le_refl 0)
 have T:=ui6 q ht
 have F:=udy q (le_refl 0)
 have O:=ueb q band.cap
 have G:=udX q b.p9
 have Q:=udY q b.p16
 have AS:=uiN q b.p16
 have _X:=ud3 q b.p8
 have BA:=ujf q b.p13
 have AT:=uhS q b.p13
 have H:=ueI q band.xx
 have _Z:=ueC q b.p14
 have M:=ug5 q rfl
 have BE:=uqA q b.hz
 have I:=udh q b.n0
 have AO:=ueh q b.n1
 have R:=udt q b.n3
 have AD:=Jos q gate.extra359
 have BB:=JjU q gate.extra376
 have AG:=JrL q gate.extra400
 have AH:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have AA:=kpA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AL:=kpv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=kpp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AB:=kpD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=kpB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AP:=kwI q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have S:=kni q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have W:=knj q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AI:=knk q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AM:=knl q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AV:=knm q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AW:=JR6 q band
 have AJ:=JQO q band
 have AQ:=JrF q geo.tr.1
 have AY:=Jsv q geo.tr.2
 have BC:=JXv q geo.tr.2
 have AF:=wlO q band
 have BD:=yzp q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbg (z:=q) AN N L K A J B D (ujL q gFee pos) (ugA q bad) AC E V F O G (ubz q pos) _X H _Z M I AD AA _Y U S W AW
  ·exact kbh (z:=q) AN N L K A J P B D (ujM q gFee neg) (ugA q bad) AC E V F G Q H _Z M I AD AA AL _Y S W AI BD AW
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbq (z:=q) AK N L K A J B D (ujL q gFee pos) (ugS q bad) E V F O G _X H M R BB AA AI
  ·exact kbr (z:=q) AK N L K A J P B D (ujM q gFee neg) (ugS q bad) E V F O G Q H M R BB AA AI
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbo (z:=q) N L K A J B D (ujL q gFee pos) (uf9 q a9) AC E T F G (ubz q pos) AS _X H M I AO AD AH AL _Y U AP S AM AF AJ AQ BC
  ·exact kbp (z:=q) N L K A J P B D (ujM q gFee neg) (uf9 q a9) E V T F G Q H M I AO AD AH AL _Y U AP S AM AF
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbk (z:=q) (JoS q bad) L K A B D (ujL q gFee pos) E T F O G (ubz q pos) _X H _Z I R AG AB W
  ·exact kbl (z:=q) (JoS q bad) L K A J P B D (ujM q gFee neg) E T F O G Q H _Z I R AG AB W
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbu (z:=q) AX AE L K A B D (ujL q gFee pos) (ugL q bad) E V F O G (ubz q pos) _X H M I _Y U S
  ·exact kbv (z:=q) AX AE L K A J P B D (ujM q gFee neg) (ugL q bad) E V F O G Q H M I _Y U S
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbm (z:=q) L K A B D (ujL q gFee pos) (ugK q a8) E T F O G (ubz q pos) _X H _Z I R AG AB W
  ·exact kbn (z:=q) L K A J P B D (ujM q gFee neg) (ugK q a8) E T F O G Q H _Z I R AG AB W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbA (z:=q) L K A B D (ujL q gFee pos) (ugJ q bad) E T F O G (ubz q pos) _X H _Z I R AG AB W
  ·exact kbB (z:=q) L K A J P B D (ujM q gFee neg) (ugJ q bad) E T F O G Q H _Z I R AG AB W
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbs (z:=q) AK AN N L K AZ A J B D (ujL q gFee pos) (ugC q a7) AC E V T F G (ubz q pos) AS _X BA H M BE I AD AH AA AL _Y W AI AF AJ AQ AY
  ·exact kbt (z:=q) BF AN N L K A J P B D (ujM q gFee neg) (ugC q a7) AC E V T F G Q H M I AH AA AL _Y W AI AF AJ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbw (z:=q) AE N A J P B D (ujL q gFee pos) (ugE q bad) E F O G (ubz q pos) Q H M I R AA U S
  ·exact kbx (z:=q) AE N A J P AR B D (ujM q gFee neg) (ugE q bad) E F O G Q AT H M I R AA U S
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYP (z:=q) AU AK N A J P B D (ujL q gFee pos) (ugB q bad) E V F G (ubz q pos) Q H M I R U S
  ·exact YYQ (z:=q) AU AK N A J P AR B D (ujM q gFee neg) (ugB q bad) E V F G Q AT H M I R U S
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kby (z:=q) N K AZ A J B D (ujL q gFee pos) (ulD q ab) AC E T F O G (ubz q pos) AS _X BA H M I AO AD AH _Y U AP S AM AV AF AJ AQ AY
  ·exact kbz (z:=q) N L K A J P B D (ujM q gFee neg) (ulD q ab) AC E V T F G Q _X H M I AO AD AH _Y U AP S AM AV AF AJ
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbi (z:=q) AE N A J P B D (ujL q gFee pos) (ugj q ai) E T F O G (ubz q pos) Q H I R AB U
  ·exact kbj (z:=q) AE N A J P AR B D (ujM q gFee neg) (ugj q ai) E F O G Q AT H M I R AB U S
theorem kUE {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (ab:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have aj:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AV:=JrN q gate.crossFour68
 have AH:=Jg3 q gate.short41b
 have D:=JQI q fine256
 have I:=udf q b.p15
 have M:=ue8 q r.r3
 have N:=udr q b.p10
 have Q:=ud8 q r.r0
 have O:=uen q r.r4
 have AU:=ueo q b.p11
 have V:=ueR q b.p17
 have T:=ueE q r.r6
 have A:=um2 q cut
 have B:=upi q mn
 have H:=udW q r.dn
 have AW:=ujr q aj
 have _Z:=uf5 q r.tn
 have BF:=ugu q r.ht
 have AI:=udy q r.un
 have BB:=ujs q r.ixn
 have R:=ufd q r.ha
 have J:=ueb q band.cap
 have S:=ufe q r.sn
 have E:=udX q b.p9
 have U:=udY q b.p16
 have P:=ud3 q b.p8
 have F:=ueI q band.xx
 have AY:=ug5 q rfl
 have K:=udh q b.n0
 have L:=ueh q b.n1
 have G:=udt q b.n3
 have AQ:=kpB q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kiz (z:=q) AV AH D I M O A B (ujL q gFee pos) (ugD q bad) BF AI R J S E (ubz q pos) F K L G AQ
  ·exact kiA (z:=q) AV AH D I M Q O T A B (ujM q gFee neg) (ugD q bad) BF AI R J S E U F K L G AQ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kix (z:=q) AH D I N AU V A B (ujL q gFee pos) (ugb q bad) H _Z AI J E P F L G AQ
  ·exact kiy (z:=q) AH D I N AU V T A B (ujM q gFee neg) (ugb q bad) H AW _Z BB J E U F AY L G AQ
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine256:=band.fine256 (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have aj:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AH:=Jg3 q gate.short41b
  have D:=JQI q fine256
  have BN:=urv q r.r2
  have I:=udf q b.p15
  have N:=udr q b.p10
  have AK:=ug9 q b.p12
  have AU:=ueo q b.p11
  have V:=ueR q b.p17
  have T:=ueE q r.r6
  have BQ:=uk5 q r.r7
  have A:=um2 q cut
  have B:=upi q mn
  have _Y:=uej q band.cc
  have H:=udW q r.dn
  have AW:=ujr q aj
  have _Z:=uf5 q r.tn
  have AI:=udy q r.un
  have BB:=ujs q r.ixn
  have J:=ueb q band.cap
  have E:=udX q b.p9
  have U:=udY q b.p16
  have AO:=uiN q b.p16
  have P:=ud3 q b.p8
  have AP:=ujf q b.p13
  have F:=ueI q band.xx
  have BG:=ueC q b.p14
  have AY:=ug5 q rfl
  have K:=udh q b.n0
  have L:=ueh q b.n1
  have G:=udt q b.n3
  have AB:=kpv q prices
  have AC:=kpp q prices
  have BI:=kpD q prices
  have AQ:=kpB q prices
  have AD:=kwj q duo
  have AE:=kwk q duo
  have AF:=kwl q duo
  have AG:=kwm q duo
  have BJ:=kwT q duo
  have BK:=kwU q duo
  have BL:=kwI q duo
  have BM:=wlB q geo.tr.1
  have BC:=JR6 q band
  have BO:=JR2 q geo.tr.1
  have BD:=wlJ q band
  intro hd ht hu hi
  by_contra ai
  obtain ⟨h1,h2⟩:=not_or.mp ai
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact krZ (z:=q) AH D BN I N AK AU V A B (ujL q gFee pos) _Y H AW _Z AI J E (ubz q pos) AO P AP F BG AY L G AB AC BI AQ AD AE AF AG BJ BK BL BD BC BM (Joo q ⟨ht,bad⟩)
  ·exact kgf (z:=q) AH D I N AK AU V T BQ A B (ujM q gFee neg) _Y H AW _Z AI BB J E U F BG AY K L G AB AC BI AQ AD AE AF AG BJ BK BL BD BC BO (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,al,aq⟩:=js
    norm_num at cashmin
    have boundJB:JB+1024<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine256:=band.fine256 (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have W:=Jli q failB
    have D:=JQI q fine256
    have I:=udf q b.p15
    have M:=ue8 q r.r3
    have N:=udr q b.p10
    have AK:=ug9 q b.p12
    have Q:=ud8 q r.r0
    have O:=uen q r.r4
    have V:=ueR q b.p17
    have T:=ueE q r.r6
    have A:=um2 q cut
    have B:=upi q mn
    have _X:=uft q ab
    have _Y:=uej q band.cc
    have H:=udW q r.dn
    have AL:=uiY q bound
    have AM:=uid q gm
    have _Z:=uf5 q r.tn
    have AX:=uiE q gn
    have R:=ufd q r.ha
    have AN:=ug3 q jn
    have J:=ueb q band.cap
    have AA:=uge q lm
    have S:=ufe q r.sn
    have E:=udX q b.p9
    have U:=udY q b.p16
    have AO:=uiN q b.p16
    have P:=ud3 q b.p8
    have AP:=ujf q b.p13
    have F:=ueI q band.xx
    have K:=udh q b.n0
    have L:=ueh q b.n1
    have G:=udt q b.n3
    have AB:=kpv q prices
    have AC:=kpp q prices
    have BT:=yzv q boundJB
    have AD:=kwj q duo
    have AE:=kwk q duo
    have AF:=kwl q duo
    have AG:=kwm q duo
    have BW:=kwW q jetPay
    have BX:=kwX q jetPay
    have AJ:=JQO q band
    have AR:=Jsv q geo.tr.2
    have AS:=JY8 q band
    have AT:=v4h q geo.tr.1
    have BA:=yzO q band
    by_contra! bad
    obtain ⟨ai,am,ak,ao,a9,ap,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact keR (z:=q) (Jsz q a9) (Jss q a7) (Jsw q a8) W D M N AK Q O V A B (ujL q gFee pos) _X _Y H AL AM _Z R AN J AA S E (ubz q pos) AO P AP F K L G AB AC AD AE AF AG AS AJ AT AR
    ·exact kgh (z:=q) (Jsz q a9) (Jss q a7) (Jsw q a8) W D I M N Q O T A B (ujM q gFee neg) _X _Y H AL AM AX R AN AA S E U P F K L G AB AC BT AD AE AF AG BW BX BA AJ
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,al,aq⟩:=js
    norm_num at cashmin
    have boundJB:JB+512<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+1*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine256:=band.fine256 (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have W:=Jli q failB
    have D:=JQI q fine256
    have I:=udf q b.p15
    have M:=ue8 q r.r3
    have N:=udr q b.p10
    have AK:=ug9 q b.p12
    have Q:=ud8 q r.r0
    have O:=uen q r.r4
    have V:=ueR q b.p17
    have T:=ueE q r.r6
    have A:=um2 q cut
    have B:=upi q mn
    have _X:=uft q ab
    have _Y:=uej q band.cc
    have H:=udW q r.dn
    have AL:=uiY q bound
    have AM:=uid q gm
    have _Z:=uf5 q r.tn
    have R:=ufd q r.ha
    have AN:=ug3 q jn
    have J:=ueb q band.cap
    have AA:=uge q lm
    have S:=ufe q r.sn
    have E:=udX q b.p9
    have U:=udY q b.p16
    have AO:=uiN q b.p16
    have P:=ud3 q b.p8
    have AP:=ujf q b.p13
    have F:=ueI q band.xx
    have K:=udh q b.n0
    have L:=ueh q b.n1
    have G:=udt q b.n3
    have AB:=kpv q prices
    have AC:=kpp q prices
    have BS:=yzu q boundJB
    have AZ:=kwH q duo
    have AD:=kwj q duo
    have AE:=kwk q duo
    have AF:=kwl q duo
    have AG:=kwm q duo
    have BV:=kwV q jetPay
    have AJ:=JQO q band
    have AR:=Jsv q geo.tr.2
    have AS:=JY8 q band
    have AT:=v4h q geo.tr.1
    have BA:=yzO q band
    by_contra! bad
    obtain ⟨ai,am,ak,ao,a9,ap,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact keR (z:=q) (Jsz q a9) (Jss q a7) (Jsw q a8) W D M N AK Q O V A B (ujL q gFee pos) _X _Y H AL AM _Z R AN J AA S E (ubz q pos) AO P AP F K L G AB AC AD AE AF AG AS AJ AT AR
    ·exact kgg (z:=q) (Jsz q a9) (Jss q a7) (Jsw q a8) W D I M N Q O T A B (ujM q gFee neg) _X _Y H AL AM R AN AA S E U P F K L G AB AC BS AZ AD AE AF AG BV BA AJ
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,al,aq⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine256:=band.fine256 (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have W:=Jli q failB
    have D:=JQI q fine256
    have I:=udf q b.p15
    have M:=ue8 q r.r3
    have N:=udr q b.p10
    have AK:=ug9 q b.p12
    have Q:=ud8 q r.r0
    have O:=uen q r.r4
    have V:=ueR q b.p17
    have T:=ueE q r.r6
    have A:=um2 q cut
    have B:=upi q mn
    have _X:=uft q ab
    have _Y:=uej q band.cc
    have H:=udW q r.dn
    have AL:=uiY q bound
    have AM:=uid q gm
    have _Z:=uf5 q r.tn
    have R:=ufd q r.ha
    have AN:=ug3 q jn
    have J:=ueb q band.cap
    have BR:=umJ q ln
    have AA:=uge q lm
    have S:=ufe q r.sn
    have E:=udX q b.p9
    have U:=udY q b.p16
    have AO:=uiN q b.p16
    have P:=ud3 q b.p8
    have AP:=ujf q b.p13
    have F:=ueI q band.xx
    have K:=udh q b.n0
    have L:=ueh q b.n1
    have G:=udt q b.n3
    have AB:=kpv q prices
    have AC:=kpp q prices
    have AD:=kwj q duo
    have AE:=kwk q duo
    have AF:=kwl q duo
    have AG:=kwm q duo
    have BY:=kwY q jetPay
    have AJ:=JQO q band
    have AR:=Jsv q geo.tr.2
    have AS:=JY8 q band
    have AT:=v4h q geo.tr.1
    have BP:=yGP q band
    by_contra! bad
    obtain ⟨ai,am,ak,ao,a9,ap,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact keR (z:=q) (Jsz q a9) (Jss q a7) (Jsw q a8) W D M N AK Q O V A B (ujL q gFee pos) _X _Y H AL AM _Z R AN J AA S E (ubz q pos) AO P AP F K L G AB AC AD AE AF AG AS AJ AT AR
    ·exact kgi (z:=q) (Jsz q a9) (Jss q a7) (Jsw q a8) W D I M N Q O T A B (ujM q gFee neg) _X _Y H AL AM R AN BR AA S E U P F K L G AB AC AD AE AF AG BY BP AJ
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have AV:=JrN q gate.crossFour68
   have W:=Jli q failB
   have AH:=Jg3 q gate.short41b
   have D:=JQI q fine256
   have I:=udf q b.p15
   have M:=ue8 q r.r3
   have Q:=ud8 q r.r0
   have O:=uen q r.r4
   have T:=ueE q r.r6
   have A:=um2 q cut
   have B:=upi q mn
   have _X:=uft q ab
   have H:=udW q r.dn
   have BE:=ulq q jt
   have AI:=udy q r.un
   have AX:=uiE q gn
   have R:=ufd q r.ha
   have J:=ueb q band.cap
   have AA:=uge q lm
   have S:=ufe q r.sn
   have E:=udX q b.p9
   have U:=udY q b.p16
   have P:=ud3 q b.p8
   have F:=ueI q band.xx
   have K:=udh q b.n0
   have G:=udt q b.n3
   have BH:=kpA q prices
   have AZ:=kwH q duo
   have BU:=kwS q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact krX (z:=q) AV W AH D I M Q O A B (ujL q gFee pos) (ugM q bad) _X H BE AI AX J AA E P F K G BH AZ BU
   ·exact krY (z:=q) W AH D I M Q O T A B (ujM q gFee neg) (ugM q bad) _X H BE AI AX R J AA S E U F K G BH AZ
theorem kUF {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have AD:=JQP q gate.crossPlus73
 have AE:=JrN q gate.crossFour68
 have BC:=JrI q gate.crossFour73
 have _X:=JsB q gate.cross3
 have AG:=JsA q gate.crossEven73
 have _Z:=Jg3 q gate.short41b
 have AI:=Jst q gate.wr72
 have P:=udf q b.p15
 have O:=udr q b.p10
 have AF:=ug9 q b.p12
 have J:=ueo q b.p11
 have AU:=uwd q b.r2
 have K:=ueR q b.p17
 have R:=uiy q b.r0
 have A:=umC q cut
 have B:=uon q mn
 have BG:=uoP q b.r1
 have AM:=uiz q b.r3
 have D:=upJ q cutX
 have L:=yAm q mFee
 have AW:=u1h q b.cor
 have AJ:=uej q band.cc
 have E:=udW q (le_refl 0)
 have AX:=uf5 q (le_refl 0)
 have F:=ui6 q ht
 have G:=udy q (le_refl 0)
 have Q:=ueb q band.cap
 have H:=udX q b.p9
 have S:=udY q b.p16
 have AN:=uiN q b.p16
 have T:=ud3 q b.p8
 have AY:=ujf q b.p13
 have AZ:=uhS q b.p13
 have AC:=ueI q band.xx
 have AO:=ueC q b.p14
 have I:=udh q b.n0
 have AA:=ueh q b.n1
 have V:=udt q b.n3
 have AP:=Jos q gate.extra359
 have BA:=JjU q gate.extra376
 have AK:=JrL q gate.extra400
 have BB:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have N:=kwf q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have M:=kwh q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have U:=kwJ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have _Y:=kwg q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=ku9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AQ:=knn q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AR:=kno q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have BD:=JQD q geo.tr.1
 have BE:=wlB q geo.tr.1
 have BF:=JQL q fst
 have AS:=JrF q geo.tr.1
 have AT:=JXv q geo.tr.2
 have AH:=JZO q band
 have AB:=JZP q band
 have AV:=JZX q band
 have AL:=v4q q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbC (z:=q) AD AE _Z AI P O J K A B D L (uim q gFee pos) (ugA q bad) E F G Q H (ubz q pos) T I N M U W AH
  ·exact kbD (z:=q) AD AE _Z AI P O J K R A B D L (uin q gFee neg) (ugA q bad) AJ E F G Q H S T AC I N M U W AH
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbL (z:=q) AE _Z P O AF J K R A B BG D L (uim q gFee pos) (ugS q bad) E F G Q H (ubz q pos) S T AY I V N M U W AB BD
  ·exact kbM (z:=q) AE _Z P O J K R A B D L (uin q gFee neg) (ugS q bad) AJ E F G Q H S T AC I V N M U W AB
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbJ (z:=q) AD AI P O AF J AU K R A B D L (uim q gFee pos) (uf9 q a9) E F G Q H (ubz q pos) S AN T AO I AA N M W AL AS AT
  ·exact kbK (z:=q) AD AI P O J K R A B D L (uin q gFee neg) (uf9 q a9) E F G Q H S T AC AO I AA N M W AL
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbF (z:=q) _X (JoS q bad) P O J K A B D L (uim q gFee pos) AW E F G H T I V M U _Y
  ·exact kbG (z:=q) _X (JoS q bad) P O J K R A B D L (uin q gFee neg) AW E F G H S I V M U _Y
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbP (z:=q) _X AG AF J K A B D L (uim q gFee pos) (ugL q bad) E F G Q H (ubz q pos) AN T AY I AA N M BE
  ·exact kbQ (z:=q) BC _X AG P O J K R A B D L (uin q gFee neg) (ugL q bad) AJ E AX F G Q H S T AC AO I AA N M W AL
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbH (z:=q) P O J K A B D L (uim q gFee pos) (ugK q a8) E F G Q H T I AK N M U _Y
  ·exact kbI (z:=q) P O J K R A B D L (uin q gFee neg) (ugK q a8) E F G Q H S I AK N M U _Y
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbV (z:=q) _X P O J K A B D L (uim q gFee pos) (ugJ q bad) E F G H T I V N M U _Y
  ·exact kbW (z:=q) _X P O J K R A B D L (uin q gFee neg) (ugJ q bad) E F G H S I V N M U _Y
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbN (z:=q) _Z O K A B D L (uim q gFee pos) (ugC q a7) E F G Q H (ubz q pos) AN I V AP BA N M W AB AS AT
  ·exact kbO (z:=q) _Z P O J K R A B D L (uin q gFee neg) (ugC q a7) E F G Q H S I V AP BA N M W AB
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbR (z:=q) _X J K R A B D L (uim q gFee pos) (ugE q bad) E F G H (ubz q pos) S I AK N M U _Y
  ·exact kbS (z:=q) _X AG J R A B AM D L (uin q gFee neg) (ugE q bad) E F G Q H S AZ I V N M _Y
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYR (z:=q) _Z P O J K R A B D L (uim q gFee pos) (ugB q bad) E F G H S I V N M U
  ·exact YYS (z:=q) _Z J K R A B AM D L (uin q gFee neg) (ugB q bad) E F G H S AZ I V N M U
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbT (z:=q) P O J K A B D L (uim q gFee pos) (ulD q ab) E F G Q H (ubz q pos) T I AA AP BB N M W AQ AR AV AH
  ·exact kbU (z:=q) AD P O J K A B D L (uin q gFee neg) (ulD q ab) AJ E F G Q H T AC I AA BB N M W AQ AR AV AH
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9x (z:=q) _X J K A B D (uim q gFee pos) (umf q aj) (ugj q ai) E F G H (ubz q pos) T I AK N _Y
  ·exact kbE (z:=q) _X AG O AF J AU K R A B AM D L (uin q gFee neg) (umf q aj) (ugj q ai) E AX F G Q H S I AA V N M _Y BF AB
theorem kUG {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have AE:=JrI q gate.crossFour73
 have AD:=Jg3 q gate.short41b
 have A:=udf q b.p15
 have R:=ue8 q r.r3
 have M:=udr q b.p10
 have S:=ud8 q r.r0
 have T:=uen q r.r4
 have AG:=ueo q b.p11
 have U:=ueR q b.p17
 have V:=ueE q r.r6
 have B:=umC q cut
 have I:=uon q mn
 have J:=upJ q cutX
 have D:=yAm q mFee
 have BF:=u1h q b.cor
 have N:=uej q band.cc
 have K:=udW q r.dn
 have W:=ugu q r.ht
 have O:=udy q r.un
 have AA:=ufd q r.ha
 have E:=ueb q band.cap
 have AB:=ufe q r.sn
 have F:=udX q b.p9
 have _X:=udY q b.p16
 have AU:=uiN q b.p16
 have P:=ud3 q b.p8
 have Q:=ueI q band.xx
 have BW:=ueC q b.p14
 have L:=udh q b.n0
 have AT:=ueh q b.n1
 have G:=udt q b.n3
 have AM:=Jos q gate.extra359
 have AC:=JjU q gate.extra376
 have AO:=kwf q prices
 have H:=kwh q duo
 have BP:=kwd q prices
 have BQ:=kwZ q duo
 have AY:=wlE q band
 have BS:=JrF q geo.tr.1
 have BT:=Jsv q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kgn (z:=q) AE AD A R S T U V B I J D (uim q gFee pos) (ugD q bad) W O AA E AB F (ubz q pos) _X AU L AT G AM AC H BP BQ AY BS BT
  ·exact kgo (z:=q) AE A R S T V B I J D (uin q gFee neg) (ugD q bad) N W O AA E AB F _X Q BW L AT G AM H BP BQ AY
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kgj (z:=q) AD A M AG U B I J D (uim q gFee pos) (ugb q bad) BF K O E F P AT G AO H
  ·exact kgk (z:=q) AD A M AG U B D (uin q gFee neg) (ugb q bad) BF N K O E F P Q AT G AO H
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have cutX:=(band.cut32x73 rfl).2
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have aj:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AE:=JrI q gate.crossFour73
  have AD:=Jg3 q gate.short41b
  have A:=udf q b.p15
  have M:=udr q b.p10
  have AG:=ueo q b.p11
  have U:=ueR q b.p17
  have B:=umC q cut
  have I:=uon q mn
  have J:=upJ q cutX
  have D:=yAm q mFee
  have BG:=unh q r.bn
  have N:=uej q band.cc
  have K:=udW q r.dn
  have BJ:=ujr q aj
  have AJ:=uf5 q r.tn
  have O:=udy q r.un
  have E:=ueb q band.cap
  have F:=udX q b.p9
  have P:=ud3 q b.p8
  have Q:=ueI q band.xx
  have BM:=ug5 q rfl
  have BN:=uqA q b.hz
  have L:=udh q b.n0
  have G:=udt q b.n3
  have AC:=JjU q gate.extra376
  have AO:=kwf q prices
  have H:=kwh q duo
  have _Y:=kwr q duo
  have _Z:=kws q duo
  have AP:=kwK q duo
  have AQ:=kwL q duo
  have AR:=kwM q duo
  have AS:=kwN q duo
  have AF:=JQR q band
  intro hd ht hu hi
  by_contra a7
  obtain ⟨h1,h2⟩:=not_or.mp a7
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kgp (z:=q) AE AD A M AG U B I J D (uim q gFee pos) BG N K BJ AJ O E F P Q BM BN L G AC AO H _Y _Z AP AQ AR AS AF (Joo q ⟨ht,bad⟩)
  ·exact kgq (z:=q) AE AD A M AG U B D (uin q gFee neg) BG N K BJ AJ O E F P Q BM BN L G AC AO H _Y _Z AP AQ AR AS AF (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AH:=Jli q failB
   have AN:=JsC q fit.area
   have BR:=urv q r.r2
   have A:=udf q b.p15
   have R:=ue8 q r.r3
   have M:=udr q b.p10
   have BB:=JZQ q r.r1
   have BU:=uz4 q r.r5
   have BC:=ug9 q b.p12
   have S:=ud8 q r.r0
   have T:=uen q r.r4
   have U:=ueR q b.p17
   have V:=ueE q r.r6
   have B:=umC q cut
   have I:=uon q mn
   have BE:=uk5 q r.r7
   have J:=upJ q cutX
   have D:=yAm q mFee
   have AI:=uft q a8
   have N:=uej q band.cc
   have K:=udW q r.dn
   have BH:=uiY q bound
   have BI:=uid q gm
   have AJ:=uf5 q r.tn
   have W:=ugu q r.ht
   have AK:=uiE q gn
   have AA:=ufd q r.ha
   have BL:=ug3 q jn
   have E:=ueb q band.cap
   have AL:=uge q lm
   have AB:=ufe q r.sn
   have F:=udX q b.p9
   have _X:=udY q b.p16
   have AU:=uiN q b.p16
   have P:=ud3 q b.p8
   have BV:=ujf q b.p13
   have Q:=ueI q band.xx
   have L:=udh q b.n0
   have G:=udt q b.n3
   have AM:=Jos q gate.extra359
   have H:=kwh q duo
   have _Y:=kwr q duo
   have _Z:=kws q duo
   have AQ:=kwL q duo
   have AR:=kwM q duo
   have AS:=kwN q duo
   have AV:=JQD q geo.tr.1
   have AF:=JQR q band
   have BD:=JZN q band
   by_contra! bad
   obtain ⟨a7,bad1,bad2,ab,bad4,ai,bad6,a9⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kgr (z:=q) (JQM q ai) (JQJ q ab) (JXA q a7) (Jsw q a9) AH AN BR A R M BB BU BC S T U V B I BE J D (uim q gFee pos) AI N K BH BI AJ W AK AA BL E AL AB F (ubz q pos) _X AU P BV Q L G AM H _Y _Z AQ AR AS BD AF AV
   ·exact kgs (z:=q) (JQM q ai) (JQJ q ab) (JXA q a7) (Jsw q a9) AH AN A R M BB BC S T V B I BE J D (uin q gFee neg) AI N K BH BI AJ W AK BL E AL F _X P Q L G AM H _Y _Z AQ AR AS BD AF AV
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AH:=Jli q failB
   have AN:=JsC q fit.area
   have A:=udf q b.p15
   have R:=ue8 q r.r3
   have M:=udr q b.p10
   have S:=ud8 q r.r0
   have T:=uen q r.r4
   have V:=ueE q r.r6
   have B:=umC q cut
   have I:=uon q mn
   have J:=upJ q cutX
   have D:=yAm q mFee
   have AI:=uft q a8
   have N:=uej q band.cc
   have K:=udW q r.dn
   have BK:=ulq q jt
   have W:=ugu q r.ht
   have O:=udy q r.un
   have AK:=uiE q gn
   have AA:=ufd q r.ha
   have E:=ueb q band.cap
   have AL:=uge q lm
   have AB:=ufe q r.sn
   have F:=udX q b.p9
   have _X:=udY q b.p16
   have P:=ud3 q b.p8
   have Q:=ueI q band.xx
   have L:=udh q b.n0
   have G:=udt q b.n3
   have AC:=JjU q gate.extra376
   have H:=kwh q duo
   have _Y:=kwr q duo
   have BO:=kwJ q duo
   have _Z:=kws q duo
   have AP:=kwK q duo
   have AW:=wlT q band
   have AX:=JY5 q band
   have AZ:=JZS q band
   have BA:=JZT q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kgl (z:=q) AH AN A R S T V B I J D (uim q gFee pos) (ugM q bad) AI K BK W O AK AA E AL AB F (ubz q pos) _X P L G AC H _Y BO _Z AP AX AW AZ BA
   ·exact kgm (z:=q) AH AN A R M S T V B I J D (uin q gFee neg) (ugM q bad) AI N K BK W O AK AA E AL AB F _X Q L G AC H _Y BO _Z AP AX AW AZ BA
theorem kUH {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have S:=JsB q gate.cross3
 have BC:=JsA q gate.crossEven73
 have AJ:=Jg3 q gate.short41b
 have AU:=Jst q gate.wr72
 have O:=udf q b.p15
 have M:=udr q b.p10
 have AI:=ug9 q b.p12
 have J:=ueo q b.p11
 have AL:=uwd q b.r2
 have K:=ueR q b.p17
 have R:=uiy q b.r0
 have A:=umC q cut
 have B:=uon q mn
 have AS:=uoP q b.r1
 have AM:=uiz q b.r3
 have D:=upJ q cutX
 have AV:=uej q band.cc
 have E:=udW q (le_refl 0)
 have F:=ui6 q ht
 have G:=udy q (le_refl 0)
 have L:=ueb q band.cap
 have H:=udX q b.p9
 have P:=udY q b.p16
 have AN:=uiN q b.p16
 have V:=ud3 q b.p8
 have AW:=ujf q b.p13
 have AX:=uhS q b.p13
 have BH:=ueI q band.xx
 have AD:=ueC q b.p14
 have AE:=ug5 q rfl
 have _Z:=uqA q b.hz
 have I:=udh q b.n0
 have AA:=ueh q b.n1
 have Q:=udt q b.n3
 have _Y:=Jos q gate.extra359
 have AB:=JjU q gate.extra376
 have AK:=JrL q gate.extra400
 have AF:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have W:=kwf q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AY:=kwd q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have N:=kwe q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=kwg q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=ku9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AG:=kue q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=knp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AO:=kmL q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AP:=knq q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AQ:=knr q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AR:=JQD q geo.tr.1
 have AZ:=JQL q fst
 have BA:=JrF q geo.tr.1
 have BB:=JsF q geo.tr.2
 have BD:=JZO q band
 have _X:=JZP q band
 have AH:=JZX q band
 have BE:=wlL q band
 have BF:=v4q q band
 have BG:=yAb q band
 have AT:=yI8 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbX (z:=q) AJ O M AI J AL K A B AS D (uim q gFee pos) (ugA q bad) E F G L H (ubz q pos) P AN V AW _Z I AA Q _Y AB AF W N U _X AR
  ·exact kbY (z:=q) AJ O M J K R A B D (uin q gFee neg) (ugA q bad) E F G L H P _Z I AA Q _Y AB AF W N U _X
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4Z (z:=q) O M AI J K A B AS D (uim q gFee pos) (ugS q bad) E F G L H (ubz q pos) P AN V AW _Z I Q AB W N U AH _X AR
  ·exact k50 (z:=q) O M J K R A B D (uin q gFee neg) (ugS q bad) E F G L H P _Z I Q AB W N U AH _X
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kbZ (z:=q) AU O M J K A B D (u3q q mFee pos) (uim q gFee pos) (uf9 q a9) E F G L H (ubz q pos) V AE I AA _Y AF AY N U AG AC AH _X
  ·exact kc0 (z:=q) AU O M J K R A B D (u6H q mFee neg) (uin q gFee neg) (uf9 q a9) E F G L H P AE I AA _Y AF AY N U AG AC AH _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9z (z:=q) S (JoS q bad) O M J K A B D (uim q gFee pos) E F G L H V AD I Q N T
  ·exact k9A (z:=q) S (JoS q bad) O M J K R A B D (uin q gFee neg) E F G L H P AD I Q N T
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k55 (z:=q) S O M J K A B D (u3q q mFee pos) (uim q gFee pos) (ugL q bad) AV E F G L H (ubz q pos) V BH AE I AA _Y AK N T U AG AC AH BD BG
  ·exact k56 (z:=q) S O M J K R A B D (u6H q mFee neg) (uin q gFee neg) (ugL q bad) E F G L H P AE I AA AK N T U AG AC BF BE
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9B (z:=q) S O M J K A B D (uim q gFee pos) (ugK q a8) E F G L H V AD I Q N T
  ·exact k9C (z:=q) S O M J K R A B D (uin q gFee neg) (ugK q a8) E F G L H P AD I Q N T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k51 (z:=q) S O M J K A B D (uim q gFee pos) (ugJ q bad) E F G L H V AD I Q N T
  ·exact k52 (z:=q) S O M J K R A B D (uin q gFee neg) (ugJ q bad) E F G L H P AD I Q N T
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k53 (z:=q) AJ O M J A B D (uim q gFee pos) (ugC q a7) E F G L H (ubz q pos) V _Z I Q _Y AB W N U AO _X
  ·exact k54 (z:=q) AJ O M J K R A B D (uin q gFee neg) (ugC q a7) E F G L H P _Z I Q _Y AB W N U AO _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k57 (z:=q) S J K R A B D (u3q q mFee pos) (uim q gFee pos) (ugE q bad) E F G L H (ubz q pos) P AE I Q N T AC
  ·exact k58 (z:=q) S BC J R A B AM D (uin q gFee neg) (ugE q bad) E F G L H P AX I Q W N T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YU8 (z:=q) O M J K R A B D (uim q gFee pos) (ugB q bad) E F G L H P _Z I Q AB W N
  ·exact YU9 (z:=q) J K R A B AM D (uin q gFee neg) (ugB q bad) E F G L H P AX _Z I Q AB W N
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k59 (z:=q) O M AI J AL K R A B D (u3q q mFee pos) (uim q gFee pos) (ulD q ab) E F G L H (ubz q pos) P AN V AE I AA _Y AF U AG AC AP AQ _X AT BA BB
  ·exact k5a (z:=q) O M J K A B D (u6H q mFee neg) (uin q gFee neg) (ulD q ab) AV E F G L H V AD AE I AA _Y AF U AG AC AP AQ _X AT
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9x (z:=q) S J K A B D (uim q gFee pos) (umf q aj) (ugj q ai) E F G H (ubz q pos) V I AK W T
  ·exact k9y (z:=q) S M AI AL K R A B AM D (uin q gFee neg) (umf q aj) (ugj q ai) E F G H P I AK W T AZ
theorem kUI {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (ab:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have al:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have CO:=JXH q gate.cross15
 have M:=Jg3 q gate.short41b
 have A:=udf q b.p15
 have O:=ue8 q r.r3
 have L:=udr q b.p10
 have P:=ud8 q r.r0
 have Q:=uen q r.r4
 have BC:=ueo q b.p11
 have AC:=ueR q b.p17
 have F:=ueE q r.r6
 have E:=umC q cut
 have G:=uon q mn
 have H:=upJ q cutX
 have R:=uej q band.cc
 have I:=udW q r.dn
 have BE:=ujr q al
 have AR:=uf5 q r.tn
 have V:=ugu q r.ht
 have S:=udy q r.un
 have BP:=ujs q r.ixn
 have T:=ufd q r.ha
 have B:=ueb q band.cap
 have U:=ufe q r.sn
 have D:=udX q b.p9
 have J:=udY q b.p16
 have W:=ud3 q b.p8
 have AG:=ueI q band.xx
 have AA:=ueC q b.p14
 have BF:=ug5 q rfl
 have K:=udh q b.n0
 have _X:=ueh q b.n1
 have N:=udt q b.n3
 have _Y:=Jos q gate.extra359
 have AT:=JjU q gate.extra376
 have AK:=kwd q prices
 have _Z:=kwe q prices
 have AB:=kwi q duo
 have CG:=kx2 q duo
 have BS:=wlE q band
 have BT:=wlV q band
 have BU:=wlG q band
 have BW:=yzP q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kgw (z:=q) M A O P Q F E G H (u3q q mFee pos) (uim q gFee pos) (ugD q bad) R V S T B U D (ubz q pos) J K _X N _Y AT AK _Z AB CG BU BS BW BT
  ·exact kgx (z:=q) M A O P Q F E G H (u6H q mFee neg) (uin q gFee neg) (ugD q bad) R V S T B U D J AG K _X N _Y AT AK _Z AB CG BU BS BW BT
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kgt (z:=q) CO M A L BC AC E G H (uim q gFee pos) (ugb q bad) I BE AR B D W AA BF _X N _Z
  ·exact kfg (z:=q) CO M A L BC AC F E G H (uin q gFee neg) (ugb q bad) I BE AR BP B D J AA BF _X N _Z
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have cutX:=(band.cut32x73 rfl).2
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have al:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have BQ:=JrI q gate.crossFour73
  have M:=Jg3 q gate.short41b
  have A:=udf q b.p15
  have L:=udr q b.p10
  have AN:=ug9 q b.p12
  have BC:=ueo q b.p11
  have AC:=ueR q b.p17
  have F:=ueE q r.r6
  have E:=umC q cut
  have G:=uon q mn
  have H:=upJ q cutX
  have CA:=unh q r.bn
  have R:=uej q band.cc
  have I:=udW q r.dn
  have BE:=ujr q al
  have AR:=uf5 q r.tn
  have S:=udy q r.un
  have BP:=ujs q r.ixn
  have B:=ueb q band.cap
  have D:=udX q b.p9
  have J:=udY q b.p16
  have AX:=uiN q b.p16
  have W:=ud3 q b.p8
  have AY:=ujf q b.p13
  have AG:=ueI q band.xx
  have AA:=ueC q b.p14
  have BF:=ug5 q rfl
  have K:=udh q b.n0
  have _X:=ueh q b.n1
  have N:=udt q b.n3
  have AT:=JjU q gate.extra376
  have BG:=JrL q gate.extra400
  have CD:=kwf q prices
  have AK:=kwd q prices
  have _Z:=kwe q prices
  have AH:=kwn q duo
  have AM:=kwo q prices
  have AI:=kwp q duo
  have AL:=kwq q duo
  have BK:=kwg q prices
  have BL:=JQD q geo.tr.1
  have BA:=JQR q band
  have BX:=yGQ q band
  intro hd ht hu hi
  by_contra aj
  obtain ⟨h1,h2⟩:=not_or.mp aj
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kgy (z:=q) BQ M A L AN BC AC E G H (u3q q mFee pos) (uim q gFee pos) CA R I BE AR S B D (ubz q pos) AX W AY AG BF K _X N AT BG CD AK _Z AH AM AI AL BA BX BL (Joo q ⟨ht,bad⟩)
  ·exact kgz (z:=q) BQ M A L BC AC F E G H (u6H q mFee neg) (uin q gFee neg) CA R I BE AR S BP B D J AG AA BF K _X N AT BG CD AK _Z AH AM AI AL BK BA BX (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,aw,ap,av⟩:=js
    norm_num at cashmin
    have jetE:JB+2*64<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
    have ak:=klG (av rfl) (je rfl) (m0 rfl) g0
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AD:=Jli q failB
    have M:=Jg3 q gate.short41b
    have CV:=yAk q fit.size
    have A:=udf q b.p15
    have O:=ue8 q r.r3
    have L:=udr q b.p10
    have BB:=JZQ q r.r1
    have AN:=ug9 q b.p12
    have P:=ud8 q r.r0
    have Q:=uen q r.r4
    have AC:=ueR q b.p17
    have F:=ueE q r.r6
    have E:=umC q cut
    have G:=uon q mn
    have AZ:=uk5 q r.r7
    have BZ:=yIU q jetE
    have H:=upJ q cutX
    have AE:=uft q ab
    have BD:=u3s q boostT
    have R:=uej q band.cc
    have I:=udW q r.dn
    have AQ:=uiY q bound
    have AW:=uid q gm
    have V:=ugu q r.ht
    have S:=udy q r.un
    have AJ:=uiE q gn
    have T:=ufd q r.ha
    have AS:=ug3 q jn
    have B:=ueb q band.cap
    have BJ:=umJ q ln
    have AF:=uge q lm
    have U:=ufe q r.sn
    have D:=udX q b.p9
    have J:=udY q b.p16
    have AX:=uiN q b.p16
    have W:=ud3 q b.p8
    have AY:=ujf q b.p13
    have AA:=ueC q b.p14
    have K:=udh q b.n0
    have _X:=ueh q b.n1
    have N:=udt q b.n3
    have _Y:=Jos q gate.extra359
    have BG:=JrL q gate.extra400
    have _Z:=kwe q prices
    have AH:=kwn q duo
    have AU:=kwt q duo
    have AB:=kwi q duo
    have AM:=kwo q prices
    have AI:=kwp q duo
    have AL:=kwq q duo
    have CJ:=uwx q jetPay
    have CK:=kx5 q jetPay
    have CL:=kuy q jetPay
    have CM:=kuz q jetPay
    have CW:=kuA q jetPay
    have CX:=kuB q jetPay
    have CY:=kuC q jetPay
    have AV:=JY5 q band
    have BM:=JrF q geo.tr.1
    have CT:=JXv q geo.tr.2
    have CU:=JZN q band
    have AO:=v4i q band
    have AP:=v4n q band
    have BO:=yzQ q band
    have BI:=wlK q band
    by_contra! bad
    obtain ⟨aj,am,ao,a8,aq,a9,ai,a7⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kgC (z:=q) (JQM q a9) (JQJ q a8) (Jsw q a7) AD M A O L BB AN P Q AC F E G AZ BZ H (u3q q mFee pos) (uim q gFee pos) AE BD I AQ AW V S AJ T AS B AF U D (ubz q pos) J AX W AY K _X N _Y BG _Z AH AU AB AI AL CJ CK CL CM CU AO BM CT AP BI
    ·exact kgD (z:=q) (JQM q a9) (JQJ q a8) (Jss q ai) (Jsw q a7) AD CV A O L P Q F E G BZ H (u6H q mFee neg) (uin q gFee neg) AE BD R I AQ AW AJ T AS B BJ AF U D J AA K _X N BG _Z AH AU AB AM AI CJ CK CL CM CW CX CY AV AO BO AP BI (yGS q (ak neg))
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,aw,ap,av⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AD:=Jli q failB
    have M:=Jg3 q gate.short41b
    have CQ:=urv q r.r2
    have A:=udf q b.p15
    have O:=ue8 q r.r3
    have L:=udr q b.p10
    have BB:=JZQ q r.r1
    have BH:=uz4 q r.r5
    have AN:=ug9 q b.p12
    have P:=ud8 q r.r0
    have Q:=uen q r.r4
    have AC:=ueR q b.p17
    have F:=ueE q r.r6
    have E:=umC q cut
    have G:=uon q mn
    have AZ:=uk5 q r.r7
    have H:=upJ q cutX
    have AE:=uft q ab
    have R:=uej q band.cc
    have I:=udW q r.dn
    have AQ:=uiY q bound
    have AW:=uid q gm
    have AR:=uf5 q r.tn
    have V:=ugu q r.ht
    have S:=udy q r.un
    have AJ:=uiE q gn
    have T:=ufd q r.ha
    have AS:=ug3 q jn
    have B:=ueb q band.cap
    have BJ:=umJ q ln
    have AF:=uge q lm
    have U:=ufe q r.sn
    have D:=udX q b.p9
    have J:=udY q b.p16
    have AX:=uiN q b.p16
    have W:=ud3 q b.p8
    have AY:=ujf q b.p13
    have AG:=ueI q band.xx
    have AA:=ueC q b.p14
    have K:=udh q b.n0
    have _X:=ueh q b.n1
    have N:=udt q b.n3
    have _Y:=Jos q gate.extra359
    have AK:=kwd q prices
    have AH:=kwn q duo
    have AU:=kwt q duo
    have AB:=kwi q duo
    have AM:=kwo q prices
    have AI:=kwp q duo
    have AL:=kwq q duo
    have CH:=kx3 q jetPay
    have CI:=kx4 q jetPay
    have CP:=wlB q geo.tr.1
    have AV:=JY5 q band
    have BM:=JrF q geo.tr.1
    have BN:=JsF q geo.tr.2
    have AO:=v4i q band
    have BY:=yGR q band
    have AP:=v4n q band
    have BO:=yzQ q band
    have BI:=wlK q band
    by_contra! bad
    obtain ⟨aj,am,ao,a8,aq,a9,ai,a7⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kgA (z:=q) (JQM q a9) (JQJ q a8) (Jss q ai) (Jsw q a7) AD M CQ A O L BB BH AN P Q AC F E G AZ H (u3q q mFee pos) (uim q gFee pos) AE I AQ AW AR V S AJ T AS B BJ AF U D (ubz q pos) J AX W AY K _X N _Y AK AH AU AM AI AL CH CI AV AO BY BM BN AP
    ·exact kgB (z:=q) (JQM q a9) (JQJ q a8) (JXA q aj) (Jss q ai) (Jsw q a7) AD A O L BH AN P Q F E G AZ H (u6H q mFee neg) (uin q gFee neg) AE R I AQ AW AR V AJ T AS B BJ AF U D J W AG AA K _X N _Y AK AH AU AB AM AI AL CH CI AV AO BO BY CP AP BI
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,aw,ap,av⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AD:=Jli q failB
    have M:=Jg3 q gate.short41b
    have A:=udf q b.p15
    have O:=ue8 q r.r3
    have L:=udr q b.p10
    have BB:=JZQ q r.r1
    have BH:=uz4 q r.r5
    have AN:=ug9 q b.p12
    have P:=ud8 q r.r0
    have Q:=uen q r.r4
    have F:=ueE q r.r6
    have E:=umC q cut
    have G:=uon q mn
    have AZ:=uk5 q r.r7
    have H:=upJ q cutX
    have AE:=uft q ab
    have BD:=u3s q boostT
    have R:=uej q band.cc
    have I:=udW q r.dn
    have AQ:=uiY q bound
    have AW:=uid q gm
    have V:=ugu q r.ht
    have S:=udy q r.un
    have AJ:=uiE q gn
    have T:=ufd q r.ha
    have AS:=ug3 q jn
    have B:=ueb q band.cap
    have AF:=uge q lm
    have U:=ufe q r.sn
    have D:=udX q b.p9
    have J:=udY q b.p16
    have AX:=uiN q b.p16
    have W:=ud3 q b.p8
    have AY:=ujf q b.p13
    have AG:=ueI q band.xx
    have AA:=ueC q b.p14
    have K:=udh q b.n0
    have N:=udt q b.n3
    have _Y:=Jos q gate.extra359
    have AK:=kwd q prices
    have _Z:=kwe q prices
    have AB:=kwi q duo
    have AI:=kwp q duo
    have AL:=kwq q duo
    have BK:=kwg q prices
    have CN:=kuD q jetPay
    have BL:=JQD q geo.tr.1
    have BN:=JsF q geo.tr.2
    have AO:=v4i q band
    have AP:=v4n q band
    by_contra! bad
    obtain ⟨aj,am,ao,a8,aq,a9,ai,a7⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kgE (z:=q) (JQM q a9) (JQJ q a8) (Jss q ai) (Jsw q a7) AD M A O L BB BH AN P Q F E G AZ H (u3q q mFee pos) (uim q gFee pos) AE BD R I AQ V S AJ T AS B AF U D (ubz q pos) J AX W AY AG K N _Y AK _Z AI AL BK CN AO BL BN AP
    ·exact kgF (z:=q) (JQM q a9) (JY4 q am) (JQJ q a8) (JXA q aj) (Jss q ai) (Jsw q a7) AD A O L P Q F (u6H q mFee neg) (uin q gFee neg) AE BD R I AQ AW V T AS B AF U D J W AG AA K N _Y _Z AB AI AL BK CN AO AP
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AD:=Jli q failB
   have M:=Jg3 q gate.short41b
   have CC:=JsC q fit.area
   have A:=udf q b.p15
   have O:=ue8 q r.r3
   have L:=udr q b.p10
   have P:=ud8 q r.r0
   have Q:=uen q r.r4
   have AC:=ueR q b.p17
   have F:=ueE q r.r6
   have E:=umC q cut
   have G:=uon q mn
   have H:=upJ q cutX
   have AE:=uft q ab
   have R:=uej q band.cc
   have I:=udW q r.dn
   have CB:=ulq q jt
   have V:=ugu q r.ht
   have S:=udy q r.un
   have AJ:=uiE q gn
   have T:=ufd q r.ha
   have B:=ueb q band.cap
   have AF:=uge q lm
   have U:=ufe q r.sn
   have D:=udX q b.p9
   have J:=udY q b.p16
   have W:=ud3 q b.p8
   have AG:=ueI q band.xx
   have AA:=ueC q b.p14
   have K:=udh q b.n0
   have _Y:=Jos q gate.extra359
   have AT:=JjU q gate.extra376
   have AH:=kwn q duo
   have AU:=kwt q duo
   have AB:=kwi q duo
   have CE:=kx0 q duo
   have CF:=kx1 q duo
   have AM:=kwo q prices
   have BA:=JQR q band
   have BR:=wlD q band
   have AV:=JY5 q band
   have CR:=JZS q band
   have BV:=JZT q band
   have CS:=yzF q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kgu (z:=q) AD M CC A O L P Q F E G H (u3q q mFee pos) (uim q gFee pos) (ugM q bad) AE I CB V S AJ T B AF U D (ubz q pos) J W K _Y AT AH AU AB CE CF AV BA CR BV BR
   ·exact kgv (z:=q) AD M CC A O P Q AC F E (u6H q mFee neg) (uin q gFee neg) (ugM q bad) AE R I CB V S AJ T B AF U D J AG AA K _Y AT AH AU AB CE CF AM AV BA CS BV BR
theorem kUJ {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have gFee:=rebate.1.1
 norm_num at gFee
 have AK:=JXH q gate.cross15
 have AL:=JQP q gate.crossPlus73
 have V:=JsB q gate.cross3
 have AT:=JsA q gate.crossEven73
 have AW:=JXw q gate.short63
 have AE:=Jg3 q gate.short41b
 have AX:=Jst q gate.wr72
 have O:=udf q b.p15
 have M:=udr q b.p10
 have AD:=ug9 q b.p12
 have J:=ueo q b.p11
 have AN:=uwd q b.r2
 have K:=ueR q b.p17
 have R:=uiy q b.r0
 have A:=umC q cut
 have B:=uon q mn
 have BF:=uoP q b.r1
 have AO:=uiz q b.r3
 have D:=upJ q cutX
 have AY:=uej q band.cc
 have E:=udW q (le_refl 0)
 have F:=ui6 q ht
 have G:=udy q (le_refl 0)
 have L:=ueb q band.cap
 have H:=udX q b.p9
 have Q:=udY q b.p16
 have AF:=uiN q b.p16
 have _X:=ud3 q b.p8
 have BG:=ujf q b.p13
 have AZ:=uhS q b.p13
 have BA:=ueI q band.xx
 have AA:=ueC q b.p14
 have BB:=ug5 q rfl
 have AG:=uqA q b.hz
 have I:=udh q b.n0
 have _Y:=ueh q b.n1
 have S:=udt q b.n3
 have AB:=Jos q gate.extra359
 have AH:=JjU q gate.extra376
 have AI:=JrL q gate.extra400
 have AJ:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have P:=kwf q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BH:=kwd q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have N:=kwe q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have T:=kwg q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=ku9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=kue q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AP:=kmL q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AQ:=kns q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AR:=knt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have BC:=JQD q geo.tr.1
 have BD:=JQL q fst
 have AM:=JrF q geo.tr.1
 have BE:=JsF q geo.tr.2
 have AS:=JXv q geo.tr.2
 have AU:=JZO q band
 have W:=JZP q band
 have _Z:=JZX q band
 have AV:=yAb q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5b (z:=q) AK AL AW AE AX O M AD J AN K R A B D (uim q gFee pos) (ugA q bad) E F G L H (ubz q pos) Q AF I _Y S P N U W AM BE
  ·exact k5c (z:=q) AK AL AW AE AX O M J K R A B D (uin q gFee neg) (ugA q bad) E F G L H Q I _Y S P N U W
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4Z (z:=q) O M AD J K A B BF D (uim q gFee pos) (ugS q bad) E F G L H (ubz q pos) Q AF _X BG AG I S AH P N U _Z W BC
  ·exact k50 (z:=q) O M J K R A B D (uin q gFee neg) (ugS q bad) E F G L H Q AG I S AH P N U _Z W
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5d (z:=q) O M AD J AN K R A B D (uim q gFee pos) (uf9 q a9) E F G L H (ubz q pos) Q AF _X I _Y AB AJ P N U AC _Z W AM AS
  ·exact k5e (z:=q) O M J K R A B D (uin q gFee neg) (uf9 q a9) E F G L H Q I _Y AB AJ P N U AC _Z W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9z (z:=q) V (JoS q bad) O M J K A B D (uim q gFee pos) E F G L H _X AA I S N T
  ·exact k9A (z:=q) V (JoS q bad) O M J K R A B D (uin q gFee neg) E F G L H Q AA I S N T
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5h (z:=q) O M J K A B D (uim q gFee pos) (ugL q bad) AY E F G L H (ubz q pos) _X BA I _Y AB AI P N T U AC _Z AU AV
  ·exact k5i (z:=q) O M J K R A B D (uin q gFee neg) (ugL q bad) AY E F G L H Q BA I _Y AB AI P N T U AC _Z AU AV
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9B (z:=q) V O M J K A B D (uim q gFee pos) (ugK q a8) E F G L H _X AA I S N T
  ·exact k9C (z:=q) V O M J K R A B D (uin q gFee neg) (ugK q a8) E F G L H Q AA I S N T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k51 (z:=q) V O M J K A B D (uim q gFee pos) (ugJ q bad) E F G L H _X AA I S N T
  ·exact k52 (z:=q) V O M J K R A B D (uin q gFee neg) (ugJ q bad) E F G L H Q AA I S N T
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5f (z:=q) AK AL AE M K A B D (uim q gFee pos) (ugC q a7) E F G L H (ubz q pos) AF I S P N U AP W AM AS
  ·exact k5g (z:=q) AK AL AE O M J K R A B D (uin q gFee neg) (ugC q a7) E F G L H Q I S P N U AP W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5j (z:=q) V AT J K R A B D (uim q gFee pos) (ugE q bad) E F G L H (ubz q pos) Q I P N T
  ·exact k5k (z:=q) V AT J R A B AO D (uin q gFee neg) (ugE q bad) E F G L H Q AZ I P BH N T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YU8 (z:=q) O M J K R A B D (uim q gFee pos) (ugB q bad) E F G L H Q AG I S AH P N
  ·exact YU9 (z:=q) J K R A B AO D (uin q gFee neg) (ugB q bad) E F G L H Q AZ AG I S AH P N
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5l (z:=q) O M J A B D (uim q gFee pos) (ulD q ab) E F G L H (ubz q pos) _X BB I _Y AB AJ P U AC AQ AR W
  ·exact k5m (z:=q) O M J K A B D (uin q gFee neg) (ulD q ab) E F G L H _X BB I _Y AB AJ P U AC AQ AR W
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9x (z:=q) V J K A B D (uim q gFee pos) (umf q aj) (ugj q ai) E F G H (ubz q pos) _X I AI P T
  ·exact k9y (z:=q) V M AD AN K R A B AO D (uin q gFee neg) (umf q aj) (ugj q ai) E F G H Q I AI P T BD
theorem kUK {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (ab:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have ak:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have CP:=JXH q gate.cross15
 have BA:=JrI q gate.crossFour73
 have AE:=Jg3 q gate.short41b
 have G:=udf q b.p15
 have Q:=ue8 q r.r3
 have L:=udr q b.p10
 have M:=ud8 q r.r0
 have N:=uen q r.r4
 have BH:=ueo q b.p11
 have W:=ueR q b.p17
 have H:=ueE q r.r6
 have A:=umC q cut
 have B:=uon q mn
 have D:=upJ q cutX
 have AF:=uej q band.cc
 have I:=udW q r.dn
 have BB:=ujr q ak
 have AN:=uf5 q r.tn
 have O:=ugu q r.ht
 have R:=udy q r.un
 have BO:=ujs q r.ixn
 have _Z:=ufd q r.ha
 have E:=ueb q band.cap
 have AB:=ufe q r.sn
 have F:=udX q b.p9
 have J:=udY q b.p16
 have U:=ud3 q b.p8
 have AG:=ueI q band.xx
 have AI:=ueC q b.p14
 have BD:=ug5 q rfl
 have P:=udh q b.n0
 have S:=ueh q b.n1
 have K:=udt q b.n3
 have AH:=Jos q gate.extra359
 have AP:=JjU q gate.extra376
 have AC:=kwd q prices
 have T:=kwe q prices
 have CE:=kuF q duo
 have CF:=kuG q duo
 have BQ:=wlE q band
 have BR:=wlV q band
 have BS:=wlG q band
 have BT:=yzP q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kiC (z:=q) AE G Q M N H A B D (uim q gFee pos) (ugD q bad) AF O R _Z E AB F (ubz q pos) J AG P S K AH AP AC T CE CF BS BQ BT BR
  ·exact kiD (z:=q) BA AE G Q M N H A B D (uin q gFee neg) (ugD q bad) AF O R _Z E AB F J AG P S K AH AP AC T CE CF BS BQ BT BR
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kgG (z:=q) CP AE G L BH W A B D (uim q gFee pos) (ugb q bad) I AN R E F U AI S K T
  ·exact kfg (z:=q) CP AE G L BH W H A B D (uin q gFee neg) (ugb q bad) I BB AN BO E F J AI BD S K T
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have cutX:=(band.cut32x73 rfl).2
  have gFee:=rebate.1.1
  norm_num at gFee
  have ak:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AJ:=JsB q gate.cross3
  have AE:=Jg3 q gate.short41b
  have G:=udf q b.p15
  have L:=udr q b.p10
  have AU:=ug9 q b.p12
  have BH:=ueo q b.p11
  have W:=ueR q b.p17
  have H:=ueE q r.r6
  have A:=umC q cut
  have B:=uon q mn
  have D:=upJ q cutX
  have BX:=unh q r.bn
  have I:=udW q r.dn
  have BB:=ujr q ak
  have AN:=uf5 q r.tn
  have R:=udy q r.un
  have BO:=ujs q r.ixn
  have E:=ueb q band.cap
  have F:=udX q b.p9
  have J:=udY q b.p16
  have AW:=uiN q b.p16
  have U:=ud3 q b.p8
  have AX:=ujf q b.p13
  have BD:=ug5 q rfl
  have CB:=uqA q b.hz
  have P:=udh q b.n0
  have S:=ueh q b.n1
  have K:=udt q b.n3
  have AP:=JjU q gate.extra376
  have AY:=kwf q prices
  have AC:=kwd q prices
  have T:=kwe q prices
  have AQ:=kwg q prices
  have AD:=ku8 q duo
  have AR:=kub q duo
  have BI:=kuk q duo
  have AZ:=kuc q duo
  have CG:=ku9 q prices
  have AS:=kud q duo
  have CH:=kue q prices
  have AT:=JQD q geo.tr.1
  have BE:=JQR q band
  have CQ:=JZT q band
  have V:=JZN q band
  intro hd ht hu hi
  by_contra aj
  obtain ⟨h1,h2⟩:=not_or.mp aj
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kiE (z:=q) AJ AE G L AU BH W A B D (uim q gFee pos) BX I BB AN R E F AW U AX BD CB P S K AP AY AC T AQ AD AR BI AZ CG AS CH BE (Joo q ⟨ht,bad⟩) V CQ AT
  ·exact kiF (z:=q) AJ AE G L BH W H A B D (uin q gFee neg) BX I BB AN R BO E F J BD CB P S K AP AY AC T AQ AD AR BI AZ CG AS CH BE (Joo q ⟨ht,bad⟩) V
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,ap,aq⟩:=js
    norm_num at cashmin
    obtain ⟨trial,trialCap,trialPay⟩:=trialOK rfl rfl
    have jetE:JB+2*64<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,trial,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have BA:=JrI q gate.crossFour73
    have AJ:=JsB q gate.cross3
    have _X:=Jli q failB
    have BL:=urv q r.r2
    have G:=udf q b.p15
    have Q:=ue8 q r.r3
    have L:=udr q b.p10
    have BF:=JZQ q r.r1
    have BM:=uz4 q r.r5
    have AU:=ug9 q b.p12
    have M:=ud8 q r.r0
    have N:=uen q r.r4
    have W:=ueR q b.p17
    have H:=ueE q r.r6
    have A:=umC q cut
    have B:=uon q mn
    have AV:=uk5 q r.r7
    have BV:=yIU q jetE
    have D:=upJ q cutX
    have _Y:=uft q ab
    have AK:=u3s q boostT
    have AF:=uej q band.cc
    have I:=udW q r.dn
    have AL:=uiY q bound
    have AM:=uid q gm
    have O:=ugu q r.ht
    have R:=udy q r.un
    have BC:=uiE q gn
    have _Z:=ufd q r.ha
    have AO:=ug3 q jn
    have E:=ueb q band.cap
    have AA:=uge q lm
    have AB:=ufe q r.sn
    have CA:=yJ2 q trialCap
    have F:=udX q b.p9
    have J:=udY q b.p16
    have AW:=uiN q b.p16
    have U:=ud3 q b.p8
    have AX:=ujf q b.p13
    have AG:=ueI q band.xx
    have AI:=ueC q b.p14
    have P:=udh q b.n0
    have K:=udt q b.n3
    have CS:=JrL q gate.extra400
    have AC:=kwd q prices
    have T:=kwe q prices
    have AQ:=kwg q prices
    have AD:=ku8 q duo
    have AR:=kub q duo
    have AZ:=kuc q duo
    have AS:=kud q duo
    have CK:=kuJ q trialPay
    have CL:=kuK q jetPay
    have CM:=kuL q jetPay
    have CN:=kuM q jetPay
    have AT:=JQD q geo.tr.1
    have V:=JZN q band
    have BG:=v4i q band
    have BJ:=v4n q band
    have BN:=wlK q band
    have BK:=wwn q band
    by_contra! bad
    obtain ⟨aj,am,al,ai,ao,a9,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kiI (z:=q) (JQM q a9) (JQJ q ai) (Jss q a7) (Jsw q a8) BA AJ _X BL G Q L BF BM AU M N W H A B AV BV D (uim q gFee pos) _Y AK AF I AL AM O _Z AO E AA AB CA F (ubz q pos) J AW U AX AG AI P K AC T AQ AD AR AZ AS CK CL CM CN V BG AT BK
    ·exact kiJ (z:=q) (JQM q a9) (JQJ q ai) (Jss q a7) (Jsw q a8) AJ _X G Q L M N H A B BV D (uin q gFee neg) _Y AK I AL AM O R BC _Z AO E AA AB CA F J P K CS AC T AQ AD AR AS CK CL CM CN V BG BJ BN
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,ap,aq⟩:=js
    norm_num at cashmin
    have jetD:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have ak:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
    have BA:=JrI q gate.crossFour73
    have AJ:=JsB q gate.cross3
    have _X:=Jli q failB
    have BL:=urv q r.r2
    have G:=udf q b.p15
    have Q:=ue8 q r.r3
    have L:=udr q b.p10
    have BF:=JZQ q r.r1
    have BM:=uz4 q r.r5
    have AU:=ug9 q b.p12
    have M:=ud8 q r.r0
    have N:=uen q r.r4
    have W:=ueR q b.p17
    have H:=ueE q r.r6
    have BU:=yJ0 q jetD
    have A:=umC q cut
    have B:=uon q mn
    have AV:=uk5 q r.r7
    have D:=upJ q cutX
    have _Y:=uft q ab
    have AK:=u3s q boostT
    have AF:=uej q band.cc
    have I:=udW q r.dn
    have AL:=uiY q bound
    have AM:=uid q gm
    have BB:=ujr q ak
    have O:=ugu q r.ht
    have R:=udy q r.un
    have BC:=uiE q gn
    have _Z:=ufd q r.ha
    have AO:=ug3 q jn
    have E:=ueb q band.cap
    have BZ:=umJ q ln
    have AA:=uge q lm
    have AB:=ufe q r.sn
    have F:=udX q b.p9
    have J:=udY q b.p16
    have AW:=uiN q b.p16
    have U:=ud3 q b.p8
    have AX:=ujf q b.p13
    have AG:=ueI q band.xx
    have AI:=ueC q b.p14
    have BD:=ug5 q rfl
    have P:=udh q b.n0
    have S:=ueh q b.n1
    have K:=udt q b.n3
    have AH:=Jos q gate.extra359
    have AC:=kwd q prices
    have T:=kwe q prices
    have AQ:=kwg q prices
    have AD:=ku8 q duo
    have AZ:=kuc q duo
    have CI:=kuH q jetPay
    have CJ:=kuI q jetPay
    have AT:=JQD q geo.tr.1
    have V:=JZN q band
    have BG:=v4i q band
    have BN:=wlK q band
    have BK:=wwn q band
    by_contra! bad
    obtain ⟨aj,am,al,ai,ao,a9,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kiG (z:=q) (JQM q a9) (JY4 q am) (JQJ q ai) (Jss q a7) (Jsw q a8) BA AJ _X BL G Q L BF BM AU M N W H BU A B AV D (uim q gFee pos) _Y AK AF I AL AM BB O R BC _Z AO E BZ AA AB F (ubz q pos) J AW U AX AG BD P S K AC T AQ AD AZ CI CJ V BG AT BK
    ·exact kiH (z:=q) (JQM q a9) (JY4 q am) (JQJ q ai) (Jss q a7) (Jsw q a8) BA AJ _X G Q L M N H BU A B D (uin q gFee neg) _Y AK AF I AL AM O _Z AO E BZ AA AB F J AG AI P S K AH AC T AQ AD AZ CI CJ V BG BN BK
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,av,ap,aq⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have _X:=Jli q failB
    have G:=udf q b.p15
    have Q:=ue8 q r.r3
    have L:=udr q b.p10
    have BF:=JZQ q r.r1
    have AU:=ug9 q b.p12
    have M:=ud8 q r.r0
    have N:=uen q r.r4
    have H:=ueE q r.r6
    have A:=umC q cut
    have B:=uon q mn
    have AV:=uk5 q r.r7
    have D:=upJ q cutX
    have _Y:=uft q ab
    have AK:=u3s q boostT
    have AF:=uej q band.cc
    have I:=udW q r.dn
    have AL:=uiY q bound
    have AM:=uid q gm
    have AN:=uf5 q r.tn
    have O:=ugu q r.ht
    have AO:=ug3 q jn
    have E:=ueb q band.cap
    have AA:=uge q lm
    have F:=udX q b.p9
    have J:=udY q b.p16
    have AW:=uiN q b.p16
    have U:=ud3 q b.p8
    have AX:=ujf q b.p13
    have AG:=ueI q band.xx
    have AI:=ueC q b.p14
    have P:=udh q b.n0
    have S:=ueh q b.n1
    have K:=udt q b.n3
    have AH:=Jos q gate.extra359
    have AY:=kwf q prices
    have AS:=kud q duo
    have CO:=kuN q jetPay
    have AT:=JQD q geo.tr.1
    have BJ:=v4n q band
    by_contra! bad
    obtain ⟨aj,am,al,ai,ao,a9,a7,a8⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kiK (z:=q) (JQM q a9) (Jsz q ao) (JXI q al) (JXA q aj) (Jss q a7) (Jsw q a8) _X G Q L BF AU M N H A B AV D (uim q gFee pos) _Y AK AF I AL AM AN O AO E AA F (ubz q pos) J AW U AX AG AI P S K AH AS CO AT BJ
    ·exact kiL (z:=q) (JQM q a9) (JQJ q ai) (JXI q al) (JXA q aj) (Jss q a7) (Jsw q a8) _X G Q L M N H A B D (uin q gFee neg) _Y AK AF I AL AM AN O AO E AA F (u6I q neg) J U AG AI P S K AH AY AS CO BJ
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have _X:=Jli q failB
   have AE:=Jg3 q gate.short41b
   have BW:=Jst q gate.wr72
   have CC:=JsC q fit.area
   have G:=udf q b.p15
   have Q:=ue8 q r.r3
   have M:=ud8 q r.r0
   have N:=uen q r.r4
   have W:=ueR q b.p17
   have H:=ueE q r.r6
   have A:=umC q cut
   have B:=uon q mn
   have AV:=uk5 q r.r7
   have D:=upJ q cutX
   have _Y:=uft q ab
   have I:=udW q r.dn
   have BY:=ulq q jt
   have O:=ugu q r.ht
   have R:=udy q r.un
   have BC:=uiE q gn
   have _Z:=ufd q r.ha
   have E:=ueb q band.cap
   have AA:=uge q lm
   have AB:=ufe q r.sn
   have F:=udX q b.p9
   have J:=udY q b.p16
   have U:=ud3 q b.p8
   have CR:=uhS q b.p13
   have AH:=Jos q gate.extra359
   have AP:=JjU q gate.extra376
   have AY:=kwf q prices
   have AD:=ku8 q duo
   have AR:=kub q duo
   have CD:=kuE q duo
   have BI:=kuk q duo
   have BE:=JQR q band
   have BP:=wlD q band
   have V:=JZN q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kgH (z:=q) _X AE BW CC G Q M N H A B D (uim q gFee pos) (ugM q bad) _Y I BY O R BC _Z E AA AB F (ubz q pos) J U AH AP AY AD AR CD BI V BE BP
   ·exact kiB (z:=q) _X AE BW CC M N W H A B AV D (uin q gFee neg) (ugM q bad) _Y I BY O R BC _Z E AA AB F J CR AH AP AY AD AR CD BI V BE BP
end ProximityPrize.SubmissionBinaryLower.ucl
end
