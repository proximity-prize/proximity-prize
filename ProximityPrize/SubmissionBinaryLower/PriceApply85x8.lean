import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x8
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
theorem k_Q {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have AN:=JQP q gate.crossPlus73
 have AO:=JrN q gate.crossFour68
 have AS:=JsB q gate.cross3
 have U:=JsA q gate.crossEven73
 have AU:=JXw q gate.short63
 have AC:=Jg3 q gate.short41b
 have AV:=Jst q gate.wr72
 have _Z:=Jsq q fine512
 have O:=udf q b.p15
 have N:=udr q b.p10
 have AG:=ug9 q b.p12
 have J:=ueo q b.p11
 have K:=ueR q b.p17
 have W:=uiy q b.r0
 have AH:=uiz q b.r3
 have A:=um3 q cut
 have H:=un3 q mn
 have Q:=yIz q mFee
 have AI:=uej q band.cc
 have B:=udW q (le_refl 0)
 have AD:=uf5 q (le_refl 0)
 have S:=ui6 q ht
 have D:=udy q (le_refl 0)
 have L:=ueb q band.cap
 have E:=udX q b.p9
 have _X:=udY q b.p16
 have AJ:=uiN q b.p16
 have V:=ud3 q b.p8
 have AK:=ujf q b.p13
 have AL:=uhS q b.p13
 have I:=ueI q band.xx
 have M:=ueC q b.p14
 have R:=ug5 q rfl
 have BC:=uqA q b.hz
 have F:=udh q b.n0
 have AM:=ueh q b.n1
 have T:=udt q b.n3
 have AB:=Jos q gate.extra359
 have AE:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have G:=ktY q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=kul q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=ku0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=knu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have _Y:=knv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AP:=kmK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AQ:=knw q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AR:=JQD q geo.tr.1
 have AW:=yAy q geo.tr.1
 have AX:=yzx q geo.tr.2
 have AY:=JrF q geo.tr.1
 have AZ:=Jsv q geo.tr.2
 have BA:=wlM q band
 have AT:=yA5 q band
 have BB:=yzq q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5n (z:=q) AN AU O N J A H Q (ujN q gFee pos) (ugA q bad) B AD D L E (ubz q pos) V I M R F G P
  ·exact k5o (z:=q) AN AU O N J K A H Q (ujO q gFee neg) (ugA q bad) B AD D L E V I M R F G P
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4P (z:=q) AC O N J K A H (ugS q bad) (ujN q gFee pos) B D L E V M F T G AP
  ·exact k4Q (z:=q) AC O N J K W A H (ugS q bad) (ujO q gFee neg) B D L E _X M F T G AP
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5r (z:=q) _Z N K A H Q (uf9 q a9) (ujN q gFee pos) B S D L E (ubz q pos) AJ I M R F AM AB AE G P _Y AT AY AZ
  ·exact k5s (z:=q) _Z O N AG J K W A H Q (uf9 q a9) (ujO q gFee neg) AI B S D E (u6I q neg) _X V AK I M R F AM AB AE G P _Y AT AW AX
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4C (z:=q) U (JoS q bad) O N J A H (ujN q gFee pos) B S D L E (ubz q pos) V I M F T G AA
  ·exact k4F (z:=q) U (JoS q bad) O N J K W A H (ujO q gFee neg) B S D L E _X I M F T G AA
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5v (z:=q) AS U O N J A H Q (ujN q gFee pos) (ugL q bad) B S D L E (ubz q pos) V I M R F G P
  ·exact k5w (z:=q) AS U O N J K A H Q (ujO q gFee neg) (ugL q bad) B S D L E V I M R F G P
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4K (z:=q) U O N J A H (ujN q gFee pos) (ugK q a8) B S D L E (ubz q pos) V I M F T G AA
  ·exact k4L (z:=q) U O N J K W A H (ujO q gFee neg) (ugK q a8) B S D L E _X I M F T G AA
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4T (z:=q) U O N J A H (ujN q gFee pos) (ugJ q bad) B S D L E (ubz q pos) V I M F T G AA
  ·exact k4Y (z:=q) U O N J K W A H (ujO q gFee neg) (ugJ q bad) B S D L E _X I M F T G AA
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5t (z:=q) AN AV AG J K A H Q (ujN q gFee pos) (ugC q a7) B AD D L E (ubz q pos) AJ V AK I M R F G P AR
  ·exact k5u (z:=q) AV _Z O N J K W A H Q (ujO q gFee neg) (ugC q a7) AI B AD D E _X I R F AB G P _Y BB
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5x (z:=q) U J K W A H Q (ujN q gFee pos) (ugE q bad) B D L E (ubz q pos) _X I R F T G AF P _Y
  ·exact k5y (z:=q) U J K W AH A H Q (ujO q gFee neg) (ugE q bad) B D L E _X AL I R F T G AF P _Y
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYT (z:=q) AO AC _Z O N J K W A H Q (ujN q gFee pos) (ugB q bad) B D E _X I R F T G AF P
  ·exact YYU (z:=q) AO AC _Z J K W AH A H Q (ujO q gFee neg) (ugB q bad) B D E _X AL I R F T G AF P
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5z (z:=q) AG K A H Q (ujN q gFee pos) (ulD q ab) B S D L E (ubz q pos) AJ V AK I M R BC F AB AE G P AQ AR
  ·exact k5A (z:=q) _Z O N J K A Q (ujO q gFee neg) (ulD q ab) AI B S D E V I M R F AM AB AE G P _Y AQ BA
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5p (z:=q) U O N K A H Q (ujN q gFee pos) (ugj q ai) B S D L E (ubz q pos) I M R F T G P
  ·exact k5q (z:=q) U J K W AH A H Q (ujO q gFee neg) (ugj q ai) B S D L E _X AL I M R F T G P
theorem k_R {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AP:=JrN q gate.crossFour68
 have AG:=Jg3 q gate.short41b
 have T:=Jsq q fine512
 have E:=udf q b.p15
 have Q:=ue8 q r.r3
 have I:=udr q b.p10
 have AK:=ud8 q r.r0
 have L:=uen q r.r4
 have _Z:=ueo q b.p11
 have R:=ueR q b.p17
 have AF:=ueE q r.r6
 have A:=um3 q cut
 have B:=un3 q mn
 have F:=udW q r.dn
 have AL:=ujr q a8
 have S:=uf5 q r.tn
 have AU:=ugu q r.ht
 have J:=udy q r.un
 have BD:=ujs q r.ixn
 have W:=ufd q r.ha
 have K:=ueb q band.cap
 have _X:=ufe q r.sn
 have D:=udX q b.p9
 have AH:=udY q b.p16
 have _Y:=ud3 q b.p8
 have U:=ueC q b.p14
 have AO:=ug5 q rfl
 have V:=udh q b.n0
 have G:=ueh q b.n1
 have H:=udt q b.n3
 have O:=ktY q prices
 have AY:=kul q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kiQ (z:=q) AP AG T E Q L A B (ujN q gFee pos) (ugD q bad) AU J W K _X D (ubz q pos) V G H AY
  ·exact kiR (z:=q) AP AG T E Q AK L AF A B (ujO q gFee neg) (ugD q bad) AU J W K _X D AH V G H AY
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kiM (z:=q) AG E I _Z R A B (ugb q bad) (ujN q gFee pos) F AL K D _Y U AO G H O
  ·exact kiN (z:=q) AG E I _Z R AF A B (ugb q bad) (ujO q gFee neg) F S J BD K D AH U G H O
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
  have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have T:=Jsq q fine512
  have E:=udf q b.p15
  have I:=udr q b.p10
  have AJ:=ug9 q b.p12
  have _Z:=ueo q b.p11
  have R:=ueR q b.p17
  have A:=um3 q cut
  have B:=un3 q mn
  have M:=yIz q mFee
  have F:=udW q r.dn
  have AL:=ujr q a8
  have S:=uf5 q r.tn
  have J:=udy q r.un
  have D:=udX q b.p9
  have AM:=uiN q b.p16
  have _Y:=ud3 q b.p8
  have AN:=ujf q b.p13
  have N:=ueI q band.xx
  have AO:=ug5 q rfl
  have G:=ueh q b.n1
  have H:=udt q b.n3
  have AW:=JrL q gate.extra400
  have O:=ktY q prices
  have P:=kuf q duo
  have AE:=kum q duo
  have AZ:=kuO q duo
  have AI:=JQD q geo.tr.1
  have AQ:=JXE q band
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kiS (z:=q) T E I AJ _Z R A B M (ujN q gFee pos) F AL S J D (ubz q pos) AM _Y AN N AO G H AW O P AE AZ AQ AI (Joo q ⟨ht,bad⟩)
  ·exact kiT (z:=q) T E I _Z R A B M (ujO q gFee neg) F S J D _Y N G H AW O P AE AZ AQ (Joo q ⟨ht,bad⟩)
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
   have AA:=Jli q failB
   have E:=udf q b.p15
   have Q:=ue8 q r.r3
   have I:=udr q b.p10
   have BA:=uz4 q r.r5
   have AJ:=ug9 q b.p12
   have L:=uen q r.r4
   have R:=ueR q b.p17
   have A:=um3 q cut
   have B:=un3 q mn
   have M:=yIz q mFee
   have AB:=uft q a7
   have F:=udW q r.dn
   have AS:=uiY q bound
   have S:=uf5 q r.tn
   have AC:=uiE q gn
   have W:=ufd q r.ha
   have AV:=ug3 q jn
   have K:=ueb q band.cap
   have AD:=uge q lm
   have _X:=ufe q r.sn
   have D:=udX q b.p9
   have AM:=uiN q b.p16
   have _Y:=ud3 q b.p8
   have AN:=ujf q b.p13
   have N:=ueI q band.xx
   have U:=ueC q b.p14
   have V:=udh q b.n0
   have G:=ueh q b.n1
   have H:=udt q b.n3
   have P:=kuf q duo
   have AE:=kum q duo
   have AI:=JQD q geo.tr.1
   by_contra! bad
   obtain ⟨a9,bad1,bad2,bad3,ab,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kiU (z:=q) (Jsz q ab) AA BA AJ L R A B M (ujN q gFee pos) AB F AS S AC W AV K AD _X D (ubz q pos) AM _Y AN N U V G H P AE AI
   ·exact kiV (z:=q) (Jsz q ab) AA E Q I L A B M (ujO q gFee neg) AB F AS S AC AV K AD D (u6I q neg) N U G H P AE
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
   have AA:=Jli q failB
   have AR:=Jst q gate.wr72
   have T:=Jsq q fine512
   have AX:=JsC q fit.area
   have E:=udf q b.p15
   have Q:=ue8 q r.r3
   have I:=udr q b.p10
   have AK:=ud8 q r.r0
   have L:=uen q r.r4
   have AF:=ueE q r.r6
   have A:=um3 q cut
   have B:=un3 q mn
   have M:=yIz q mFee
   have BC:=unh q r.bn
   have AB:=uft q a7
   have F:=udW q r.dn
   have AT:=ulq q jt
   have J:=udy q r.un
   have AC:=uiE q gn
   have W:=ufd q r.ha
   have K:=ueb q band.cap
   have AD:=uge q lm
   have _X:=ufe q r.sn
   have D:=udX q b.p9
   have AH:=udY q b.p16
   have N:=ueI q band.xx
   have U:=ueC q b.p14
   have V:=udh q b.n0
   have O:=ktY q prices
   have P:=kuf q duo
   have BB:=yGT q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kiO (z:=q) AA AR T AX E Q I L A B M (ujN q gFee pos) (ugM q bad) BC AB F AT J AC AD D N V O P BB
   ·exact kiP (z:=q) AA AR AX E Q AK L AF A B M (ujO q gFee neg) (ugM q bad) AB F AT J AC W K AD _X D AH N U V O P
theorem k_S {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have AN:=JQP q gate.crossPlus73
 have AO:=JrN q gate.crossFour68
 have AS:=JrI q gate.crossFour73
 have U:=JsA q gate.crossEven73
 have AC:=JXw q gate.short63
 have AE:=Jg3 q gate.short41b
 have AU:=Jst q gate.wr72
 have W:=Jsq q fine512
 have N:=udf q b.p15
 have L:=udr q b.p10
 have AG:=ug9 q b.p12
 have H:=ueo q b.p11
 have K:=ueR q b.p17
 have Q:=uiy q b.r0
 have AH:=uiz q b.r3
 have A:=um3 q cut
 have B:=un3 q mn
 have AI:=uej q band.cc
 have D:=udW q (le_refl 0)
 have _Z:=uf5 q (le_refl 0)
 have _X:=ui6 q ht
 have E:=udy q (le_refl 0)
 have M:=ueb q band.cap
 have F:=udX q b.p9
 have R:=udY q b.p16
 have AJ:=uiN q b.p16
 have _Y:=ud3 q b.p8
 have AK:=ujf q b.p13
 have AL:=uhS q b.p13
 have I:=ueI q band.xx
 have T:=ueC q b.p14
 have O:=ug5 q rfl
 have AV:=uqA q b.hz
 have G:=udh q b.n0
 have AA:=ueh q b.n1
 have S:=udt q b.n3
 have AF:=Jos q gate.extra359
 have AM:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have J:=ktY q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have V:=ktZ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AB:=ku0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AP:=kmK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=knx q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AD:=kny q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AQ:=knz q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AR:=knA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AW:=JQD q geo.tr.1
 have AX:=wlB q geo.tr.1
 have AY:=Jsv q geo.tr.2
 have AZ:=JZV q geo.tr.1
 have BA:=yzq q band
 have BB:=yI9 q band
 have AT:=yAc q band
 have BC:=yzr q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5B (z:=q) AN AC N L H A B (ujN q gFee pos) (ugA q bad) D _Z E M F (ubz q pos) _Y I T O G J P
  ·exact k5C (z:=q) AN AC N L H K Q A B (ujO q gFee neg) (ugA q bad) D _Z E M F R I T O G J P
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4P (z:=q) AE N L H K A B (ugS q bad) (ujN q gFee pos) D E M F _Y T G S J AP
  ·exact k4Q (z:=q) AE N L H K Q A B (ugS q bad) (ujO q gFee neg) D E M F R T G S J AP
 ·by_contra! bad
  have ab:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5F (z:=q) W L AG H K A B (uf9 q ab) (ujN q gFee pos) D _Z _X E F (ubz q pos) AJ _Y AK O AV G AA AF AM V AD BB AZ AY
  ·exact k5G (z:=q) W N L H K Q A B (ujO q gFee neg) AI D _Z _X E F R I O G AA AF AM V (JXC q bad) P AD AT
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4C (z:=q) U (JoS q bad) N L H A B (ujN q gFee pos) D _X E M F (ubz q pos) _Y I T G S J AB
  ·exact k4F (z:=q) U (JoS q bad) N L H K Q A B (ujO q gFee neg) D _X E M F R I T G S J AB
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5J (z:=q) AS U N L H A B (ujN q gFee pos) (ugL q bad) D E M F (ubz q pos) _Y I T O G J V P
  ·exact k5K (z:=q) AS U N L H K Q A B (ujO q gFee neg) (ugL q bad) D E M F R I T O G J V P
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4K (z:=q) U N L H A B (ujN q gFee pos) (ugK q a8) D _X E M F (ubz q pos) _Y I T G S J AB
  ·exact k4L (z:=q) U N L H K Q A B (ujO q gFee neg) (ugK q a8) D _X E M F R I T G S J AB
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4T (z:=q) U N L H A B (ujN q gFee pos) (ugJ q bad) D _X E M F (ubz q pos) _Y I T G S J AB
  ·exact k4Y (z:=q) U N L H K Q A B (ujO q gFee neg) (ugJ q bad) D _X E M F R I T G S J AB
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5H (z:=q) AC AG H K A B (ujN q gFee pos) (ugC q a7) D _Z E M F (ubz q pos) AJ _Y AK T G J V AX
  ·exact k5I (z:=q) AN AC AU W N L H K Q A B (ujO q gFee neg) (ugC q a7) AI D _Z E F R I O G J V P BA
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5L (z:=q) U W H K Q A B (ujN q gFee pos) (ugE q bad) D E M F (ubz q pos) R I O G S J V P
  ·exact k5M (z:=q) U W H K Q AH A B (ujO q gFee neg) (ugE q bad) D E M F R AL I O G S J V P
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYV (z:=q) AO AE W N L H K Q A B (ujN q gFee pos) (ugB q bad) D E F R I O G AA S J P
  ·exact YYW (z:=q) AO AE W H K Q AH A B (ujO q gFee neg) (ugB q bad) D E F R AL I O G AA S J P
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5N (z:=q) AC AU AG K A B (yAe q mFee pos) (ujN q gFee pos) (ulD q a9) D _Z _X E F (ubz q pos) AJ _Y AK I O AV G AA AF V P AD AQ AR BC AW
  ·exact k5O (z:=q) W N L H K A B (yAf q mFee neg) (ujO q gFee neg) (ulD q a9) AI D _Z _X E F _Y I O G AA AF AM V P AD AQ AR AT
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5D (z:=q) U W H K Q A B (ujN q gFee pos) (ugj q ai) D E M F (ubz q pos) R I O G S J V P
  ·exact k5E (z:=q) U W H K Q AH A B (ujO q gFee neg) (ugj q ai) D E M F R AL I O G S J V P
theorem k_T {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a9:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have BS:=JrN q gate.crossFour68
 have AU:=Jg3 q gate.short41b
 have H:=Jsq q fine512
 have F:=udf q b.p15
 have W:=ue8 q r.r3
 have N:=udr q b.p10
 have AR:=ud8 q r.r0
 have AD:=uen q r.r4
 have AE:=ueo q b.p11
 have O:=ueR q b.p17
 have Q:=ueE q r.r6
 have A:=um3 q cut
 have E:=un3 q mn
 have G:=udW q r.dn
 have AP:=ujr q ab
 have AH:=uf5 q r.tn
 have BU:=ugu q r.ht
 have S:=udy q r.un
 have AX:=ujs q r.ixn
 have _Z:=ufd q r.ha
 have AJ:=ueb q band.cap
 have AA:=ufe q r.sn
 have B:=udX q b.p9
 have R:=udY q b.p16
 have T:=ud3 q b.p8
 have AQ:=ug5 q rfl
 have I:=udh q b.n0
 have K:=ueh q b.n1
 have D:=udt q b.n3
 have J:=ktY q prices
 have M:=ktZ q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kir (z:=q) BS AU H F W AD A E (ujN q gFee pos) (ugD q bad) BU S _Z AJ AA B (ubz q pos) I K D M
  ·exact kis (z:=q) BS AU H F W AR AD Q A E (ujO q gFee neg) (ugD q bad) BU S _Z AJ AA B R I K D M
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kip (z:=q) AU F N AE O A E (ugb q bad) (ujN q gFee pos) G AH S AJ B T K D J M
  ·exact kiq (z:=q) AU F N AE O Q A E (ugb q bad) (ujO q gFee neg) G AP AH AX AJ B R AQ K D J M
 ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
  cases mode with
  | e =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,am,ai,al⟩:=js
   norm_num at cashmin
   have boundJB:JB+2048<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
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
   have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have H:=Jsq q fine512
   have F:=udf q b.p15
   have N:=udr q b.p10
   have AB:=ug9 q b.p12
   have AE:=ueo q b.p11
   have O:=ueR q b.p17
   have Q:=ueE q r.r6
   have A:=um3 q cut
   have E:=un3 q mn
   have AG:=u3s q boostT
   have AV:=uej q band.cc
   have G:=udW q r.dn
   have AP:=ujr q ab
   have AH:=uf5 q r.tn
   have S:=udy q r.un
   have AX:=ujs q r.ixn
   have B:=udX q b.p9
   have R:=udY q b.p16
   have AL:=uiN q b.p16
   have T:=ud3 q b.p8
   have AM:=ujf q b.p13
   have L:=ueI q band.xx
   have AQ:=ug5 q rfl
   have I:=udh q b.n0
   have K:=ueh q b.n1
   have D:=udt q b.n3
   have AZ:=JrL q gate.extra400
   have J:=ktY q prices
   have M:=ktZ q prices
   have P:=ku1 q prices
   have U:=ku3 q duo
   have V:=ku4 q duo
   have _X:=ku0 q prices
   have _Y:=ku5 q duo
   have BA:=kug q duo
   have AN:=ku6 q duo
   have BM:=yAh q boundJB
   have BN:=kuq q jetPay
   have BO:=kur q jetPay
   have BP:=kus q jetPay
   have BQ:=kut q jetPay
   have AC:=JXE q band
   have BD:=JrF q geo.tr.1
   have BF:=JXv q geo.tr.2
   have BG:=yzS q band
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kia (z:=q) H F N AB AE O A E (yAe q mFee pos) (ujN q gFee pos) G AP AH S B (ubz q pos) AL T AM L AQ I K D AZ J M P U V _X _Y BA AC BD BF (Joo q ⟨ht,bad⟩)
   ·exact kj0 (z:=q) H F N AE O Q A E (yAf q mFee neg) (ujO q gFee neg) AG AV G AP AH S AX B R L AQ I K D AZ J M P U V _X _Y AN BM BN BO BP BQ BG (JXV q ⟨ht,bad⟩)
  | d =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,am,ai,al⟩:=js
   norm_num at cashmin
   have boundJB:JB+1024<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+1*cashmin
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
   have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have H:=Jsq q fine512
   have F:=udf q b.p15
   have N:=udr q b.p10
   have AB:=ug9 q b.p12
   have AE:=ueo q b.p11
   have O:=ueR q b.p17
   have Q:=ueE q r.r6
   have A:=um3 q cut
   have E:=un3 q mn
   have AG:=u3s q boostT
   have AV:=uej q band.cc
   have G:=udW q r.dn
   have AP:=ujr q ab
   have AH:=uf5 q r.tn
   have S:=udy q r.un
   have AX:=ujs q r.ixn
   have B:=udX q b.p9
   have R:=udY q b.p16
   have AL:=uiN q b.p16
   have T:=ud3 q b.p8
   have AM:=ujf q b.p13
   have L:=ueI q band.xx
   have AY:=ueC q b.p14
   have AQ:=ug5 q rfl
   have I:=udh q b.n0
   have K:=ueh q b.n1
   have D:=udt q b.n3
   have AZ:=JrL q gate.extra400
   have J:=ktY q prices
   have M:=ktZ q prices
   have P:=ku1 q prices
   have U:=ku3 q duo
   have V:=ku4 q duo
   have _X:=ku0 q prices
   have _Y:=ku5 q duo
   have BA:=kug q duo
   have AN:=ku6 q duo
   have BI:=kun q jetPay
   have BJ:=yAg q boundJB
   have CA:=kuP q jetPay
   have BK:=kuo q jetPay
   have BL:=kup q jetPay
   have AC:=JXE q band
   have BD:=JrF q geo.tr.1
   have BF:=JXv q geo.tr.2
   have BW:=yGU q band
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kia (z:=q) H F N AB AE O A E (yAe q mFee pos) (ujN q gFee pos) G AP AH S B (ubz q pos) AL T AM L AQ I K D AZ J M P U V _X _Y BA AC BD BF (Joo q ⟨ht,bad⟩)
   ·exact kiY (z:=q) H F N AE O Q A E (yAf q mFee neg) (ujO q gFee neg) AG AV G AP AH S AX B R L AY AQ I K D AZ J M P U V _X _Y BA AN BI BJ CA BK BL BW (JXV q ⟨ht,bad⟩)
  | z =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,am,ai,al⟩:=js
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
   have ab:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have H:=Jsq q fine512
   have F:=udf q b.p15
   have N:=udr q b.p10
   have AB:=ug9 q b.p12
   have AE:=ueo q b.p11
   have O:=ueR q b.p17
   have Q:=ueE q r.r6
   have BY:=uk5 q r.r7
   have A:=um3 q cut
   have E:=un3 q mn
   have AG:=u3s q boostT
   have G:=udW q r.dn
   have AP:=ujr q ab
   have AH:=uf5 q r.tn
   have S:=udy q r.un
   have AX:=ujs q r.ixn
   have AJ:=ueb q band.cap
   have B:=udX q b.p9
   have R:=udY q b.p16
   have AL:=uiN q b.p16
   have T:=ud3 q b.p8
   have AM:=ujf q b.p13
   have L:=ueI q band.xx
   have AY:=ueC q b.p14
   have AQ:=ug5 q rfl
   have I:=udh q b.n0
   have K:=ueh q b.n1
   have D:=udt q b.n3
   have AZ:=JrL q gate.extra400
   have J:=ktY q prices
   have M:=ktZ q prices
   have P:=ku1 q prices
   have U:=ku3 q duo
   have V:=ku4 q duo
   have _X:=ku0 q prices
   have _Y:=ku5 q duo
   have BA:=kug q duo
   have BR:=kuu q jetPay
   have AC:=JXE q band
   have BV:=JR2 q geo.tr.1
   have BD:=JrF q geo.tr.1
   have BF:=JXv q geo.tr.2
   intro hd ht hu hi
   by_contra a7
   obtain ⟨h1,h2⟩:=not_or.mp a7
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kia (z:=q) H F N AB AE O A E (yAe q mFee pos) (ujN q gFee pos) G AP AH S B (ubz q pos) AL T AM L AQ I K D AZ J M P U V _X _Y BA AC BD BF (Joo q ⟨ht,bad⟩)
   ·exact kc1 (z:=q) H F N AB AE O Q BY A E (yAf q mFee neg) (ujO q gFee neg) AG G AP AH S AX AJ B R L AY AQ I K D J P _X _Y BR BV (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,am,ai,al⟩:=js
    norm_num at cashmin
    have boundJB:JB+2048<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl+2*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine512:=band.fine512 (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AF:=Jli q failB
    have H:=Jsq q fine512
    have BC:=urv q r.r2
    have F:=udf q b.p15
    have W:=ue8 q r.r3
    have N:=udr q b.p10
    have BE:=uz4 q r.r5
    have AB:=ug9 q b.p12
    have AR:=ud8 q r.r0
    have AD:=uen q r.r4
    have O:=ueR q b.p17
    have Q:=ueE q r.r6
    have A:=um3 q cut
    have E:=un3 q mn
    have AO:=uft q a9
    have AG:=u3s q boostT
    have AV:=uej q band.cc
    have G:=udW q r.dn
    have AS:=uiY q bound
    have AW:=uid q gm
    have AI:=uiE q gn
    have _Z:=ufd q r.ha
    have AT:=ug3 q jn
    have BH:=umJ q ln
    have AK:=uge q lm
    have AA:=ufe q r.sn
    have B:=udX q b.p9
    have R:=udY q b.p16
    have AL:=uiN q b.p16
    have T:=ud3 q b.p8
    have AM:=ujf q b.p13
    have L:=ueI q band.xx
    have I:=udh q b.n0
    have K:=ueh q b.n1
    have D:=udt q b.n3
    have J:=ktY q prices
    have M:=ktZ q prices
    have P:=ku1 q prices
    have U:=ku3 q duo
    have V:=ku4 q duo
    have _X:=ku0 q prices
    have _Y:=ku5 q duo
    have AN:=ku6 q duo
    have BM:=yAh q boundJB
    have BN:=kuq q jetPay
    have BO:=kur q jetPay
    have BP:=kus q jetPay
    have BQ:=kut q jetPay
    have BB:=JQD q geo.tr.1
    have AC:=JXE q band
    have BG:=yzS q band
    by_contra! bad
    obtain ⟨a7,ap,ao,aq,a8,av,aj,ak⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kii (z:=q) (Jsz q a8) AF H BC W BE AB O A E (yAe q mFee pos) (ujN q gFee pos) AO G AS AW AI _Z AT AK AA B (ubz q pos) AL T AM L I K D J M P U V _X _Y AN AC BB
    ·exact kj1 (z:=q) (Jsz q a8) (Jss q aj) AF H F W N AR AD Q A E (yAf q mFee neg) (ujO q gFee neg) AO AG AV G AS AW AI _Z AT BH AK AA B R T L I K D J M U V AN BM BN BO BP BQ BG
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,am,ai,al⟩:=js
    norm_num at cashmin
    have boundJB:JB+1024<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl+1*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine512:=band.fine512 (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AF:=Jli q failB
    have H:=Jsq q fine512
    have BC:=urv q r.r2
    have F:=udf q b.p15
    have W:=ue8 q r.r3
    have N:=udr q b.p10
    have BE:=uz4 q r.r5
    have AB:=ug9 q b.p12
    have AR:=ud8 q r.r0
    have AD:=uen q r.r4
    have O:=ueR q b.p17
    have Q:=ueE q r.r6
    have A:=um3 q cut
    have E:=un3 q mn
    have AO:=uft q a9
    have AG:=u3s q boostT
    have AV:=uej q band.cc
    have G:=udW q r.dn
    have AS:=uiY q bound
    have AW:=uid q gm
    have AI:=uiE q gn
    have _Z:=ufd q r.ha
    have AT:=ug3 q jn
    have BH:=umJ q ln
    have AK:=uge q lm
    have AA:=ufe q r.sn
    have B:=udX q b.p9
    have R:=udY q b.p16
    have AL:=uiN q b.p16
    have T:=ud3 q b.p8
    have AM:=ujf q b.p13
    have L:=ueI q band.xx
    have AY:=ueC q b.p14
    have I:=udh q b.n0
    have K:=ueh q b.n1
    have D:=udt q b.n3
    have J:=ktY q prices
    have M:=ktZ q prices
    have P:=ku1 q prices
    have U:=ku3 q duo
    have V:=ku4 q duo
    have _X:=ku0 q prices
    have _Y:=ku5 q duo
    have AN:=ku6 q duo
    have BI:=kun q jetPay
    have BJ:=yAg q boundJB
    have BK:=kuo q jetPay
    have BL:=kup q jetPay
    have BB:=JQD q geo.tr.1
    have AC:=JXE q band
    have BX:=yzR q band
    by_contra! bad
    obtain ⟨a7,ap,ao,aq,a8,av,aj,ak⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kii (z:=q) (Jsz q a8) AF H BC W BE AB O A E (yAe q mFee pos) (ujN q gFee pos) AO G AS AW AI _Z AT AK AA B (ubz q pos) AL T AM L I K D J M P U V _X _Y AN AC BB
    ·exact kiZ (z:=q) (Jsz q a8) (Jss q aj) AF F W N AR AD Q A E (yAf q mFee neg) (ujO q gFee neg) AO AG AV G AS AW AI _Z AT BH AK AA B R T L AY I K D J M U V AN BI BJ BK BL BX
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,am,ai,al⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine512:=band.fine512 (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AF:=Jli q failB
    have H:=Jsq q fine512
    have BC:=urv q r.r2
    have F:=udf q b.p15
    have W:=ue8 q r.r3
    have BE:=uz4 q r.r5
    have AB:=ug9 q b.p12
    have AR:=ud8 q r.r0
    have AD:=uen q r.r4
    have O:=ueR q b.p17
    have Q:=ueE q r.r6
    have A:=um3 q cut
    have E:=un3 q mn
    have AO:=uft q a9
    have AG:=u3s q boostT
    have G:=udW q r.dn
    have AS:=uiY q bound
    have AW:=uid q gm
    have AI:=uiE q gn
    have _Z:=ufd q r.ha
    have AT:=ug3 q jn
    have AJ:=ueb q band.cap
    have AK:=uge q lm
    have AA:=ufe q r.sn
    have B:=udX q b.p9
    have R:=udY q b.p16
    have AL:=uiN q b.p16
    have T:=ud3 q b.p8
    have AM:=ujf q b.p13
    have L:=ueI q band.xx
    have AY:=ueC q b.p14
    have I:=udh q b.n0
    have K:=ueh q b.n1
    have D:=udt q b.n3
    have J:=ktY q prices
    have M:=ktZ q prices
    have P:=ku1 q prices
    have U:=ku3 q duo
    have V:=ku4 q duo
    have _X:=ku0 q prices
    have _Y:=ku5 q duo
    have AN:=ku6 q duo
    have BR:=kuu q jetPay
    have BB:=JQD q geo.tr.1
    have AC:=JXE q band
    by_contra! bad
    obtain ⟨a7,ap,ao,aq,a8,av,aj,ak⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kii (z:=q) (Jsz q a8) AF H BC W BE AB O A E (yAe q mFee pos) (ujN q gFee pos) AO G AS AW AI _Z AT AK AA B (ubz q pos) AL T AM L I K D J M P U V _X _Y AN AC BB
    ·exact kc2 (z:=q) (Jsz q a8) (Jss q aj) (Jsw q ak) AF H F W AR AD Q A (yAf q mFee neg) (ujO q gFee neg) AG AS AI _Z AT AJ AK AA B R L AY D BR
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have AF:=Jli q failB
   have AU:=Jg3 q gate.short41b
   have H:=Jsq q fine512
   have F:=udf q b.p15
   have W:=ue8 q r.r3
   have N:=udr q b.p10
   have AR:=ud8 q r.r0
   have AD:=uen q r.r4
   have Q:=ueE q r.r6
   have A:=um3 q cut
   have E:=un3 q mn
   have BZ:=yIV q le
   have AO:=uft q a9
   have G:=udW q r.dn
   have BT:=ulq q jt
   have S:=udy q r.un
   have AI:=uiE q gn
   have _Z:=ufd q r.ha
   have AJ:=ueb q band.cap
   have AK:=uge q lm
   have AA:=ufe q r.sn
   have B:=udX q b.p9
   have R:=udY q b.p16
   have L:=ueI q band.xx
   have I:=udh q b.n0
   have D:=udt q b.n3
   have J:=ktY q prices
   have P:=ku1 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kiW (z:=q) AF AU H F W N AD A E (ujN q gFee pos) BZ (ugM q bad) AO G BT S AI AJ AK B L I D J P
   ·exact kiX (z:=q) AF AU H F W AR AD Q A E (ujO q gFee neg) (ugM q bad) AO G BT S AI _Z AJ AK AA B R L I D J P
theorem k_U {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have AG:=JQP q gate.crossPlus73
 have AM:=JrN q gate.crossFour68
 have AP:=JrI q gate.crossFour73
 have U:=JsA q gate.crossEven73
 have AB:=JXw q gate.short63
 have AC:=Jg3 q gate.short41b
 have BB:=Jst q gate.wr72
 have T:=Jsq q fine512
 have N:=udf q b.p15
 have L:=udr q b.p10
 have AQ:=ug9 q b.p12
 have G:=ueo q b.p11
 have K:=ueR q b.p17
 have Q:=uiy q b.r0
 have AI:=uiz q b.r3
 have A:=um3 q cut
 have B:=un3 q mn
 have AR:=ury q ri
 have AS:=uej q band.cc
 have D:=udW q (le_refl 0)
 have _Z:=uf5 q (le_refl 0)
 have V:=ui6 q ht
 have E:=udy q (le_refl 0)
 have M:=ueb q band.cap
 have H:=udX q b.p9
 have R:=udY q b.p16
 have AJ:=uiN q b.p16
 have _X:=ud3 q b.p8
 have AT:=ujf q b.p13
 have AK:=uhS q b.p13
 have I:=ueI q band.xx
 have W:=ueC q b.p14
 have O:=ug5 q rfl
 have AU:=uqA q b.hz
 have F:=udh q b.n0
 have AD:=ueh q b.n1
 have S:=udt q b.n3
 have AL:=Jos q gate.extra359
 have AE:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have J:=ktY q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=ktZ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=ku0 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=kui q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AN:=kmK q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=knB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AO:=knC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AV:=JQD q geo.tr.1
 have AW:=wlB q geo.tr.1
 have AX:=JrF q geo.tr.1
 have AY:=Jsv q geo.tr.2
 have AZ:=yzq q band
 have BA:=yAc q band
 have AH:=yzr q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5P (z:=q) AG AB N L G A B (ujN q gFee pos) (ugA q bad) D _Z E M H (ubz q pos) _X I W O F J P
  ·exact k5Q (z:=q) AG AB N L G K Q A B (ujO q gFee neg) (ugA q bad) D _Z E M H R I W O F J P
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4P (z:=q) AC N L G K A B (ugS q bad) (ujN q gFee pos) D E M H _X W F S J AN
  ·exact k4Q (z:=q) AC N L G K Q A B (ugS q bad) (ujO q gFee neg) D E M H R W F S J AN
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5T (z:=q) T N L AQ G K A B (uf9 q a9) (ujN q gFee pos) D _Z V E H (ubz q pos) AJ _X AT I O AU F AD AL AE J _Y AF P AH AV
  ·exact k5U (z:=q) T N L G K Q A B (uf9 q a9) (ujO q gFee neg) AS D _Z V E H R I F AD AE _Y AF BA
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4C (z:=q) U (JoS q bad) N L G A B (ujN q gFee pos) D V E M H (ubz q pos) _X I W F S J AA
  ·exact k4F (z:=q) U (JoS q bad) N L G K Q A B (ujO q gFee neg) D V E M H R I W F S J AA
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5X (z:=q) AP U T N L G A B (ujN q gFee pos) (ugL q bad) D E M H (ubz q pos) _X I O F J _Y P
  ·exact k5Y (z:=q) AP U T N L G K Q A B (ujO q gFee neg) (ugL q bad) D E M H R I O F J _Y P
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4K (z:=q) U N L G A B (ujN q gFee pos) (ugK q a8) D V E M H (ubz q pos) _X I W F S J AA
  ·exact k4L (z:=q) U N L G K Q A B (ujO q gFee neg) (ugK q a8) D V E M H R I W F S J AA
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k4T (z:=q) U N L G A B (ujN q gFee pos) (ugJ q bad) D V E M H (ubz q pos) _X I W F S J AA
  ·exact k4Y (z:=q) U N L G K Q A B (ujO q gFee neg) (ugJ q bad) D V E M H R I W F S J AA
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5V (z:=q) AG AB AQ G K A B (ujN q gFee pos) (ugC q a7) D _Z E M H (ubz q pos) AJ _X AT I W O F J P AW
  ·exact k5W (z:=q) AG AB BB T N L G K Q A B (ujO q gFee neg) (ugC q a7) AS D _Z E H R I O F J _Y P AZ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5Z (z:=q) U T G K Q A B (ujN q gFee pos) (ugE q bad) AR D E M H (ubz q pos) R I O F S J P
  ·exact k60 (z:=q) U T G K Q AI A B (ujO q gFee neg) (ugE q bad) AR D E M H R AK I O F S J P
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYX (z:=q) AM AC T G K Q A B (ujN q gFee pos) (ugB q bad) D V E H (ubz q pos) R I O F S J P
  ·exact YYY (z:=q) AM AC T G K Q AI A B (ujO q gFee neg) (ugB q bad) D V E R AK I O AU F S J P
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k61 (z:=q) T L K A B (ujN q gFee pos) (ulD q ab) D _Z V E H (ubz q pos) AJ I O F AD AL AE _Y AF AO AH AX AY
  ·exact k62 (z:=q) T N L G K A B (ujO q gFee neg) (ulD q ab) D _Z V E H _X I O F AD AL AE _Y AF P AO AH
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k5R (z:=q) U T G K Q A B (ujN q gFee pos) (ugj q ai) D E M H (ubz q pos) R I O F S J _Y P
  ·exact k5S (z:=q) U T G K Q AI A B (ujO q gFee neg) (ugj q ai) D E M H R AK I O F S J _Y P
theorem k_V {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AO:=JrN q gate.crossFour68
 have I:=Jg3 q gate.short41b
 have N:=Jsq q fine512
 have E:=udf q b.p15
 have K:=ue8 q r.r3
 have L:=udr q b.p10
 have _Y:=ud8 q r.r0
 have S:=uen q r.r4
 have AC:=ueo q b.p11
 have T:=ueR q b.p17
 have M:=ueE q r.r6
 have A:=um3 q cut
 have B:=un3 q mn
 have F:=udW q r.dn
 have AI:=ujr q a8
 have AF:=uf5 q r.tn
 have AS:=ugu q r.ht
 have J:=udy q r.un
 have AM:=ujs q r.ixn
 have _Z:=ufd q r.ha
 have G:=ueb q band.cap
 have AA:=ufe q r.sn
 have D:=udX q b.p9
 have O:=udY q b.p16
 have U:=ud3 q b.p8
 have AJ:=ug5 q rfl
 have Q:=udh q b.n0
 have V:=ueh q b.n1
 have W:=udt q b.n3
 have H:=ktY q prices
 have _X:=ktZ q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kir (z:=q) AO I N E K S A B (ujN q gFee pos) (ugD q bad) AS J _Z G AA D (ubz q pos) Q V W _X
  ·exact kis (z:=q) AO I N E K _Y S M A B (ujO q gFee neg) (ugD q bad) AS J _Z G AA D O Q V W _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kip (z:=q) I E L AC T A B (ugb q bad) (ujN q gFee pos) F AF J G D U V W H _X
  ·exact kiq (z:=q) I E L AC T M A B (ugb q bad) (ujO q gFee neg) F AI AF AM G D O AJ V W H _X
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine512:=band.fine512 (by decide)
  have gFee:=rebate.1.1
  norm_num at gFee
  have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have I:=Jg3 q gate.short41b
  have N:=Jsq q fine512
  have E:=udf q b.p15
  have L:=udr q b.p10
  have BC:=ug9 q b.p12
  have AC:=ueo q b.p11
  have T:=ueR q b.p17
  have M:=ueE q r.r6
  have BE:=uk5 q r.r7
  have A:=um3 q cut
  have B:=un3 q mn
  have BG:=uej q band.cc
  have F:=udW q r.dn
  have AI:=ujr q a8
  have AF:=uf5 q r.tn
  have J:=udy q r.un
  have AM:=ujs q r.ixn
  have G:=ueb q band.cap
  have D:=udX q b.p9
  have O:=udY q b.p16
  have AN:=uiN q b.p16
  have U:=ud3 q b.p8
  have P:=ueI q band.xx
  have AJ:=ug5 q rfl
  have V:=ueh q b.n1
  have H:=ktY q prices
  have _X:=ktZ q prices
  have AX:=ku0 q prices
  have R:=kuh q duo
  have AK:=kui q duo
  have AH:=kuv q duo
  have AY:=kuQ q duo
  have AZ:=JQD q geo.tr.1
  have AB:=JXE q band
  have BA:=JR2 q geo.tr.1
  have AL:=JrF q geo.tr.1
  have BD:=JXv q geo.tr.2
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kc5 (z:=q) I N E L AC T A B (ujN q gFee pos) F AI AF J G D (ubz q pos) AN U P AJ V H _X AX R AK AH AY AB AZ (Joo q ⟨ht,bad⟩) AL BD
  ·exact kc6 (z:=q) I N E L BC AC T M BE A B (ujO q gFee neg) BG F AI AF J AM D O P AJ V H _X AX R AK AH AY AB BA (Joo q ⟨ht,bad⟩)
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
   have AD:=Jli q failB
   have N:=Jsq q fine512
   have E:=udf q b.p15
   have K:=ue8 q r.r3
   have L:=udr q b.p10
   have _Y:=ud8 q r.r0
   have S:=uen q r.r4
   have T:=ueR q b.p17
   have M:=ueE q r.r6
   have A:=um3 q cut
   have B:=un3 q mn
   have AE:=uft q a7
   have F:=udW q r.dn
   have AP:=uiY q bound
   have AQ:=uid q gm
   have _Z:=ufd q r.ha
   have AU:=ug3 q jn
   have G:=ueb q band.cap
   have AG:=uge q lm
   have AA:=ufe q r.sn
   have D:=udX q b.p9
   have O:=udY q b.p16
   have AN:=uiN q b.p16
   have U:=ud3 q b.p8
   have P:=ueI q band.xx
   have Q:=udh q b.n0
   have W:=udt q b.n3
   have H:=ktY q prices
   have R:=kuh q duo
   have AH:=kuv q duo
   have AB:=JXE q band
   have AL:=JrF q geo.tr.1
   have BB:=Jsv q geo.tr.2
   by_contra! bad
   obtain ⟨a9,bad1,bad2,bad3,ab,bad5,ai,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kc7 (z:=q) (Jsz q ab) AD N K L T A B (ujN q gFee pos) AE F AP AQ _Z AU G AG AA D (ubz q pos) AN P Q W H R AH AB AL BB
   ·exact kc8 (z:=q) (Jsz q ab) (Jss q ai) AD N E K L _Y S M A B (ujO q gFee neg) AE F AP AQ AU AG D O U P Q W H R AH AB
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have AD:=Jli q failB
   have I:=Jg3 q gate.short41b
   have BF:=Jst q gate.wr72
   have AW:=JsC q fit.area
   have E:=udf q b.p15
   have K:=ue8 q r.r3
   have _Y:=ud8 q r.r0
   have S:=uen q r.r4
   have M:=ueE q r.r6
   have A:=um3 q cut
   have B:=un3 q mn
   have AE:=uft q a7
   have F:=udW q r.dn
   have AR:=ulq q jt
   have J:=udy q r.un
   have AT:=uiE q gn
   have _Z:=ufd q r.ha
   have G:=ueb q band.cap
   have AG:=uge q lm
   have AA:=ufe q r.sn
   have D:=udX q b.p9
   have O:=udY q b.p16
   have U:=ud3 q b.p8
   have P:=ueI q band.xx
   have AV:=ueC q b.p14
   have Q:=udh q b.n0
   have H:=ktY q prices
   have R:=kuh q duo
   have AK:=kui q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kc3 (z:=q) AD BF AW E K _Y S A B (ujN q gFee pos) (ugM q bad) AE F AR J AT G AG D U P AV Q H R AK
   ·exact kc4 (z:=q) AD I AW E K _Y S M A B (ujO q gFee neg) (ugM q bad) AE F AR J AT _Z G AG AA D O P AV Q H R
theorem k_W {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have mFee:=rebate.1.2
 norm_num at mFee
 have AZ:=JXH q gate.cross15
 have BA:=JQP q gate.crossPlus73
 have AN:=JrI q gate.crossFour73
 have _Y:=JsB q gate.cross3
 have AE:=JsA q gate.crossEven73
 have AT:=JXw q gate.short63
 have AF:=Jg3 q gate.short41b
 have AA:=Jst q gate.wr72
 have H:=JsE q triple
 have M:=udf q b.p15
 have N:=udr q b.p10
 have AJ:=ug9 q b.p12
 have A:=ueo q b.p11
 have BE:=uwd q b.r2
 have I:=ueR q b.p17
 have S:=uiy q b.r0
 have AK:=uoP q b.r1
 have AS:=uiz q b.r3
 have B:=ume q cut
 have J:=uph q mn
 have O:=usm q cutX
 have D:=yAo q mFee
 have AL:=uej q band.cc
 have E:=udW q (le_refl 0)
 have W:=uf5 q (le_refl 0)
 have R:=ui6 q ht
 have F:=udy q (le_refl 0)
 have _X:=ueb q band.cap
 have G:=udX q b.p9
 have T:=udY q b.p16
 have AU:=uiN q b.p16
 have U:=ud3 q b.p8
 have AV:=ujf q b.p13
 have AW:=uhS q b.p13
 have AX:=ueI q band.xx
 have BF:=ueC q b.p14
 have Q:=ug5 q rfl
 have K:=udh q b.n0
 have AG:=ueh q b.n1
 have AB:=udt q b.n3
 have AC:=Jos q gate.extra359
 have AY:=JrL q gate.extra400
 have AH:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have L:=uyt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AD:=kua q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have _Z:=kx6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have P:=knD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have V:=knE q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo)
 have AM:=knF q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo) rfl
 have AI:=JQD q geo.tr.1
 have AO:=JQQ q band
 have BB:=JrF q geo.tr.1
 have BC:=Jsv q geo.tr.2
 have BD:=JsF q geo.tr.2
 have AP:=JZY q band
 have AQ:=v74 q band
 have AR:=vt0 q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k63 (z:=q) BA AA H M N A I B J D (ui2 q gFee pos) (ugA q bad) E W F _X G U Q K L P
  ·exact k64 (z:=q) BA AA H M N A I S B J D (ui3 q gFee neg) (ugA q bad) E W F _X G T Q K L P
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6d (z:=q) AZ AF H M N A I B J D (ui2 q gFee pos) (ugS q bad) E R F _X G U Q AB L P
  ·exact k6e (z:=q) AZ AF H M N A I B J D (ui3 q gFee neg) (ugS q bad) E R F _X G U Q AB L P
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6b (z:=q) AT AA H M N AJ A BE I S AK B J O D (ui2 q gFee pos) (uf9 q a9) E R F G (ubz q pos) T AU U Q K AG AC L P V AQ AR AI BD
  ·exact k6c (z:=q) AT AA H M N AJ A I S AK B O D (ui3 q gFee neg) (uf9 q a9) AL E R F G T U AV AX BF Q K AG AC L P V AQ AR AI
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k67 (z:=q) _Y (JoS q bad) H M N A I B J O D (ui2 q gFee pos) E R F G U Q K AB L _Z P
  ·exact k68 (z:=q) _Y (JoS q bad) H M N A I S B J O D (ui3 q gFee neg) E R F G T Q K AB L _Z P
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6h (z:=q) AN AE H M N A I B J O D (ui2 q gFee pos) (ugL q bad) E W F _X G U K L V
  ·exact k6i (z:=q) AN AE H M N A I B J O D (ui3 q gFee neg) (ugL q bad) E W F _X G U K L V
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k69 (z:=q) _Y H M N A I B J O D (ui2 q gFee pos) (ugK q a8) E R F _X G U Q K L _Z P
  ·exact k6a (z:=q) _Y H M N A I S B J O D (ui3 q gFee neg) (ugK q a8) E R F _X G T Q K L _Z P
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6n (z:=q) _Y H M N A I B J O D (ui2 q gFee pos) (ugJ q bad) E R F G U Q K AB L _Z P
  ·exact k6o (z:=q) _Y H M N A I S B J O D (ui3 q gFee neg) (ugJ q bad) E R F G T Q K AB L _Z P
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6f (z:=q) AA H M N A B J D (ui2 q gFee pos) (ugC q a7) E R F G (ubz q pos) U Q K AC AH L P
  ·exact k6g (z:=q) AA H M N A I B D (ui3 q gFee neg) (ugC q a7) AL E R F G U Q K AC AH L P
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6j (z:=q) H A I S B J O D (ui2 q gFee pos) (ugE q bad) E W F G (ubz q pos) T K AY L AD _Z V
  ·exact k6k (z:=q) H A I S AS B J O D (ui3 q gFee neg) (ugE q bad) E W F G T AW Q K AY L AD P V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YYZ (z:=q) AF H M N A I S B J O D (ui2 q gFee pos) (ugB q bad) E W F G T K AG AD V
  ·exact YZ0 (z:=q) AF H M N A I S B J O D (ui3 q gFee neg) (ugB q bad) E W F G T K AG AD V
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6l (z:=q) H M N A I S B J O D (ui2 q gFee pos) (ulD q ab) E R F _X G (ubz q pos) T AU Q K AC AH L P V AM AP AO BB BC
  ·exact k6m (z:=q) H M N AJ A I AK B J O D (ui3 q gFee neg) (ulD q ab) AL E R F G U AV AX Q K AC AH L P V AM AP AO AI
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k65 (z:=q) _Y AE H A I S B J O D (ui2 q gFee pos) (ugj q ai) E W F G (ubz q pos) T K L AD V
  ·exact k66 (z:=q) _Y AE H A I S AS B J O D (ui3 q gFee neg) (ugj q ai) E W F G T AW K L AD V
theorem k_X {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AG:=JrI q gate.crossFour73
 have AM:=Jg3 q gate.short41b
 have F:=JsE q triple
 have A:=udf q b.p15
 have AA:=ue8 q r.r3
 have I:=udr q b.p10
 have M:=ud8 q r.r0
 have AB:=uen q r.r4
 have U:=ueo q b.p11
 have V:=ueR q b.p17
 have N:=ueE q r.r6
 have B:=ume q cut
 have O:=uph q mn
 have _Z:=usm q cutX
 have G:=yAo q mFee
 have H:=udW q r.dn
 have AH:=ujr q a7
 have P:=uf5 q r.tn
 have AC:=ugu q r.ht
 have Q:=udy q r.un
 have AV:=ujs q r.ixn
 have AQ:=ufd q r.ha
 have L:=ueb q band.cap
 have AS:=ufe q r.sn
 have D:=udX q b.p9
 have R:=udY q b.p16
 have J:=ud3 q b.p8
 have AI:=ug5 q rfl
 have _X:=udh q b.n0
 have _Y:=ueh q b.n1
 have E:=udt q b.n3
 have K:=uyt q prices
 have T:=kua q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kcc (z:=q) AG F A AA M AB N B O _Z G (ui2 q gFee pos) (ugD q bad) AC Q AQ L AS D R _X _Y E K T
  ·exact kcd (z:=q) AG F A AA M AB N B O _Z G (ui3 q gFee neg) (ugD q bad) AC Q AQ L AS D R _X _Y E K T
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kc9 (z:=q) AM F A I U V B O (ui2 q gFee pos) (ugb q bad) H AH P L D J AI _Y E K
  ·exact k9D (z:=q) AM F A I U V N B O (ui3 q gFee neg) (ugb q bad) H AH P AV L D R AI _Y E K
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have cutX:=(band.cut64x73 rfl).2
  have triple:=band.triple64x73 rfl
  have gFee:=rebate.1.1
  norm_num at gFee
  have mFee:=rebate.1.2
  norm_num at mFee
  have a7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have AG:=JrI q gate.crossFour73
  have F:=JsE q triple
  have A:=udf q b.p15
  have I:=udr q b.p10
  have U:=ueo q b.p11
  have V:=ueR q b.p17
  have B:=ume q cut
  have _Z:=usm q cutX
  have G:=yAo q mFee
  have W:=uej q band.cc
  have H:=udW q r.dn
  have AH:=ujr q a7
  have P:=uf5 q r.tn
  have Q:=udy q r.un
  have L:=ueb q band.cap
  have D:=udX q b.p9
  have J:=ud3 q b.p8
  have AE:=ueI q band.xx
  have AI:=ug5 q rfl
  have _X:=udh q b.n0
  have _Y:=ueh q b.n1
  have E:=udt q b.n3
  have K:=uyt q prices
  have S:=kuj q duo
  have AJ:=kuw q duo
  have T:=kua q duo
  have AF:=kux q duo
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kce (z:=q) F A I U B _Z G (ui2 q gFee pos) W H P Q L D J AE _Y E K S T AF (Joo q ⟨ht,bad⟩)
  ·exact kcf (z:=q) AG F A I U V B G (ui3 q gFee neg) W H AH P Q D J AE AI _X _Y E K S AJ T AF (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AL:=Jli q failB
   have F:=JsE q triple
   have A:=udf q b.p15
   have AA:=ue8 q r.r3
   have I:=udr q b.p10
   have AU:=ug9 q b.p12
   have M:=ud8 q r.r0
   have AB:=uen q r.r4
   have N:=ueE q r.r6
   have B:=ume q cut
   have O:=uph q mn
   have _Z:=usm q cutX
   have G:=yAo q mFee
   have AN:=uft q a8
   have W:=uej q band.cc
   have H:=udW q r.dn
   have AO:=uiY q bound
   have AP:=uid q gm
   have P:=uf5 q r.tn
   have AD:=ug3 q jn
   have AR:=uge q lm
   have D:=udX q b.p9
   have R:=udY q b.p16
   have AW:=uiN q b.p16
   have J:=ud3 q b.p8
   have AX:=ujf q b.p13
   have AE:=ueI q band.xx
   have E:=udt q b.n3
   have S:=kuj q duo
   have T:=kua q duo
   have AF:=kux q duo
   have AT:=JQD q geo.tr.1
   by_contra! bad
   obtain ⟨a9,bad1,bad2,ab,bad4,ai,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kcg (z:=q) (JQM q ai) (JQJ q ab) AL F A AA I AU M AB N B O _Z G (ui2 q gFee pos) AN W H AO AP P AD AR D (ubz q pos) R AW J AX AE E S T AF AT
   ·exact kch (z:=q) (JQM q ai) (JQJ q ab) AL F A AA M AB N B G (ui3 q gFee neg) AN W H AO AP P AD AR D R J AE E S T AF
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have AK:=JrN q gate.crossFour68
   have F:=JsE q triple
   have A:=udf q b.p15
   have I:=udr q b.p10
   have M:=ud8 q r.r0
   have U:=ueo q b.p11
   have V:=ueR q b.p17
   have N:=ueE q r.r6
   have B:=ume q cut
   have O:=uph q mn
   have G:=yAo q mFee
   have W:=uej q band.cc
   have H:=udW q r.dn
   have AC:=ugu q r.ht
   have Q:=udy q r.un
   have AD:=ug3 q jn
   have L:=ueb q band.cap
   have D:=udX q b.p9
   have R:=udY q b.p16
   have J:=ud3 q b.p8
   have _X:=udh q b.n0
   have E:=udt q b.n3
   have K:=uyt q prices
   have S:=kuj q duo
   have AJ:=kuw q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kca (z:=q) AK F A I M U V B O G (ui2 q gFee pos) (ugM q bad) H AC Q AD L D J _X E K S AJ
   ·exact kcb (z:=q) AK F A I M V N B G (ui3 q gFee neg) (ugM q bad) W H AC Q AD L D R J _X E K S AJ
theorem k_Y {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have mFee:=rebate.1.2
 norm_num at mFee
 have AI:=JrI q gate.crossFour73
 have _Z:=JsA q gate.crossEven73
 have AL:=JXw q gate.short63
 have AM:=Jg3 q gate.short41b
 have AE:=Jst q gate.wr72
 have H:=JsE q triple
 have M:=udf q b.p15
 have N:=udr q b.p10
 have AJ:=ug9 q b.p12
 have A:=ueo q b.p11
 have AW:=uwd q b.r2
 have I:=ueR q b.p17
 have P:=uiy q b.r0
 have AF:=uiz q b.r3
 have B:=ume q cut
 have D:=uph q mn
 have K:=usm q cutX
 have AN:=u1h q b.cor
 have E:=udW q (le_refl 0)
 have O:=ui6 q ht
 have F:=udy q (le_refl 0)
 have _Y:=ueb q band.cap
 have G:=udX q b.p9
 have Q:=udY q b.p16
 have AO:=uiN q b.p16
 have U:=ud3 q b.p8
 have BA:=ujf q b.p13
 have AG:=uhS q b.p13
 have AP:=ueC q b.p14
 have T:=ug5 q rfl
 have AQ:=uqA q b.hz
 have L:=udh q b.n0
 have V:=ueh q b.n1
 have R:=udt q b.n3
 have AD:=Jos q gate.extra359
 have AR:=JjU q gate.extra376
 have AA:=JrL q gate.extra400
 have AB:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have J:=uyt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _X:=ku7 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have W:=kx9 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=kx6 q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have S:=knG q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using duo) rfl
 have AH:=knH q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spduo)
 have AS:=JQD q geo.tr.1
 have AT:=JQQ q band
 have AU:=JrF q geo.tr.1
 have AV:=JXv q geo.tr.2
 have AX:=JZY q band
 have AK:=v74 q band
 have AY:=vt0 q band
 have AZ:=yIa q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6p (z:=q) H M N A I B D K (uxe q mFee pos) (ui2 q gFee pos) (ugA q bad) E F _Y G U T L AD AB J _X S
  ·exact k6q (z:=q) H M N A I P B D K (uxf q mFee neg) (ui3 q gFee neg) (ugA q bad) E F _Y G Q T L AD AB J _X S
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6z (z:=q) H M N A I B D K (uxe q mFee pos) (ui2 q gFee pos) (ugS q bad) E O F _Y G U T AQ R AR J S
  ·exact k6A (z:=q) H M N A I P B D K (uxf q mFee neg) (ui3 q gFee neg) (ugS q bad) E O F _Y G Q T AQ R AR J S
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6x (z:=q) AL AE H M N AJ A AW I P B D K (ui2 q gFee pos) (uf9 q a9) E O F G (ubz q pos) Q AO U AP L V J _X W AK AY AU AV
  ·exact k6y (z:=q) AL AE H M N A I P B D K (ui3 q gFee neg) (uf9 q a9) E O F G Q AP L V J _X W AK AZ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6t (z:=q) (JoS q bad) H M N A I B D K (uxe q mFee pos) (ui2 q gFee pos) E O F G U T L R AA J AC S
  ·exact k6u (z:=q) (JoS q bad) H M N A I P B D K (uxf q mFee neg) (ui3 q gFee neg) E O F G Q T L R AA J AC S
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6D (z:=q) AI _Z H M N A I B D (ui2 q gFee pos) (ugL q bad) E F _Y G U L V J _X
  ·exact k6E (z:=q) AI _Z H M N A I P B D (ui3 q gFee neg) (ugL q bad) E F _Y G Q L V J _X
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6v (z:=q) H M N A I B D K (uxe q mFee pos) (ui2 q gFee pos) (ugK q a8) E O F G U T L R AA J AC S
  ·exact k6w (z:=q) H M N A I P B D K (uxf q mFee neg) (ui3 q gFee neg) (ugK q a8) E O F G Q T L R AA J AC S
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6J (z:=q) H M N A I B D K (uxe q mFee pos) (ui2 q gFee pos) (ugJ q bad) E O F G U T L R AA J AC S
  ·exact k6K (z:=q) H M N A I P B D K (uxf q mFee neg) (ui3 q gFee neg) (ugJ q bad) E O F G Q T L R AA J AC S
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6B (z:=q) AE H M N A B D K (uxe q mFee pos) (ui2 q gFee pos) (ugC q a7) E O F G (ubz q pos) U T L AD AB J S
  ·exact k6C (z:=q) AE H M N A I P B D K (uxf q mFee neg) (ui3 q gFee neg) (ugC q a7) E O F G Q T L AD AB J S
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6F (z:=q) _Z H A I P B D K (ui2 q gFee pos) AN (ugE q bad) E F G (ubz q pos) Q L V R J W
  ·exact k6G (z:=q) _Z H A I P AF B D K (ui3 q gFee neg) AN (ugE q bad) E F G Q AG L V R J W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YUa (z:=q) AM H M N A I P B D K (ui2 q gFee pos) (ugB q bad) E O F G Q L R J W
  ·exact YUb (z:=q) AM H A I P AF B D K (ui3 q gFee neg) (ugB q bad) E O F G Q AG L R J W
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6H (z:=q) H AJ A I B D K (uxe q mFee pos) (ui2 q gFee pos) (ulD q ab) E O F _Y G (ubz q pos) AO U BA L V AB _X AH AS
  ·exact k6I (z:=q) H M N A I B D K (uxf q mFee neg) (ui3 q gFee neg) (ulD q ab) E O F G U T L V AD AB J _X W S AH AX AT
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6r (z:=q) _Z H A I P B D K (ui2 q gFee pos) (ugj q ai) E O F G (ubz q pos) Q L V R J W
  ·exact k6s (z:=q) _Z H A I P AF B D K (ui3 q gFee neg) (ugj q ai) E O F G Q AG L V R J W
theorem k_Z {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (aq:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have BL:=JrN q gate.crossFour68
 have BE:=Jg3 q gate.short41b
 have A:=JsE q triple
 have D:=udf q b.p15
 have AB:=ue8 q r.r3
 have Q:=udr q b.p10
 have _X:=ud8 q r.r0
 have AC:=uen q r.r4
 have U:=ueo q b.p11
 have L:=ueR q b.p17
 have M:=ueE q r.r6
 have F:=ume q cut
 have J:=uph q mn
 have G:=udW q r.dn
 have AY:=ugu q r.ht
 have R:=udy q r.un
 have AP:=ujs q r.ixn
 have AK:=ufd q r.ha
 have I:=ueb q band.cap
 have AM:=ufe q r.sn
 have E:=udX q b.p9
 have O:=udY q b.p16
 have P:=ud3 q b.p8
 have H:=udh q b.n0
 have S:=ueh q b.n1
 have K:=udt q b.n3
 have B:=uyt q prices
 have AF:=ku7 q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9E (z:=q) BL BE A D AB _X AC M F J (ui2 q gFee pos) (ugD q bad) AY R AK I AM E O H S K B
  ·exact k9F (z:=q) BL BE A D AB _X AC M F J (ui3 q gFee neg) (ugD q bad) AY R AK I AM E O H S K B
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact kci (z:=q) BE A D Q U L F J (ui2 q gFee pos) (ugb q bad) G R I E P S K B AF
  ·exact kcj (z:=q) BE A D Q U L M F J (ui3 q gFee neg) (ugb q bad) G R AP I E O S K B AF
 ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
  cases mode with
  | e =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ai,am,ap⟩:=js
   norm_num at cashmin
   have a7:=(ai rfl).2
   have cuts:=ai rfl
   have jetE:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
   have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
   have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have A:=JsE q triple
   have D:=udf q b.p15
   have Q:=udr q b.p10
   have AN:=ug9 q b.p12
   have U:=ueo q b.p11
   have L:=ueR q b.p17
   have M:=ueE q r.r6
   have AD:=yIv q cashmin
   have F:=ume q cut
   have J:=uph q mn
   have V:=usm q cutX
   have AX:=yIE q jetE
   have N:=u3s q boostT
   have T:=uej q band.cc
   have G:=udW q r.dn
   have R:=udy q r.un
   have AP:=ujs q r.ixn
   have I:=ueb q band.cap
   have E:=udX q b.p9
   have O:=udY q b.p16
   have AQ:=uiN q b.p16
   have P:=ud3 q b.p8
   have AR:=ujf q b.p13
   have W:=ueI q band.xx
   have H:=udh q b.n0
   have S:=ueh q b.n1
   have B:=uyt q prices
   have AF:=ku7 q prices
   have _Y:=kx7 q duo
   have AS:=kx9 q prices
   have AA:=kxa q duo
   have BB:=kxu q jetPay
   have BC:=kxv q jetPay
   have BF:=kxw q jetPay
   have BG:=kxx q jetPay
   have AT:=JQQ q band
   have AU:=JrF q geo.tr.1
   have BT:=JsF q geo.tr.2
   have AV:=yzU q a7
   intro hd ht hu hi
   by_contra a8
   obtain ⟨h1,h2⟩:=not_or.mp a8
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kcq (z:=q) A D Q AN U L AD F J V (uxe q mFee pos) (ui2 q gFee pos) AX N T G R I E (ubz q pos) AQ P AR W H S B AF _Y AS AA BB BC BF AT AU BT (JXV q ⟨ht,bad⟩) AV
   ·exact kcr (z:=q) A D Q U L M AD F J V (uxf q mFee neg) (ui3 q gFee neg) AX N T G R AP I E O W H S B AF _Y AS AA BB BC BG AT (JXV q ⟨ht,bad⟩) AV
  | d =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ai,am,ap⟩:=js
   norm_num at cashmin
   have cuts:=ai rfl
   have jetD:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
   have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
   have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have A:=JsE q triple
   have D:=udf q b.p15
   have Q:=udr q b.p10
   have AN:=ug9 q b.p12
   have U:=ueo q b.p11
   have L:=ueR q b.p17
   have M:=ueE q r.r6
   have AD:=yIv q cashmin
   have F:=ume q cut
   have J:=uph q mn
   have V:=usm q cutX
   have AW:=yID q jetD
   have N:=u3s q boostT
   have T:=uej q band.cc
   have G:=udW q r.dn
   have R:=udy q r.un
   have AP:=ujs q r.ixn
   have I:=ueb q band.cap
   have E:=udX q b.p9
   have O:=udY q b.p16
   have AQ:=uiN q b.p16
   have P:=ud3 q b.p8
   have AR:=ujf q b.p13
   have W:=ueI q band.xx
   have AG:=ueC q b.p14
   have H:=udh q b.n0
   have S:=ueh q b.n1
   have B:=uyt q prices
   have AF:=ku7 q prices
   have _Y:=kx7 q duo
   have AS:=kx9 q prices
   have AA:=kxa q duo
   have BA:=kxt q jetPay
   have AT:=JQQ q band
   have AU:=JrF q geo.tr.1
   have BM:=JY7 q band
   have BU:=JXv q geo.tr.2
   intro hd ht hu hi
   by_contra a8
   obtain ⟨h1,h2⟩:=not_or.mp a8
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kcm (z:=q) A D Q AN U L AD F J V (uxe q mFee pos) (ui2 q gFee pos) AW N G R I E (ubz q pos) AQ P AR H S B AF _Y AS AA BA BM AT AU BU (Joo q ⟨ht,bad⟩)
   ·exact kcn (z:=q) A D Q U L M AD F J V (uxf q mFee neg) (ui3 q gFee neg) AW N T G R AP I E O W AG H S B AF _Y AS AA BA BM AT (Joo q ⟨ht,bad⟩)
  | z =>
   obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ai,am,ap⟩:=js
   norm_num at cashmin
   let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have A:=JsE q triple
   have D:=udf q b.p15
   have Q:=udr q b.p10
   have U:=ueo q b.p11
   have L:=ueR q b.p17
   have M:=ueE q r.r6
   have F:=ume q cut
   have J:=uph q mn
   have V:=usm q cutX
   have BK:=ury q ri
   have N:=u3s q boostT
   have T:=uej q band.cc
   have G:=udW q r.dn
   have AO:=uf5 q r.tn
   have R:=udy q r.un
   have AP:=ujs q r.ixn
   have I:=ueb q band.cap
   have E:=udX q b.p9
   have O:=udY q b.p16
   have P:=ud3 q b.p8
   have W:=ueI q band.xx
   have AG:=ueC q b.p14
   have H:=udh q b.n0
   have S:=ueh q b.n1
   have K:=udt q b.n3
   have B:=uyt q prices
   have AF:=ku7 q prices
   have _Z:=kx8 q duo
   have AA:=kxa q duo
   have AH:=kx6 q prices
   have BD:=kxy q jetPay
   intro hd ht hu hi
   by_contra a8
   obtain ⟨h1,h2⟩:=not_or.mp a8
   have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kcu (z:=q) A D Q U F J V (uxe q mFee pos) (ui2 q gFee pos) BK N G AO R I E P H S K B AF _Z AA AH BD (Joo q ⟨ht,bad⟩)
   ·exact kcv (z:=q) A D Q U L M (uxf q mFee neg) (ui3 q gFee neg) N T G AO R AP I E O W AG H S K B AF _Z AA AH BD (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨_,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ai,am,ap⟩:=js
    norm_num at cashmin
    have a7:=(ai rfl).2
    have cuts:=ai rfl
    have jetE:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut64x73 rfl).2
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AI:=Jli q failB
    have A:=JsE q triple
    have BH:=urv q r.r2
    have D:=udf q b.p15
    have AB:=ue8 q r.r3
    have BI:=uz4 q r.r5
    have AN:=ug9 q b.p12
    have _X:=ud8 q r.r0
    have AC:=uen q r.r4
    have L:=ueR q b.p17
    have M:=ueE q r.r6
    have AD:=yIv q cashmin
    have F:=ume q cut
    have J:=uph q mn
    have V:=usm q cutX
    have AX:=yIE q jetE
    have N:=u3s q boostT
    have T:=uej q band.cc
    have G:=udW q r.dn
    have AJ:=uiY q bound
    have BP:=uid q gm
    have AO:=uf5 q r.tn
    have AZ:=uiE q gn
    have AK:=ufd q r.ha
    have AE:=ug3 q jn
    have I:=ueb q band.cap
    have AL:=uge q lm
    have AM:=ufe q r.sn
    have E:=udX q b.p9
    have O:=udY q b.p16
    have AQ:=uiN q b.p16
    have P:=ud3 q b.p8
    have AR:=ujf q b.p13
    have W:=ueI q band.xx
    have AG:=ueC q b.p14
    have H:=udh q b.n0
    have K:=udt q b.n3
    have B:=uyt q prices
    have _Y:=kx7 q duo
    have _Z:=kx8 q duo
    have AA:=kxa q duo
    have BB:=kxu q jetPay
    have BC:=kxv q jetPay
    have BF:=kxw q jetPay
    have BG:=kxx q jetPay
    have AH:=kx6 q prices
    have AU:=JrF q geo.tr.1
    have BS:=Jsv q geo.tr.2
    have BJ:=yzT q band
    have AV:=yzU q a7
    have BN:=yGZ q band
    have BO:=yH0 q band
    have BZ:=yH1 q band
    have CA:=yH2 q cuts
    by_contra! bad
    obtain ⟨a8,ao,av,ak,ab,al,a9,aj⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kcs (z:=q) (JQM q al) (JY4 q ao) (JQJ q ak) (Jsz q ab) (Jss q a9) (Jsw q aj) AI A BH D AB BI AN AC L AD F J V (uxe q mFee pos) (ui2 q gFee pos) AX N (yJ1 q gCash pos) T G AJ BP AO AZ AK AE I AL AM E (ubz q pos) AQ P AR H K B _Y _Z BB BC BF BG AH BN BO AU BS AV
    ·exact kct (z:=q) (JQM q al) (JY4 q ao) (JQJ q ak) (Jsz q ab) (Jss q a9) (Jsw q aj) AI A D AB _X AC M AD F J V (uxf q mFee neg) (ui3 q gFee neg) AX N (yIF q mCash neg) (yIG q gCash neg) T G AJ BP AO AZ AK AE I AL AM E O W AG H K B _Z AA BB BC BF BG AH BN BO BJ BZ CA AV
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ai,am,ap⟩:=js
    norm_num at cashmin
    have cuts:=ai rfl
    have jetD:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AI:=Jli q failB
    have A:=JsE q triple
    have BH:=urv q r.r2
    have D:=udf q b.p15
    have AB:=ue8 q r.r3
    have BI:=uz4 q r.r5
    have AN:=ug9 q b.p12
    have _X:=ud8 q r.r0
    have AC:=uen q r.r4
    have L:=ueR q b.p17
    have M:=ueE q r.r6
    have AD:=yIv q cashmin
    have F:=ume q cut
    have J:=uph q mn
    have AW:=yID q jetD
    have CC:=uft q aq
    have N:=u3s q boostT
    have T:=uej q band.cc
    have G:=udW q r.dn
    have AJ:=uiY q bound
    have AO:=uf5 q r.tn
    have AZ:=uiE q gn
    have AK:=ufd q r.ha
    have AE:=ug3 q jn
    have I:=ueb q band.cap
    have AL:=uge q lm
    have AM:=ufe q r.sn
    have E:=udX q b.p9
    have O:=udY q b.p16
    have AQ:=uiN q b.p16
    have P:=ud3 q b.p8
    have AR:=ujf q b.p13
    have W:=ueI q band.xx
    have AG:=ueC q b.p14
    have H:=udh q b.n0
    have K:=udt q b.n3
    have B:=uyt q prices
    have _Y:=kx7 q duo
    have _Z:=kx8 q duo
    have AA:=kxa q duo
    have BA:=kxt q jetPay
    have AH:=kx6 q prices
    have BR:=JQD q geo.tr.1
    have BV:=yGV q band
    have BW:=yGW q band
    have BJ:=yzT q band
    have BX:=yGX q band
    have BY:=yGY q cuts
    by_contra! bad
    obtain ⟨a8,ao,av,ak,ab,al,a9,aj⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kco (z:=q) (Jsz q ab) (Jss q a9) (Jsw q aj) AI A BH AB BI AN AC L AD F J (uxe q mFee pos) (ui2 q gFee pos) AW N G AJ AZ AK AE I AL AM (ubz q pos) AQ P AR K B BA BR
    ·exact kcp (z:=q) (JQM q al) (JQJ q ak) (Jsz q ab) (Jss q a9) (Jsw q aj) AI A D AB _X AC M AD F (uxf q mFee neg) (ui3 q gFee neg) AW CC N (yIF q mCash neg) (yIG q gCash neg) T G AJ AO AZ AK AE AL AM E O P W AG H K B _Y _Z AA BA AH BV BW BJ BX BY
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,ai,am,ap⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have AI:=Jli q failB
    have A:=JsE q triple
    have D:=udf q b.p15
    have AB:=ue8 q r.r3
    have Q:=udr q b.p10
    have _X:=ud8 q r.r0
    have AC:=uen q r.r4
    have M:=ueE q r.r6
    have F:=ume q cut
    have CB:=yIV q le
    have BK:=ury q ri
    have N:=u3s q boostT
    have T:=uej q band.cc
    have G:=udW q r.dn
    have AJ:=uiY q bound
    have AE:=ug3 q jn
    have AL:=uge q lm
    have E:=udX q b.p9
    have O:=udY q b.p16
    have P:=ud3 q b.p8
    have W:=ueI q band.xx
    have AG:=ueC q b.p14
    have H:=udh q b.n0
    have S:=ueh q b.n1
    have K:=udt q b.n3
    have B:=uyt q prices
    have _Z:=kx8 q duo
    have AS:=kx9 q prices
    have AH:=kx6 q prices
    have BD:=kxy q jetPay
    by_contra! bad
    obtain ⟨a8,ao,av,ak,ab,al,a9,aj⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact kcw (z:=q) (JQM q al) (JQJ q ak) (Jss q a9) AI A D AB _X AC F (uxe q mFee pos) (ui2 q gFee pos) CB BK N T AJ AE AL E P W H K B _Z AH BD
    ·exact kcx (z:=q) (Jsz q ab) (Jss q a9) AI A D AB Q _X AC M (uxf q mFee neg) (ui3 q gFee neg) N T G AJ AE AL E O W AG H S K B AS BD
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have A:=JsE q triple
   have D:=udf q b.p15
   have Q:=udr q b.p10
   have _X:=ud8 q r.r0
   have U:=ueo q b.p11
   have L:=ueR q b.p17
   have M:=ueE q r.r6
   have F:=ume q cut
   have J:=uph q mn
   have V:=usm q cutX
   have G:=udW q r.dn
   have AY:=ugu q r.ht
   have R:=udy q r.un
   have AE:=ug3 q jn
   have I:=ueb q band.cap
   have E:=udX q b.p9
   have O:=udY q b.p16
   have P:=ud3 q b.p8
   have H:=udh q b.n0
   have K:=udt q b.n3
   have BQ:=JjU q gate.extra376
   have B:=uyt q prices
   have _Y:=kx7 q duo
   have _Z:=kx8 q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact kck (z:=q) A D Q _X U L F J V (uxe q mFee pos) (ui2 q gFee pos) (ugM q bad) G AY R AE I E P H K BQ B _Y _Z
   ·exact kcl (z:=q) A D Q _X L M F J V (uxf q mFee neg) (ui3 q gFee neg) (ugM q bad) G AY R AE I E O P H K BQ B _Y _Z
end ProximityPrize.SubmissionBinaryLower.ucl
