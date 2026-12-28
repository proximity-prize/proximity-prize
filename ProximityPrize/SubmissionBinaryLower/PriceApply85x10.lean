import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x13
import ProximityPrize.SubmissionBinaryLower.PriceLift85x8
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem kYb {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have AX:=JrN q gate.crossFour68
 have AY:=JrI q gate.crossFour73
 have AS:=JsB q gate.cross3
 have V:=JsA q gate.crossEven73
 have AD:=Jg3 q gate.short41b
 have AG:=Jst q gate.wr72
 have M:=JQI q fine256
 have K:=udf q b.p15
 have I:=udr q b.p10
 have AU:=ug9 q b.p12
 have A:=ueo q b.p11
 have H:=ueR q b.p17
 have O:=uiy q b.r0
 have AI:=uiz q b.r3
 have E:=um2 q cut
 have L:=upi q mn
 have W:=uej q band.cc
 have B:=udW q (le_refl 0)
 have S:=uf5 q (le_refl 0)
 have _Y:=ui6 q ht
 have C:=udy q (le_refl 0)
 have N:=ueb q band.cap
 have F:=udX q b.p9
 have P:=udY q b.p16
 have AV:=uiN q b.p16
 have _Z:=ud3 q b.p8
 have AW:=ujf q b.p13
 have AK:=uhS q b.p13
 have D:=ueI q band.xx
 have Q:=ueC q b.p14
 have T:=ug5 q rfl
 have AL:=uqA q b.hz
 have G:=udh q b.n0
 have AE:=ueh q b.n1
 have R:=udt q b.n3
 have AB:=Jos q gate.extra359
 have AC:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have J:=kxf q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AH:=kxL q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AM:=kxM q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AF:=kxg q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AA:=kxO q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have U:=kMp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have _X:=kMq q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AN:=kMr q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AO:=kMs q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AP:=kMt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices)
 have AQ:=JR6 q band
 have AZ:=JQO q band
 have AR:=JrF q geo.tr.1
 have AT:=Jsv q geo.tr.2
 have BA:=wlO q band
 have BB:=yA9 q band
 have BC:=yzp q band
 have BD:=yAa q band
 have AJ:=yIn q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_0 (z:=q) AG M K I A H E L (ugA q bad) W B S C N (uer q fee pos) F (ubz q pos) _Z D Q T G AB J AF U _X AQ
  ·exact Y_1 (z:=q) AG M K I A H O E (ugA q bad) W B S C (ues q fee neg) F P D Q T G AB J AF U _X AJ
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_a (z:=q) AD K I A H E L (ugS q bad) B S C N (uer q fee pos) F _Z D Q R J AH
  ·exact Y_b (z:=q) AD M K I A H O (ugS q bad) W B S C N (ues q fee neg) F P D Q R J AH
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_8 (z:=q) M K I A H E L B S C (uer q fee pos) F (ubz q pos) _Z D T G AE AB AC J (JXC q bad) U BD
  ·exact Y_9 (z:=q) M K I A H O E W B S _Y C (ues q fee neg) F P D Q T G AE AB AC J (JXC q bad) U AJ
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_4 (z:=q) V (JoS q bad) K I A E L B _Y C N (uer q fee pos) F (ubz q pos) _Z D Q G R AA _X
  ·exact Y_5 (z:=q) V (JoS q bad) K I A H O E L B _Y C N (ues q fee neg) F P D Q G R AA _X
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_e (z:=q) AS V K I A E L (ugL q bad) B S C N (uer q fee pos) F (ubz q pos) _Z D T G AE J U
  ·exact Y_f (z:=q) AS V M K I A H O (ugL q bad) W B S C N (ues q fee neg) F P D Q T G J U
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_6 (z:=q) V K I A E L (ugK q a8) B _Y C N (uer q fee pos) F (ubz q pos) _Z D Q G R AA _X
  ·exact Y_7 (z:=q) V K I A H O E L (ugK q a8) B _Y C N (ues q fee neg) F P D Q G R AA _X
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_k (z:=q) V K I A E L (ugJ q bad) B _Y C N (uer q fee pos) F (ubz q pos) _Z D Q G R AA _X
  ·exact Y_l (z:=q) V K I A H O E L (ugJ q bad) B _Y C N (ues q fee neg) F P D Q G R AA _X
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_c (z:=q) AD AG M K I AU A H O E L (ugC q a7) W B S _Y C (uer q fee pos) F (ubz q pos) P AV _Z AW D AL G AB AC J AM AF _X BA AZ AR AT
  ·exact Y_d (z:=q) AG M K I A H O E (ugC q a7) W B S _Y C (ues q fee neg) F P D Q G AC J AM AF _X BB
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_g (z:=q) V M A H O E L (ugE q bad) B C N (uer q fee pos) F (ubz q pos) P D T G R J AH U
  ·exact Y_h (z:=q) V M A H O AI E L (ugE q bad) B C N (ues q fee neg) F P AK D T G R J AH U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YU0 (z:=q) AX AD M A H O E L (ugB q bad) B S C (uer q fee pos) (ubz q pos) P D AL G R J AM
  ·exact YU1 (z:=q) AY AD M A H O AI E (ugB q bad) W B C (ues q fee neg) P AK D T AL G R J AF U
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have ai:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_i (z:=q) M I AU A H E L (ulD q a9) (uhR q ai) W B S C N (uer q fee pos) F (ubz q pos) AV _Z AW D Q T G AE AB AC J AN AO AP BC AQ AR AT
  ·exact Y_j (z:=q) M K I A H E (ulD q a9) W B S _Y C (ues q fee neg) F _Z D Q T G AE AB AC J U AN AO AP AJ
 ·by_contra! bad
  obtain ⟨ab,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_2 (z:=q) V M A H O E L (ugj q ab) B C N (uer q fee pos) F (ubz q pos) P D T G R J AA U
  ·exact Y_3 (z:=q) V M A H O AI E (ugj q ab) W B C N (ues q fee neg) F P AK D T G R J AA U
theorem kYr {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have AW:=JrI q gate.crossFour73
 have U:=Jg3 q gate.short41b
 have N:=JQI q fine256
 have D:=udf q b.p15
 have Q:=ue8 q r.r3
 have R:=udr q b.p10
 have _Y:=ud8 q r.r0
 have S:=uen q r.r4
 have AF:=ueo q b.p11
 have T:=ueR q b.p17
 have M:=ueE q r.r6
 have F:=um2 q cut
 have _Z:=upi q mn
 have G:=uej q band.cc
 have A:=udW q r.dn
 have AM:=ujr q a8
 have V:=uf5 q r.tn
 have BA:=ugu q r.ht
 have O:=udy q r.un
 have AT:=ujs q r.ixn
 have AB:=ufd q r.ha
 have H:=ueb q band.cap
 have AC:=ufe q r.sn
 have B:=udX q b.p9
 have P:=udY q b.p16
 have W:=ud3 q b.p8
 have C:=ueI q band.xx
 have I:=ueC q b.p14
 have AN:=ug5 q rfl
 have E:=udh q b.n0
 have J:=ueh q b.n1
 have K:=udt q b.n3
 have L:=kxf q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8o (z:=q) AW N D Q R S F _Z (ugD q bad) A BA O H (uer q fee pos) B (ubz q pos) C E J K L
  ·exact k8p (z:=q) AW N D Q _Y S M (ugD q bad) G A BA O AB H AC (ues q fee neg) B P C I E J K L
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8k (z:=q) U N D R AF T F (ugb q bad) G A V O H (uer q fee pos) B W C J K L
  ·exact k8l (z:=q) U N D R AF T M (ugb q bad) G A AM V AT H (ues q fee neg) B P C I AN J K L
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine256:=band.fine256 (by decide)
  have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have U:=Jg3 q gate.short41b
  have N:=JQI q fine256
  have AR:=urv q r.r2
  have D:=udf q b.p15
  have R:=udr q b.p10
  have AS:=ug9 q b.p12
  have AF:=ueo q b.p11
  have T:=ueR q b.p17
  have M:=ueE q r.r6
  have F:=um2 q cut
  have _Z:=upi q mn
  have G:=uej q band.cc
  have A:=udW q r.dn
  have AM:=ujr q a8
  have V:=uf5 q r.tn
  have O:=udy q r.un
  have AT:=ujs q r.ixn
  have H:=ueb q band.cap
  have B:=udX q b.p9
  have P:=udY q b.p16
  have AU:=uiN q b.p16
  have W:=ud3 q b.p8
  have AV:=ujf q b.p13
  have C:=ueI q band.xx
  have I:=ueC q b.p14
  have AN:=ug5 q rfl
  have E:=udh q b.n0
  have J:=ueh q b.n1
  have K:=udt q b.n3
  have L:=kxf q prices
  have _X:=kxs q prices
  have AA:=kxg q prices
  have AK:=kxN q prices
  have BJ:=kxO q prices
  have BK:=kxX q prices
  have AL:=kBa q prices
  have AO:=kBb q prices
  have AP:=kBc q prices
  have AQ:=kBd q prices
  have AD:=JR6 q band
  have BF:=JrF q geo.tr.1
  have BG:=JsF q geo.tr.2
  have AE:=wlJ q band
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8q (z:=q) U N AR D R AS AF T F _Z G A AM V O H (uer q fee pos) B (ubz q pos) AU W AV C I AN E J K L _X AA AK BJ BK AL AO AP AE AD BF BG (Joo q ⟨ht,bad⟩)
  ·exact k8r (z:=q) U N D R AF T M F G A AM V O AT H (ues q fee neg) B P C I AN E J K L _X AK AL AQ AE AD (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have AG:=Jli q failB
   have N:=JQI q fine256
   have AR:=urv q r.r2
   have D:=udf q b.p15
   have Q:=ue8 q r.r3
   have R:=udr q b.p10
   have BH:=uz4 q r.r5
   have AS:=ug9 q b.p12
   have _Y:=ud8 q r.r0
   have S:=uen q r.r4
   have T:=ueR q b.p17
   have M:=ueE q r.r6
   have F:=um2 q cut
   have _Z:=upi q mn
   have AH:=uft q a7
   have G:=uej q band.cc
   have A:=udW q r.dn
   have AX:=uiY q bound
   have AY:=uid q gm
   have V:=uf5 q r.tn
   have AI:=uiE q gn
   have AB:=ufd q r.ha
   have BB:=ug3 q jn
   have BI:=umJ q ln
   have AJ:=uge q lm
   have AC:=ufe q r.sn
   have B:=udX q b.p9
   have P:=udY q b.p16
   have AU:=uiN q b.p16
   have W:=ud3 q b.p8
   have AV:=ujf q b.p13
   have C:=ueI q band.xx
   have I:=ueC q b.p14
   have E:=udh q b.n0
   have J:=ueh q b.n1
   have K:=udt q b.n3
   have L:=kxf q prices
   have _X:=kxs q prices
   have AA:=kxg q prices
   have AK:=kxN q prices
   have AL:=kBa q prices
   have AO:=kBb q prices
   have AP:=kBc q prices
   have AQ:=kBd q prices
   have BE:=wlB q geo.tr.1
   have AD:=JR6 q band
   have AE:=wlJ q band
   by_contra! bad
   obtain ⟨a9,bad1,bad2,ak,aj,bad5,ab,ai⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8s (z:=q) (Jsz q aj) (Jss q ab) (Jsw q ai) AG AR Q BH AS _Y S T F _Z AH A AX AY V AI AB BB AJ AC (uer q fee pos) B (ubz q pos) AU W AV C I E J K L _X AA AK AL AO AP AQ AE AD BE
   ·exact k8t (z:=q) (JQJ q ak) (Jsz q aj) (Jss q ab) (Jsw q ai) AG N D Q R _Y S T M F AH G A AX AY V AI AB BB BI AJ AC (ues q fee neg) B P W C I E J K L _X AA AK AL AO AP AQ AE AD
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have AG:=Jli q failB
   have U:=Jg3 q gate.short41b
   have D:=udf q b.p15
   have Q:=ue8 q r.r3
   have _Y:=ud8 q r.r0
   have S:=uen q r.r4
   have M:=ueE q r.r6
   have F:=um2 q cut
   have _Z:=upi q mn
   have AH:=uft q a7
   have G:=uej q band.cc
   have A:=udW q r.dn
   have AZ:=ulq q jt
   have O:=udy q r.un
   have AI:=uiE q gn
   have AB:=ufd q r.ha
   have H:=ueb q band.cap
   have AJ:=uge q lm
   have AC:=ufe q r.sn
   have B:=udX q b.p9
   have P:=udY q b.p16
   have W:=ud3 q b.p8
   have C:=ueI q band.xx
   have I:=ueC q b.p14
   have E:=udh q b.n0
   have BC:=kxL q prices
   have _X:=kxs q prices
   have BD:=kxM q prices
   have AA:=kxg q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8m (z:=q) AG U D Q _Y S M F _Z (ugM q bad) AH A AZ O AI H AJ (uer q fee pos) B P W C E BC _X BD AA
   ·exact k8n (z:=q) AG U D Q _Y S M (ugM q bad) AH G A AZ O AI AB H AJ AC (ues q fee neg) B P C I E BC _X BD AA
theorem kYp {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have AS:=JrN q gate.crossFour68
 have AI:=JsB q gate.cross3
 have V:=JsA q gate.crossEven73
 have AC:=Jg3 q gate.short41b
 have AY:=Jst q gate.wr72
 have J:=udf q b.p15
 have K:=udr q b.p10
 have AO:=ug9 q b.p12
 have F:=ueo q b.p11
 have BD:=uwd q b.r2
 have A:=ueR q b.p17
 have O:=uiy q b.r0
 have N:=umC q cut
 have W:=uon q mn
 have AK:=uoP q b.r1
 have AP:=uiz q b.r3
 have S:=upJ q cutX
 have AZ:=u1h q b.cor
 have P:=uej q band.cc
 have B:=udW q (le_refl 0)
 have C:=ui6 q ht
 have D:=udy q (le_refl 0)
 have E:=ueb q band.cap
 have G:=udX q b.p9
 have L:=udY q b.p16
 have BA:=uiN q b.p16
 have _Z:=ud3 q b.p8
 have AQ:=uhS q b.p13
 have I:=ueI q band.xx
 have T:=ueC q b.p14
 have AA:=ug5 q rfl
 have AG:=uqA q b.hz
 have H:=udh q b.n0
 have AD:=ueh q b.n1
 have _X:=udt q b.n3
 have AF:=Jos q gate.extra359
 have AH:=JjU q gate.extra376
 have BB:=JrL q gate.extra400
 have AL:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have BC:=JXL q (sub_le_iff_le_add.mpr gate.extra534)
 have AE:=kAq q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AR:=kAr q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have M:=kAv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have Q:=kAw q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AM:=kAG q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have R:=kAR q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=kMu q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have U:=kMv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AT:=kMw q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AN:=JQD q geo.tr.1
 have AU:=JsF q geo.tr.2
 have BE:=JZO q band
 have AB:=JZP q band
 have AV:=JZX q band
 have AW:=wlL q band
 have AJ:=y5p q band
 have AX:=v4q q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_m (z:=q) AC AY J K F A N W S (ugA q bad) P B C D E (uer q fee pos) G (ubz q pos) _Z I AA H AF AH AE AR M Q R _Y BE
  ·exact Y_n (z:=q) AC AY J K F A O (ugA q bad) P B C D E (ues q fee neg) G L I T AA H AF AH AE M Q R _Y AJ AB
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_w (z:=q) J K F A N W S (ugS q bad) B C D E (uer q fee pos) G _Z T AG AH AE Q R
  ·exact Y_x (z:=q) AC J K F A O (ugS q bad) AZ P B C D E (ues q fee neg) G L I T _X AE Q
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_u (z:=q) J K AO F BD A O N W AK S (uf9 q a9) B C D E (uer q fee pos) G (ubz q pos) L BA _Z I AA H AD AF AL M R _Y AJ AB AW AN AU
  ·exact Y_v (z:=q) J K F A O (uf9 q a9) P B C D E (ues q fee neg) G L I T AA H AD AF AL M R _Y AB AW
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_q (z:=q) V (JoS q bad) J K F A O N S B C D E (uer q fee pos) G L I H _X Q R U
  ·exact Y_r (z:=q) V (JoS q bad) J K F A O AZ P B C D E (ues q fee neg) G L I T H _X Q U
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_A (z:=q) AI V J K F A N W S (ugL q bad) P B C D E (uer q fee pos) G (ubz q pos) _Z I H AD M R AB
  ·exact Y_B (z:=q) AI V J K F A O N (ugL q bad) P B C D E (ues q fee neg) G L I T H AD M R AB
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_s (z:=q) V J K F A O N S (ugK q a8) B C D E (uer q fee pos) G L I H Q AM R U
  ·exact Y_t (z:=q) V J K F A O (ugK q a8) P B C D E (ues q fee neg) G L I T H M Q AM U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_G (z:=q) V J K F A O N S (ugJ q bad) B C D E (uer q fee pos) G L I H _X Q R U
  ·exact Y_H (z:=q) V J K F A O (ugJ q bad) P B C D E (ues q fee neg) G L I T H _X M Q U
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_y (z:=q) AC J K AO F A O N W AK S (ugC q a7) B C D E (uer q fee pos) G (ubz q pos) L BA _Z AA AG H _X AH AE M R _Y AJ AX AN AU
  ·exact Y_z (z:=q) AC J K AO F A O N AK (ugC q a7) P B C D E (ues q fee neg) G L I T AA AG H _X AH AE M R _Y AJ AX AN
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_C (z:=q) V F A O N W S (ugE q bad) B C D E (uer q fee pos) G (ubz q pos) L H M Q AM U
  ·exact Y_D (z:=q) AI V A AP (ugE q bad) P B C D E (ues q fee neg) G L AQ I T H AD AE M U
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YU2 (z:=q) AS AC F A O N W S (ugB q bad) B C D E (uer q fee pos) (ubz q pos) L AG H _X M Q
  ·exact YU3 (z:=q) AS AC F A N AK AP (ugB q bad) P B C D E (ues q fee neg) L AQ I AG H _X M Q
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_E (z:=q) J K F A N W S (ulD q ab) P B C D E (uer q fee pos) G (ubz q pos) _Z I AA H AD AF AL BC AR M R _Y AT AV AB
  ·exact Y_F (z:=q) J K F A N (ulD q ab) P B C D E (ues q fee neg) G _Z I T AA H AD AF AL BC AR M R _Y AT AV AB
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_o (z:=q) F A N W S (ugj q ai) B C D E (uer q fee pos) G (ubz q pos) _Z H BB M Q AM U
  ·exact Y_p (z:=q) AI A AP (umf q aj) (ugj q ai) P B C D E (ues q fee neg) G L AQ I T H BB M Q U
theorem kYm {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have AB:=JrI q gate.crossFour73
 have BK:=Jg3 q gate.short41b
 have BL:=JXJ q fit.volume
 have A:=udf q b.p15
 have Q:=ue8 q r.r3
 have F:=udr q b.p10
 have R:=ud8 q r.r0
 have S:=uen q r.r4
 have _X:=ueo q b.p11
 have G:=ueR q b.p17
 have H:=ueE q r.r6
 have M:=umC q cut
 have _Y:=uon q mn
 have T:=upJ q cutX
 have N:=uej q band.cc
 have B:=udW q r.dn
 have AU:=uf5 q r.tn
 have U:=ugu q r.ht
 have C:=udy q r.un
 have AY:=ujs q r.ixn
 have AG:=ufd q r.ha
 have D:=ueb q band.cap
 have AJ:=ufe q r.sn
 have E:=udX q b.p9
 have I:=udY q b.p16
 have P:=ud3 q b.p8
 have J:=ueI q band.xx
 have K:=ueC q b.p14
 have AV:=uqA q b.hz
 have L:=udh q b.n0
 have AL:=ueh q b.n1
 have O:=udt q b.n3
 have _Z:=JjU q gate.extra376
 have AN:=kAq q prices
 have AW:=kAr q prices
 have AX:=kAv q prices
 have AP:=kAG q prices
 have AR:=kBe q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8y (z:=q) AB A Q R S H M T (ugD q bad) B U C AG D AJ (uer q fee pos) E I J K L O AP AR
  ·exact k8z (z:=q) AB BL A Q R S H (ugD q bad) N B U C AG D AJ (ues q fee neg) E I J K L O AP AR
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8u (z:=q) A F _X G M _Y T (ugb q bad) B C D (uer q fee pos) E P K AV AL O _Z AN AW
  ·exact k8v (z:=q) BK A F _X G H (ugb q bad) N B AU C AY D (ues q fee neg) E I J K AL O AN AX
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have cutX:=(band.cut32x73 rfl).2
  have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have A:=udf q b.p15
  have F:=udr q b.p10
  have _X:=ueo q b.p11
  have G:=ueR q b.p17
  have H:=ueE q r.r6
  have M:=umC q cut
  have _Y:=uon q mn
  have T:=upJ q cutX
  have BB:=unh q r.bn
  have N:=uej q band.cc
  have B:=udW q r.dn
  have AF:=ujr q a9
  have AU:=uf5 q r.tn
  have C:=udy q r.un
  have AY:=ujs q r.ixn
  have D:=ueb q band.cap
  have E:=udX q b.p9
  have I:=udY q b.p16
  have P:=ud3 q b.p8
  have J:=ueI q band.xx
  have K:=ueC q b.p14
  have AK:=ug5 q rfl
  have AV:=uqA q b.hz
  have L:=udh q b.n0
  have AL:=ueh q b.n1
  have O:=udt q b.n3
  have _Z:=JjU q gate.extra376
  have AN:=kAq q prices
  have AW:=kAr q prices
  have AX:=kAv q prices
  have AO:=kAw q prices
  have V:=kAz q prices
  have W:=kAS q prices
  have AA:=kAT q prices
  have AR:=kBe q prices
  have AS:=kBf q prices
  have AT:=kBg q prices
  have AC:=JQR q band
  intro hd ht hu hi
  by_contra a7
  obtain ⟨h1,h2⟩:=not_or.mp a7
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8A (z:=q) A F _X G M _Y T BB N B AF AU C D (uer q fee pos) E P J AK AV L AL O _Z AN AW AX AO V W AR AS AT AC (Joo q ⟨ht,bad⟩)
  ·exact k8B (z:=q) A F _X G H M BB N B AF AU C AY D (ues q fee neg) E I J K AK AV L AL O _Z AN AW AX AO V W AA AR AS AT AC (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have a9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have AB:=JrI q gate.crossFour73
   have AD:=Jli q failB
   have AM:=JsC q fit.area
   have A:=udf q b.p15
   have Q:=ue8 q r.r3
   have F:=udr q b.p10
   have R:=ud8 q r.r0
   have S:=uen q r.r4
   have G:=ueR q b.p17
   have H:=ueE q r.r6
   have M:=umC q cut
   have _Y:=uon q mn
   have T:=upJ q cutX
   have AE:=uft q a8
   have N:=uej q band.cc
   have B:=udW q r.dn
   have BC:=uiY q bound
   have BD:=uid q gm
   have AF:=ujr q a9
   have U:=ugu q r.ht
   have C:=udy q r.un
   have AH:=ug3 q jn
   have D:=ueb q band.cap
   have AI:=uge q lm
   have E:=udX q b.p9
   have I:=udY q b.p16
   have P:=ud3 q b.p8
   have J:=ueI q band.xx
   have K:=ueC q b.p14
   have AK:=ug5 q rfl
   have L:=udh q b.n0
   have O:=udt q b.n3
   have BG:=Jos q gate.extra359
   have V:=kAz q prices
   have AQ:=kAR q prices
   have W:=kAS q prices
   have AA:=kAT q prices
   have AS:=kBf q prices
   have AT:=kBg q prices
   have AC:=JQR q band
   have BH:=wlD q band
   have BI:=yzG q band
   have BA:=JZN q band
   have BJ:=wwn q band
   by_contra! bad
   obtain ⟨a7,ai,ab,bad3,bad4,aj,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8C (z:=q) (JQM q aj) (JY4 q ai) (JXI q ab) (JXA q a7) AB AD AM A Q F R S G H M _Y T AE N B BC BD AF U C AH D AI (uer q fee pos) E (ubz q pos) I P J K AK L O BG V AQ W AA AS AT BA AC BI BJ
   ·exact k8D (z:=q) (JQM q aj) (JY4 q ai) (JXI q ab) (JXA q a7) AB AD AM A Q F R S G H M AE N B BC BD AF U C AH D AI (ues q fee neg) E I P J K AK L O BG V AQ W AA AS AT BA AC BH
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have AD:=Jli q failB
   have AM:=JsC q fit.area
   have A:=udf q b.p15
   have Q:=ue8 q r.r3
   have F:=udr q b.p10
   have R:=ud8 q r.r0
   have S:=uen q r.r4
   have _X:=ueo q b.p11
   have G:=ueR q b.p17
   have H:=ueE q r.r6
   have M:=umC q cut
   have _Y:=uon q mn
   have T:=upJ q cutX
   have AE:=uft q a8
   have N:=uej q band.cc
   have B:=udW q r.dn
   have BE:=ulq q jt
   have U:=ugu q r.ht
   have C:=udy q r.un
   have BF:=uiE q gn
   have AG:=ufd q r.ha
   have AH:=ug3 q jn
   have D:=ueb q band.cap
   have AI:=uge q lm
   have AJ:=ufe q r.sn
   have E:=udX q b.p9
   have I:=udY q b.p16
   have P:=ud3 q b.p8
   have J:=ueI q band.xx
   have K:=ueC q b.p14
   have L:=udh q b.n0
   have _Z:=JjU q gate.extra376
   have AO:=kAw q prices
   have V:=kAz q prices
   have AP:=kAG q prices
   have AQ:=kAR q prices
   have W:=kAS q prices
   have AA:=kAT q prices
   have AZ:=wlT q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8w (z:=q) AD AM A Q F R S _X G H M _Y T (ugM q bad) AE B BE U C BF AG AH D AI AJ (uer q fee pos) E (ubz q pos) I P L _Z AO V AP AQ W AZ
   ·exact k8x (z:=q) AD AM A Q F R S G H (ugM q bad) AE N B BE U C BF AG AH D AI AJ (ues q fee neg) E I P J K L _Z AO V AP AQ W AA AZ
theorem kYn {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have BE:=JQP q gate.crossPlus73
 have AN:=JrN q gate.crossFour68
 have AQ:=JsB q gate.cross3
 have S:=JsA q gate.crossEven73
 have AT:=JXw q gate.short63
 have AC:=Jg3 q gate.short41b
 have AD:=Jst q gate.wr72
 have O:=Jsq q fine512
 have M:=udf q b.p15
 have K:=udr q b.p10
 have AX:=ug9 q b.p12
 have G:=ueo q b.p11
 have J:=ueR q b.p17
 have N:=uiy q b.r0
 have AK:=uiz q b.r3
 have A:=um3 q cut
 have B:=un3 q mn
 have AU:=uej q band.cc
 have C:=udW q (le_refl 0)
 have AA:=uf5 q (le_refl 0)
 have R:=ui6 q ht
 have D:=udy q (le_refl 0)
 have L:=ueb q band.cap
 have H:=udX q b.p9
 have P:=udY q b.p16
 have AE:=uiN q b.p16
 have _X:=ud3 q b.p8
 have BD:=ujf q b.p13
 have AL:=uhS q b.p13
 have E:=ueI q band.xx
 have T:=ueC q b.p14
 have _Z:=ug5 q rfl
 have AM:=uqA q b.hz
 have I:=udh q b.n0
 have AF:=ueh q b.n1
 have U:=udt q b.n3
 have AG:=Jos q gate.extra359
 have AV:=JjU q gate.extra376
 have AB:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have F:=kAn q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AH:=kAV q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AI:=kBh q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have Q:=kAW q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have V:=kAX q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have _Y:=kMx q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have W:=kMy q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AO:=kMz q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AW:=JQD q geo.tr.1
 have AP:=JrF q geo.tr.1
 have AR:=Jsv q geo.tr.2
 have AY:=JXv q geo.tr.2
 have AZ:=JZV q geo.tr.1
 have AJ:=yzr q band
 have AS:=yIo q band
 have BA:=yIp q band
 have BB:=yIq q band
 have BC:=yIr q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_I (z:=q) AT AD O K J A B (ugA q bad) C AA D L (uer q fee pos) H (ubz q pos) AE E T _Z I AG F AI Q V _Y AS AP AR
  ·exact Y_J (z:=q) AT AD O M K G J N A B (ugA q bad) AU C AA D (ues q fee neg) H P E _Z I AG F AI Q V _Y BA
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_S (z:=q) AC O M K G J A B (ugS q bad) C AA D L (uer q fee pos) H _X E _Z U AV F _Y
  ·exact Y_T (z:=q) AC O M K G J N A B (ugS q bad) C AA D L (ues q fee neg) H P E _Z U AV F _Y
 ·by_contra! bad
  have ab:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_Q (z:=q) O M K G J A B (uf9 q ab) C R D (uer q fee pos) H (ubz q pos) AE _X E I AF AB F AI Q V AJ AZ AR
  ·exact Y_R (z:=q) O M K G J N A B C R D (ues q fee neg) H P E T I AF AB F Q V (JXC q bad) BB
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_M (z:=q) S (JoS q bad) M K G A B C R D L (uer q fee pos) H (ubz q pos) _X E T I U F W
  ·exact Y_N (z:=q) S (JoS q bad) M K G J N A B C R D L (ues q fee neg) H P E T I U F W
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_W (z:=q) AQ S M K G A B (ugL q bad) C R D L (uer q fee pos) H (ubz q pos) _X E T I F Q
  ·exact Y_X (z:=q) AQ S M K G J N A B (ugL q bad) C R D L (ues q fee neg) H P E T I F Q
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_O (z:=q) S M K G A B (ugK q a8) C R D L (uer q fee pos) H (ubz q pos) _X E T I U F W
  ·exact Y_P (z:=q) S M K G J N A B (ugK q a8) C R D L (ues q fee neg) H P E T I U F W
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k02 (z:=q) S M K G A B (ugJ q bad) C R D L (uer q fee pos) H (ubz q pos) _X E T I U F W
  ·exact k03 (z:=q) S M K G J N A B (ugJ q bad) C R D L (ues q fee neg) H P E T I U F W
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_U (z:=q) AD O K J A B (ugC q a7) C AA D L (uer q fee pos) H (ubz q pos) AE E T I F AS AP AY
  ·exact Y_V (z:=q) BE AD O M K G J N A B (ugC q a7) AU C AA R D (ues q fee neg) H P E T _Z I AB F V _Y BC
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_Y (z:=q) S G J N A B (ugE q bad) C D L (uer q fee pos) H (ubz q pos) P E I U F AH Q V
  ·exact Y_Z (z:=q) S G J N AK A B (ugE q bad) C D L (ues q fee neg) H P AL E I U F AH Q V
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YU4 (z:=q) AN AC O G J N A B (ugB q bad) C D (uer q fee pos) (ubz q pos) P E AM I AF U F Q
  ·exact YU5 (z:=q) AN AC O G J N AK A B (ugB q bad) C D (ues q fee neg) P AL E AM I AF U F Q
 ·by_contra! bad
  have a9:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k00 (z:=q) O AX G J A B (ulD q a9) C R D (uer q fee pos) H (ubz q pos) AE _X BD E _Z AM I AG AB F Q V _Y AO AJ AW
  ·exact k01 (z:=q) O M K G J A B (ulD q a9) C R D (ues q fee neg) H _X E _Z I AG AB F AI Q V _Y AO AJ
 ·by_contra! bad
  obtain ⟨ai,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Y_K (z:=q) S O G J N A B (ugj q ai) C D L (uer q fee pos) H (ubz q pos) P E I F AH Q W
  ·exact Y_L (z:=q) S O G J N AK A B (ugj q ai) C D L (ues q fee neg) H P AL E I F AH Q W
theorem kYs {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a7:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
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
 have AU:=JrI q gate.crossFour73
 have Q:=Jg3 q gate.short41b
 have H:=Jsq q fine512
 have F:=udf q b.p15
 have _Z:=ue8 q r.r3
 have G:=udr q b.p10
 have _Y:=ud8 q r.r0
 have U:=uen q r.r4
 have AA:=ueo q b.p11
 have P:=ueR q b.p17
 have M:=ueE q r.r6
 have A:=um3 q cut
 have V:=un3 q mn
 have B:=udW q r.dn
 have AD:=ujr q a8
 have W:=uf5 q r.tn
 have R:=ugu q r.ht
 have S:=udy q r.un
 have AQ:=ujs q r.ixn
 have AR:=ufd q r.ha
 have I:=ueb q band.cap
 have AS:=ufe q r.sn
 have C:=udX q b.p9
 have N:=udY q b.p16
 have T:=ud3 q b.p8
 have D:=ueI q band.xx
 have O:=ueC q b.p14
 have AF:=ug5 q rfl
 have J:=udh q b.n0
 have L:=ueh q b.n1
 have K:=udt q b.n3
 have E:=kAn q prices
 have AM:=kAV q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8I (z:=q) AU F _Z G U A V (ugD q bad) B R S I (uer q fee pos) C (ubz q pos) D O J L E AM
  ·exact k8J (z:=q) AU H F _Z _Y U M A (ugD q bad) B R S AR I AS (ues q fee neg) C N D O J L E AM
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8E (z:=q) Q F G AA P A V (ugb q bad) B AD W I (uer q fee pos) C T D O AF L K E
  ·exact k8F (z:=q) Q H F G AA P M A (ugb q bad) B AD W AQ I (ues q fee neg) C N D O AF L K E
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have fine512:=band.fine512 (by decide)
  have a8:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
  have Q:=Jg3 q gate.short41b
  have H:=Jsq q fine512
  have F:=udf q b.p15
  have G:=udr q b.p10
  have BG:=ug9 q b.p12
  have AA:=ueo q b.p11
  have P:=ueR q b.p17
  have M:=ueE q r.r6
  have BN:=uk5 q r.r7
  have A:=um3 q cut
  have V:=un3 q mn
  have AP:=uej q band.cc
  have B:=udW q r.dn
  have AD:=ujr q a8
  have W:=uf5 q r.tn
  have R:=ugu q r.ht
  have S:=udy q r.un
  have AQ:=ujs q r.ixn
  have I:=ueb q band.cap
  have C:=udX q b.p9
  have N:=udY q b.p16
  have AT:=uiN q b.p16
  have T:=ud3 q b.p8
  have BO:=uhS q b.p13
  have D:=ueI q band.xx
  have O:=ueC q b.p14
  have AF:=ug5 q rfl
  have J:=udh q b.n0
  have L:=ueh q b.n1
  have K:=udt q b.n3
  have E:=kAn q prices
  have _X:=kAU q prices
  have AM:=kAV q prices
  have BD:=kBh q prices
  have AG:=kBi q prices
  have AH:=kBj q prices
  have AN:=kAW q prices
  have AI:=kAX q prices
  have AJ:=kBk q prices
  have AK:=kBl q prices
  have AL:=kBm q prices
  have BE:=yzx q geo.tr.2
  have AO:=Jsv q geo.tr.2
  have BI:=yH8 q band
  have BJ:=JZV q geo.tr.1
  have BK:=yH9 q band
  have BL:=yHa q geo.tr.1
  intro hd ht hu hi
  by_contra a9
  obtain ⟨h1,h2⟩:=not_or.mp a9
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8K (z:=q) Q H F G AA P A V B AD W R S I (uer q fee pos) C (ubz q pos) AT T D O AF J L K E _X AM BD AG AH AN AI AJ AK AL BI BJ AO (JXV q ⟨ht,bad⟩)
  ·exact k8L (z:=q) Q H F G BG AA P M BN A V AP B AD W R S AQ (ues q fee neg) C N BO D O AF J L K E _X BD AG AH AN AI AJ AK AL BK BL BE (JXV q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have AB:=Jli q failB
   have H:=Jsq q fine512
   have F:=udf q b.p15
   have _Z:=ue8 q r.r3
   have G:=udr q b.p10
   have _Y:=ud8 q r.r0
   have U:=uen q r.r4
   have P:=ueR q b.p17
   have M:=ueE q r.r6
   have A:=um3 q cut
   have V:=un3 q mn
   have AC:=uft q a7
   have AP:=uej q band.cc
   have B:=udW q r.dn
   have AV:=uiY q bound
   have AW:=uid q gm
   have W:=uf5 q r.tn
   have R:=ugu q r.ht
   have AR:=ufd q r.ha
   have AZ:=ug3 q jn
   have I:=ueb q band.cap
   have BA:=umJ q ln
   have AE:=uge q lm
   have AS:=ufe q r.sn
   have C:=udX q b.p9
   have N:=udY q b.p16
   have AT:=uiN q b.p16
   have T:=ud3 q b.p8
   have D:=ueI q band.xx
   have O:=ueC q b.p14
   have J:=udh q b.n0
   have L:=ueh q b.n1
   have K:=udt q b.n3
   have E:=kAn q prices
   have _X:=kAU q prices
   have AG:=kBi q prices
   have AH:=kBj q prices
   have AN:=kAW q prices
   have AI:=kAX q prices
   have AJ:=kBk q prices
   have AK:=kBl q prices
   have AL:=kBm q prices
   have BF:=JrF q geo.tr.1
   have AO:=Jsv q geo.tr.2
   have BH:=yzR q band
   have BM:=yHb q band
   by_contra! bad
   obtain ⟨a9,bad1,bad2,bad3,ai,bad5,aj,ab⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8M (z:=q) (Jsz q ai) (Jss q aj) (Jsw q ab) AB H _Z G P A V AC B AV AW R AR AZ I BA AE AS (uer q fee pos) C (ubz q pos) AT D J L K E _X AG AH AI AJ AK AL BM BF AO
   ·exact k8N (z:=q) (Jsz q ai) (Jsw q ab) AB H F _Z G _Y U P M A AC AP B AV AW W R AZ BA AE (ues q fee neg) C N T D O J L K E AG AH AN AI AJ AK AL BH
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have AB:=Jli q failB
   have Q:=Jg3 q gate.short41b
   have H:=Jsq q fine512
   have F:=udf q b.p15
   have G:=udr q b.p10
   have _Y:=ud8 q r.r0
   have U:=uen q r.r4
   have M:=ueE q r.r6
   have A:=um3 q cut
   have AC:=uft q a7
   have B:=udW q r.dn
   have AX:=ulq q jt
   have S:=udy q r.un
   have AY:=uiE q gn
   have I:=ueb q band.cap
   have AE:=uge q lm
   have C:=udX q b.p9
   have N:=udY q b.p16
   have T:=ud3 q b.p8
   have D:=ueI q band.xx
   have J:=udh q b.n0
   have K:=udt q b.n3
   have BB:=JjU q gate.extra376
   have E:=kAn q prices
   have BC:=kBw q prices
   have _X:=kAU q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8G (z:=q) AB Q H F G _Y U M A (ugM q bad) AC B AX S AY I AE (uer q fee pos) C N T D J K BB E BC _X
   ·exact k8H (z:=q) AB Q H F G _Y U M A (ugM q bad) AC B AX S AY I AE (ues q fee neg) C N T D J K BB E BC _X
theorem kYq {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have AV:=JQP q gate.crossPlus73
 have AO:=JrN q gate.crossFour68
 have AP:=JrI q gate.crossFour73
 have AG:=JsB q gate.cross3
 have U:=JsA q gate.crossEven73
 have AB:=Jg3 q gate.short41b
 have AH:=Jst q gate.wr72
 have L:=JsE q triple
 have H:=udf q b.p15
 have I:=udr q b.p10
 have AT:=ug9 q b.p12
 have E:=ueo q b.p11
 have K:=ueR q b.p17
 have P:=uiy q b.r0
 have AL:=uoP q b.r1
 have AM:=uiz q b.r3
 have F:=ume q cut
 have N:=uph q mn
 have O:=usm q cutX
 have V:=uej q band.cc
 have A:=udW q (le_refl 0)
 have B:=ui6 q ht
 have C:=udy q (le_refl 0)
 have S:=ueb q band.cap
 have D:=udX q b.p9
 have M:=udY q b.p16
 have AU:=uiN q b.p16
 have W:=ud3 q b.p8
 have AN:=uhS q b.p13
 have _X:=ueI q band.xx
 have Q:=ueC q b.p14
 have _Z:=ug5 q rfl
 have AZ:=uqA q b.hz
 have J:=udh q b.n0
 have AI:=ueh q b.n1
 have T:=udt q b.n3
 have AA:=Jos q gate.extra359
 have BA:=JjU q gate.extra376
 have AJ:=JrK q (sub_le_iff_le_add.mpr gate.extra533)
 have BB:=kAp q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AE:=kBq q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have G:=kAZ q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AK:=kBr q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have R:=kBs q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AW:=kBt q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have BC:=kBv q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AC:=kMA q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have _Y:=kMB q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices) rfl
 have AQ:=kMC q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using prices)
 have AR:=kMD q (by simpa only [_P1,_P2,_P3,_P4,_P5,q,mul_zero,add_zero] using spprices) rfl
 have AX:=JQD q geo.tr.1
 have AD:=JQQ q band
 have AY:=JrF q geo.tr.1
 have AS:=JsF q geo.tr.2
 have AF:=JZY q band
 have paidArea:x 4+x 5+x 6<=23300:=by
  by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k04 (z:=q) AH L H I E F N O (ugA q bad) A B C S (uer q fee pos) D (ubz q pos) W _Z AA AK AC _Y
  ·exact k05 (z:=q) AH L H I E K P (ugA q bad) V A B C (ues q fee neg) D M _X Q _Z AA BA AK AC _Y AF AD
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0e (z:=q) AB H I E F N O (ugS q bad) A B C S (uer q fee pos) D (ubz q pos) W Q T AK AQ
  ·exact k0f (z:=q) AB L H I E K P (ugS q bad) V A B C S (ues q fee neg) D M _X Q T AK AQ
 ·by_contra! bad
  have a9:20400<x 6:=lt_trans (by norm_num: (20400:ℚ)<21400) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0c (z:=q) L H I AT E K P AL F N O (uf9 q a9) A B C (uer q fee pos) D (ubz q pos) M AU W _Z J AI AA AE G AC _Y AF AD AY AS
  ·exact k0d (z:=q) L H I E K P (uf9 q a9) V A B C (ues q fee neg) D M _X Q _Z J AI AA AE G AC _Y AF AD
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k08 (z:=q) U (JoS q bad) H I E F N O A B C S (uer q fee pos) D (ubz q pos) W Q J T G R
  ·exact k09 (z:=q) U (JoS q bad) H I E K P F N O A B C S (ues q fee neg) D M Q J T G R
 ·exact paidArea
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0i (z:=q) AG U L H I E F N O (ugL q bad) A B C S (uer q fee pos) D (ubz q pos) W J AE G
  ·exact k0j (z:=q) AG U L H I E K P (ugL q bad) V A B C S (ues q fee neg) D M _X Q J AE G
 ·by_contra! bad
  have a8:106850+z<x 1+(x 4+x 5):=lt_trans (by linarith only:106850+z<110000+z) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0a (z:=q) U H I E F N O (ugK q a8) A B C S (uer q fee pos) D (ubz q pos) W Q J T G R
  ·exact k0b (z:=q) U H I E K P F N O (ugK q a8) A B C S (ues q fee neg) D M Q J T G R
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0o (z:=q) U H I K F N O (ugJ q bad) A B C S (uer q fee pos) D (ubz q pos) Q J T G R
  ·exact k0p (z:=q) U H I E K P F N O (ugJ q bad) A B C S (ues q fee neg) D M Q J T G R
 ·by_contra! bad
  have a7:343800<x 1+3*(x 4+x 5):=by linear_combination bad+paidArea
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0g (z:=q) AB AH L H I AT E K P AL F N O (ugC q a7) A B C (uer q fee pos) D (ubz q pos) M AU W _Z J AA AJ G _Y AF AD AX AS
  ·exact k0h (z:=q) AB AH L H I E K P F (ugC q a7) V A B C (ues q fee neg) D M _X Q _Z J AA AJ G _Y AF AD
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0k (z:=q) AV AP L E K P F N O (ugE q bad) A B C (uer q fee pos) D (ubz q pos) M J AI G R
  ·exact k0l (z:=q) AV AP L K AM F (ugE q bad) V A B C (ues q fee neg) D M AN _X J AI BB G R
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact YU6 (z:=q) AO AB L E K P F N O (ugB q bad) A B C (uer q fee pos) D (ubz q pos) M T G R AW
  ·exact YU7 (z:=q) AO AB L E K AL AM F (ugB q bad) V A B C (ues q fee neg) M AN _X AZ T G R AW
 ·by_contra! bad
  have ab:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k0m (z:=q) L H I E F N O (ulD q ab) A B C (uer q fee pos) D (ubz q pos) W _Z J AA AJ AE AC _Y AR
  ·exact k0n (z:=q) AB L H I E K (ulD q ab) V A B C (ues q fee neg) D W _X Q _Z J AA AJ AE G BC AC _Y AR AD
 ·by_contra! bad
  obtain ⟨ai,aj⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k06 (z:=q) AG U L E K P F N O (umf q aj) (ugj q ai) A B C (uer q fee pos) D (ubz q pos) M J G R
  ·exact k07 (z:=q) AG U L E P AM F (umf q aj) (ugj q ai) V A B C (ues q fee neg) D M AN _X J T G R
theorem kYo {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (a8:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:J4M x)
 (w:uiR .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have AS:=JrI q gate.crossFour73
 have D:=JsE q triple
 have A:=udf q b.p15
 have _Z:=ue8 q r.r3
 have E:=udr q b.p10
 have Q:=ud8 q r.r0
 have AB:=uen q r.r4
 have R:=ueo q b.p11
 have F:=ueR q b.p17
 have I:=ueE q r.r6
 have G:=ume q cut
 have O:=uph q mn
 have N:=usm q cutX
 have V:=uej q band.cc
 have B:=udW q r.dn
 have AX:=uf5 q r.tn
 have AC:=ugu q r.ht
 have J:=udy q r.un
 have AM:=ujs q r.ixn
 have AN:=ufd q r.ha
 have W:=ueb q band.cap
 have AO:=ufe q r.sn
 have C:=udX q b.p9
 have K:=udY q b.p16
 have S:=ud3 q b.p8
 have T:=ueI q band.xx
 have AE:=ueC q b.p14
 have AF:=uqA q b.hz
 have L:=udh q b.n0
 have U:=ueh q b.n1
 have H:=udt q b.n3
 have AG:=Jos q gate.extra359
 have _X:=JjU q gate.extra376
 have M:=kAp q prices
 have AH:=kBn q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8S (z:=q) AS D A _Z E AB G O N (ugD q bad) B AC J W (uer q fee pos) C (ubz q pos) L U AG M
  ·exact k8T (z:=q) AS D A _Z Q AB I G (ugD q bad) V B AC J AN W AO (ues q fee neg) C K T L U AG M
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8O (z:=q) D A E R F G N (ugb q bad) B AX J W (uer q fee pos) C S T U H _X M AH
  ·exact k8P (z:=q) D A E R F I (ugb q bad) V B AX J AM (ues q fee neg) C K T AE AF U H _X M AH
 ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
  have mn:=band.mn
  norm_num at mn
  have cut:=band.cutAll73 (by decide)
  norm_num at cut
  have cutX:=(band.cut64x73 rfl).2
  have triple:=band.triple64x73 rfl
  have BI:=Jg3 q gate.short41b
  have D:=JsE q triple
  have A:=udf q b.p15
  have E:=udr q b.p10
  have R:=ueo q b.p11
  have F:=ueR q b.p17
  have I:=ueE q r.r6
  have G:=ume q cut
  have O:=uph q mn
  have N:=usm q cutX
  have V:=uej q band.cc
  have B:=udW q r.dn
  have J:=udy q r.un
  have AM:=ujs q r.ixn
  have C:=udX q b.p9
  have K:=udY q b.p16
  have AP:=uiN q b.p16
  have S:=ud3 q b.p8
  have T:=ueI q band.xx
  have AE:=ueC q b.p14
  have AF:=uqA q b.hz
  have L:=udh q b.n0
  have U:=ueh q b.n1
  have H:=udt q b.n3
  have _X:=JjU q gate.extra376
  have M:=kAp q prices
  have AH:=kBn q prices
  have AI:=kBo q prices
  have P:=kAY q prices
  have BA:=kBq q prices
  have AK:=kAZ q prices
  have BB:=kBr q prices
  have BC:=kBs q prices
  have BK:=kBt q prices
  have BL:=kBx q prices
  have AQ:=kBu q prices
  have BM:=kBy q prices
  have BN:=kBz q prices
  have BO:=kBv q prices
  have _Y:=JQQ q band
  have BE:=JrF q geo.tr.1
  have AL:=JsF q geo.tr.2
  have AA:=JY7 q band
  intro hd ht hu hi
  by_contra a7
  obtain ⟨h1,h2⟩:=not_or.mp a7
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8U (z:=q) D A E R F G O N B J (uer q fee pos) C (ubz q pos) AP S AF L U H M P BA AK BB BC AA _Y BE AL (JXV q ⟨ht,bad⟩)
  ·exact k8V (z:=q) BI D A E R F I V B J AM (ues q fee neg) C K T AE AF U H _X M AH AI P BA BB BC BK BL AQ BM BN BO AA _Y (Joo q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have AT:=Jli q failB
   have BJ:=JsC q fit.area
   have D:=JsE q triple
   have A:=udf q b.p15
   have _Z:=ue8 q r.r3
   have E:=udr q b.p10
   have BF:=JZQ q r.r1
   have BG:=ug9 q b.p12
   have Q:=ud8 q r.r0
   have AB:=uen q r.r4
   have F:=ueR q b.p17
   have I:=ueE q r.r6
   have BH:=uk5 q r.r7
   have G:=ume q cut
   have O:=uph q mn
   have N:=usm q cutX
   have AU:=uft q a8
   have V:=uej q band.cc
   have B:=udW q r.dn
   have AV:=uiY q bound
   have AW:=uid q gm
   have AN:=ufd q r.ha
   have AD:=ug3 q jn
   have AY:=umJ q ln
   have AZ:=uge q lm
   have AO:=ufe q r.sn
   have C:=udX q b.p9
   have K:=udY q b.p16
   have AP:=uiN q b.p16
   have S:=ud3 q b.p8
   have T:=ueI q band.xx
   have AE:=ueC q b.p14
   have L:=udh q b.n0
   have H:=udt q b.n3
   have AG:=Jos q gate.extra359
   have _X:=JjU q gate.extra376
   have M:=kAp q prices
   have P:=kAY q prices
   have AJ:=kBp q prices
   have AK:=kAZ q prices
   have AQ:=kBu q prices
   have BD:=JQD q geo.tr.1
   have _Y:=JQQ q band
   have AL:=JsF q geo.tr.2
   have AA:=JY7 q band
   by_contra! bad
   obtain ⟨a7,bad1,aj,ai,bad4,bad5,a9,ab⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8W (z:=q) (JQJ q ai) (Jss q a9) (Jsw q ab) AT D A _Z E BF BG Q AB F I BH G O N AU B AV AW AN AD AY AZ AO (uer q fee pos) C (ubz q pos) K AP L H M P AK AA _Y BD AL
   ·exact k8X (z:=q) (JQJ q ai) (JXI q aj) (JXA q a7) (Jss q a9) (Jsw q ab) AT BJ D A _Z E Q AB F I G AU V B AV AW AD AY AZ (ues q fee neg) C K S T AE L H AG _X M P AJ AK AQ AA _Y
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have AR:=JrN q gate.crossFour68
   have D:=JsE q triple
   have A:=udf q b.p15
   have E:=udr q b.p10
   have Q:=ud8 q r.r0
   have R:=ueo q b.p11
   have F:=ueR q b.p17
   have I:=ueE q r.r6
   have G:=ume q cut
   have O:=uph q mn
   have N:=usm q cutX
   have B:=udW q r.dn
   have AC:=ugu q r.ht
   have J:=udy q r.un
   have AD:=ug3 q jn
   have W:=ueb q band.cap
   have C:=udX q b.p9
   have K:=udY q b.p16
   have S:=ud3 q b.p8
   have L:=udh q b.n0
   have H:=udt q b.n3
   have AI:=kBo q prices
   have P:=kAY q prices
   have AJ:=kBp q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact k8Q (z:=q) AR D A E Q F I G O N (ugM q bad) B AC J AD W (uer q fee pos) C K S L H AI P AJ
   ·exact k8R (z:=q) AR D A E Q R F I G O N (ugM q bad) B AC J AD W (ues q fee neg) C K L H AI P AJ
end ProximityPrize.SubmissionBinaryLower.ucl
