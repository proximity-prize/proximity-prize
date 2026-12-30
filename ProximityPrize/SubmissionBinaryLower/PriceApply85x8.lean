import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x13
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x17
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x18
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x19
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceLift85x0
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x2
import ProximityPrize.SubmissionBinaryLower.PriceLift85x3
import ProximityPrize.SubmissionBinaryLower.PriceLift85x4
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.PriceLift85x6
import ProximityPrize.SubmissionBinaryLower.PriceLift85x7
import ProximityPrize.SubmissionBinaryLower.PriceLift85x8
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.MY BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem AAl (d:Ka) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem S0R {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 512 d ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 512 d C S74 ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 512 d C ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using Ww
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=BJq q gate.AY1
 have _g0:=Avh q gate.APS
 have _g1:=Ah4 q gate.AMw
 have _g2:=Cp5 q gate.BTg
 have _g3:=ALT q gate.AEZ
 have _g4:=BCf q gate.AP7
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have a9:=Aso q gate.AOL
 have e4:=Ac7 q gate.AMo
 have e5:=ALT q gate.AEZ
 have d4:=A5e q gate.ATI
 have e2:=ATK q gate.AAk
 have d8:=A4G q gate.AM3
 have d3:=BK7 q AWJ
 have c1:=udf q b.NI
 have c2:=udr q b.Nh
 have b0:=ueo q b.Ns
 have b9:=ueR q b.Oa
 have c9:=uiy q b.r0
 have e0:=uiz q b.r3
 have b1:=um3 q MG
 have b2:=un3 q mn
 have c3:=IAT q AFm
 have b3:=udW q (le_refl 0)
 have d1:=uf5 q (le_refl 0)
 have c5:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have c0:=ueb q LN.Kw
 have b5:=udX q b.p9
 have d0:=udY q b.Ox
 have c6:=ud3 q b.p8
 have e1:=uhS q b.PE
 have b8:=ueI q LN.xx
 have c4:=ueC q b.OY
 have d5:=ug5 q rfl
 have b6:=udh q b.n0
 have d7:=ueh q b.n1
 have c7:=udt q b.n3
 have e3:=IlT q _s
 have d6:=SIE q _s0 rfl
 have c8:=SIG q _s0
 have d2:=DUP q _s
 have d9:=Bzw q _s
 have b7:=uyu q _s
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl4 (z:=q) e2 c1 c2 b0 b9 b1 b2 (ugS q KG) (ujN q Qp pos) b3 b4 c0 b5 c6 c4 b6 c7 e3 b7
  .exact Jl5 (z:=q) e2 c1 c2 b0 b9 c9 b1 b2 (ugS q KG) (ujO q Qp neg) b3 b4 c0 b5 d0 c4 b6 c7 e3 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact RwY (z:=q) (ug9 q b.Tb) b9 (uiN q b.Ox) (ujf q b.PE) (u2A q RU.tr.1) _g4 d1 (CBH q _s) (HZB q _s0) d7 d3 (EHe q LN) d8 c1 c2 b0 b1 b2 c3 (uf9 q KG) (ujN q Qp pos) b3 c5 b4 c0 b5 (jF q pos) c6 b8 c4 b6 c8 b7
  .exact RwZ (z:=q) (OWv q rfl rfl (by simpa only [q,AAl] using Ww)) _g4 d1 (HZB q _s0) (CBH q _s) d7 c9 d3 d0 (EHe q LN) d8 c1 c2 b0 b9 b1 b2 c3 (uf9 q KG) (ujO q Qp neg) b3 c5 b4 c0 b5 c6 b8 c4 b6 c8 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl6 (z:=q) b9 (uiN q b.Ox) (CLr q RU.degrees.AHX rfl) (BYo q RU.tr.1) (BIb q RU.tr.2) _g d4 (AmE q KG) c1 c2 b0 b1 b2 (ujN q Qp pos) b3 c5 b4 c0 b5 (jF q pos) c6 b8 c4 b6 c7 d2 b7
  .exact Jl7 (z:=q) d3 d7 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g d4 (AmE q KG) c1 c2 b0 b9 c9 b1 b2 (ujO q Qp neg) b3 c5 b4 c0 b5 d0 b8 c4 b6 c7 d2 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rwc (z:=q) _g4 d3 b9 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (uiN q b.Ox) d5 (CBH q _s) (CLr q RU.degrees.AHX rfl) (DzH q LN) (BYo q RU.tr.1) (BIb q RU.tr.2) d8 c1 c2 b0 b1 b2 c3 (ujN q Qp pos) (ugA q KG) b3 d1 b4 c0 b5 (jF q pos) c6 b8 c4 b6 c8 b7
  .exact Rwd (z:=q) _g4 d3 c9 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) d0 d5 (CBH q _s) (DzH q LN) d8 c1 c2 b0 b9 b1 b2 c3 (ujO q Qp neg) (ugA q KG) b3 d1 b4 c0 b5 c6 b8 c4 b6 c8 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rwe (z:=q) (DUP q _s) (A0J q gate.AhO) d3 d1 d7 (CBH q _s) (HZB q _s0) _g1 _g (Dgr q LN) _g0 _g3 d4 c1 c2 b0 b9 b1 b2 c3 (ujN q Qp pos) (ugL q KG) b3 c5 b4 c0 b5 c6 b8 c4 b6 c8 b7
  .exact Rwf (z:=q) (DUP q _s) (A0J q gate.AhO) d3 c9 d1 d0 d7 (CBH q _s) (HZB q _s0) _g1 _g (Dgr q LN) _g0 _g3 d4 c1 c2 b0 b9 b1 b2 c3 (ujO q Qp neg) (ugL q KG) b3 c5 b4 c0 b5 c6 b8 c4 b6 c8 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl8 (z:=q) b9 (uiN q b.Ox) _g (usA q RU.tr.2) (u2A q RU.tr.1) (FmF q gate.FkE) _g2 d4 c1 c2 b0 b1 b2 (ujN q Qp pos) (ugK q KG) b3 c5 b4 c0 b5 (jF q pos) c6 b8 c4 b6 c7 d2 b7
  .exact Jl9 (z:=q) d7 (CqF q _s) (CBH q _s) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) d3 (EHe q LN) _g2 d4 c1 c2 b0 b9 c9 b1 b2 (ujO q Qp neg) (ugK q KG) b3 c5 b4 c0 b5 d0 b8 c4 b6 c7 d2 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmA (z:=q) d3 b9 d7 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g d4 c1 c2 b0 b1 b2 (ujN q Qp pos) (ugJ q KG) b3 c5 b4 c0 b5 (jF q pos) c6 b8 c4 b6 c7 d2 b7
  .exact JmB (z:=q) d3 d7 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g _g0 d4 c1 c2 b0 b9 c9 b1 b2 (ujO q Qp neg) (ugJ q KG) b3 c5 b4 c0 b5 d0 b8 c4 b6 c7 d2 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rwg (z:=q) d8 c1 c2 b0 b1 b2 c3 (ujN q Qp pos) (ugC q KG) b3 d1 b4 c0 b5 (jF q pos) c6 b8 c4 b6 c8 b7
  .exact Rwh (z:=q) d8 c1 c2 b0 b9 c9 b1 b2 c3 (ujO q Qp neg) (ugC q KG) b3 d1 b4 c0 b5 d0 b8 c4 b6 c8 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rwj (z:=q) d3 d2 (CBH q _s) d4 b0 b9 c9 b1 b2 c3 (ujN q Qp pos) (ugE q KG) b3 b4 c0 b5 (jF q pos) d0 b8 d5 b6 c7 d6 c8 d9 b7
  .exact Rwk (z:=q) d3 d2 (CBH q _s) d4 b0 b9 c9 e0 b1 b2 c3 (ujO q Qp neg) (ugE q KG) b3 b4 c0 b5 d0 e1 b8 d5 b6 c7 d6 c8 d9 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact R1F (z:=q) d1 e4 e2 d3 c1 c2 b0 b9 c9 b1 b2 c3 (ujN q Qp pos) (ugB q KG) b3 b4 b5 d0 b8 d5 b6 c7 d6 d9 b7
  .exact R1G (z:=q) d1 e4 e2 d3 b0 b9 c9 e0 b1 b2 c3 (ujO q Qp neg) (ugB q KG) b3 b4 b5 d0 e1 b8 d5 b6 c7 d6 d9 b7
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rwl (z:=q) b9 (CqF q _s) b7 (B9C q AQd) (BYn q AQ9) d1 d3 (CBH q _s) (FoP q _s1) (A4F q b.n3 ARS) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 d8 c1 c2 b0 b1 b2 c3 (ujN q Qp pos) (Atx q b.n3 AQd) b3 c5 b4 b5 (jF q pos) c6 b8 d5 b6 d7 d6 c8
  .exact Rwm (z:=q) (CqF q _s) b7 (B9C q AQd) (BYn q AQ9) d1 d3 (CBH q _s) (FoP q _s1) (A4F q b.n3 ARS) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 d8 c1 c2 b0 b9 b1 b2 c3 (ujO q Qp neg) (Atx q b.n3 AQd) b3 c5 b4 b5 c6 b8 d5 b6 d7 d6 c8
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rwn (z:=q) c0 c6 d2 (CBH q _s) d4 d3 b0 b9 c9 b1 b2 c3 (ujN q Qp pos) (ugj q AMA) b3 c5 b4 b5 (jF q pos) d0 b8 d5 b6 c7 d6 c8 b7
  .exact Rwo (z:=q) c0 d2 d9 (CBH q _s) d4 d3 b0 b9 c9 e0 b1 b2 c3 (ujO q Qp neg) (ugj q AMA) b3 c5 b4 b5 d0 e1 b8 d5 b6 c7 d6 c8 b7
theorem SRF {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 512 d ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 512 d C S74 ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 512 d C ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g1:=Ac7 q gate.AMo
 have g2:=ALT q gate.AEZ
 have e6:=ATK q gate.AAk
 have d0:=BK7 q AWJ
 have b0:=udf q b.NI
 have b8:=ue8 q r.r3
 have b5:=udr q b.Nh
 have g5:=ug9 q b.Tb
 have d1:=ud8 q r.r0
 have b9:=uen q r.r4
 have d7:=ueo q b.Ns
 have d8:=ueR q b.Oa
 have d9:=ueE q r.r6
 have b1:=um3 q MG
 have b2:=un3 q mn
 have c0:=IAT q AFm
 have e0:=uej q LN.cc
 have b4:=udW q r.dn
 have e7:=ujr q Ado
 have c7:=uf5 q r.tn
 have f3:=ugu q r.ht
 have c1:=udy q r.un
 have g8:=ujs q r.ixn
 have e1:=ufd q r.ha
 have c2:=ueb q LN.Kw
 have e2:=ufe q r.sn
 have b3:=udX q b.p9
 have e3:=udY q b.Ox
 have g9:=uiN q b.Ox
 have d5:=ud3 q b.p8
 have h0:=ujf q b.PE
 have c3:=ueI q LN.xx
 have c4:=ueC q b.OY
 have e8:=ug5 q rfl
 have c8:=udh q b.n0
 have b6:=ueh q b.n1
 have b7:=udt q b.n3
 have f5:=SIF q Ww
 have e9:=Mzu q Ww
 have f6:=Bzw q Mh
 have c9:=JoP q Ww
 have f0:=M03 q Ww
 have d6:=M06 q Ww
 have c5:=Joa q Ww
 have c6:=uyu q Mh
 have f7:=uml q RU.tr.1
 have e4:=SE5 q LN
 have f8:=FWu q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R6G (z:=q) (Ah4 q gate.AMw) (BW6 q gate.AfW) g2 (CBH q Mh) e4 g1 e6 d0 b0 b8 b9 b1 b2 (ujN q Qp pos) (AlP q mv.tn KG) f3 c1 e1 c2 e2 b3 (jF q pos) c8 b6 b7 f6
  .exact R6H (z:=q) (BW6 q gate.AfW) (CRB q gate.CRF) g2 (CBH q Mh) e0 e4 g1 e6 d0 b0 b8 d1 b9 d9 b1 b2 (ujO q Qp neg) (AlP q mv.tn KG) f3 c1 e1 c2 e2 b3 e3 c8 b6 b7 f6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R6I (z:=q) e6 b0 b5 d7 d8 b1 b2 (ugb q KG) (ujN q Qp pos) b4 e7 c2 b3 d5 c4 e8 b6 b7 c6
  .exact R6J (z:=q) e6 b0 b5 d7 d8 d9 b1 b2 (ugb q KG) (ujO q Qp neg) b4 c7 c1 g8 c2 b3 e3 c4 b6 b7 c6
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R6K (z:=q) (CBH q Mh) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) f7 _g0 e6 d0 b0 b5 g5 d7 d8 b1 b2 c0 (ujN q Qp pos) e0 b4 e7 c7 c1 b3 (jF q pos) g9 d5 h0 c3 e8 c8 b6 b7 f5 e9 c9 f0 d6 c5 c6 e4 f7 (uhm q ⟨ht,KG⟩)
  .exact R6L (z:=q) e7 c4 e8 (CBH q Mh) (LU7 q Ww) _g0 d0 b0 b5 d7 d8 b1 b2 c0 (ujO q Qp neg) b4 c7 c1 b3 d5 c3 b6 b7 f5 c9 d6 c5 c6 f8 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have e5:=AYa q failB
   have d0:=BK7 q AWJ
   have b0:=udf q b.NI
   have b8:=ue8 q r.r3
   have b5:=udr q b.Nh
   have d1:=ud8 q r.r0
   have b9:=uen q r.r4
   have b1:=um3 q MG
   have b2:=un3 q mn
   have c0:=IAT q AFm
   have g6:=ury q ri
   have d2:=uft q AIg
   have e0:=uej q LN.cc
   have b4:=udW q r.dn
   have f1:=uiY q bound
   have c7:=uf5 q r.tn
   have d3:=uiE q gn
   have f4:=ug3 q jn
   have c2:=ueb q LN.Kw
   have d4:=uge q lm
   have b3:=udX q b.p9
   have d5:=ud3 q b.p8
   have c3:=ueI q LN.xx
   have c4:=ueC q b.OY
   have b6:=ueh q b.n1
   have b7:=udt q b.n3
   have e9:=Mzu q Ww
   have c9:=JoP q Ww
   have f0:=M03 q Ww
   have d6:=M06 q Ww
   have c5:=Joa q Ww
   have f9:=SE6 q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6M (z:=q) (uk5 q r.r7) (uid q gm) (Agu q failB) (LU7 q Ww) (uml q RU.tr.1) (ug9 q b.Tb) c7 (uiN q b.Ox) (ujf q b.PE) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueE q r.r6) (ufd q r.ha) (ufe q r.sn) (udY q b.Ox) (udh q b.n0) (uml q RU.tr.1) (DPl q RU.tr.1) (A6b q AYq) (ArN q bad6) (Aru q bad7) e5 d0 b0 b8 b5 d1 b9 b1 b2 c0 (ujN q Qp pos) g6 d2 e0 b4 f1 d3 f4 d4 b3 d5 c3 c4 b6 b7 e9 c9 f0 d6 c5 f9
   .exact R6N (z:=q) (uid q gm) (Agu q failB) (A6b q AYq) e5 b0 b8 b5 b9 b1 b2 c0 (ujO q Qp neg) d2 b4 f1 c7 d3 f4 c2 d4 b3 (u6I q neg) c3 c4 b6 b7 d6 c5
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have e5:=AYa q failB
   have g3:=A4G q gate.AM3
   have d0:=BK7 q AWJ
   have g4:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have b8:=ue8 q r.r3
   have b5:=udr q b.Nh
   have d1:=ud8 q r.r0
   have b9:=uen q r.r4
   have d9:=ueE q r.r6
   have b1:=um3 q MG
   have b2:=un3 q mn
   have c0:=IAT q AFm
   have g7:=unh q r.bn
   have d2:=uft q AIg
   have b4:=udW q r.dn
   have f2:=ulq q jt
   have c1:=udy q r.un
   have d3:=uiE q gn
   have e1:=ufd q r.ha
   have c2:=ueb q LN.Kw
   have d4:=uge q lm
   have e2:=ufe q r.sn
   have b3:=udX q b.p9
   have e3:=udY q b.Ox
   have c3:=ueI q LN.xx
   have c4:=ueC q b.OY
   have c8:=udh q b.n0
   have c9:=JoP q Ww
   have c5:=Joa q Ww
   have c6:=uyu q Mh
   have g0:=SE7 q LN
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6O (z:=q) e5 g3 d0 g4 b0 b8 b5 b9 b1 b2 c0 (ujN q Qp pos) (ugM q KG) g7 d2 b4 f2 c1 d3 d4 b3 c3 c8 c9 c5 c6 g0
   .exact R6P (z:=q) e5 g3 g4 b0 b8 d1 b9 d9 b1 b2 c0 (ujO q Qp neg) (ugM q KG) d2 b4 f2 c1 d3 e1 c2 d4 e2 b3 e3 c3 c4 c8 c5 c6
theorem S0S {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 512 d ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 512 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 512 d C S74 ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 512 d C ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using Ww
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=BJq q gate.AY1
 have _g0:=Avh q gate.APS
 have _g1:=Cp5 q gate.BTg
 have _g2:=ALT q gate.AEZ
 have _g3:=u2A q RU.tr.1
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have a9:=Aso q gate.AOL
 have f1:=Ac7 q gate.AMo
 have f2:=ALT q gate.AEZ
 have d5:=A5e q gate.ATI
 have d7:=BCf q gate.AP7
 have e4:=ATK q gate.AAk
 have e5:=A4G q gate.AM3
 have d1:=BK7 q AWJ
 have c1:=udf q b.NI
 have c0:=udr q b.Nh
 have b6:=ueo q b.Ns
 have b9:=ueR q b.Oa
 have c6:=uiy q b.r0
 have e2:=uiz q b.r3
 have b0:=um3 q MG
 have b1:=un3 q mn
 have d8:=uej q LN.cc
 have b2:=udW q (le_refl 0)
 have d0:=uf5 q (le_refl 0)
 have d2:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c2:=ueb q LN.Kw
 have b4:=udX q b.p9
 have c7:=udY q b.Ox
 have d9:=uiN q b.Ox
 have d3:=ud3 q b.p8
 have e3:=uhS q b.PE
 have b7:=ueI q LN.xx
 have c3:=ueC q b.OY
 have c4:=ug5 q rfl
 have b5:=udh q b.n0
 have d6:=ueh q b.n1
 have c8:=udt q b.n3
 have e6:=IlT q _s
 have e7:=SHg q _s0 rfl
 have c5:=SH2 q _s0 rfl
 have e8:=SIq q _s1 rfl
 have d4:=DUP q _s
 have c9:=CBH q _s
 have b8:=uyu q _s
 have e9:=uws q RU.tr.1
 have e0:=usA q RU.tr.2
 have e1:=JnS q LN
 have f0:=Mya q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl4 (z:=q) e4 c1 c0 b6 b9 b0 b1 (ugS q KG) (ujN q Qp pos) b2 b3 c2 b4 d3 c3 b5 c8 e6 b8
  .exact Jl5 (z:=q) e4 c1 c0 b6 b9 c6 b0 b1 (ugS q KG) (ujO q Qp neg) b2 b3 c2 b4 c7 c3 b5 c8 e6 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rwp (z:=q) d7 (HYi q _s0) a9 e5 d1 c0 b9 b0 b1 (uf9 q KG) (ujN q Qp pos) b2 d0 d2 b3 b4 (jF q pos) d9 b7 c4 b5 d6 e7 c5 c9 e1 e9 e0
  .exact Rwq (z:=q) d7 (HYi q _s0) (IkJ q _s0) a9 e5 d1 c1 c0 b6 b9 c6 b0 b1 (uf9 q KG) (ujO q Qp neg) d8 b2 d0 d2 b3 b4 c7 b7 c4 b5 d6 e7 c5 c9 f0
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl6 (z:=q) b9 d9 (CLr q RU.degrees.AHX rfl) (BYo q RU.tr.1) (BIb q RU.tr.2) _g d5 (AmE q KG) c1 c0 b6 b0 b1 (ujN q Qp pos) b2 d2 b3 c2 b4 (jF q pos) d3 b7 c3 b5 c8 d4 b8
  .exact Jl7 (z:=q) d1 d6 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g d5 (AmE q KG) c1 c0 b6 b9 c6 b0 b1 (ujO q Qp neg) b2 d2 b3 c2 b4 c7 b7 c3 b5 c8 d4 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rwr (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (CqF q _s) (CLr q RU.degrees.AHX rfl) (DzH q LN) (BIb q RU.tr.2) b9 d9 e0 _g3 d1 c9 a9 d7 c1 c0 b6 b0 b1 (ujN q Qp pos) (ugA q KG) b2 d0 b3 c2 b4 (jF q pos) d3 b7 c3 c4 b5 c5 b8
  .exact Rws (z:=q) d8 (uqA q b.hz) (CqF q _s) (Dgr q LN) d1 c9 a9 d7 c1 c0 b6 b9 c6 b0 b1 (ujO q Qp neg) (ugA q KG) b2 d0 b3 c2 b4 c7 b7 c3 c4 b5 c5 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rwu (z:=q) (DUP q _s) (A0J q gate.AhO) (ug9 q b.Tb) b9 d9 (ujf q b.PE) (HYi q _s0) (IkJ q _s0) _g3 d8 e1 _g0 d0 d1 d6 _g2 d5 c1 c0 b6 b0 b1 (ujN q Qp pos) (ugL q KG) b2 b3 c2 b4 (jF q pos) d3 b7 c3 c4 b5 c5 c9 b8
  .exact Rwv (z:=q) (DUP q _s) (A0J q gate.AhO) (HYi q _s0) (IkJ q _s0) (Ah4 q gate.AMw) _g d8 e1 _g0 d0 d1 d6 _g2 d5 c1 c0 b6 b9 c6 b0 b1 (ujO q Qp neg) (ugL q KG) b2 b3 c2 b4 c7 b7 c3 c4 b5 c5 c9 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl8 (z:=q) b9 d9 _g e0 _g3 (FmF q gate.FkE) _g1 d5 c1 c0 b6 b0 b1 (ujN q Qp pos) (ugK q KG) b2 d2 b3 c2 b4 (jF q pos) d3 b7 c3 b5 c8 d4 b8
  .exact Jl9 (z:=q) d6 (CqF q _s) (CBH q _s) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) d1 (EHe q LN) _g1 d5 c1 c0 b6 b9 c6 b0 b1 (ujO q Qp neg) (ugK q KG) b2 d2 b3 c2 b4 c7 b7 c3 b5 c8 d4 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmA (z:=q) d1 b9 d6 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g d5 c1 c0 b6 b0 b1 (ujN q Qp pos) (ugJ q KG) b2 d2 b3 c2 b4 (jF q pos) d3 b7 c3 b5 c8 d4 b8
  .exact JmB (z:=q) d1 d6 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g _g0 d5 c1 c0 b6 b9 c6 b0 b1 (ujO q Qp neg) (ugJ q KG) b2 d2 b3 c2 b4 c7 b7 c3 b5 c8 d4 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rww (z:=q) c9 a9 d7 c1 c0 b6 b0 b1 (ujN q Qp pos) (ugC q KG) b2 d0 b3 c2 b4 (jF q pos) d3 b7 c3 c4 b5 c5 b8
  .exact Rwx (z:=q) d1 d8 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (CqF q _s) (DzH q LN) c9 a9 d7 c1 c0 b6 b9 c6 b0 b1 (ujO q Qp neg) (ugC q KG) b2 d0 b3 c2 b4 c7 b7 c3 c4 b5 c5 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rwy (z:=q) d4 (Bzw q _s) d5 d1 b6 b9 c6 b0 b1 (ujN q Qp pos) (ugE q KG) b2 b3 c2 b4 (jF q pos) c7 b7 c4 b5 c8 c5 c9 b8
  .exact Rwz (z:=q) d4 (Bzw q _s) d5 d1 b6 b9 c6 e2 b0 b1 (ujO q Qp neg) (ugE q KG) b2 b3 c2 b4 c7 e3 b7 c4 b5 c8 c5 c9 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2R (z:=q) d0 (Bzw q _s) f1 e4 d1 c1 c0 b6 b9 c6 b0 b1 (ujN q Qp pos) (ugB q KG) b2 b3 b4 c7 b7 c4 b5 d6 c8 c5 b8
  .exact R2S (z:=q) d0 (Bzw q _s) f1 e4 d1 b6 b9 c6 e2 b0 b1 (ujO q Qp neg) (ugB q KG) b2 b3 b4 c7 e3 b7 c4 b5 d6 c8 c5 b8
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rw0 (z:=q) b9 (CqF q _s) b8 (B9C q AQd) (BYn q AQ9) e5 d0 d1 (FoP q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 d7 c1 c0 b6 b0 b1 (Ji1 q AFm pos) (ujN q Qp pos) (A4F q b.n3 ARS) b2 d2 b3 b4 (jF q pos) d3 b7 c3 c4 b5 d6 c5 e8 c9
  .exact Rw1 (z:=q) (CqF q _s) b8 (B9C q AQd) (BYn q AQ9) e5 d0 d1 (FoP q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 d7 c1 c0 b6 b9 b0 b1 (Ji2 q AFm neg) (ujO q Qp neg) (A4F q b.n3 ARS) b2 d2 b3 b4 d3 b7 c3 c4 b5 d6 c5 e8 c9
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rw2 (z:=q) d3 d4 (by change q.dt<=0;norm_num[q]) d5 d1 b6 b9 c6 b0 b1 (ujN q Qp pos) (ugj q AMA) b2 b3 c2 b4 (jF q pos) c7 b7 c4 b5 c8 c5 c9 b8
  .exact Rw3 (z:=q) d4 (by change q.dt<=0;norm_num[q]) (Bzw q _s) d5 d1 b6 b9 c6 e2 b0 b1 (ujO q Qp neg) (ugj q AMA) b2 b3 c2 b4 c7 e3 b7 c4 b5 c8 c5 c9 b8
theorem SRG {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 512 d ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 512 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .WV db (2*dt+du) (back+Ov) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 512 d C S74 ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 512 d C ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g6:=Ac7 q gate.AMo
 have g7:=ALT q gate.AEZ
 have f4:=A5e q gate.ATI
 have d4:=ATK q gate.AAk
 have h8:=D1r q SP.size
 have c5:=BK7 q AWJ
 have f0:=urv q r.r2
 have b4:=udf q b.NI
 have c0:=ue8 q r.r3
 have d1:=udr q b.Nh
 have e5:=ug9 q b.Tb
 have d5:=ud8 q r.r0
 have c1:=uen q r.r4
 have e6:=ueo q b.Ns
 have d2:=ueR q b.Oa
 have c6:=ueE q r.r6
 have g9:=uk5 q r.r7
 have b0:=um3 q MG
 have b1:=un3 q mn
 have h3:=ury q ri
 have d7:=uej q LN.cc
 have b5:=udW q r.dn
 have f1:=ujr q Ado
 have e7:=uf5 q r.tn
 have f7:=ugu q r.ht
 have c2:=udy q r.un
 have f8:=ujs q r.ixn
 have c7:=ufd q r.ha
 have c8:=ueb q LN.Kw
 have c9:=ufe q r.sn
 have b2:=udX q b.p9
 have d0:=udY q b.Ox
 have e8:=uiN q b.Ox
 have d3:=ud3 q b.p8
 have f2:=ujf q b.PE
 have c3:=ueI q LN.xx
 have f3:=ug5 q rfl
 have b6:=udh q b.n0
 have b8:=ueh q b.n1
 have b3:=udt q b.n3
 have g0:=CqF q Mh
 have e0:=MzM q Ww
 have e1:=DUP q Mh
 have b9:=CBH q Mh
 have h5:=SJq q Ww
 have h6:=SJ0 q Ww
 have e2:=M0m q Ww
 have e3:=M0S q Ww
 have b7:=uyu q Mh
 have c4:=E16 q Mh
 have g1:=uml q RU.tr.1
 have e4:=GBU q LN
 have h7:=CUN q RU.tr.2
 have g4:=Dgr q LN
 have g5:=MyV q RU.tr.1
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact MxL (z:=q) (Ah4 q gate.AMw) (BW6 q gate.AfW) g7 (Bzw q Mh) e4 g6 d4 c5 b4 c0 c1 b0 b1 (ujN q Qp pos) (AlP q mv.tn KG) f7 c2 c7 c8 c9 b2 (jF q pos) b6 b8 b3 b9
  .exact MxM (z:=q) (BW6 q gate.AfW) (CRB q gate.CRF) g7 d7 (Bzw q Mh) e4 g6 d4 c5 b4 c0 d5 c1 c6 b0 b1 (ujO q Qp neg) (AlP q mv.tn KG) f7 c2 c7 c8 c9 b2 d0 b6 b8 b3 b9
 .by_contra! KG
  rcases WX with pos|neg
  .exact MxN (z:=q) d4 b4 d1 e6 d2 b0 b1 (ugb q KG) (ujN q Qp pos) b5 e7 c2 c8 b2 d3 b8 b3 b9 b7
  .exact MxO (z:=q) d4 b4 d1 e6 d2 c6 b0 b1 (ugb q KG) (ujO q Qp neg) b5 f1 e7 f8 c8 b2 d0 f3 b8 b3 b9 b7
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R6Q (z:=q) (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) (Bzw q Mh) (BMG q RU.tr.2) (FHC q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨⟨(HYy q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(HYz q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(HY0 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(HY1 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(HY2 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(HY3 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact (Or.inr (Or.inr (HY4 q J75 jf75 jp75)))) g1 (ALT q gate.AEZ) c5 f0 b4 d1 e5 e6 d2 b0 b1 (Ji1 q AFm pos) (ujN q Qp pos) h3 d7 b5 f1 e7 c2 b2 (jF q pos) e8 d3 f2 c3 f3 b6 b8 b3 g0 e0 e1 b9 h5 h6 e2 e3 b7 c4 g4 g1 (uhm q ⟨ht,KG⟩)
  .exact R6R (z:=q) (LGE q Mh) (HSh q Mh) (uiz q b.r3) (by change (q.LU+((-1)*q.KN+(-2)*q.La))<=0;dsimp only [q];linarith only [b.PE]) (uwd q b.r2) (FHC q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨⟨(HYy q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(HYz q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(HY0 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(HY1 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(HY2 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(HY3 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact (Or.inr (Or.inr (HY4 q J75 jf75 jp75)))) (uiy q b.r0) (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) d3 (ueC q b.OY) (Bzw q Mh) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(LNN q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LNO q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d=>exact (Or.inr (Or.inl ⟨(LNP q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LNQ q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact (Or.inr (Or.inr (LNR q J75 jf75 jp75)))) f4 h8 c5 b4 d1 e5 e6 d2 c6 g9 b0 b1 (Ji2 q AFm neg) (ujO q Qp neg) d7 b5 f1 e7 c2 f8 b2 d0 e8 c3 f3 b6 b8 b3 g0 e0 e1 b9 e2 e3 b7 c4 e4 g5 h7 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have f4:=A5e q gate.ATI
   have e9:=AYa q failB
   have c5:=BK7 q AWJ
   have f0:=urv q r.r2
   have b4:=udf q b.NI
   have c0:=ue8 q r.r3
   have g8:=uz4 q r.r5
   have e5:=ug9 q b.Tb
   have d5:=ud8 q r.r0
   have c1:=uen q r.r4
   have d2:=ueR q b.Oa
   have c6:=ueE q r.r6
   have b0:=um3 q MG
   have b1:=un3 q mn
   have d6:=uft q AIg
   have d7:=uej q LN.cc
   have b5:=udW q r.dn
   have f5:=uiY q bound
   have h4:=uid q gm
   have d8:=uiE q gn
   have c7:=ufd q r.ha
   have f9:=ug3 q jn
   have d9:=uge q lm
   have c9:=ufe q r.sn
   have b2:=udX q b.p9
   have d0:=udY q b.Ox
   have e8:=uiN q b.Ox
   have d3:=ud3 q b.p8
   have f2:=ujf q b.PE
   have c3:=ueI q LN.xx
   have b6:=udh q b.n0
   have b8:=ueh q b.n1
   have b3:=udt q b.n3
   have e0:=MzM q Ww
   have e1:=DUP q Mh
   have b9:=CBH q Mh
   have e2:=M0m q Ww
   have e3:=M0S q Ww
   have b7:=uyu q Mh
   have c4:=E16 q Mh
   have e4:=GBU q LN
   have g2:=uqG q RU.tr.1
   have g3:=FWu q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6S (z:=q) (Ayw q failB) (uf5 q r.tn) (Agu q failB) (Aru q bad7) (Bzw q Mh) (BMG q RU.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨⟨(HYy q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(HYz q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(HY0 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(HY1 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(HY2 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(HY3 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact (Or.inr (Or.inr (HY4 q J75 jf75 jp75)))) (LTq q Ww) (A6b q AYq) f4 e9 c5 f0 c0 g8 e5 c1 d2 b0 b1 (Ji1 q AFm pos) (ujN q Qp pos) d6 b5 f5 h4 d8 c7 f9 d9 c9 b2 (jF q pos) e8 d3 f2 c3 b6 b8 b3 e0 e1 b9 e2 e3 b7 c4 g3 g2
   .exact R6T (z:=q) (Ayw q failB) (BJq q gate.AY1) (IbF q Mh) (HSh q Mh) (OLt q Ww) (Fnz q LN) (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (Agu q failB) (Aru q bad7) (uf5 q r.tn) (Bzw q Mh) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨⟨(HYy q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(HYz q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(HY0 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(HY1 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(HY2 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(HY3 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact (Or.inr (Or.inr (HY4 q J75 jf75 jp75)))) (udr q b.Nh) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (ArN q bad6) (ueC q b.OY) (LTq q Ww) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(LNN q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LNO q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d=>exact (Or.inr (Or.inl ⟨(LNP q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LNQ q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact (Or.inr (Or.inr (LNR q J75 jf75 jp75)))) (A6b q AYq) e9 c5 b4 c0 d5 c1 c6 b0 b1 (Ji2 q AFm neg) (ujO q Qp neg) d6 d7 b5 f5 d8 c7 f9 d9 c9 b2 d0 d3 c3 b6 b8 b3 e0 e1 b9 e2 e3 b7 c4 e4
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have e9:=AYa q failB
   have d4:=ATK q gate.AAk
   have c5:=BK7 q AWJ
   have b4:=udf q b.NI
   have c0:=ue8 q r.r3
   have d1:=udr q b.Nh
   have d5:=ud8 q r.r0
   have c1:=uen q r.r4
   have c6:=ueE q r.r6
   have b0:=um3 q MG
   have b1:=un3 q mn
   have h0:=Mtc q le
   have d6:=uft q AIg
   have b5:=udW q r.dn
   have f6:=ulq q jt
   have c2:=udy q r.un
   have d8:=uiE q gn
   have c7:=ufd q r.ha
   have c8:=ueb q LN.Kw
   have d9:=uge q lm
   have c9:=ufe q r.sn
   have b2:=udX q b.p9
   have d0:=udY q b.Ox
   have c3:=ueI q LN.xx
   have b6:=udh q b.n0
   have b3:=udt q b.n3
   have b7:=uyu q Mh
   have c4:=E16 q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6U (z:=q) e9 d4 c5 b4 c0 d1 c1 b0 b1 (ujN q Qp pos) h0 (ugM q KG) d6 b5 f6 c2 d8 c8 d9 b2 c3 b6 b3 b7 c4
   .exact R6V (z:=q) e9 d4 c5 b4 c0 d5 c1 c6 b0 b1 (ujO q Qp neg) (ugM q KG) d6 b5 f6 c2 d8 c7 c8 d9 c9 b2 d0 c3 b6 b3 b7 c4
theorem S0T {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 512 d ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 512 d C S74 ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 512 d C ->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using Ww
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=BJq q gate.AY1
 have _g0:=Avh q gate.APS
 have _g1:=Ah4 q gate.AMw
 have _g2:=Cp5 q gate.BTg
 have _g3:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have a9:=Aso q gate.AOL
 have f4:=Ac7 q gate.AMo
 have f5:=ALT q gate.AEZ
 have d5:=A5e q gate.ATI
 have d7:=BCf q gate.AP7
 have e6:=ATK q gate.AAk
 have e7:=A4G q gate.AM3
 have d2:=BK7 q AWJ
 have c2:=udf q b.NI
 have c0:=udr q b.Nh
 have b7:=ueo q b.Ns
 have b9:=ueR q b.Oa
 have c6:=uiy q b.r0
 have e4:=uiz q b.r3
 have b0:=um3 q MG
 have b1:=un3 q mn
 have e8:=ury q ri
 have d8:=uej q LN.cc
 have b2:=udW q (le_refl 0)
 have d0:=uf5 q (le_refl 0)
 have d1:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c1:=ueb q LN.Kw
 have b4:=udX q b.p9
 have c7:=udY q b.Ox
 have d9:=uiN q b.Ox
 have d3:=ud3 q b.p8
 have e5:=uhS q b.PE
 have b8:=ueI q LN.xx
 have c3:=ueC q b.OY
 have c4:=ug5 q rfl
 have e9:=uqA q b.hz
 have b5:=udh q b.n0
 have d6:=ueh q b.n1
 have c8:=udt q b.n3
 have f0:=IlT q _s
 have e0:=SHd q _s0 rfl
 have c5:=SH5 q _s0 rfl
 have d4:=DUP q _s
 have c9:=CBH q _s
 have b6:=uyu q _s
 have f1:=uws q RU.tr.1
 have e1:=usA q RU.tr.2
 have f2:=uvs q RU.tr.1
 have f3:=u0M q RU.tr.2
 have e2:=JnS q LN
 have e3:=Mya q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl4 (z:=q) e6 c2 c0 b7 b9 b0 b1 (ugS q KG) (ujN q Qp pos) b2 b3 c1 b4 d3 c3 b5 c8 f0 b6
  .exact Jl5 (z:=q) e6 c2 c0 b7 b9 c6 b0 b1 (ugS q KG) (ujO q Qp neg) b2 b3 c1 b4 c7 c3 b5 c8 f0 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rv4 (z:=q) b7 c6 c7 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩) | z=>exact (Or.inr ⟨(FoX q J75 jf75 (by simpa only [q,AAl] using jp75)),(FoY q J75 jf75 (by simpa only [q,AAl] using jp75))⟩)) d7 c3 (IFK q _s0) a9 e7 d2 c0 b9 b0 b1 (uf9 q KG) (ujN q Qp pos) b2 d0 d1 b3 b4 (jF q pos) d9 b8 c4 b5 d6 e0 c5 c9 b6 e2 f2 e1
  .exact Rv5 (z:=q) d7 (Fnz q LN) c3 d3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩) | z=>exact (Or.inr ⟨(FoX q J75 jf75 (by simpa only [q,AAl] using jp75)),(FoY q J75 jf75 (by simpa only [q,AAl] using jp75))⟩)) (IFK q _s0) a9 e7 d2 c2 c0 b7 b9 c6 b0 b1 (uf9 q KG) (ujO q Qp neg) d8 b2 d0 d1 b3 b4 c7 b8 c4 b5 d6 e0 c5 c9 b6 e3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl6 (z:=q) b9 d9 (CLr q RU.degrees.AHX rfl) (BYo q RU.tr.1) (BIb q RU.tr.2) _g d5 (AmE q KG) c2 c0 b7 b0 b1 (ujN q Qp pos) b2 d1 b3 c1 b4 (jF q pos) d3 b8 c3 b5 c8 d4 b6
  .exact Jl7 (z:=q) d2 d6 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g d5 (AmE q KG) c2 c0 b7 b9 c6 b0 b1 (ujO q Qp neg) b2 d1 b3 c1 b4 c7 b8 c3 b5 c8 d4 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rv6 (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (CqF q _s) (CLr q RU.degrees.AHX rfl) (DzH q LN) (BIb q RU.tr.2) b9 d9 e1 (u2A q RU.tr.1) d2 c9 a9 d7 c2 c0 b7 b0 b1 (ujN q Qp pos) (ugA q KG) b2 d0 b3 c1 b4 (jF q pos) d3 b8 c3 c4 b5 c5 b6
  .exact Rv7 (z:=q) d8 e9 (CqF q _s) (Dgr q LN) d2 c9 a9 d7 c2 c0 b7 b9 c6 b0 b1 (ujO q Qp neg) (ugA q KG) b2 d0 b3 c1 b4 c7 b8 c3 c4 b5 c5 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rv8 (z:=q) (DUP q _s) (A0J q gate.AhO) _g1 _g _g0 d0 c3 d6 d8 e3 _g3 d5 d2 c2 c0 b7 b0 b1 (ujN q Qp pos) (ugL q KG) b2 b3 c1 b4 (jF q pos) d3 b8 c4 b5 c5 c9 b6
  .exact Rv9 (z:=q) (DUP q _s) (A0J q gate.AhO) _g1 _g (OOW q _s0) _g0 d0 c3 d6 d8 e2 _g3 d5 d2 c2 c0 b7 b9 c6 b0 b1 (ujO q Qp neg) (ugL q KG) b2 b3 c1 b4 c7 b8 c4 b5 c5 c9 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jl8 (z:=q) b9 d9 _g e1 (u2A q RU.tr.1) (FmF q gate.FkE) _g2 d5 c2 c0 b7 b0 b1 (ujN q Qp pos) (ugK q KG) b2 d1 b3 c1 b4 (jF q pos) d3 b8 c3 b5 c8 d4 b6
  .exact Jl9 (z:=q) d6 (CqF q _s) (CBH q _s) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) d2 (EHe q LN) _g2 d5 c2 c0 b7 b9 c6 b0 b1 (ujO q Qp neg) (ugK q KG) b2 d1 b3 c1 b4 c7 b8 c3 b5 c8 d4 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmA (z:=q) d2 b9 d6 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g d5 c2 c0 b7 b0 b1 (ujN q Qp pos) (ugJ q KG) b2 d1 b3 c1 b4 (jF q pos) d3 b8 c3 b5 c8 d4 b6
  .exact JmB (z:=q) d2 d6 (Bzw q _s) (BmF q gate.BmK) (DmV q rfl rfl (by simpa only [q,AAl] using Mh)) _g _g0 d5 c2 c0 b7 b9 c6 b0 b1 (ujO q Qp neg) (ugJ q KG) b2 d1 b3 c1 b4 c7 b8 c3 b5 c8 d4 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RwA (z:=q) c9 a9 d7 c2 c0 b7 b0 b1 (ujN q Qp pos) (ugC q KG) b2 d0 b3 c1 b4 (jF q pos) d3 b8 c3 c4 b5 c5 b6
  .exact RwB (z:=q) d2 d8 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (CqF q _s) (DzH q LN) c9 a9 d7 c2 c0 b7 b9 c6 b0 b1 (ujO q Qp neg) (ugC q KG) b2 d0 b3 c1 b4 c7 b8 c3 c4 b5 c5 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RwC (z:=q) d4 c9 (Bzw q _s) d5 d2 b7 b9 c6 b0 b1 (ujN q Qp pos) (ugE q KG) e8 b2 b3 c1 b4 (jF q pos) c7 b8 c4 b5 c8 c5 b6
  .exact RxE (z:=q) d4 c9 (Bzw q _s) d5 d2 b7 b9 c6 e4 b0 b1 (ujO q Qp neg) (ugE q KG) e8 b2 b3 c1 b4 c7 e5 b8 c4 b5 c8 c5 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2T (z:=q) c2 c0 d0 (Bzw q _s) f4 e6 d2 b7 b9 c6 b0 b1 (ujN q Qp pos) (ugB q KG) b2 d1 b3 b4 (jF q pos) c7 b8 c4 b5 c8 c5 b6
  .exact R2U (z:=q) d0 b4 (Bzw q _s) f4 e6 d2 b7 b9 c6 e4 b0 b1 (ujO q Qp neg) (ugB q KG) b2 d1 b3 c7 e5 b8 c4 e9 b5 c8 c5 b6
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact RxG (z:=q) (B9C q AQd) (BYn q AQ9) (A4F q b.n3 ARS) (Jtm q _s0) (FoP q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (CqF q _s) a9 d7 e7 d2 c0 b9 b0 b1 (ujN q Qp pos) (Atx q b.n3 AQd) b2 d0 d1 b3 c1 b4 (jF q pos) d9 b8 c4 b5 d6 e0 c5 c9 b6 e2 f1 f3
  .exact RxH (z:=q) (B9C q AQd) (BYn q AQ9) d7 (Jtm q _s0) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (FoP q _s1) (A4F q b.n3 ARS) (IFK q _s0) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (CqF q _s) a9 e7 d2 c2 c0 b7 b9 b0 b1 (ujO q Qp neg) (Atx q b.n3 AQd) d8 b2 d0 d1 b3 b4 d3 b8 c4 b5 d6 e0 c5 c9 b6 e3
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact RxI (z:=q) d3 d4 (by change q.dt<=0;norm_num[q]) d5 d2 b7 b9 c6 b0 b1 (ujN q Qp pos) (ugj q AMA) b2 b3 c1 b4 (jF q pos) c7 b8 c4 b5 c8 c5 c9 b6
  .exact RxJ (z:=q) d4 (by change q.dt<=0;norm_num[q]) (Bzw q _s) d5 d2 b7 b9 c6 e4 b0 b1 (ujO q Qp neg) (ugj q AMA) b2 b3 c1 b4 c7 e5 b8 c4 b5 c8 c5 c9 b6
theorem SRH {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 512 d ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip db (2*dt+du) (back+Ov) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 512 d C S74 ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 512 d C ->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=Aso q gate.AOL
 have g0:=Ac7 q gate.AMo
 have d7:=ATK q gate.AAk
 have d1:=BK7 q AWJ
 have b0:=udf q b.NI
 have c0:=ue8 q r.r3
 have b8:=udr q b.Nh
 have e6:=ug9 q b.Tb
 have c7:=ud8 q r.r0
 have c1:=uen q r.r4
 have d8:=ueo q b.Ns
 have d9:=ueR q b.Oa
 have c6:=ueE q r.r6
 have g3:=uk5 q r.r7
 have b1:=um3 q MG
 have b2:=un3 q mn
 have e2:=uej q LN.cc
 have b4:=udW q r.dn
 have e3:=ujr q Ado
 have e0:=uf5 q r.tn
 have f0:=ugu q r.ht
 have c2:=udy q r.un
 have f2:=ujs q r.ixn
 have d3:=ufd q r.ha
 have b5:=ueb q LN.Kw
 have d5:=ufe q r.sn
 have b3:=udX q b.p9
 have c3:=udY q b.Ox
 have f4:=uiN q b.Ox
 have c8:=ud3 q b.p8
 have g4:=ujf q b.PE
 have c4:=ueI q LN.xx
 have e4:=ug5 q rfl
 have b6:=udh q b.n0
 have c9:=ueh q b.n1
 have b9:=udt q b.n3
 have f6:=CqF q Mh
 have f7:=Jtm q Ww
 have c5:=Jnt q Ww
 have f8:=DUP q Mh
 have d0:=CBH q Mh
 have d6:=M0g q Ww
 have b7:=uyu q Mh
 have g6:=uml q RU.tr.1
 have g7:=CUN q RU.tr.2
 have f9:=FXA q RU.tr.1
 have e5:=FWu q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact MxL (z:=q) (Ah4 q gate.AMw) (BW6 q gate.AfW) _g (Bzw q Mh) (GBU q LN) g0 d7 d1 b0 c0 c1 b1 b2 (ujN q Qp pos) (AlP q mv.tn KG) f0 c2 d3 b5 d5 b3 (jF q pos) b6 c9 b9 d0
  .exact MxM (z:=q) (BW6 q gate.AfW) (CRB q gate.CRF) _g e2 (Bzw q Mh) (GBU q LN) g0 d7 d1 b0 c0 c7 c1 c6 b1 b2 (ujO q Qp neg) (AlP q mv.tn KG) f0 c2 d3 b5 d5 b3 c3 b6 c9 b9 d0
 .by_contra! KG
  rcases WX with pos|neg
  .exact MxN (z:=q) d7 b0 b8 d8 d9 b1 b2 (ugb q KG) (ujN q Qp pos) b4 e0 c2 b5 b3 c8 c9 b9 d0 b7
  .exact MxO (z:=q) d7 b0 b8 d8 d9 c6 b1 b2 (ugb q KG) (ujO q Qp neg) b4 e3 e0 f2 b5 b3 c3 e4 c9 b9 d0 b7
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R6W (z:=q) (uiy q b.r0) (u3s q ASk) c3 b9 (E16 q Mh) (BMG q RU.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) ABf),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) ABf),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩) | z=>exact (Or.inr ⟨(FoX q J75 jf75 jp75),(FoY q J75 jf75 jp75)⟩)) a9 d7 d1 b0 b8 e6 d8 d9 b1 b2 (ujN q Qp pos) e2 b4 e3 e0 c2 b3 (jF q pos) f4 c8 g4 c4 e4 b6 c9 f6 f7 c5 f8 d0 d6 b7 e5 g6 (uhm q ⟨ht,KG⟩)
  .exact R6X (z:=q) (uiy q b.r0) (unh q r.bn) b9 c8 (E16 q Mh) (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) ABf),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) ABf),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩) | z=>exact (Or.inr ⟨(FoX q J75 jf75 jp75),(FoY q J75 jf75 jp75)⟩)) d7 d1 b0 b8 e6 d8 d9 c6 g3 b1 b2 (ujO q Qp neg) e2 b4 e3 e0 c2 f2 b3 c3 f4 c4 e4 b6 c9 f6 f7 c5 f8 d0 d6 b7 e5 f9 g7 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have e1:=AYa q failB
   have d1:=BK7 q AWJ
   have b0:=udf q b.NI
   have c0:=ue8 q r.r3
   have b8:=udr q b.Nh
   have c7:=ud8 q r.r0
   have c1:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um3 q MG
   have b2:=un3 q mn
   have d2:=uft q AIg
   have b4:=udW q r.dn
   have e7:=uiY q bound
   have e8:=uid q gm
   have f3:=ug3 q jn
   have b5:=ueb q LN.Kw
   have d4:=uge q lm
   have b3:=udX q b.p9
   have c3:=udY q b.Ox
   have c8:=ud3 q b.p8
   have c4:=ueI q LN.xx
   have b6:=udh q b.n0
   have b9:=udt q b.n3
   have c5:=Jnt q Ww
   have d6:=M0g q Ww
   have b7:=uyu q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6Y (z:=q) (DUP q Mh) (BIZ q Aa6) (Ayw q failB) (BmF q gate.BmK) (IbF q Mh) (HSh q Mh) (BYo q RU.tr.1) (uz4 q r.r5) (uiE q gn) (CBH q Mh) (Agu q failB) (ueh q b.n1) (At0 q bad3) (E16 q Mh) (uf5 q r.tn) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (Aru q bad7) (ug9 q b.Tb) (ueR q b.Oa) (uiN q b.Ox) (ujf q b.PE) (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (ufd q r.ha) (ufe q r.sn) (uml q RU.tr.1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) ABf),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) ABf),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩) | z=>exact (Or.inr ⟨(FoX q J75 jf75 jp75),(FoY q J75 jf75 jp75)⟩)) c0 (ArN q bad6) (FWu q LN) (A6b q AYq) e1 d1 b0 b8 c7 c1 b1 b2 (ujN q Qp pos) d2 b4 e7 e8 f3 b5 d4 b3 (jF q pos) c8 c4 b6 b9 c5 d6 b7
   .exact R6Z (z:=q) (CqF q Mh) (DUP q Mh) (Ayw q failB) (BJq q gate.AY1) (A0J q gate.AhO) (LGE q Mh) (IbF q Mh) (HSh q Mh) (Agu q failB) (ueh q b.n1) (CBH q Mh) (E16 q Mh) (uej q LN.cc) (uf5 q r.tn) (At0 q bad3) (Aru q bad7) (FHC q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) ABf),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(Dnj q T75 (by dsimp only [q];linarith only[tc75]) ABf),(Dnk q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩) | z=>exact (Or.inr ⟨(FoX q J75 jf75 jp75),(FoY q J75 jf75 jp75)⟩)) c8 (ArN q bad6) (FWu q LN) (A6b q AYq) e1 d1 b0 c0 b8 c7 c1 c6 b1 b2 (ujO q Qp neg) d2 b4 e7 e8 f3 b5 d4 b3 c3 c4 b6 b9 c5 d6 b7
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have a9:=Aso q gate.AOL
   have e1:=AYa q failB
   have g1:=A4G q gate.AM3
   have g2:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have c0:=ue8 q r.r3
   have b8:=udr q b.Nh
   have c7:=ud8 q r.r0
   have c1:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um3 q MG
   have b2:=un3 q mn
   have d2:=uft q AIg
   have b4:=udW q r.dn
   have e9:=ulq q jt
   have c2:=udy q r.un
   have f1:=uiE q gn
   have d3:=ufd q r.ha
   have b5:=ueb q LN.Kw
   have d4:=uge q lm
   have d5:=ufe q r.sn
   have b3:=udX q b.p9
   have c3:=udY q b.Ox
   have c4:=ueI q LN.xx
   have f5:=ueC q b.OY
   have b6:=udh q b.n0
   have g5:=IFK q Ww
   have c5:=Jnt q Ww
   have b7:=uyu q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6a (z:=q) (uf5 q r.tn) d3 d5 (udt q b.n3) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change (23068672+((-12)*q.KW+((-44)*q.Kp+((-27)*q.KN+((-60)*q.Ku+(16*q.KV+((-22)*q.KL+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))<=0;dsimp only [q];unfold AfX at le;linarith only [le]) (E16 q Mh) a9 e1 g1 g2 b0 c0 b8 c1 b1 b2 (ujN q Qp pos) (ugM q KG) d2 b4 e9 c2 f1 b5 d4 b3 c4 f5 b6 g5 c5 b7
   .exact R6b (z:=q) e1 g1 g2 b0 c0 c7 c1 c6 b1 b2 (ujO q Qp neg) (ugM q KG) d2 b4 e9 c2 f1 d3 b5 d4 d5 b3 c3 c4 f5 b6 c5 b7
theorem S0U {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 64 d ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 64 d C S74 ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 64 d C ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using Ww
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=BCf q gate.AP7
 have _g0:=BrY q gate.Asj
 have _g1:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CWc rfl).2
 have triple:=LN.BmI rfl
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have e6:=ALT q gate.AEZ
 have d5:=Avh q gate.APS
 have d8:=A5e q gate.ATI
 have d9:=ATK q gate.AAk
 have e0:=A4G q gate.AM3
 have c3:=Bup q triple
 have c0:=udf q b.NI
 have c1:=udr q b.Nh
 have b0:=ueo q b.Ns
 have b1:=ueR q b.Oa
 have c8:=uiy q b.r0
 have e5:=uiz q b.r3
 have b2:=ume q MG
 have b8:=uph q mn
 have c2:=usm q AvK
 have b3:=IAL q AFm
 have e1:=uej q LN.cc
 have b4:=udW q (le_refl 0)
 have c6:=uf5 q (le_refl 0)
 have c4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have d4:=ueb q LN.Kw
 have b6:=udX q b.p9
 have c7:=udY q b.Ox
 have c5:=ud3 q b.p8
 have e2:=uhS q b.PE
 have e3:=ueI q LN.xx
 have c9:=ug5 q rfl
 have b7:=udh q b.n0
 have d0:=ueh q b.n1
 have d7:=udt q b.n3
 have d1:=GYA q _s0
 have e4:=Dnt q _s
 have d2:=LXH q _s0
 have d3:=Jtn q _s0 rfl
 have b9:=uwx q _s
 have d6:=HDF q _s
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxK (z:=q) c2 c6 b7 d1 (CWq q _s0) a8 d9 c3 c0 c1 b0 b1 b2 b8 b3 (ui2 q Qp pos) (ugS q KG) b4 c4 b5 d4 b6 c5 c9 d7 d3 b9
  .exact RxL (z:=q) e1 c6 e3 b7 d1 (CWq q _s0) a8 d9 c3 c0 c1 b0 b1 b2 b8 b3 (ui3 q Qp neg) (ugS q KG) b4 c4 b5 d4 b6 c5 c9 d7 d3 b9
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxM (z:=q) d0 (CBK q _s) (CWq q _s0) (BfV q LN) (BfW q LN) b8 _g (C6n q _s) e0 c3 c0 c1 b0 b1 b2 c2 b3 (ui2 q Qp pos) (uf9 q KG) b4 c4 b5 d4 b6 (jF q pos) c5 b7 d2 b9
  .exact RxN (z:=q) c2 d0 (CBK q _s) (CWq q _s0) (BfV q LN) (BfW q LN) c8 b8 _g c7 (C6n q _s) e0 c3 c0 c1 b0 b1 b2 b3 (ui3 q Qp neg) (uf9 q KG) e1 b4 c4 b5 d4 b6 c5 e3 b7 d2 b9
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxO (z:=q) d1 (CWq q _s0) d5 (AmE q KG) c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui2 q Qp pos) b4 c4 b5 b6 c5 c9 b7 d7 d3 b9 d6
  .exact RxP (z:=q) d1 (CWq q _s0) d5 (AmE q KG) c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui3 q Qp neg) b4 c4 b5 b6 c7 c9 b7 d7 d3 b9 d6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxR (z:=q) _g (CWq q _s0) a9 e0 c3 c0 c1 b0 b1 b2 b8 b3 (ui2 q Qp pos) (ugA q KG) b4 c6 b5 d4 b6 c5 c9 b7 d3 b9
  .exact RxS (z:=q) _g (CWq q _s0) a9 e0 c3 c0 c1 b0 b1 c8 b2 b8 b3 (ui3 q Qp neg) (ugA q KG) b4 c6 b5 d4 b6 c7 c9 b7 d3 b9
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxT (z:=q) (C6n q _s) (CBK q _s) (CWq q _s0) (CJl q LN) (Bo6 q LN) d5 (uoP q b.r1) c7 e2 d0 _g1 d8 c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui2 q Qp pos) (ugL q KG) b4 c6 b5 d4 b6 c5 b7 d2 b9
  .exact RxU (z:=q) c8 (C6n q _s) (CBK q _s) (CWq q _s0) (CJl q LN) (Bo6 q LN) d5 (uoP q b.r1) c7 e2 d0 _g1 d8 c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui3 q Qp neg) (ugL q KG) b4 c6 b5 d4 b6 c5 b7 d2 b9
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxV (z:=q) d8 (CWq q _s0) d5 c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui2 q Qp pos) (ugK q KG) b4 c4 b5 d4 b6 c5 c9 b7 d3 b9 d6
  .exact RxW (z:=q) d8 (CWq q _s0) d5 c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui3 q Qp neg) (ugK q KG) b4 c4 b5 d4 b6 c7 c9 b7 d3 b9 d6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxX (z:=q) d1 (CWq q _s0) d5 c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui2 q Qp pos) (ugJ q KG) b4 c4 b5 b6 c5 c9 b7 d7 d3 b9 d6
  .exact RxY (z:=q) d1 (CWq q _s0) d5 c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui3 q Qp neg) (ugJ q KG) b4 c4 b5 b6 c7 c9 b7 d7 d3 b9 d6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxZ (z:=q) b1 c2 c6 b9 (CBK q _s) (CWq q _s0) a9 d9 e0 c3 c0 c1 b0 b2 b8 b3 (ui2 q Qp pos) (ugC q KG) b4 c4 b5 b6 (jF q pos) c5 c9 b7 e4 d3
  .exact Rxa (z:=q) c6 e3 b9 (CBK q _s) (CWq q _s0) a9 d9 e0 c3 c0 c1 b0 b1 b2 b3 (ui3 q Qp neg) (ugC q KG) e1 b4 c4 b5 b6 c5 c9 b7 e4 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rxd (z:=q) d0 (CBK q _s) d5 d8 c3 b0 b1 c8 b2 b8 c2 b3 (ui2 q Qp pos) (ugE q KG) b4 b5 b6 (jF q pos) c7 b7 d1 e4 d2 b9
  .exact Rxe (z:=q) d0 (CBK q _s) d5 d8 c3 b0 b1 c8 e5 b2 b8 c2 b3 (ui3 q Qp neg) (ugE q KG) b4 b5 b6 c7 e2 b7 d1 e4 d2 b9
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2V (z:=q) (CBK q _s) d9 c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui2 q Qp pos) (ugB q KG) b4 c6 b5 b6 c7 b7 d0 d1 d2
  .exact R2W (z:=q) (CBK q _s) d9 c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui3 q Qp neg) (ugB q KG) b4 c6 b5 b6 c7 b7 d0 d1 d2
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rxf (z:=q) (BfN q ARS) (Foc q (by simpa only [q,mul_zero,add_zero] using Mh)) (LVE q (by simpa only [q,mul_zero,add_zero] using Ww)) _g0 _g c6 e1 (C6c q LN) b1 b9 a9 (CBK q _s) (FoQ q _s1) (A4F q b.n3 ARS) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d9 e0 c3 c0 c1 b0 b2 b8 c2 b3 (ui2 q Qp pos) (Atx q b.n3 AQd) b4 c4 b5 b6 (jF q pos) c5 b7 d0 d2
  .exact Rxg (z:=q) (BfN q ARS) _g0 (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (Foc q _s) c6 (LVE q _s0) (C6n q _s) (ueC q b.OY) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (Ijc q LN) (EHd q LN) b8 c2 b9 a9 (CBK q _s) (FoQ q _s1) (A4F q b.n3 ARS) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d9 e0 c3 c0 c1 b0 b1 b2 b3 (ui3 q Qp neg) (Atx q b.n3 AQd) e1 b4 c4 b5 b6 c5 e3 b7 d0 d2
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rxh (z:=q) c4 (CBK q _s) d6 c5 d0 d5 d8 c3 b0 b1 c8 b2 b8 c2 b3 (ui2 q Qp pos) (ugj q AMA) b4 c6 b5 b6 (jF q pos) c7 b7 d1 d2 b9
  .exact Rxj (z:=q) c4 (CBK q _s) d6 (uwd q b.r2) (uoP q b.r1) d0 d5 d8 c3 b0 b1 c8 e5 b2 b8 c2 b3 (ui3 q Qp neg) (ugj q AMA) b4 c6 b5 b6 c7 e2 b7 d1 d2 b9
theorem SRI {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 64 d ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 64 d C S74 ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 64 d C ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CWc rfl).2
 have triple:=LN.BmI rfl
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f7:=ALT q gate.AEZ
 have f4:=ATK q gate.AAk
 have c2:=Bup q triple
 have b0:=udf q b.NI
 have d4:=ue8 q r.r3
 have b4:=udr q b.Nh
 have c3:=ud8 q r.r0
 have d5:=uen q r.r4
 have d0:=ueo q b.Ns
 have d1:=ueR q b.Oa
 have b7:=ueE q r.r6
 have b1:=ume q MG
 have d2:=uph q mn
 have e0:=usm q AvK
 have b5:=IAL q AFm
 have c4:=uej q LN.cc
 have b6:=udW q r.dn
 have e1:=ujr q Ado
 have c7:=uf5 q r.tn
 have d6:=ugu q r.ht
 have c8:=udy q r.un
 have f5:=ujs q r.ixn
 have e7:=ufd q r.ha
 have c5:=ueb q LN.Kw
 have e9:=ufe q r.sn
 have b2:=udX q b.p9
 have b8:=udY q b.Ox
 have b9:=ud3 q b.p8
 have d8:=ueI q LN.xx
 have e2:=ug5 q rfl
 have c0:=udh q b.n0
 have d3:=ueh q b.n1
 have b3:=udt q b.n3
 have c9:=GYA q Ww
 have f0:=Dnt q Mh
 have f6:=LXH q Ww
 have e3:=Mz7 q Ww
 have c1:=uwx q Mh
 have d9:=IE5 q Ww
 have c6:=Jod q Ww
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R6c (z:=q) (Fki q gate.Fk8) _g0 c2 b0 d4 c3 d5 b7 b1 d2 e0 b5 (ui2 q Qp pos) (AlP q mv.tn KG) d6 c8 e7 c5 e9 b2 b8 c0 d3 b3 c9 c1
  .exact R6d (z:=q) (urv q mv.AAS.BgV) d1 b9 (ueC q mv.core.uii.OY) (Fki q gate.Fk8) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (HRr q LN) (BIb q RU.tr.2) _g0 c2 b0 d4 c3 d5 b7 b1 d2 e0 b5 (ui3 q Qp neg) (AlP q mv.tn KG) d6 c8 e7 c5 e9 b2 b8 c0 d3 b3 c9 c1
 .by_contra! KG
  rcases WX with pos|neg
  .exact R6e (z:=q) f4 c2 b0 b4 d0 d1 b1 d2 (ui2 q Qp pos) (ugb q KG) b6 e1 c7 c5 b2 b9 e2 d3 b3 c1
  .exact MxP (z:=q) f4 c2 b0 b4 d0 d1 b7 b1 d2 (ui3 q Qp neg) (ugb q KG) b6 e1 c7 f5 c5 b2 b8 e2 d3 b3 c1
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R6f (z:=q) (ug9 q mv.core.uii.Tb) (uwd q mv.core.uii.r2) d1 d2 (uiN q mv.core.uii.Ox) (C6n q Mh) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (BYo q RU.tr.1) (BIb q RU.tr.2) (CWq q Ww) c2 b0 b4 d0 b1 e0 b5 (ui2 q Qp pos) c4 b6 c7 c8 c5 b2 b9 d8 d3 b3 c9 f0 e3 c1 d9 c6 (uhm q ⟨ht,KG⟩)
  .exact R6g (z:=q) c0 c2 b0 b4 d0 d1 b1 b5 (ui3 q Qp neg) c4 b6 e1 c7 c8 b2 b9 d8 e2 d3 b3 c9 f0 f6 c1 d9 c6 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have triple:=LN.BmI rfl
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have f3:=AYa q failB
   have c2:=Bup q triple
   have b0:=udf q b.NI
   have d4:=ue8 q r.r3
   have b4:=udr q b.Nh
   have c3:=ud8 q r.r0
   have d5:=uen q r.r4
   have b7:=ueE q r.r6
   have b1:=ume q MG
   have b5:=IAL q AFm
   have e4:=uft q AIg
   have c4:=uej q LN.cc
   have b6:=udW q r.dn
   have e5:=uiY q bound
   have e6:=uid q gm
   have c7:=uf5 q r.tn
   have d7:=ug3 q jn
   have e8:=uge q lm
   have b2:=udX q b.p9
   have b8:=udY q b.Ox
   have b9:=ud3 q b.p8
   have d8:=ueI q LN.xx
   have c0:=udh q b.n0
   have b3:=udt q b.n3
   have c9:=GYA q Ww
   have e3:=Mz7 q Ww
   have d9:=IE5 q Ww
   have c6:=Jod q Ww
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6h (z:=q) (A6b q AYq) (Ayw q failB) (DZK q Mh) (LGr q Ww) (uz4 q r.r5) (uk5 q r.r7) (umJ q ln) (Agu q failB) (BIZ q Aa6) (Bxw q bad11) (uph q mn) (usm q AvK) (ArN q bad6) (Aru q bad7) (CWq q Ww) (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) (uwx q Mh) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) c3 b7 b8 (ueR q b.Oa) (uoP q b.r1) (C6c q LN) (ug9 q b.Tb) c7 b9 (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (ujr q Ado) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (DPl q RU.tr.1) (BLA q bad5) (At0 q bad3) f3 c2 b0 d4 b4 d5 b1 b5 (ui2 q Qp pos) e4 c4 b6 e5 e6 d7 e8 b2 d8 c0 b3 c9 e3 d9 c6
   .exact R6i (z:=q) (CBK q Mh) (uwx q Mh) (Ayw q failB) (LGr q Ww) (umJ q ln) (Agu q failB) (Bxw q bad11) (OLp q Ww) b4 c0 (ArN q bad6) (Aru q bad7) (CWq q Ww) (C6c q LN) (BLA q bad5) (At0 q bad3) f3 c2 b0 d4 c3 d5 b7 b1 b5 (ui3 q Qp neg) e4 c4 b6 e5 e6 c7 d7 e8 b2 b8 b9 d8 b3 c9 d9 c6
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have triple:=LN.BmI rfl
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have f2:=Ac7 q gate.AMo
   have c2:=Bup q triple
   have b0:=udf q b.NI
   have b4:=udr q b.Nh
   have c3:=ud8 q r.r0
   have d0:=ueo q b.Ns
   have d1:=ueR q b.Oa
   have b7:=ueE q r.r6
   have b1:=ume q MG
   have d2:=uph q mn
   have b5:=IAL q AFm
   have c4:=uej q LN.cc
   have b6:=udW q r.dn
   have d6:=ugu q r.ht
   have c8:=udy q r.un
   have d7:=ug3 q jn
   have c5:=ueb q LN.Kw
   have b2:=udX q b.p9
   have b8:=udY q b.Ox
   have b9:=ud3 q b.p8
   have c0:=udh q b.n0
   have b3:=udt q b.n3
   have f1:=SIX q Ww
   have c1:=uwx q Mh
   have c6:=Jod q Ww
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6j (z:=q) (ue8 q r.r3) (usm q AvK) (ufd q r.ha) (ufe q r.sn) (Dnt q Mh) (IE5 q Ww) (by change (-1)*q.back<=0;dsimp only [q];linarith only [mv.bn]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (CWq q Ww) (uen q r.r4) b7 (uft q AIg) c4 b8 (ueI q LN.xx) (ug5 q rfl) (GYA q Ww) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (Jtn q Ww rfl) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) f2 c2 b0 b4 c3 d0 d1 b1 d2 b5 (ui2 q Qp pos) (ugM q KG) b6 d6 c8 d7 c5 b2 b9 c0 b3 f1 c1 c6
   .exact R6k (z:=q) (ufd q r.ha) (ufe q r.sn) (Dnt q Mh) (IE5 q Ww) (by change (-1)*q.back<=0;dsimp only [q];linarith only [mv.bn]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (CWq q Ww) (ue8 q r.r3) (uen q r.r4) (uft q AIg) (ueI q LN.xx) (ug5 q rfl) (GYA q Ww) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (Jtn q Ww rfl) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) f2 c2 b0 b4 c3 d1 b7 b1 b5 (ui3 q Qp neg) (ugM q KG) c4 b6 d6 c8 d7 c5 b2 b8 b9 c0 b3 f1 c1 c6
theorem S0V {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 64 d ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 64 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .WV 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 64 d C S74 ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 64 d C ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Ww
 have _s0:=by simpa only [q,AAl] using Mh
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=BCf q gate.AP7
 have _g0:=BrY q gate.Asj
 have _g1:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CWc rfl).2
 have triple:=LN.BmI rfl
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have e4:=ALT q gate.AEZ
 have d5:=Avh q gate.APS
 have d9:=A5e q gate.ATI
 have d7:=ATK q gate.AAk
 have d8:=A4G q gate.AM3
 have c4:=Bup q triple
 have b9:=udf q b.NI
 have c0:=udr q b.Nh
 have b0:=ueo q b.Ns
 have b1:=ueR q b.Oa
 have c6:=uiy q b.r0
 have e0:=uiz q b.r3
 have b2:=ume q MG
 have b3:=uph q mn
 have b4:=usm q AvK
 have e2:=u1h q b.cor
 have b5:=udW q (le_refl 0)
 have d2:=uf5 q (le_refl 0)
 have c2:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have c3:=ueb q LN.Kw
 have b7:=udX q b.p9
 have c7:=udY q b.Ox
 have d1:=ud3 q b.p8
 have e1:=uhS q b.PE
 have c9:=ug5 q rfl
 have b8:=udh q b.n0
 have d3:=ueh q b.n1
 have c8:=udt q b.n3
 have d6:=C6n q _s0
 have d0:=O1U q _s rfl
 have e3:=SIu q _s1
 have c5:=CBK q _s0
 have c1:=uwx q _s0
 have d4:=HDF q _s0
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rxk (z:=q) (Dnt q _s0) (DPx q _s) a8 d7 c4 b9 c0 b0 b1 b2 b3 b4 (uxe q AFm pos) (ui2 q Qp pos) (ugS q KG) b5 c2 b6 c3 b7 d1 c9 c8 d0 c1
  .exact Rxl (z:=q) (Dnt q _s0) (DPx q _s) a8 d7 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q AFm neg) (ui3 q Qp neg) (ugS q KG) b5 c2 b6 c3 b7 c7 c9 c8 d0 c1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rxm (z:=q) b1 b4 _g c5 c1 d2 (ueC q b.OY) (BfV q LN) (BfW q LN) d8 c4 b9 c0 b0 b2 b3 (ui2 q Qp pos) (uf9 q KG) b5 c2 b6 c3 b7 (jF q pos) d1 b8 d3 d6
  .exact Rxn (z:=q) b4 _g c5 c1 d2 (ueC q b.OY) (BfV q LN) (BfW q LN) d8 c4 b9 c0 b0 b1 c6 b2 b3 (ui3 q Qp neg) (uf9 q KG) b5 c2 b6 c3 b7 c7 b8 d3 d6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rxq (z:=q) (DPx q _s) d5 (AmE q KG) c4 b9 c0 b0 b1 b2 b3 b4 (uxe q AFm pos) (ui2 q Qp pos) b5 c2 b6 c3 b7 d1 c9 b8 c8 d0 d4
  .exact Rxr (z:=q) (DPx q _s) d5 (AmE q KG) c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q AFm neg) (ui3 q Qp neg) b5 c2 b6 c3 b7 c7 c9 b8 c8 d0 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rxs (z:=q) a8 d7 (Dnt q _s0) c5 (CJl q LN) (Bo6 q LN) (DPx q _s) a9 d8 c4 b9 c0 b0 b1 b2 b3 b4 (uxe q AFm pos) (ui2 q Qp pos) (ugA q KG) b5 d2 b6 c3 b7 d1 c9 b8 d0 c1
  .exact Rxt (z:=q) a8 d7 (Dnt q _s0) c5 (CJl q LN) (Bo6 q LN) (DPx q _s) a9 d8 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q AFm neg) (ui3 q Qp neg) (ugA q KG) b5 d2 b6 c3 b7 c7 c9 b8 d0 c1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rxu (z:=q) (A0J q gate.AhO) (ueC q b.OY) c5 (CJl q LN) (Bo6 q LN) d5 b4 d2 d4 _g1 d9 c4 b9 c0 b0 b1 b2 b3 (ui2 q Qp pos) (ugL q KG) b5 b6 c3 b7 d1 b8 d3 d6 c1
  .exact Rxv (z:=q) (A0J q gate.AhO) (ueC q b.OY) c5 (CJl q LN) (Bo6 q LN) d5 b4 d2 d4 _g1 d9 c4 b9 c0 b0 b1 c6 b2 b3 (ui3 q Qp neg) (ugL q KG) b5 b6 c3 b7 c7 b8 d3 d6 c1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rxw (z:=q) (DPx q _s) d5 c4 b9 c0 b0 b1 b2 b3 b4 (uxe q AFm pos) (ui2 q Qp pos) (ugK q KG) b5 c2 b6 c3 b7 d1 c9 b8 d0 c1 d4
  .exact Rxx (z:=q) (DPx q _s) d5 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q AFm neg) (ui3 q Qp neg) (ugK q KG) b5 c2 b6 c3 b7 c7 c9 b8 d0 c1 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rxy (z:=q) (DPx q _s) d5 c4 b9 c0 b0 b1 b2 b3 b4 (uxe q AFm pos) (ui2 q Qp pos) (ugJ q KG) b5 c2 b6 c3 b7 d1 c9 b8 c8 d0 d4
  .exact Rxz (z:=q) (DPx q _s) d5 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q AFm neg) (ui3 q Qp neg) (ugJ q KG) b5 c2 b6 c3 b7 c7 c9 b8 c8 d0 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rx1 (z:=q) (Dnt q _s0) (BhQ q gate.Bce) (LGg q rfl rfl (by simpa only [q,AAl] using Mh)) (LGh q rfl rfl (by simpa only [q,AAl] using Ww)) d7 d2 c8 c5 (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) (by change ((-1)*q.KN+((-4)*q.KV+(6*q.KL+4*q.xr)))<=0;dsimp only [q];linarith only [LN.xx]) (BfV q LN) (BfW q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl (LUu q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,AAl] using jp75))) | d=>exact (Or.inr (Or.inl (LUv q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,AAl] using jp75)))) | z=>exact (Or.inr (Or.inr (LUw q J75 jf75 (by simpa only [q,AAl] using jp75))))) b1 (DPx q _s) a9 d8 c4 b9 c0 b0 b2 b3 b4 (uxe q AFm pos) (ui2 q Qp pos) (ugC q KG) b5 c2 b6 c3 b7 (jF q pos) d1 c9 b8 d0 c1
  .exact Rx2 (z:=q) (Dnt q _s0) (BhQ q gate.Bce) (LGg q rfl rfl (by simpa only [q,AAl] using Mh)) (LGh q rfl rfl (by simpa only [q,AAl] using Ww)) d7 d2 (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) d1 c8 c5 (by change ((-1)*q.KN+((-4)*q.KV+(6*q.KL+4*q.xr)))<=0;dsimp only [q];linarith only [LN.xx]) (BfV q LN) (BfW q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl (LUu q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,AAl] using jp75))) | d=>exact (Or.inr (Or.inl (LUv q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,AAl] using jp75)))) | z=>exact (Or.inr (Or.inr (LUw q J75 jf75 (by simpa only [q,AAl] using jp75))))) (DPx q _s) a9 d8 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q AFm neg) (ui3 q Qp neg) (ugC q KG) b5 c2 b6 c3 b7 c7 c9 b8 d0 c1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rx3 (z:=q) d9 c4 b0 b1 c6 b2 b3 b4 (ui2 q Qp pos) e2 (ugE q KG) b5 b6 b7 (jF q pos) c7 b8 d3 c8 c5 c1
  .exact Rx4 (z:=q) d9 c4 b0 b1 c6 e0 b2 b3 b4 (ui3 q Qp neg) e2 (ugE q KG) b5 b6 b7 c7 e1 b8 d3 c8 c5 c1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Mw9 (z:=q) d7 c4 b9 c0 b0 b1 c6 b2 b3 b4 (ui2 q Qp pos) (ugB q KG) b5 c2 b6 b7 c7 b8 c8 c5 c1
  .exact MxA (z:=q) d7 c4 b0 b1 c6 e0 b2 b3 b4 (ui3 q Qp neg) (ugB q KG) b5 c2 b6 b7 c7 e1 b8 c8 c5 c1
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rx5 (z:=q) b4 c5 (BfN q ARS) (BYn q AQ9) (Foc q (by simpa only [q,mul_zero,add_zero] using Mh)) _g0 _g (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) (C6c q LN) b1 d2 d3 a9 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (FoQ q _s1) d8 c4 b9 c0 b0 b2 b3 (ui2 q Qp pos) (A4F q b.n3 ARS) b5 c2 b6 c3 b7 (jF q pos) d1 b8 d6 e3 c1
  .exact Rx6 (z:=q) b4 (BfN q ARS) (BYn q AQ9) _g0 c5 (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) (by change ((-1)*q.KN+((-4)*q.KV+(6*q.KL+4*q.xr)))<=0;dsimp only [q];linarith only [LN.xx]) (Foc q _s0) (ueC q b.OY) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (Ijc q LN) (EHd q LN) d2 d3 a9 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (FoQ q _s1) d8 c4 b9 c0 b0 b1 b2 b3 (ui3 q Qp neg) (A4F q b.n3 ARS) b5 c2 b6 c3 b7 d1 b8 d6 e3 c1
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rw4 (z:=q) b9 c0 d5 d4 d9 c4 b0 b1 c6 b2 b3 b4 (ui2 q Qp pos) (ugj q AMA) b5 c2 b6 b7 (jF q pos) c7 b8 d3 c8 c5 c1
  .exact Rw5 (z:=q) (ug9 q b.Tb) (Epe q gate.Epq) (Ib2 q RU.degrees.first rfl) (BYo q RU.tr.1) d5 d4 d9 c4 b0 b1 c6 e0 b2 b3 b4 (ui3 q Qp neg) (ugj q AMA) b5 c2 b6 b7 c7 e1 b8 d3 c8 c5 c1
theorem SRJ {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 64 d ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 64 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .WV db (2*dt+du) (back+Ov) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 64 d C S74 ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 64 d C ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=ALT q gate.AEZ
 have _g1:=Aso q gate.AOL
 have _g2:=A0M q gate.AZF
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have triple:=LN.BmI rfl
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f1:=Ac7 q gate.AMo
 have f8:=ATK q gate.AAk
 have i1:=A4G q gate.AM3
 have c0:=Bup q triple
 have b0:=udf q b.NI
 have c6:=ue8 q r.r3
 have d1:=udr q b.Nh
 have d6:=ug9 q b.Tb
 have c1:=ud8 q r.r0
 have c7:=uen q r.r4
 have d7:=ueo q b.Ns
 have c2:=ueR q b.Oa
 have b9:=ueE q r.r6
 have b4:=ume q MG
 have b5:=uph q mn
 have g6:=unh q r.bn
 have d4:=uej q LN.cc
 have b6:=udW q r.dn
 have g7:=ujr q Ado
 have e6:=uf5 q r.tn
 have e7:=ugu q r.ht
 have d2:=udy q r.un
 have g8:=ujs q r.ixn
 have c8:=ufd q r.ha
 have c3:=ueb q LN.Kw
 have d0:=ufe q r.sn
 have b1:=udX q b.p9
 have b7:=udY q b.Ox
 have d9:=uiN q b.Ox
 have c4:=ud3 q b.p8
 have e9:=ujf q b.PE
 have h0:=ug5 q rfl
 have b3:=udh q b.n0
 have c5:=ueh q b.n1
 have b2:=udt q b.n3
 have f3:=C6n q Mh
 have f4:=Myr q Ww
 have b8:=uwx q Mh
 have d3:=HCt q Ww
 have e0:=uml q RU.tr.1
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact MxQ (z:=q) _g0 (ueC q b.OY) (CJl q LN) (Bo6 q LN) f1 f8 c0 b0 c6 c1 c7 b9 b4 b5 (ui2 q Qp pos) (AlP q mv.tn KG) e7 d2 c8 c3 d0 b1 b7 b3 c5 b2 b8
  .exact MxR (z:=q) _g0 (ueC q b.OY) (CJl q LN) (Bo6 q LN) f1 f8 c0 b0 c6 c1 c7 b9 b4 b5 (ui3 q Qp neg) (AlP q mv.tn KG) e7 d2 c8 c3 d0 b1 b7 b3 c5 b2 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact R6l (z:=q) f8 c0 b0 d1 d7 c2 b4 b5 (ui2 q Qp pos) (ugb q KG) b6 d2 c3 b1 c4 c5 b2 f3 b8
  .exact R6m (z:=q) f8 c0 b0 d1 d7 c2 b9 b4 b5 (ui3 q Qp neg) (ugb q KG) b6 d2 g8 c3 b1 b7 c5 b2 f3 b8
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R6n (z:=q) (DZK q Mh) _g2 _g1 (urv q r.r2) (uqA q b.hz) (C54 q LN) (FDV q LN) (FD3 q LN) (uoP q b.r1) (ueC q b.OY) (CBK q Mh) e0 (BO5 q RU.tr.1) (BMG q RU.tr.2) (BfV q LN) (BfW q LN) (Dng q LN) (Ijb q LN) (Ija q LN) (Fn0 q LN) (C6c q LN) (EHd q LN) (u3s q ASk) b3 f3 b8 d4 (ueI q LN.xx) b2 (GBu q Ww) (usm q (LN.CWc rfl).2) (uwd q b.r2) (uiy q b.r0) b7 (DPl q RU.tr.1) (CHE q RU.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(LNS q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LNT q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LNU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(LNV q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LNW q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact (Or.inr (Or.inr (LNX q J75 jf75 jp75)))) (GXG q LN) (GXH q LN) (HXu q LN) i1 c0 b0 d1 d6 d7 c2 b4 b5 (uxe q AFm pos) (ui2 q Qp pos) g6 b6 g7 e6 d2 c3 b1 (jF q pos) d9 c4 e9 h0 c5 f4 d3 e0 (utf q ⟨ht,KG⟩)
  .exact R6o (z:=q) (DZK q Mh) _g2 _g1 (uqA q b.hz) (Dnt q Mh) (C54 q LN) (FDV q LN) (FD3 q LN) (CBK q Mh) d6 (uiz q b.r3) d9 (uwd q b.r2) e0 (EHc q (by rcases RU.degrees.first with e|e;left;unfold terminalSmall.CBI at e;linarith only[e];right;unfold terminalSmall.CBJ at e;linarith only[e])) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (BfV q LN) (BfW q LN) (Dng q LN) (Fn0 q LN) (C6c q LN) (EHd q LN) (uiy q b.r0) (u3s q ASk) g7 h0 b3 b8 f1 c4 (ueI q LN.xx) (ueC q b.OY) b2 (DPx q Ww) (by change (q.LU+((-1)*q.KN+(-2)*q.La))<=0;dsimp only [q];linarith only [b.PE]) f3 (GBu q Ww) (ErG q mv.AAS.sh) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(LNS q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LNT q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LNU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(LNV q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LNW q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact (Or.inr (Or.inr (LNX q J75 jf75 jp75)))) (GXG q LN) (HXv q LN) (GXH q LN) (HXu q LN) i1 c0 b0 d1 d7 c2 b9 b4 b5 (uxf q AFm neg) (ui3 q Qp neg) g6 d4 b6 e6 d2 g8 c3 b1 b7 c5 f4 d3 (utf q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e=>
    obtain ⟨O7,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have AbA:=c64 rfl
    have E1j:JB+2*O7<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have FJ6:4*sr+21*O7<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have FsF:2*mix+5*O7<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:KP:=⟨JB,back,Ov,O7,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=LN.mn
    norm_num at mn
    have MG:=LN.AKC (by decide)
    norm_num at MG
    have triple:=LN.BmI rfl
    have Qp:=AD0.1.1
    norm_num at Qp
    have AFm:=AD0.1.2
    norm_num at AFm
    have e1:=AYa q failB
    have c0:=Bup q triple
    have f7:=urv q r.r2
    have b0:=udf q b.NI
    have c6:=ue8 q r.r3
    have e2:=uz4 q r.r5
    have d6:=ug9 q b.Tb
    have c1:=ud8 q r.r0
    have c7:=uen q r.r4
    have c2:=ueR q b.Oa
    have b9:=ueE q r.r6
    have e3:=Mta q cashmin
    have b4:=ume q MG
    have b5:=uph q mn
    have g5:=Mte q E1j
    have f2:=uft q AIg
    have e4:=u3s q ASk
    have d4:=uej q LN.cc
    have b6:=udW q r.dn
    have d5:=uiY q bound
    have e5:=uid q gm
    have e6:=uf5 q r.tn
    have e8:=uiE q gn
    have c8:=ufd q r.ha
    have c9:=ug3 q jn
    have d8:=uge q lm
    have d0:=ufe q r.sn
    have b1:=udX q b.p9
    have b7:=udY q b.Ox
    have d9:=uiN q b.Ox
    have c4:=ud3 q b.p8
    have e9:=ujf q b.PE
    have f0:=ueC q b.OY
    have b3:=udh q b.n0
    have c5:=ueh q b.n1
    have b2:=udt q b.n3
    have h4:=SHb q jetPay
    have h5:=SIz q jetPay
    have i4:=SI0 q jetPay
    have f4:=Myr q Ww
    have h7:=SI9 q jetPay
    have i5:=SJD q jetPay
    have h8:=SJE q jetPay
    have b8:=uwx q Mh
    have f5:=GBu q Ww
    have d3:=HCt q Ww
    have f6:=uqG q RU.tr.1
    have i0:=CJl q LN
    have f9:=M7j q LN
    have g1:=IFJ q AbA
    have g2:=SE8 q AbA
    by_contra! KG
    obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact R6t (z:=q) (ueI q LN.xx) (CBK q Mh) (GT9 q bad10) (Bxw q bad11) (Ayw q failB) (DZK q Mh) (BYo q RU.tr.1) (Cfu q r.r1) b9 (uk5 q r.r7) b7 (C54 q LN) (FDV q LN) (FD3 q LN) (Agu q failB) (BIZ q Aa6) (CWa q bad9) (udr q b.Nh) (uml q RU.tr.1) f6 (BO5 q RU.tr.1) (BMG q RU.tr.2) (Dng q LN) (C6c q LN) (EHd q LN) (ujs q r.ixn) (unh q r.bn) (udy q r.un) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (LTv q jetPay) (uml q RU.tr.1) f6 g1 g2 (DPl q RU.tr.1) (CHE q RU.tr.2) (Bo6 q LN) (LTF q LN) (LTG q LN) (IjW q LN) (Owl q gate.C56) (GXG q LN) (HXu q LN) (Owm q LN) (LTH q (c64 rfl)) (BLA q bad5) (B9U q bad1) (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) e1 c0 f7 b0 c6 e2 d6 c1 c7 c2 e3 b4 b5 (uxe q AFm pos) (ui2 q Qp pos) g5 f2 e4 (Ji8 q FsF pos) (Ji9 q FJ6 pos) d4 b6 d5 e5 e6 e8 c8 c9 d8 d0 b1 (jF q pos) d9 c4 e9 f0 b3 c5 b2 h4 h5 i4 f4 h7 i5 h8 b8 f5 i0 f9 f6 g1
    .exact R6u (z:=q) (uwd q mv.core.uii.r2) (C6n q Mh) (GT9 q bad10) (Bxw q bad11) (Ayw q failB) (DZK q Mh) (by change (256+(JB+((-2)*(x 15)+((-4)*(x 18)+8*(x 19)))))≤0;linarith only[E1j,cashmin]) (OWx q jetPay) (OWy q jetPay) (OWz q jetPay) (OW0 q jetPay) (OW1 q jetPay) (OXO q jetPay) (OXP q jetPay) (OXQ q jetPay) (OXR q jetPay) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (FCt q LN) (IZ9 q LN) (OeU q (c64 rfl)) (BYo q RU.tr.1) (BIb q RU.tr.2) (C54 q LN) (FDV q LN) (FD3 q LN) (Agu q failB) (BIZ q Aa6) (CWa q bad9) c2 (by change (q.LU+((-1)*q.KN+(-2)*q.La))<=0;dsimp only [q];linarith only [b.PE]) d9 (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) e2 (uml q RU.tr.1) (EHc q (by rcases RU.degrees.first with e|e;left;unfold terminalSmall.CBI at e;linarith only[e];right;unfold terminalSmall.CBJ at e;linarith only[e])) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (Fn0 q LN) (EHd q LN) (udy q r.un) c4 (ujs q r.ixn) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (unh q r.bn) f0 (Erc q SP.high) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueI q LN.xx) f5 (CBK q Mh) (udr q b.Nh) f2 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (LTv q jetPay) (Ow8 q jetPay) (Bo6 q LN) (FG9 q LN) (LTF q LN) (LTG q LN) (GXG q LN) (HXv q LN) (GXH q LN) (Own q LN) (LTH q (c64 rfl)) (BLA q bad5) (B9U q bad1) (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) e1 c0 b0 c6 c1 c7 b9 e3 b4 b5 (uxf q AFm neg) (ui3 q Qp neg) g5 e4 (Mtf q FJ6 neg) d4 b6 d5 e5 e6 e8 c8 c9 d8 d0 b1 b7 b3 c5 b2 h4 h5 h7 h8 b8 d3 f9 g2
   | d=>
    obtain ⟨O7,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have EOO:JB+O7<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    let q:KP:=⟨JB,back,Ov,O7,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=LN.mn
    norm_num at mn
    have MG:=LN.AKC (by decide)
    norm_num at MG
    have triple:=LN.BmI rfl
    have Qp:=AD0.1.1
    norm_num at Qp
    have AFm:=AD0.1.2
    norm_num at AFm
    have e1:=AYa q failB
    have c0:=Bup q triple
    have f7:=urv q r.r2
    have b0:=udf q b.NI
    have c6:=ue8 q r.r3
    have e2:=uz4 q r.r5
    have d6:=ug9 q b.Tb
    have c1:=ud8 q r.r0
    have c7:=uen q r.r4
    have c2:=ueR q b.Oa
    have b9:=ueE q r.r6
    have e3:=Mta q cashmin
    have b4:=ume q MG
    have b5:=uph q mn
    have g4:=Mtd q EOO
    have e4:=u3s q ASk
    have b6:=udW q r.dn
    have d5:=uiY q bound
    have e8:=uiE q gn
    have c8:=ufd q r.ha
    have c9:=ug3 q jn
    have c3:=ueb q LN.Kw
    have d8:=uge q lm
    have d0:=ufe q r.sn
    have b1:=udX q b.p9
    have b7:=udY q b.Ox
    have d9:=uiN q b.Ox
    have c4:=ud3 q b.p8
    have e9:=ujf q b.PE
    have b3:=udh q b.n0
    have b2:=udt q b.n3
    have h6:=SI1 q jetPay
    have e0:=uml q RU.tr.1
    by_contra! KG
    obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact R6r (z:=q) (Ayw q failB) (DZK q Mh) (BYo q RU.tr.1) (Ac7 q gate.AMo) (Cfu q r.r1) (uk5 q r.r7) (unh q r.bn) (ugu q r.ht) (udy q r.un) (CBK q Mh) (HCt q Ww) (C54 q LN) (FDV q LN) (FD3 q LN) (OrL q jetPay) (Agu q failB) (BIZ q Aa6) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (ueC q b.OY) (BfV q LN) (C6c q LN) b0 c1 b9 (uoP q b.r1) (uft q AIg) b1 b7 (uwx q Mh) (GBu q Ww) (At0 q bad3) (udr q b.Nh) (ArN q bad6) (LTs q jetPay) (uf5 q r.tn) (ueh q b.n1) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (LTu q jetPay) (uej q LN.cc) (ueI q LN.xx) (LTr q jetPay) (usm q (LN.CWc rfl).2) (CJl q LN) (IFJ q (c64 rfl)) (DPl q RU.tr.1) (CHE q RU.tr.2) (Bo6 q LN) (IjW q LN) (BLA q bad5) (B9U q bad1) (Aru q bad7) e1 c0 f7 c6 e2 d6 c7 c2 e3 b4 b5 (uxe q AFm pos) (ui2 q Qp pos) g4 e4 b6 d5 e8 c8 c9 c3 d8 d0 (jF q pos) d9 c4 e9 b3 b2 h6 e0
    .exact R6s (z:=q) (Ayw q failB) (DZK q Mh) (by change (128+(JB+((-1)*(x 15)+((-2)*(x 18)+4*(x 19)))))≤0;linarith only[EOO,cashmin]) (OXM q jetPay) (OXN q jetPay) (Fj5 q LN) (A0M q gate.AZF) (uk5 q r.r7) (ugu q r.ht) (CBK q Mh) (C54 q LN) (FDV q LN) (FD3 q LN) (Agu q failB) (BIZ q Aa6) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (usm q (LN.CWc rfl).2) c2 (uft q AIg) (GBu q Ww) (CJl q LN) (IFJ q (c64 rfl)) (BO5 q RU.tr.1) (BMG q RU.tr.2) (BfV q LN) (Fn0 q LN) (C6c q LN) (udr q b.Nh) (uej q LN.cc) (ArN q bad6) (uwx q Mh) (LTs q jetPay) (ueC q b.OY) (uf5 q r.tn) c4 (ueh q b.n1) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (At0 q bad3) (LTu q jetPay) (ueI q LN.xx) (LTr q jetPay) e2 d6 (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) (by change (q.LU+((-1)*q.KN+(-2)*q.La))<=0;dsimp only [q];linarith only [b.PE]) e0 (CJl q LN) (M7j q LN) (IFJ q (c64 rfl)) (ErG q mv.AAS.sh) (Bo6 q LN) (GXG q LN) (HXv q LN) (GXH q LN) (HXu q LN) (Owk q LN) (BLA q bad5) (B9U q bad1) (Aru q bad7) e1 c0 b0 c6 c1 c7 b9 e3 b4 b5 (uxf q AFm neg) (ui3 q Qp neg) g4 e4 b6 d5 e8 c8 c9 c3 d8 d0 b1 b7 b3 b2 h6
   | z=>
    obtain ⟨O7,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:KP:=⟨JB,back,Ov,O7,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have triple:=LN.BmI rfl
    have Qp:=AD0.1.1
    norm_num at Qp
    have AFm:=AD0.1.2
    norm_num at AFm
    have e1:=AYa q failB
    have c0:=Bup q triple
    have b0:=udf q b.NI
    have c6:=ue8 q r.r3
    have d1:=udr q b.Nh
    have c1:=ud8 q r.r0
    have c7:=uen q r.r4
    have b9:=ueE q r.r6
    have f2:=uft q AIg
    have d4:=uej q LN.cc
    have b6:=udW q r.dn
    have d5:=uiY q bound
    have e5:=uid q gm
    have c8:=ufd q r.ha
    have c9:=ug3 q jn
    have i2:=umJ q ln
    have d8:=uge q lm
    have d0:=ufe q r.sn
    have b1:=udX q b.p9
    have b7:=udY q b.Ox
    have g9:=ueI q LN.xx
    have f0:=ueC q b.OY
    have b3:=udh q b.n0
    have c5:=ueh q b.n1
    have b2:=udt q b.n3
    have i3:=SIw q jetPay
    have h9:=SJj q jetPay
    have b8:=uwx q Mh
    have f5:=GBu q Ww
    have d3:=HCt q Ww
    by_contra! KG
    obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact R5l (z:=q) (uz4 q r.r5) (ume q MG) (u3s q ASk) (ueb q LN.Kw) (uiN q b.Ox) (ujf q b.PE) (BLA q bad5) (B9U q bad1) (LTt q jetPay) (uqG q RU.tr.1) (At0 q bad3) (ArN q bad6) (Aru q bad7) e1 c0 b0 c6 c7 (uxe q AFm pos) (ui2 q Qp pos) f2 d4 d5 e5 c8 c9 d8 d0 b1 g9 f0 b3 c5 h9 b8 f5 d3
    .exact R5m (z:=q) (uf5 q r.tn) c8 (ueb q LN.Kw) d0 (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (Aru q bad7) (LTt q jetPay) (ArN q bad6) e1 c0 b0 c6 d1 c1 c7 b9 (uxf q AFm neg) (ui3 q Qp neg) d4 b6 d5 e5 c9 i2 b1 b7 g9 f0 b3 c5 b2 i3 h9 b8
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AvK:=(LN.CWc rfl).2
   have triple:=LN.BmI rfl
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have f1:=Ac7 q gate.AMo
   have c0:=Bup q triple
   have b0:=udf q b.NI
   have d1:=udr q b.Nh
   have c1:=ud8 q r.r0
   have d7:=ueo q b.Ns
   have c2:=ueR q b.Oa
   have b9:=ueE q r.r6
   have b4:=ume q MG
   have b5:=uph q mn
   have g3:=usm q AvK
   have b6:=udW q r.dn
   have e7:=ugu q r.ht
   have d2:=udy q r.un
   have c9:=ug3 q jn
   have c3:=ueb q LN.Kw
   have b1:=udX q b.p9
   have b7:=udY q b.Ox
   have c4:=ud3 q b.p8
   have b3:=udh q b.n0
   have b2:=udt q b.n3
   have h3:=DPx q Ww
   have b8:=uwx q Mh
   have d3:=HCt q Ww
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R6p (z:=q) (AYa q failB) (uen q mv.AAS.lk) b9 (uft q AIg) (uiE q gn) (uge q lm) b7 (Ah4 q gate.AMw) (DZK q Mh) (unh q r.bn) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) f1 c0 b0 d1 c1 d7 c2 b4 b5 g3 (uxe q AFm pos) (ui2 q Qp pos) (ugM q KG) b6 e7 d2 c9 c3 b1 c4 b3 b2 h3 b8 d3
   .exact R6q (z:=q) (AYa q failB) (uft q AIg) (uiE q gn) (uge q lm) (Ah4 q gate.AMw) (DZK q Mh) (unh q r.bn) c4 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) f1 c0 b0 d1 c1 d7 c2 b9 b4 b5 g3 (uxf q AFm neg) (ui3 q Qp neg) (ugM q KG) b6 e7 d2 c9 c3 b1 b7 b3 b2 h3 b8 d3
end ProximityPrize.SubmissionBinaryLower.ucl
