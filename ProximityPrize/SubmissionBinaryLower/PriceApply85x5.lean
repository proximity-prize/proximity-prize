import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.MY BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem AAl (d:Ka) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem S0C {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 128 d ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 128 d C S74 ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 128 d C ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Ww
 have _s0:=by simpa only [q,AAl] using Mh
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=BJq q gate.AY1
 have _g0:=Avh q gate.APS
 have _g1:=Cp5 q gate.BTg
 have _g2:=Aso q gate.AOL
 have _g3:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have BF1:=LN.ABP (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have f6:=ALT q gate.AEZ
 have d7:=A5e q gate.ATI
 have e4:=BCf q gate.AP7
 have f2:=ATK q gate.AAk
 have e0:=A4G q gate.AM3
 have d4:=Bun q BF1
 have c1:=udf q b.NI
 have c2:=udr q b.Nh
 have e3:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have e8:=uwd q b.r2
 have b1:=ueR q b.Oa
 have c6:=uiy q b.r0
 have e9:=uoP q b.r1
 have e5:=uiz q b.r3
 have b2:=umS q MG
 have b9:=uoQ q mn
 have b3:=IAN q AFm
 have c7:=uej q LN.cc
 have b4:=udW q (le_refl 0)
 have c4:=uf5 q (le_refl 0)
 have d8:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have c0:=ueb q LN.Kw
 have b6:=udX q b.p9
 have c8:=udY q b.Ox
 have d9:=uiN q b.Ox
 have c5:=ud3 q b.p8
 have f0:=ujf q b.PE
 have e6:=uhS q b.PE
 have b7:=ueI q LN.xx
 have d3:=ueC q b.OY
 have b8:=udh q b.n0
 have d2:=ueh q b.n1
 have c9:=udt q b.n3
 have c3:=IlN q _s
 have d0:=IlO q _s
 have f1:=IlS q _s0
 have f4:=SIj q _s1
 have d5:=FXF q _s0
 have e7:=F9q q _s0
 have d1:=IEU q _s
 have f5:=GBV q RU.tr.2
 have e1:=uqG q RU.tr.1
 have e2:=usA q RU.tr.2
 have d6:=MyZ q LN
 have f3:=SFY q RU.tr.1
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rbq (z:=q) f2 d4 c1 c2 b0 b1 b2 b9 b3 (ui4 q Qp pos) (ugS q KG) b4 b5 c0 b6 c5 b7 b8 c9 f1 d1
  .exact Rbr (z:=q) f2 d4 c1 c2 b0 b1 b2 b3 (ui5 q Qp neg) (ugS q KG) c7 b4 b5 c0 b6 c5 b7 b8 c9 f1 d1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rbs (z:=q) e4 (DUV q LN) e0 c1 c2 e3 b0 e8 b1 c6 e9 b2 b9 b3 (ui4 q Qp pos) (uf9 q KG) b4 c4 b5 b6 (jF q pos) c8 d9 b7 b8 d2 c3 d0 d6 e1 e2
  .exact Rbt (z:=q) (DUV q LN) e4 c5 (FHE q LN) e0 c1 c2 e3 b0 e8 b1 c6 e9 b2 b9 b3 (ui5 q Qp neg) (uf9 q KG) c7 b4 c4 b5 b6 c8 f0 b7 d3 b8 d2 c3 d0 d6 f3 f5
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rbu (z:=q) (Epg q _s0) c6 c8 (FoJ q (by simpa only [q,mul_zero,add_zero] using Ww)) _g _g0 b1 c4 d1 d9 d4 e1 e2 (DPn q LN) _g1 d7 (AmE q KG) c1 c2 b0 b2 b9 b3 (ui4 q Qp pos) b4 d8 b5 c0 b6 (jF q pos) c5 b7 d3 b8 c9 c3 d5
  .exact Rbv (z:=q) (Epg q _s0) d2 (FoJ q (by simpa only [q,mul_zero,add_zero] using Ww)) _g _g0 e3 e8 d4 f1 d1 e6 (Oxw q _s) d9 c7 e5 e9 f5 e1 e2 d6 f3 (EHc q (by rcases RU.degrees.first with e|e;left;unfold terminalSmall.CBI at e;linarith only[e];right;unfold terminalSmall.CBJ at e;linarith only[e])) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (DPn q LN) (Daj q LN) _g1 d7 (AmE q KG) c1 c2 b0 b1 c6 b2 b9 b3 (ui5 q Qp neg) b4 d8 b5 c0 b6 c8 b7 d3 b8 c9 c3 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rbw (z:=q) c6 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c8 (ug5 q rfl) (EGM q LN) (BIb q RU.tr.2) e3 d9 f0 (u2A q RU.tr.1) c7 b1 e0 d4 (CHF q LN) e4 c1 c2 b0 b2 b9 b3 (ui4 q Qp pos) (ugA q KG) b4 c4 b5 c0 b6 (jF q pos) c5 b7 b8 c3 d0 d1
  .exact Rbx (z:=q) _g2 (uqA q b.hz) (Ij7 q _s) (EOm q LN) e0 d4 d3 (CHF q LN) e4 c1 c2 b0 b1 b2 b3 (ui5 q Qp neg) (ugA q KG) c7 b4 c4 b5 c0 b6 c5 b7 b8 c3 d0 d1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rby (z:=q) (FXF q _s0) (A0J q gate.AhO) _g0 c7 d3 d6 _g3 d7 c1 c2 b0 b1 b2 b9 b3 (ui4 q Qp pos) (ugL q KG) b4 c4 b5 c0 b6 c5 b7 b8 d2 c3 d0
  .exact Rbz (z:=q) (FXF q _s0) (A0J q gate.AhO) _g0 d3 d6 _g3 d7 c1 c2 b0 b1 b2 b3 (ui5 q Qp neg) (ugL q KG) c7 b4 c4 b5 c0 b6 c5 b7 b8 d2 c3 d0
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rb0 (z:=q) c7 d9 d2 _g e2 (u2A q RU.tr.1) (E2A q LN) (E18 q LN) d1 b1 c6 c4 c8 d4 (DPn q LN) _g1 _g0 (FoJ q _s) d7 c1 c2 b0 b2 b9 b3 (ui4 q Qp pos) (ugK q KG) b4 d8 b5 c0 b6 (jF q pos) c5 b7 d3 b8 c9 c3 d5
  .exact Rb1 (z:=q) (Epg q _s0) _g d1 c4 d2 c7 d4 (DPn q LN) _g1 _g0 (FoJ q _s) d7 c1 c2 b0 b1 c6 b2 b9 b3 (ui5 q Qp neg) (ugK q KG) b4 d8 b5 c0 b6 c8 b7 d3 b8 c9 c3 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rb2 (z:=q) (Epg q _s0) c6 c7 c8 (FoJ q (by simpa only [q,mul_zero,add_zero] using Ww)) _g _g0 b1 c4 d4 d3 d6 _g1 d7 c1 c2 b0 b2 b9 b3 (ui4 q Qp pos) (ugJ q KG) b4 d8 b5 c0 b6 (jF q pos) c5 b7 b8 c9 c3 d5 d1
  .exact Rb3 (z:=q) (Epg q _s0) (FoJ q (by simpa only [q,mul_zero,add_zero] using Ww)) _g (EOm q LN) _g0 c7 c4 c5 d4 d3 d6 _g1 d7 c1 c2 b0 b1 c6 b2 b9 b3 (ui5 q Qp neg) (ugJ q KG) b4 d8 b5 c0 b6 c8 b7 b8 c9 c3 d5 d1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rb4 (z:=q) b1 _g2 c3 (Ij7 q _s) c7 d4 (DPn q LN) e0 c1 c2 b0 b2 b9 b3 (ui4 q Qp pos) (ugC q KG) b4 c4 b5 c0 b6 (jF q pos) c5 b7 b8 d1
  .exact Rb5 (z:=q) _g2 c3 (Ij7 q _s) d3 d4 (DPn q LN) e0 c1 c2 b0 b1 b2 b3 (ui5 q Qp neg) (ugC q KG) c7 b4 c4 b5 c0 b6 c5 b7 b8 d1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rb6 (z:=q) d7 b0 b1 c6 b2 b9 b3 (ui4 q Qp pos) (ugE q KG) b4 b5 c0 b6 (jF q pos) c8 b7 b8 c9 d0 d5 e7 d1
  .exact Rb7 (z:=q) d7 b0 b1 c6 e5 b2 b9 b3 (ui5 q Qp neg) (ugE q KG) b4 b5 c0 b6 c8 e6 b7 b8 c9 d0 d5 e7 d1
 .by_contra! KG
  rcases WX with pos|neg
  .exact R1o (z:=q) f2 c1 c2 b0 b1 c6 b2 b9 b3 (ui4 q Qp pos) (ugB q KG) b4 c4 b5 b6 c8 b7 b8 d2 c9 d0
  .exact R1p (z:=q) f2 b0 b1 c6 e5 b2 b9 b3 (ui5 q Qp neg) (ugB q KG) b4 c4 b5 b6 c8 e6 b7 b8 d2 c9 d0
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rb8 (z:=q) (BfN q ARS) (B9C q AQd) (BYn q AQ9) e3 d9 f0 e1 b1 d4 c4 d0 (FoK q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e4 e0 c1 c2 b0 b2 b9 b3 (ui4 q Qp pos) (A4F q b.n3 ARS) b4 d8 b5 c0 b6 (jF q pos) c5 b7 b8 d2 c3 f4
  .exact Rb9 (z:=q) (BfN q ARS) (B9C q AQd) (BYn q AQ9) c7 (CHF q LN) d4 c4 d0 (FoK q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e4 e0 c1 c2 b0 b1 b2 b9 b3 (ui5 q Qp neg) (A4F q b.n3 ARS) b4 d8 b5 c0 b6 c5 b7 b8 d2 c3 f4
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact RcA (z:=q) d2 (by change q.dt<=0;norm_num[q]) d7 b0 b1 c6 b2 b9 b3 (ui4 q Qp pos) (ugj q AMA) b4 b5 c0 b6 (jF q pos) c8 b7 b8 c9 c3 d0 d5 e7
  .exact RcB (z:=q) d2 (by change q.dt<=0;norm_num[q]) d7 b0 b1 c6 e5 b2 b9 b3 (ui5 q Qp neg) (ugj q AMA) b4 b5 c0 b6 c8 e6 b7 b8 c9 c3 d0 d5 e7
theorem SQ0 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 128 d ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 128 d C S74 ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 128 d C ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have BF1:=LN.ABP (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have h6:=Ac7 q gate.AMo
 have d7:=ATK q gate.AAk
 have e2:=Bun q BF1
 have b0:=udf q b.NI
 have c3:=ue8 q r.r3
 have d2:=udr q b.Nh
 have f2:=ug9 q b.Tb
 have c4:=ud8 q r.r0
 have c5:=uen q r.r4
 have d8:=ueo q b.Ns
 have d9:=ueR q b.Oa
 have c6:=ueE q r.r6
 have b1:=umS q MG
 have e0:=uoQ q mn
 have b2:=IAN q AFm
 have b5:=uej q LN.cc
 have b6:=udW q r.dn
 have f3:=ujr q Ado
 have f4:=uf5 q r.tn
 have g4:=ugu q r.ht
 have c7:=udy q r.un
 have e4:=ufd q r.ha
 have b8:=ueb q LN.Kw
 have e6:=ufe q r.sn
 have b3:=udX q b.p9
 have c8:=udY q b.Ox
 have f5:=uiN q b.Ox
 have d3:=ud3 q b.p8
 have f6:=ujf q b.PE
 have b4:=ueI q LN.xx
 have d4:=ueC q b.OY
 have f7:=ug5 q rfl
 have b7:=udh q b.n0
 have b9:=ueh q b.n1
 have c0:=udt q b.n3
 have c1:=IlN q Ww
 have c2:=IlO q Ww
 have d5:=Jnc q Ww
 have f8:=Mzb q Ww
 have e7:=Mzd q Ww
 have c9:=JnW q Ww
 have f0:=M0O q Ww
 have e8:=JtC q Ww
 have g8:=F9q q Mh
 have f9:=M01 q Ww
 have d6:=IEU q Ww
 have d0:=JoV q Ww
 have h8:=FWv q LN
 have g9:=u0O q LN
 have h9:=Js4 q LN
 have i0:=Myd q LN
 have d1:=uqG q RU.tr.1
 have e1:=EOm q LN
 have h0:=E2A q LN
 have h3:=SEg q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R3b (z:=q) b6 (GSZ q Mh) c4 c6 c8 (Ah4 q gate.AMw) _g b9 c0 (C6m q Mh) e2 b5 d4 (DKQ q Mh) e1 h6 d7 b0 c3 c5 b1 e0 b2 (ui4 q Qp pos) (AlP q mv.tn KG) g4 c7 e4 b8 e6 b3 (jF q pos) b4 b7 c1 c2 g8 d6
  .exact R3c (z:=q) (Ah4 q gate.AMw) b6 (DUV q LN) (E1t q LN) _g b9 c0 (C6m q Mh) e2 b5 d4 e1 h6 d7 b0 c3 c4 c5 c6 b1 e0 b2 (ui5 q Qp neg) (AlP q mv.tn KG) g4 c7 e4 b8 e6 b3 c8 b4 b7 c1 c2 g8 d6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R3d (z:=q) d7 b0 d2 d8 d9 b1 e0 b2 (ui4 q Qp pos) (ugb q KG) b6 f3 b8 b3 d3 b4 f7 b9 c0 c1 c2
  .exact R3e (z:=q) d7 b0 d2 d8 d9 b1 b2 (ui5 q Qp neg) (ugb q KG) b5 b6 f4 c7 b8 b3 d3 b4 b9 c0 c1 c2
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R3f (z:=q) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (HZI q Ww) (HZJ q Ww) (uoP q b.r1) d1 (uiy q b.r0) d1 d7 e2 b0 d2 f2 d8 d9 b1 e0 b2 (ui4 q Qp pos) b5 b6 f3 f4 c7 b8 b3 (jF q pos) f5 d3 f6 b4 d4 f7 b7 b9 c0 c1 c2 d5 f8 e7 c9 f0 e8 f9 d6 d0 e1 h0 h8 g9 d1 (uhm q ⟨ht,KG⟩)
  .exact R3g (z:=q) d6 (E1z q Mh) c0 (HZI q Ww) (LVS q Ww) (HZJ q Ww) (Daj q LN) (CHF q LN) f3 f7 e1 d7 e2 b0 d2 d8 d9 b1 b2 (ui5 q Qp neg) b5 b6 f4 c7 b8 b3 d3 b4 d4 b7 b9 c1 c2 d5 e7 c9 e8 d0 h9 i0 h3 g9 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have BF1:=LN.ABP (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have f1:=AYa q failB
   have e2:=Bun q BF1
   have b0:=udf q b.NI
   have c3:=ue8 q r.r3
   have d2:=udr q b.Nh
   have f2:=ug9 q b.Tb
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have d8:=ueo q b.Ns
   have d9:=ueR q b.Oa
   have c6:=ueE q r.r6
   have h7:=uk5 q r.r7
   have b1:=umS q MG
   have e0:=uoQ q mn
   have b2:=IAN q AFm
   have e3:=uft q AIg
   have b5:=uej q LN.cc
   have b6:=udW q r.dn
   have g1:=uiY q bound
   have g2:=uid q gm
   have e9:=uiE q gn
   have g5:=ug3 q jn
   have g6:=umJ q ln
   have e5:=uge q lm
   have b3:=udX q b.p9
   have c8:=udY q b.Ox
   have f5:=uiN q b.Ox
   have d3:=ud3 q b.p8
   have f6:=ujf q b.PE
   have b4:=ueI q LN.xx
   have d4:=ueC q b.OY
   have b7:=udh q b.n0
   have b9:=ueh q b.n1
   have c0:=udt q b.n3
   have c1:=IlN q Ww
   have c2:=IlO q Ww
   have d5:=Jnc q Ww
   have f8:=Mzb q Ww
   have e7:=Mzd q Ww
   have g7:=SIg q Ww
   have c9:=JnW q Ww
   have f0:=M0O q Ww
   have e8:=JtC q Ww
   have f9:=M01 q Ww
   have d0:=JoV q Ww
   have d1:=uqG q RU.tr.1
   have h4:=SEh q LN
   have g0:=SEi q LN
   have h5:=SEj q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R3h (z:=q) (uf5 q mv.tn) (E1z q Mh) (BIZ q Aa6) (Ayw q failB) (Dyv q LN) (LEN q LN) (At0 q bad3) (Cfu q r.r1) (Agu q failB) (HZI q Ww) (HZJ q Ww) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (u0O q LN) (BMG q RU.tr.2) (Fn2 q LN) (GXJ q LN) (LTL q LN) (CHF q LN) (by change (3+(7*q.ix+((-2)*q.x1+2*q.LU)))<=0;dsimp only [q];linarith only [mv.AAS.lq]) (ufd q r.ha) (ufe q r.sn) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) d1 (A6b q AYq) (ArN q bad6) (Aru q bad7) f1 e2 b0 c3 d2 f2 c4 c5 d8 d9 c6 h7 b1 e0 b2 (ui4 q Qp pos) e3 b5 b6 g1 g2 e9 g5 g6 e5 b3 (jF q pos) c8 f5 d3 f6 b4 d4 b7 b9 c0 c1 c2 f8 e7 g7 c9 f0 e8 f9 d0 h4 g0 d1
   .exact R3i (z:=q) f2 d9 (uiy q mv.core.uii.r0) e0 (ufd q mv.ha) (ufe q mv.sn) f5 f6 (BIZ q Aa6) (Ayw q failB) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (EpT q LN) (GRU q LN) (BYo q RU.tr.1) (At0 q bad3) (IEU q Ww) (ArN q bad6) (HZI q Ww) (HZJ q Ww) (LVS q Ww) (Agu q failB) (uf5 q r.tn) (Aru q bad7) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (u0O q LN) (Daj q LN) (HX3 q LN) (HX2 q LN) (CHF q LN) c0 c6 c8 e2 (Js4 q LN) (E2A q LN) g0 (HXx q LN) (A6b q AYq) f1 b0 c3 d2 c4 c5 b1 b2 (ui5 q Qp neg) e3 b5 b6 g1 g2 g5 g6 e5 b3 (u6I q neg) d3 b4 d4 b7 b9 c1 c2 d5 e7 g7 c9 f0 e8 d0 h5
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have f1:=AYa q failB
   have d7:=ATK q gate.AAk
   have b0:=udf q b.NI
   have c3:=ue8 q r.r3
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=umS q MG
   have b2:=IAN q AFm
   have e3:=uft q AIg
   have b5:=uej q LN.cc
   have b6:=udW q r.dn
   have g3:=ulq q jt
   have c7:=udy q r.un
   have e9:=uiE q gn
   have e4:=ufd q r.ha
   have b8:=ueb q LN.Kw
   have e5:=uge q lm
   have e6:=ufe q r.sn
   have b3:=udX q b.p9
   have c8:=udY q b.Ox
   have b4:=ueI q LN.xx
   have b7:=udh q b.n0
   have d5:=Jnc q Ww
   have c9:=JnW q Ww
   have d6:=IEU q Ww
   have d0:=JoV q Ww
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R3j (z:=q) (Bun q BF1) b5 (ujr q Ado) (ug5 q rfl) (udt q b.n3) (JtC q Ww) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) f1 d7 b0 c3 c4 c5 c6 b1 b2 (ui4 q Qp pos) (ugM q KG) e3 b6 g3 c7 e9 e4 b8 e5 e6 b3 (jF q pos) c8 b4 b7 d5 c9 d6 d0
   .exact R3k (z:=q) (Bun q BF1) (uf5 q r.tn) (udt q b.n3) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) f1 d7 b0 c3 c4 c5 c6 b1 b2 (ui5 q Qp neg) (ugM q KG) e3 b5 b6 g3 c7 e9 e4 b8 e5 e6 b3 c8 b4 b7 d5 c9 d6 d0
theorem S0D {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 128 d ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 128 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .WV 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 128 d C S74 ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 128 d C ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have BF1:=LN.ABP (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have h0:=ALT q gate.AEZ
 have d9:=A5e q gate.ATI
 have e6:=BCf q gate.AP7
 have f5:=ATK q gate.AAk
 have e7:=A4G q gate.AM3
 have c4:=Bun q BF1
 have b9:=udf q b.NI
 have c0:=udr q b.Nh
 have f1:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have f9:=uwd q b.r2
 have b6:=ueR q b.Oa
 have c1:=uiy q b.r0
 have g0:=uoP q b.r1
 have f2:=uiz q b.r3
 have b1:=umS q MG
 have b2:=uoQ q mn
 have d2:=uej q LN.cc
 have b3:=udW q (le_refl 0)
 have c5:=uf5 q (le_refl 0)
 have c8:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have e0:=ueb q LN.Kw
 have b5:=udX q b.p9
 have c2:=udY q b.Ox
 have e9:=uiN q b.Ox
 have d5:=ud3 q b.p8
 have f3:=uhS q b.PE
 have b7:=ueI q LN.xx
 have c9:=ueC q b.OY
 have d0:=uuE q rfl
 have b8:=udh q b.n0
 have d6:=ueh q b.n1
 have d7:=udt q b.n3
 have c3:=FHl q _s0
 have d3:=C6m q _s
 have g1:=IlS q _s
 have e3:=GYD q _s
 have d1:=O1P q _s0 rfl (by norm_num [q])
 have g2:=SIS q _s1
 have d8:=FXF q _s
 have e4:=DKQ q _s
 have c6:=EgZ q _s
 have e5:=M76 q _s
 have e1:=GB0 q _s
 have c7:=GBm q _s
 have f4:=uml q RU.tr.1
 have e2:=usA q RU.tr.2
 have f6:=JnO q LN
 have d4:=E1t q LN
 have e8:=GBl q LN
 have f7:=MyW q LN
 have g3:=uvs q RU.tr.1
 have g4:=E18 q LN
 have g5:=SFZ q LN
 have g6:=SFa q LN
 have f0:=SFb q LN
 have g7:=SFc q LN
 have f8:=SFd q LN
 have g8:=SEr q LN
 have g9:=SEs q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcC (z:=q) f5 c4 b9 c0 b0 b6 b1 b2 (ui4 q Qp pos) (ugS q KG) b3 b4 e0 b5 d5 b8 d7 c3 g1
  .exact RcD (z:=q) f5 c4 b9 c0 b0 b6 c1 b1 b2 (ui5 q Qp neg) (ugS q KG) b3 b4 e0 b5 c2 b8 d7 c3 g1
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcE (z:=q) b9 f1 b0 d5 (ujf q b.PE) c9 (uqA q b.hz) (BrY q gate.Asj) (EOm q LN) (CHE q RU.tr.2) (Ooz q LN) e6 f0 f8 (CHF q LN) e7 c4 c0 b6 b1 b2 (ui4 q Qp pos) (uf9 q KG) d2 b3 c5 c8 b4 b5 (jF q pos) e9 b7 b8 d6 c3 d3 e3 c6 e5 e1 c7 g5 g6 d4 e8 f0 g3 e2
  .exact RcF (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (LGG q _s) (DzR q _s) (OWP q rfl rfl (by simpa only [q,AAl] using Ww)) (GRT q LN) (EpT q LN) (GRU q LN) e6 e3 (FHD q LN) (HX2 q LN) (FHE q LN) (CHF q LN) e7 c4 b9 c0 b0 b6 c1 b1 b2 (ui5 q Qp neg) (uf9 q KG) d2 b3 c5 c8 b4 b5 c2 b7 c9 b8 d6 d3 c6 e5 e1 c7 g7 f8 g4 e8 f6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcG (z:=q) (Foe q _s0) _g0 b6 c4 c5 _g2 d9 (AmE q KG) b9 c0 b0 b1 b2 (u1g q AFm pos) (ui4 q Qp pos) b3 c8 b4 b5 (jF q pos) d5 b7 c9 d0 b8 d7 c3 d1 d8
  .exact RcH (z:=q) d2 (Foe q _s0) _g0 c4 c5 _g2 d9 (AmE q KG) b9 c0 b0 b6 c1 b1 b2 (uz5 q AFm neg) (ui5 q Qp neg) b3 c8 b4 b5 c2 b7 c9 d0 b8 d7 c3 d1 d8
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcI (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c8 (ug5 q rfl) (LGG q _s) (DzR q _s) d2 (u0O q LN) (u2A q RU.tr.1) e6 e7 c4 b9 c0 f1 b0 f9 b6 c1 g0 b1 b2 (ui4 q Qp pos) (ugA q KG) b3 c5 b4 b5 (jF q pos) c2 e9 d5 b7 b8 c3 d3 e3 c6 e5 e1 c7 f7 d4 f4 e2
  .exact RcJ (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (DzR q _s) (EVh q LN) (Dyv q LN) (EGM q LN) (u0O q LN) e6 e7 c4 b9 c0 b0 b6 c1 b1 b2 (ui5 q Qp neg) (ugA q KG) d2 b3 c5 b4 b5 c2 b7 c9 b8 c3 d3 e3 c6 e5 e1 c7 f7 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcK (z:=q) (A0J q gate.AhO) c1 c2 e9 e3 _g1 _g (u0O q LN) e2 (u2A q RU.tr.1) (DUV q LN) e8 d8 d4 _g0 b6 b8 d6 e1 d9 c5 d2 c4 (HXy q LN) _g3 b9 c0 b0 b1 b2 (u1g q AFm pos) (ui4 q Qp pos) (ugL q KG) b3 c8 b4 e0 b5 (jF q pos) d5 b7 d0 d3 d1 c6 e5 c7
  .exact RcL (z:=q) (A0J q gate.AhO) c9 e3 _g1 _g (u0O q LN) (DUV q LN) e8 d8 d4 _g0 b8 d6 e1 d9 c5 d2 c4 (HXy q LN) _g3 b9 c0 b0 b6 c1 b1 b2 (uz5 q AFm neg) (ui5 q Qp neg) (ugL q KG) b3 c8 b4 e0 b5 c2 b7 d0 d3 d1 c6 e5 c7
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcN (z:=q) _g e0 (Foe q _s0) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) d9 b9 c0 b0 b1 b2 (u1g q AFm pos) (ui4 q Qp pos) (ugK q KG) b3 c8 b4 b5 (jF q pos) d5 b7 c9 d0 b8 d7 c3 d1 d8
  .exact RcO (z:=q) _g d2 e0 (Foe q _s0) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) d9 b9 c0 b0 b6 c1 b1 b2 (uz5 q AFm neg) (ui5 q Qp neg) (ugK q KG) b3 c8 b4 b5 c2 b7 c9 d0 b8 d7 c3 d1 d8
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcP (z:=q) (Foe q _s0) _g d9 b9 c0 b0 b1 b2 (u1g q AFm pos) (ui4 q Qp pos) (ugJ q KG) b3 c8 b4 b5 (jF q pos) d5 b7 c9 d0 b8 d7 c3 d1 d8
  .exact RcQ (z:=q) (Foe q _s0) _g d9 b9 c0 b0 b6 c1 b1 b2 (uz5 q AFm neg) (ui5 q Qp neg) (ugJ q KG) b3 c8 b4 b5 c2 b7 c9 d0 b8 d7 c3 d1 d8
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcR (z:=q) d2 c9 f0 e6 e7 c4 b9 c0 f1 b0 f9 b6 c1 g0 b1 b2 (ui4 q Qp pos) (ugC q KG) b3 c5 b4 b5 (jF q pos) c2 e9 d5 b7 b8 c3 d3 c6 e1 c7 g8 d4 f4 e2
  .exact RcS (z:=q) d2 c9 f6 e6 e7 c4 b9 c0 b0 b6 c1 b1 b2 (ui5 q Qp neg) (ugC q KG) b3 c5 b4 b5 c2 b7 b8 c3 d3 c6 e1 c7 g9 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcT (z:=q) d9 c4 b0 b6 c1 b1 b2 (u1g q AFm pos) (ui4 q Qp pos) (ugE q KG) b3 b4 b5 (jF q pos) c2 b7 d0 b8 d6 d1 e4 c6 c7
  .exact RcU (z:=q) d9 c4 b0 b6 c1 f2 b1 b2 (uz5 q AFm neg) (ui5 q Qp neg) (ugE q KG) b3 b4 b5 c2 f3 b7 d0 b8 d6 d1 e4 c6 c7
 .by_contra! KG
  rcases WX with pos|neg
  .exact R1q (z:=q) f5 c4 b9 c0 b0 b6 c1 b1 b2 (ui4 q Qp pos) (ugB q KG) b3 c5 b4 b5 c2 b7 d7 c3 d3 e4
  .exact R1r (z:=q) f5 c4 b0 b6 c1 f2 b1 b2 (ui5 q Qp neg) (ugB q KG) b3 c5 b4 b5 c2 f3 b7 d7 c3 d3 e4
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact RbU (z:=q) c5 (BfN q ARS) (B9C q AQd) (BYn q AQ9) b6 e9 f4 e2 d4 e0 c7 (FoK q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e6 e7 c4 b9 c0 b0 b1 b2 (ui4 q Qp pos) (A4F q b.n3 ARS) b3 c8 b4 b5 (jF q pos) d5 b7 b8 d6 g2 c6
  .exact RbV (z:=q) (BfN q ARS) (B9C q AQd) (BYn q AQ9) c5 d3 d2 (FHD q LN) e0 c7 (FoK q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e6 e7 c4 b9 c0 b0 b6 b1 b2 (ui5 q Qp neg) (A4F q b.n3 ARS) b3 c8 b4 b5 d5 b7 b8 d6 g2 c6
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact RbW (z:=q) b9 c0 c6 (by change q.dt<=0;norm_num[q]) d9 c4 b0 b6 c1 b1 b2 (u1g q AFm pos) (ui4 q Qp pos) (ugj q AMA) b3 b4 b5 (jF q pos) c2 b7 d0 b8 d6 d1 d8 e4 c7
  .exact RbX (z:=q) _g0 c6 (by change q.dt<=0;norm_num[q]) d9 c4 b0 b6 c1 f2 b1 b2 (uz5 q AFm neg) (ui5 q Qp neg) (ugj q AMA) b3 b4 b5 c2 f3 b7 d0 b8 d6 d1 d8 e4 c7
theorem SQ1 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 128 d ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 128 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .WV db (2*dt+du) (back+Ov) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 128 d C S74 ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 128 d C ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=Ah4 q gate.AMw
 have _g1:=ALT q gate.AEZ
 have env:(x 15-2*x 19)<512\/512<(x 15-2*x 19)\/joint<=64:=by
  rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
  .exact .inl h
  .exact .inr (.inr ((LN.CWP rfl).1 h))
  .exact .inr (.inl h)
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have BF1:=LN.ABP (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=Aso q gate.AOL
 have k7:=Ac7 q gate.AMo
 have e7:=ATK q gate.AAk
 have l4:=A4G q gate.AM3
 have d0:=Bun q BF1
 have f2:=urv q r.r2
 have b0:=udf q b.NI
 have b8:=ue8 q r.r3
 have c4:=udr q b.Nh
 have e8:=ug9 q b.Tb
 have b9:=ud8 q r.r0
 have c8:=uen q r.r4
 have f9:=ueo q b.Ns
 have d1:=ueR q b.Oa
 have b5:=ueE q r.r6
 have g8:=uk5 q r.r7
 have b1:=umS q MG
 have b6:=uoQ q mn
 have g9:=ury q ri
 have c0:=uej q LN.cc
 have b3:=udW q r.dn
 have g1:=ujr q Ado
 have g2:=uf5 q r.tn
 have h8:=ugu q r.ht
 have e4:=udy q r.un
 have h9:=ujs q r.ixn
 have d2:=ufd q r.ha
 have c5:=ueb q LN.Kw
 have d3:=ufe q r.sn
 have b2:=udX q b.p9
 have b4:=udY q b.Ox
 have e5:=uiN q b.Ox
 have c9:=ud3 q b.p8
 have f6:=ujf q b.PE
 have c1:=ueI q LN.xx
 have d5:=ueC q b.OY
 have g3:=ug5 q rfl
 have c2:=udh q b.n0
 have c6:=ueh q b.n1
 have b7:=udt q b.n3
 have c3:=FHl q Ww
 have c7:=C6m q Mh
 have i0:=GYD q Mh
 have i1:=SJF q Ww
 have d4:=DKQ q Mh
 have f7:=Js7 q Ww
 have e6:=Jn6 q Ww
 have i8:=EgZ q Mh
 have g4:=F9q q Mh
 have e3:=E1z q Mh
 have i9:=uml q RU.tr.1
 have l3:=FWv q LN
 have j0:=u0O q LN
 have j1:=uww q RU.tr.2
 have j2:=JnM q LN
 have h0:=FXA q RU.tr.1
 have j3:=IEv q LN
 have g5:=SEk q LN
 have j4:=M7h q LN
 have j5:=SEl q LN
 have h3:=HDV q env
 have j6:=JnN q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R3l (z:=q) (GSZ q Mh) (DzR q Mh) b9 b5 b4 _g0 _g1 c6 b7 c7 d0 (GBm q Mh) c0 d5 g5 a9 k7 e7 b0 b8 c8 b1 b6 (ui4 q Qp pos) (AlP q mv.tn KG) h8 e4 d2 c5 d3 b2 (jF q pos) c1 c2 c3 d4 g4
  .exact R3m (z:=q) (GSZ q Mh) (DzR q Mh) _g0 _g1 c6 b7 c7 d0 (GBm q Mh) c0 d5 g5 a9 k7 e7 b0 b8 b9 c8 b5 b1 b6 (ui5 q Qp neg) (AlP q mv.tn KG) h8 e4 d2 c5 d3 b2 b4 c1 c2 c3 d4 g4
 .by_contra! KG
  rcases WX with pos|neg
  .exact R3n (z:=q) e7 d0 b0 c4 f9 d1 b1 b6 (ui4 q Qp pos) (ugb q KG) b3 g1 g2 c5 b2 c9 g3 c6 b7 c7
  .exact R3o (z:=q) e7 d0 b0 c4 f9 d1 b5 b1 b6 (ui5 q Qp neg) (ugb q KG) b3 g1 g2 h9 c5 b2 b4 g3 c6 b7 c7
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R3p (z:=q) (Fkm q Mh) (FkN q Ww) (LFD q Ww) (FoT q Ww) j1 h0 (BMG q RU.tr.2) (Daj q LN) (HX3 q LN) (CHF q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl (LVB q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d=>exact (Or.inr (Or.inl (LUp q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact (Or.inr (Or.inr (LVC q J75 jf75 jp75)))) (u3s q ASk) (uoP q b.r1) (GB0 q Mh) (uiy q b.r0) b4 d5 h3 (CHE q RU.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨⟨(LNZ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LNa q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LNb q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LNc q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(LNd q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LNe q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LNf q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact (Or.inr (Or.inr ⟨(LNg q J75 jf75 jp75),(LNh q J75 jf75 jp75)⟩))) e7 l4 d0 f2 b0 c4 e8 f9 d1 b1 b6 (u1g q AFm pos) (ui4 q Qp pos) g9 c0 b3 g1 g2 e4 c5 b2 (jF q pos) e5 c9 f6 c1 g3 c2 c6 b7 c3 c7 i0 i1 d4 f7 e6 i8 e3 j3 g5 j2 j0 i9 (uhm q ⟨ht,KG⟩)
  .exact R3q (z:=q) (IZ1 q Ww) (IZ2 q Ww) (IZ4 q Ww) (IZ5 q Ww) (Fkm q Mh) (DzR q Mh) (IZc q LN) (IZd q LN) (Dyv q LN) (EpT q LN) (LE7 q Ww) (FkN q Ww) (LFD q Ww) (u2A q RU.tr.1) (DUV q LN) (FoT q Ww) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl (LVB q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d=>exact (Or.inr (Or.inl (LUp q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact (Or.inr (Or.inr (LVC q J75 jf75 jp75)))) (u3s q ASk) c9 (uiy q b.r0) (GB0 q Mh) (M76 q Mh) i9 j0 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨⟨(LNZ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LNa q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LNb q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LNc q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(LNd q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LNe q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LNf q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact (Or.inr (Or.inr ⟨(LNg q J75 jf75 jp75),(LNh q J75 jf75 jp75)⟩))) e7 d0 b0 c4 e8 f9 d1 b5 g8 b1 b6 (uz5 q AFm neg) (ui5 q Qp neg) c0 b3 g1 g2 e4 h9 c5 b2 b4 e5 c1 d5 g3 c2 c6 b7 c3 c7 i0 i1 d4 f7 e6 i8 e3 j4 j5 h3 l3 j6 h0 j1 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e=>
    obtain ⟨O7,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have shape:=c128 rfl
    have E1j:JB+2*O7<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have FJ6:4*sr+21*O7<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have FsF:2*mix+5*O7<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:KP:=⟨JB,back,Ov,O7,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=LN.mn
    norm_num at mn
    have MG:=LN.AKC (by decide)
    norm_num at MG
    have BF1:=LN.ABP (by decide)
    have Qp:=AD0.1.1
    norm_num at Qp
    have AFm:=AD0.1.2
    norm_num at AFm
    have d7:=AYa q failB
    have d0:=Bun q BF1
    have f2:=urv q r.r2
    have b0:=udf q b.NI
    have b8:=ue8 q r.r3
    have g7:=uz4 q r.r5
    have e8:=ug9 q b.Tb
    have b9:=ud8 q r.r0
    have c8:=uen q r.r4
    have d1:=ueR q b.Oa
    have b5:=ueE q r.r6
    have f3:=Mtb q cashmin
    have b1:=umS q MG
    have b6:=uoQ q mn
    have g9:=ury q ri
    have h5:=Mte q E1j
    have f4:=uft q AIg
    have f5:=u3s q ASk
    have k8:=Rie q cashlo
    have c0:=uej q LN.cc
    have b3:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have e0:=uiE q gn
    have d2:=ufd q r.ha
    have e1:=ug3 q jn
    have e9:=umJ q ln
    have e2:=uge q lm
    have d3:=ufe q r.sn
    have b2:=udX q b.p9
    have b4:=udY q b.Ox
    have e5:=uiN q b.Ox
    have c9:=ud3 q b.p8
    have f6:=ujf q b.PE
    have c1:=ueI q LN.xx
    have d5:=ueC q b.OY
    have c2:=udh q b.n0
    have c6:=ueh q b.n1
    have b7:=udt q b.n3
    have c3:=FHl q Ww
    have c7:=C6m q Mh
    have l0:=SJJ q jetPay
    have i4:=SJP q jetPay
    have i5:=SJQ q jetPay
    have i6:=SIa q jetPay
    have f7:=Js7 q Ww
    have e6:=Jn6 q Ww
    have f8:=GBm q Mh
    have e3:=E1z q Mh
    have d6:=uqG q RU.tr.1
    have f0:=MyQ q LN
    have g6:=JnO q LN
    have f1:=MyR q shape
    have k1:=SEq q LN
    have k2:=SD3 q LN
    have k3:=SD4 q
    have k4:=SD5 q shape
    have k5:=SD6 q LN
    have k6:=SD7 q LN
    by_contra! KG
    obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact R3v (z:=q) d0 k8 (uf5 q mv.tn) (Ayw q failB) (LEZ q jetPay) (Fkm q Mh) (DzR q Mh) (by change (512+(JB+((-2)*(x 15)+((-4)*(x 18)+8*(x 19)))))≤0;linarith only[E1j,cashmin]) (EVh q LN) (BYo q RU.tr.1) (HRy q Ww) (LE8 q jetPay) (LE9 q jetPay) (FkN q Ww) (LFE q jetPay) (LFF q jetPay) (IZ4 q Ww) (IZ5 q Ww) (usA q RU.tr.2) (u2A q RU.tr.1) (HXs q LN) (Fnx q LN) (LNk q jetPay) (FoT q Ww) (Agu q failB) (BIZ q Aa6) d6 (FXA q RU.tr.1) (HDV q env) (BMG q RU.tr.2) (LTK q LN) (Daj q LN) (LUL q jetPay) (LUM q jetPay) (udr q b.Nh) d6 (FXA q RU.tr.1) (CHE q RU.tr.2) (Fny q LN) (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) d7 f2 b0 b8 g7 e8 b9 c8 d1 f3 b1 b6 (u1g q AFm pos) (ui4 q Qp pos) g9 h5 f4 f5 (Ji8 q FsF pos) (Ji9 q FJ6 pos) c0 b3 d8 d9 e0 d2 e1 e9 e2 d3 b2 (jF q pos) e5 c9 f6 c1 d5 c2 c6 b7 c3 c7 l0 i4 i5 i6 f7 e6 f8 e3 k1 k2 f0 g6 k3 d6 k4
    .exact R3w (z:=q) e8 f6 (GYD q Mh) (Ayw q failB) (by change (512+(JB+((-2)*(x 15)+((-4)*(x 18)+8*(x 19)))))≤0;linarith only[E1j,cashmin]) (OXH q jetPay) (OXS q jetPay) (EVh q LN) (GRT q LN) (IZc q LN) d1 e5 (uhS q b.PE) (LE7 q Ww) (HRy q Ww) (LE8 q jetPay) (LE9 q jetPay) (FkN q Ww) (LFE q jetPay) (LFF q jetPay) (LEZ q jetPay) (OL9 q jetPay) (CUN q RU.tr.2) (u2A q RU.tr.1) (DUU q RU.tr.1) (E18 q LN) (HXs q LN) (ErG q mv.AAS.sh) (Daj q LN) (Agu q failB) (BIZ q Aa6) (udr q b.Nh) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (FoT q Ww) (LNk q jetPay) (uf5 q r.tn) c6 c9 (LUM q jetPay) (LUL q jetPay) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) b7 (DKQ q Mh) (HDV q env) f0 (Fny q LN) (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) d7 d0 b0 b8 b9 c8 b5 f3 b1 b6 (uz5 q AFm neg) (ui5 q Qp neg) h5 f4 f5 k8 (Rif q FsF neg) (Mtf q FJ6 neg) c0 b3 d8 d9 e0 d2 e1 e2 d3 b2 b4 c1 c2 c3 c7 i4 i5 i6 f7 e6 f8 e3 k5 k6 f1
   | d=>
    obtain ⟨O7,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have shape:=c128 rfl
    have EOO:JB+O7<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    have FJ6:4*sr+21*O7<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have FsF:2*mix+5*O7<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:KP:=⟨JB,back,Ov,O7,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=LN.mn
    norm_num at mn
    have MG:=LN.AKC (by decide)
    norm_num at MG
    have BF1:=LN.ABP (by decide)
    have Qp:=AD0.1.1
    norm_num at Qp
    have AFm:=AD0.1.2
    norm_num at AFm
    have d7:=AYa q failB
    have d0:=Bun q BF1
    have f2:=urv q r.r2
    have b0:=udf q b.NI
    have b8:=ue8 q r.r3
    have c4:=udr q b.Nh
    have g7:=uz4 q r.r5
    have e8:=ug9 q b.Tb
    have b9:=ud8 q r.r0
    have c8:=uen q r.r4
    have d1:=ueR q b.Oa
    have b5:=ueE q r.r6
    have g8:=uk5 q r.r7
    have f3:=Mtb q cashmin
    have b1:=umS q MG
    have b6:=uoQ q mn
    have h4:=Mtd q EOO
    have f5:=u3s q ASk
    have c0:=uej q LN.cc
    have b3:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have e0:=uiE q gn
    have d2:=ufd q r.ha
    have e1:=ug3 q jn
    have e9:=umJ q ln
    have e2:=uge q lm
    have d3:=ufe q r.sn
    have b2:=udX q b.p9
    have b4:=udY q b.Ox
    have e5:=uiN q b.Ox
    have c9:=ud3 q b.p8
    have f6:=ujf q b.PE
    have c1:=ueI q LN.xx
    have d5:=ueC q b.OY
    have b7:=udt q b.n3
    have c3:=FHl q Ww
    have i2:=SJG q jetPay
    have k9:=SJI q jetPay
    have i7:=SIe q jetPay
    have d4:=DKQ q Mh
    have e3:=E1z q Mh
    have d6:=uqG q RU.tr.1
    have j7:=SEm q LN
    have j8:=SEn q LN
    have f0:=MyQ q LN
    have g6:=JnO q LN
    have f1:=MyR q shape
    have j9:=SEo q LN
    have k0:=SEp q LN
    by_contra! KG
    obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact R3t (z:=q) (Ayw q failB) (LE6 q jetPay) (IZ1 q Ww) (IZ2 q Ww) (LEe q Ww) (Fkm q Mh) (IbH q Mh) (by change (256+(JB+((-1)*(x 15)+((-2)*(x 18)+4*(x 19)))))≤0;linarith only[EOO,cashmin]) (Bxv q mv.AAS.sh) (EVh q LN) (BYo q RU.tr.1) (BIb q RU.tr.2) (HRy q Ww) (FkN q Ww) (usA q RU.tr.2) (u2A q RU.tr.1) (Fnx q LN) (uft q AIg) (LNi q jetPay) (FoT q Ww) (Agu q failB) (BIZ q Aa6) (LNj q jetPay) (uml q RU.tr.1) d6 (FXA q RU.tr.1) (HDV q env) (BMG q RU.tr.2) (Daj q LN) (CHF q LN) (udh q b.n0) (ueh q b.n1) (LUD q jetPay) (LUE q jetPay) (OxE q jetPay) (C6m q Mh) (uf5 q r.tn) d4 (OxD q jetPay) b5 d6 (BLA q bad5) (B9U q bad1) (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) d7 d0 f2 b0 b8 c4 g7 e8 b9 c8 d1 g8 f3 b1 b6 (u1g q AFm pos) (ui4 q Qp pos) h4 f5 (Ji8 q FsF pos) (Ji9 q FJ6 pos) c0 b3 d8 d9 e0 d2 e1 e9 e2 d3 b2 (jF q pos) b4 e5 c9 f6 c1 d5 b7 c3 i2 k9 i7 e3 j7 j8 f0 g6 d6 f1
    .exact R3u (z:=q) (uwd q mv.core.uii.r2) c9 (C6m q Mh) (Ayw q failB) (Fkm q Mh) (DzR q Mh) (by change (256+(JB+((-1)*(x 15)+((-2)*(x 18)+4*(x 19)))))≤0;linarith only[EOO,cashmin]) (OWQ q jetPay) (OWR q jetPay) (OWS q jetPay) (OWT q jetPay) (OWU q jetPay) (OWV q jetPay) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (EVh q LN) (GRT q LN) (IZd q LN) (Dyv q LN) (Ois q LN) (EpT q LN) (GRU q LN) d1 (uiz q b.r3) b6 (uft q AIg) (uhS q b.PE) (OOY q jetPay) (LE6 q jetPay) (HRy q Ww) (FkN q Ww) (IZ1 q Ww) (OLr q Ww) (OLs q Ww) (IZ2 q Ww) (LEe q Ww) (IZ4 q Ww) (IZ5 q Ww) (u0O q LN) (CUN q RU.tr.2) f1 (DUV q LN) (E1t q LN) (DUU q RU.tr.1) (HXs q LN) (LTE q LN) (Fny q LN) (Daj q LN) (HX3 q LN) (Agu q failB) (BIZ q Aa6) (LNi q jetPay) (FoT q Ww) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (uf5 q r.tn) (LNj q jetPay) (CWa q bad9) c4 (udh q b.n0) (ueh q b.n1) (LUD q jetPay) (LUE q jetPay) (HDV q env) (HXx q LN) (BLA q bad5) (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) d7 d0 b0 b8 b9 c8 b5 f3 b1 (uz5 q AFm neg) (ui5 q Qp neg) h4 f5 c0 b3 d8 d9 e0 d2 e1 e2 d3 b2 b4 c1 d5 b7 c3 i2 i7 d4 e3 j9 k0
   | z=>
    obtain ⟨O7,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:KP:=⟨JB,back,Ov,O7,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have MG:=LN.AKC (by decide)
    norm_num at MG
    have Qp:=AD0.1.1
    norm_num at Qp
    have AFm:=AD0.1.2
    norm_num at AFm
    have d7:=AYa q failB
    have b0:=udf q b.NI
    have b8:=ue8 q r.r3
    have c4:=udr q b.Nh
    have b9:=ud8 q r.r0
    have b5:=ueE q r.r6
    have b1:=umS q MG
    have c0:=uej q LN.cc
    have b3:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have e1:=ug3 q jn
    have c5:=ueb q LN.Kw
    have e9:=umJ q ln
    have b2:=udX q b.p9
    have b4:=udY q b.Ox
    have c9:=ud3 q b.p8
    have c1:=ueI q LN.xx
    have c2:=udh q b.n0
    have c6:=ueh q b.n1
    have c7:=C6m q Mh
    have i3:=SJL q jetPay
    have l1:=SJi q jetPay
    have l2:=SJm q jetPay
    have d4:=DKQ q Mh
    have e6:=Jn6 q Ww
    have g4:=F9q q Mh
    have f8:=GBm q Mh
    by_contra! KG
    obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact R3x (z:=q) (uz4 q r.r5) (ug9 q b.Tb) (uen q r.r4) (Bun q BF1) b3 (uiN q b.Ox) (ujf q b.PE) (FHl q Ww) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (Aru q bad7) jf75 (LUN q jetPay) b5 (ufd q r.ha) (ufe q r.sn) b4 (uqG q RU.tr.1) (ArN q bad6) d7 b0 b8 c4 b9 b1 (ui4 q Qp pos) c0 d8 d9 e1 c5 e9 b2 c9 c1 c2 c6 c7 i3 l2 d4 g4 f8
    .exact R3y (z:=q) (u3s q ASk) (ufd q mv.ha) (ufe q mv.sn) (Agu q failB) (Bxw q bad11) (uz4 q r.r5) (ug9 q b.Tb) b1 (uiN q b.Ox) (ujf q b.PE) (FHl q Ww) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (uml q RU.tr.1) (uen q r.r4) (Bun q BF1) c5 (ueC q b.OY) (udt q b.n3) (Js7 q Ww) (E1z q Mh) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (At0 q bad3) (Aru q bad7) jf75 (LUN q jetPay) (A6b q AYq) (ArN q bad6) d7 b0 b8 c4 b9 b5 (uz5 q AFm neg) (ui5 q Qp neg) c0 b3 d8 d9 e1 e9 b2 b4 c9 c1 c2 c6 c7 i3 l1 d4 e6 f8
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have BF1:=LN.ABP (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have d7:=AYa q failB
   have e7:=ATK q gate.AAk
   have d0:=Bun q BF1
   have b0:=udf q b.NI
   have b8:=ue8 q r.r3
   have c4:=udr q b.Nh
   have b9:=ud8 q r.r0
   have c8:=uen q r.r4
   have b5:=ueE q r.r6
   have b1:=umS q MG
   have b6:=uoQ q mn
   have h6:=unh q r.bn
   have f4:=uft q AIg
   have b3:=udW q r.dn
   have h7:=ulq q jt
   have e4:=udy q r.un
   have e0:=uiE q gn
   have d2:=ufd q r.ha
   have c5:=ueb q LN.Kw
   have e2:=uge q lm
   have d3:=ufe q r.sn
   have b2:=udX q b.p9
   have b4:=udY q b.Ox
   have c2:=udh q b.n0
   have b7:=udt q b.n3
   have c3:=FHl q Ww
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R3r (z:=q) d7 e7 d0 b0 b8 c4 b9 c8 b5 b1 b6 (ui4 q Qp pos) (ugM q KG) h6 f4 b3 h7 e4 e0 c5 e2 b2 b4 c2 b7 c3
   .exact R3s (z:=q) d7 e7 d0 b0 b8 b9 c8 b5 b1 b6 (ui5 q Qp neg) (ugM q KG) h6 f4 b3 h7 e4 e0 d2 c5 e2 d3 b2 b4 c2 b7 c3
theorem S0E {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 128 d ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 128 d C S74 ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 128 d C ->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using Ww
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=Avh q gate.APS
 have _g0:=BJq q gate.AY1
 have _g1:=Cp5 q gate.BTg
 have _g2:=FmF q gate.FkE
 have _g3:=Ah4 q gate.AMw
 have _g4:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have BF1:=LN.ABP (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have a9:=Aso q gate.AOL
 have g2:=Ac7 q gate.AMo
 have g3:=ALT q gate.AEZ
 have d9:=A5e q gate.ATI
 have e6:=BCf q gate.AP7
 have f4:=ATK q gate.AAk
 have e8:=A4G q gate.AM3
 have c5:=Bun q BF1
 have c2:=udf q b.NI
 have c0:=udr q b.Nh
 have e3:=ug9 q b.Tb
 have b6:=ueo q b.Ns
 have f6:=uwd q b.r2
 have b7:=ueR q b.Oa
 have c3:=uiy q b.r0
 have e9:=uoP q b.r1
 have f0:=uiz q b.r3
 have b0:=umS q MG
 have b1:=uoQ q mn
 have d8:=uej q LN.cc
 have b2:=udW q (le_refl 0)
 have c7:=uf5 q (le_refl 0)
 have c8:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c9:=ueb q LN.Kw
 have b4:=udX q b.p9
 have c1:=udY q b.Ox
 have e2:=uiN q b.Ox
 have d4:=ud3 q b.p8
 have f1:=uhS q b.PE
 have b8:=ueI q LN.xx
 have d5:=ueC q b.OY
 have e4:=uuE q rfl
 have c6:=ug5 q rfl
 have f7:=uqA q b.hz
 have b5:=udh q b.n0
 have d6:=ueh q b.n1
 have d1:=udt q b.n3
 have c4:=HZz q _s0
 have f8:=IlS q _s
 have f2:=GYD q _s
 have e5:=SGz q _s0 rfl (by norm_num [q])
 have d2:=SID q _s0 rfl
 have d0:=FXS q _s0 rfl
 have f9:=SIU q _s1 rfl
 have b9:=IBl q _s0
 have d7:=FXF q _s
 have f3:=F9q q _s
 have e7:=uqG q RU.tr.1
 have f5:=uws q RU.tr.1
 have e0:=usA q RU.tr.2
 have d3:=E1t q LN
 have g0:=MyZ q LN
 have g1:=SEt q LN
 have e1:=SEu q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RbY (z:=q) f4 c5 c2 c0 b6 b7 b0 b1 (ui4 q Qp pos) (ugS q KG) b2 b3 c9 b4 d4 b5 d1 c4 f8
  .exact RbZ (z:=q) f4 c5 c2 c0 b6 b7 c3 b0 b1 (ui5 q Qp neg) (ugS q KG) b2 b3 c9 b4 c1 b5 d1 c4 f8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rba (z:=q) (u0O q LN) e6 c7 d4 (ErH q LN) (CHF q LN) a9 e8 c5 c0 e3 b6 b7 c3 e9 b0 b1 (ui4 q Qp pos) (uf9 q KG) d8 b2 c8 b3 b4 (jF q pos) c1 e2 b8 c6 b5 d6 c4 f2 d2 d0 b9 g0 d3 f5 e0
  .exact Rbb (z:=q) (u0O q LN) (CUN q RU.tr.2) e0 (u2A q RU.tr.1) (E2A q LN) e6 c7 d5 (EgZ q _s) e2 e3 e9 f1 f0 e7 f5 (EHc q (by rcases RU.degrees.first with e|e;left;unfold terminalSmall.CBI at e;linarith only[e];right;unfold terminalSmall.CBJ at e;linarith only[e])) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (FHD q LN) (Fn2 q LN) (GXJ q LN) (ErH q LN) (CHF q LN) a9 e8 c5 c2 c0 b6 b7 c3 b0 b1 (ui5 q Qp neg) (uf9 q KG) d8 b2 c8 b3 b4 c1 b8 c6 b5 d6 c4 f2 d2 d0 b9 g1 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rbc (z:=q) _g (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(C6g q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(C6g q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩⟩) | z=>exact (Or.inr ⟨(ErW q J75 jf75 (by simpa only [q,AAl] using jp75)),(ErX q J75 jf75 (by simpa only [q,AAl] using jp75))⟩)) d9 (AmE q KG) c2 c0 b6 b0 b1 (ui4 q Qp pos) b2 c8 b3 c9 b4 (jF q pos) d4 b8 d5 b5 d1 c4 d7
  .exact Rbd (z:=q) _g (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(C6g q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(C6g q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩⟩) | z=>exact (Or.inr ⟨(ErW q J75 jf75 (by simpa only [q,AAl] using jp75)),(ErX q J75 jf75 (by simpa only [q,AAl] using jp75))⟩)) d9 (AmE q KG) c2 c0 b6 b7 c3 b0 b1 (ui5 q Qp neg) b2 c8 b3 c9 b4 c1 b8 d5 b5 d1 c4 d7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rcg (z:=q) a9 e6 c5 c2 c0 e3 b6 f6 b7 c3 e9 b0 b1 (ui4 q Qp pos) (ugA q KG) b2 c7 b3 b4 (jF q pos) c1 e2 d4 b8 c6 b5 c4 f2 d2 d0 b9 e1 d3 e7 e0
  .exact Rch (z:=q) a9 e6 c5 c2 c0 b6 b7 c3 b0 b1 (ui5 q Qp neg) (ugA q KG) d8 b2 c7 b3 b4 c1 b8 d5 c6 b5 c4 f2 d2 d0 b9 e1 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rcj (z:=q) (FXF q _s) (A0J q gate.AhO) e3 c3 c1 e2 (ujf q b.PE) (C6m q _s) _g3 _g0 (u0O q LN) e0 (u2A q RU.tr.1) (DUV q LN) (GBl q LN) (E18 q LN) d3 _g c5 d6 (EgZ q _s) d8 d5 c6 d0 b7 e1 _g4 d9 c2 c0 b6 b0 b1 (ui4 q Qp pos) (ugL q KG) b2 c8 b3 b4 (jF q pos) d4 b8 e4 b5 c4 e5 d2 b9
  .exact Rck (z:=q) (FXF q _s) (A0J q gate.AhO) _g3 _g0 (EOm q LN) (E18 q LN) d3 _g c5 d6 (EgZ q _s) d8 d5 c6 d0 e1 _g4 d9 c2 c0 b6 b7 c3 b0 b1 (ui5 q Qp neg) (ugL q KG) b2 c8 b3 b4 c1 b8 e4 b5 c4 e5 d2 b9
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rcl (z:=q) (Epg q _s) c3 d8 c1 c6 d6 d0 (GB0 q _s) _g0 _g b7 c7 _g1 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(C6g q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(C6g q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩⟩) | z=>exact (Or.inr ⟨(ErW q J75 jf75 (by simpa only [q,AAl] using jp75)),(ErX q J75 jf75 (by simpa only [q,AAl] using jp75))⟩)) (LUK q _s) c5 b9 (HXw q LN) d9 c2 c0 b6 b0 b1 (ui4 q Qp pos) (ugK q KG) b2 c8 b3 c9 b4 (jF q pos) d4 b8 d5 b5 d1 c4 d7
  .exact Rcm (z:=q) _g c7 d4 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(C6g q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf)),(C6g q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))⟩⟩) | z=>exact (Or.inr ⟨(ErW q J75 jf75 (by simpa only [q,AAl] using jp75)),(ErX q J75 jf75 (by simpa only [q,AAl] using jp75))⟩)) (LUK q _s) c5 b9 (HXw q LN) d9 c2 c0 b6 b7 c3 b0 b1 (ui5 q Qp neg) (ugK q KG) b2 c8 b3 c9 b4 c1 b8 d5 b5 d1 c4 d7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rcn (z:=q) (Epg q _s) b7 e2 _g0 e0 (u2A q RU.tr.1) _g2 _g c7 b9 _g1 d9 c2 c0 b6 b0 b1 (ui4 q Qp pos) (ugJ q KG) b2 c8 b3 c9 b4 (jF q pos) d4 b8 d5 b5 d1 c4 d7
  .exact Rcp (z:=q) (C6m q _s) (Epg q _s) c5 d8 _g0 (EOm q LN) _g2 _g c7 b9 _g1 d9 c2 c0 b6 b7 c3 b0 b1 (ui5 q Qp neg) (ugJ q KG) b2 c8 b3 c9 b4 c1 b8 d5 b5 d1 c4 d7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rcq (z:=q) a9 e6 e8 c5 c2 c0 e3 b6 f6 b7 c3 e9 b0 b1 (ui4 q Qp pos) (ugC q KG) b2 c7 b3 b4 (jF q pos) c1 e2 d4 b8 c6 b5 c4 d2 d0 b9 e1 d3 e7 e0
  .exact Rcr (z:=q) a9 e6 e8 c5 c2 c0 b6 b7 c3 b0 b1 (ui5 q Qp neg) (ugC q KG) d8 b2 c7 b3 b4 c1 b8 d5 c6 b5 c4 d2 d0 b9 e1 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rcs (z:=q) c9 c6 d0 d7 (DKQ q _s) d9 c5 b6 b7 c3 b0 b1 (ui4 q Qp pos) (ugE q KG) b2 b3 b4 (jF q pos) c1 b8 e4 b5 d1 e5 d2 b9 f3
  .exact Rct (z:=q) b6 c3 c9 c6 d0 (DKQ q _s) d9 c5 b7 f0 b0 b1 (ui5 q Qp neg) (ugE q KG) b2 b3 b4 c1 f1 b8 e4 b5 d1 e5 d2 b9 d7 f3
 .by_contra! KG
  rcases WX with pos|neg
  .exact R1t (z:=q) c2 c0 c7 b4 (DKQ q _s) g2 f4 c5 b6 b7 c3 b0 b1 (ui4 q Qp pos) (ugB q KG) b2 b3 (jF q pos) c1 b8 c6 f7 b5 d6 d1 d2 b9
  .exact R1u (z:=q) c7 b4 (DKQ q _s) g2 f4 c5 b6 b7 c3 f0 b0 b1 (ui5 q Qp neg) (ugB q KG) b2 b3 c1 f1 b8 c6 f7 b5 d6 d1 d2 b9
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rcu (z:=q) c7 (BfN q ARS) (B9C q AQd) (BYn q AQ9) e3 e2 (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) b7 e7 d3 e6 c5 b9 (EgZ q _s) (FoK q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 e8 c2 c0 b6 b0 b1 (ui4 q Qp pos) (A4F q b.n3 ARS) (Atx q b.n3 AQd) b2 c8 b3 c9 b4 (jF q pos) d4 b8 c6 b5 d6 d0 f9
  .exact Rcv (z:=q) (BfN q ARS) (B9C q AQd) (BYn q AQ9) c7 c4 d8 (FHD q LN) e6 c5 b9 (EgZ q _s) (FoK q _s1) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 e8 c2 c0 b6 b7 b0 b1 (ui5 q Qp neg) (A4F q b.n3 ARS) (Atx q b.n3 AQd) b2 c8 b3 c9 b4 d4 b8 c6 b5 d6 d0 f9
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rcw (z:=q) c9 d9 c5 b6 b7 c3 b0 b1 (ui4 q Qp pos) (ugj q AMA) b2 c8 b3 b4 (jF q pos) c1 b8 e4 b5 d6 e5 b9 d7
  .exact Rcx (z:=q) _g c9 (DKQ q _s) (EgZ q _s) (GBm q _s) d9 c5 b7 f0 b0 b1 (ui5 q Qp neg) (ugj q AMA) b2 c8 b3 b4 c1 f1 b8 e4 b5 d6 e5 b9 d7 f3
theorem SQ2 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 128 d ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip db (2*dt+du) (back+Ov) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 128 d C S74 ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 128 d C ->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=Ah4 q gate.AMw
 have _g0:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have BF1:=LN.ABP (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=Aso q gate.AOL
 have h0:=Ac7 q gate.AMo
 have c9:=ATK q gate.AAk
 have f0:=Bun q BF1
 have b0:=udf q b.NI
 have c3:=ue8 q r.r3
 have c7:=udr q b.Nh
 have f1:=ug9 q b.Tb
 have c4:=ud8 q r.r0
 have c5:=uen q r.r4
 have e2:=ueo q b.Ns
 have e3:=ueR q b.Oa
 have b8:=ueE q r.r6
 have h4:=uk5 q r.r7
 have b1:=umS q MG
 have b2:=uoQ q mn
 have c8:=uej q LN.cc
 have b9:=udW q r.dn
 have f4:=ujr q Ado
 have e4:=uf5 q r.tn
 have f6:=ugu q r.ht
 have c1:=udy q r.un
 have f8:=ujs q r.ixn
 have d3:=ufd q r.ha
 have b6:=ueb q LN.Kw
 have d5:=ufe q r.sn
 have b3:=udX q b.p9
 have b7:=udY q b.Ox
 have g0:=uiN q b.Ox
 have d0:=ud3 q b.p8
 have h5:=ujf q b.PE
 have b4:=ueI q LN.xx
 have e8:=ueC q b.OY
 have e5:=ug5 q rfl
 have c0:=udh q b.n0
 have c2:=ueh q b.n1
 have d1:=udt q b.n3
 have c6:=HZz q Ww
 have d6:=LWy q Ww
 have d7:=Mzy q Ww
 have d8:=Mz5 q Ww
 have b5:=IBl q Ww
 have d9:=M0h q Ww
 have g1:=F9q q Mh
 have e1:=E1z q Mh
 have e9:=uml q RU.tr.1
 have h6:=FWv q LN
 have g2:=u0O q LN
 have h7:=u4T q RU.tr.1
 have h8:=uww q RU.tr.2
 have g3:=JnM q LN
 have g4:=IEv q LN
 have g5:=JnN q LN
 have g6:=Js2 q LN
 have e6:=SD8 q LN
 have g7:=M7e q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R3z (z:=q) (GSZ q Mh) (DzR q Mh) c4 b8 b7 e5 (FXS q Ww rfl) _g _g0 c2 d1 (C6m q Mh) (DKQ q Mh) c8 e8 e6 a9 h0 c9 f0 b0 c3 c5 b1 b2 (ui4 q Qp pos) (AlP q mv.tn KG) f6 c1 d3 b6 d5 b3 (jF q pos) b4 c0 b5 g1
  .exact R4A (z:=q) (GSZ q Mh) (DzR q Mh) e5 (FXS q Ww rfl) _g _g0 c2 d1 (C6m q Mh) (DKQ q Mh) c8 e8 e6 a9 h0 c9 f0 b0 c3 c4 c5 b8 b1 b2 (ui5 q Qp neg) (AlP q mv.tn KG) f6 c1 d3 b6 d5 b3 b7 b4 c0 b5 g1
 .by_contra! KG
  rcases WX with pos|neg
  .exact R4B (z:=q) c9 b0 c7 e2 e3 b1 b2 (ui4 q Qp pos) (ugb q KG) b9 e4 c1 b6 b3 d0 b4 c2 d1 b5
  .exact R4C (z:=q) c9 b0 c7 e2 e3 b8 b1 b2 (ui5 q Qp neg) (ugb q KG) b9 e4 c1 f8 b6 b3 b7 b4 c2 d1 b5
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R4D (z:=q) (IbH q Mh) c0 (uqA q b.hz) (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) (FXS q Ww rfl) (uiy q b.r0) b7 (GB0 q Mh) (C6m q Mh) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) e9 (BMG q RU.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) ABf),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) ABf),(C6g q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) ABf),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) ABf),(C6g q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩⟩) | z=>exact (Or.inr ⟨(ErW q J75 jf75 jp75),(ErX q J75 jf75 jp75)⟩)) c9 f0 b0 c7 f1 e2 e3 b1 b2 (ui4 q Qp pos) c8 b9 f4 e4 c1 b6 b3 (jF q pos) g0 d0 h5 b4 e5 c2 d1 c6 d6 d7 d8 b5 d9 e1 g6 e6 g3 g2 e9 (uhm q ⟨ht,KG⟩)
  .exact R4E (z:=q) (DzR q Mh) (IbH q Mh) (GRT q LN) (IZc q LN) (IZd q LN) (Dyv q LN) (EpT q LN) d0 (uqA q b.hz) c0 (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) (FXS q Ww rfl) (GYD q Mh) (DKQ q Mh) (EgZ q Mh) (GB0 q Mh) g0 e9 g2 (Fn2 q LN) (Daj q LN) (CHF q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) ABf),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) ABf),(C6g q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) ABf),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) ABf),(C6g q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩⟩) | z=>exact (Or.inr ⟨(ErW q J75 jf75 jp75),(ErX q J75 jf75 jp75)⟩)) (uiy q b.r0) (C6m q Mh) (HXx q LN) c9 f0 b0 c7 f1 e2 e3 b8 h4 b1 b2 (ui5 q Qp neg) c8 b9 f4 e4 c1 f8 b6 b3 b7 b4 e8 e5 c2 d1 c6 d6 d7 d8 b5 d9 e1 g4 g7 h6 g5 h7 h8 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have e7:=AYa q failB
   have b0:=udf q b.NI
   have c3:=ue8 q r.r3
   have c7:=udr q b.Nh
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have b8:=ueE q r.r6
   have b1:=umS q MG
   have b2:=uoQ q mn
   have d2:=uft q AIg
   have c8:=uej q LN.cc
   have b9:=udW q r.dn
   have f2:=uiY q bound
   have f3:=uid q gm
   have f9:=ug3 q jn
   have b6:=ueb q LN.Kw
   have d4:=uge q lm
   have b3:=udX q b.p9
   have b7:=udY q b.Ox
   have d0:=ud3 q b.p8
   have b4:=ueI q LN.xx
   have c0:=udh q b.n0
   have c2:=ueh q b.n1
   have c6:=HZz q Ww
   have d6:=LWy q Ww
   have d7:=Mzy q Ww
   have d8:=Mz5 q Ww
   have b5:=IBl q Ww
   have d9:=M0h q Ww
   have e0:=M0z q Ww
   have e1:=E1z q Mh
   have g8:=SD9 q LN
   have g9:=SEA q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4F (z:=q) (uf5 q mv.tn) (Ayw q failB) (uz4 q r.r5) (u3s q ASk) (uiE q gn) (umJ q ln) (ug5 q rfl) (FXS q Ww rfl) (DKQ q Mh) (Agu q failB) (usA q RU.tr.2) (u2A q RU.tr.1) (E2A q LN) (M7h q LN) (E18 q LN) (Fny q LN) (udt q b.n3) (At0 q bad3) (ug9 q b.Tb) (ueR q b.Oa) (uiN q b.Ox) (ujf q b.PE) c6 (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (ufd q r.ha) (ufe q r.sn) (uqA q b.hz) (Aru q bad7) b8 b7 (C6m q Mh) (ueC q b.OY) (uml q RU.tr.1) (u0O q LN) (BO5 q RU.tr.1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) ABf),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) ABf),(C6g q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) ABf),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) ABf),(C6g q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩⟩) | z=>exact (Or.inr ⟨(ErW q J75 jf75 jp75),(ErX q J75 jf75 jp75)⟩)) (FWv q LN) (u0O q LN) (IEv q LN) (M7e q LN) (HXx q LN) (A6b q AYq) (ArN q bad6) e7 b0 c3 c7 c4 c5 b1 b2 (ui4 q Qp pos) d2 c8 b9 f2 f3 f9 d4 b3 (jF q pos) d0 b4 c0 c2 d6 d7 d8 b5 d9 e0 e1 g8
   .exact R4G (z:=q) (urv q mv.AAS.BgV) (ug9 q mv.core.uii.Tb) (uwd q mv.core.uii.r2) (uiy q mv.core.uii.r0) (uf5 q mv.tn) (BIZ q Aa6) (Ayw q failB) (Fkm q Mh) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (Dyv q LN) (BIb q RU.tr.2) (Agu q failB) (udt q b.n3) (At0 q bad3) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) c2 (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (Aru q bad7) (uqA q b.hz) (ug5 q rfl) (FXS q Ww rfl) (ueC q b.OY) (u0O q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) ABf),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) ABf),(C6g q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩⟩) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(C6e q T75 (by dsimp only [q];linarith only[tc75]) ABf),⟨(C6f q T75 (by dsimp only [q];linarith only[tc75]) ABf),(C6g q T75 (by dsimp only [q];linarith only[tc75]) ABf)⟩⟩) | z=>exact (Or.inr ⟨(ErW q J75 jf75 jp75),(ErX q J75 jf75 jp75)⟩)) (C6m q Mh) (u0O q LN) (IEv q LN) (Fnx q LN) (A6b q AYq) (ArN q bad6) e7 b0 c3 c7 c4 c5 b8 b1 b2 (ui5 q Qp neg) d2 c8 b9 f2 f3 f9 b6 d4 b3 b7 d0 b4 c0 c6 d6 d7 d8 b5 d9 e0 e1 g9
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have e7:=AYa q failB
   have c9:=ATK q gate.AAk
   have h3:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have c3:=ue8 q r.r3
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have b8:=ueE q r.r6
   have b1:=umS q MG
   have b2:=uoQ q mn
   have d2:=uft q AIg
   have b9:=udW q r.dn
   have f5:=ulq q jt
   have c1:=udy q r.un
   have f7:=uiE q gn
   have d3:=ufd q r.ha
   have b6:=ueb q LN.Kw
   have d4:=uge q lm
   have d5:=ufe q r.sn
   have b3:=udX q b.p9
   have b7:=udY q b.Ox
   have b4:=ueI q LN.xx
   have c0:=udh q b.n0
   have c6:=HZz q Ww
   have b5:=IBl q Ww
   have e0:=M0z q Ww
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4H (z:=q) e7 c9 h3 b0 c3 c4 c5 b8 b1 b2 (ui4 q Qp pos) (ugM q KG) d2 b9 f5 c1 f7 d3 b6 d4 d5 b3 b7 b4 c0 c6 b5 e0
   .exact R4I (z:=q) e7 c9 h3 b0 c3 c4 c5 b8 b1 b2 (ui5 q Qp neg) (ugM q KG) d2 b9 f5 c1 f7 d3 b6 d4 d5 b3 b7 b4 c0 c6 b5 e0
theorem S0F {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 16 d ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 16 d C S74 ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 16 d C ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Ww
 have _g:=ALT q gate.AEZ
 have _g0:=A0M q gate.AZF
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have a9:=Aso q gate.AOL
 have e1:=Ac7 q gate.AMo
 have e6:=ALT q gate.AEZ
 have e2:=Avh q gate.APS
 have d5:=ATK q gate.AAk
 have d6:=A4G q gate.AM3
 have b0:=udf q b.NI
 have b1:=udr q b.Nh
 have b2:=ueo q b.Ns
 have b3:=ueR q b.Oa
 have b4:=up9 q MG
 have d4:=uuD q mn
 have d7:=uiy q b.r0
 have e3:=uiz q b.r3
 have b5:=IAI q AFm
 have c5:=uej q LN.cc
 have b6:=udW q (le_refl 0)
 have c9:=uf5 q (le_refl 0)
 have d0:=ui6 q ht
 have b7:=udy q (le_refl 0)
 have b8:=ueb q LN.Kw
 have b9:=udX q b.p9
 have d8:=udY q b.Ox
 have c4:=ud3 q b.p8
 have e5:=uhS q b.PE
 have c0:=ueI q LN.xx
 have d9:=ueC q b.OY
 have c6:=ug5 q rfl
 have c1:=udh q b.n0
 have e0:=ueh q b.n1
 have c7:=udt q b.n3
 have d1:=SHa q _s
 have c8:=HDY q _s rfl
 have d2:=IBG q _s
 have c2:=IBI q _s
 have c3:=HDI q _s
 have d3:=CUP q LN
 have e4:=SEv q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rcy (z:=q) d5 b0 b1 b2 b3 b4 d4 b5 (ujJ q Qp pos) (ugS q KG) c5 b6 c9 d0 b7 b8 b9 c4 c0 c1 c7 d1 d2 c2 c3 d3
  .exact Rcz (z:=q) d5 b0 b1 b2 b3 b4 b5 (ujK q Qp neg) (ugS q KG) c5 b6 c9 d0 b7 b8 b9 c4 c0 d9 c1 c7 d1 d2 c2 c3 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rc0 (z:=q) (BCf q gate.AP7) d4 c9 (BJo q gate.A5f) (BhQ q gate.Bce) (DZL q (by simpa only [q,AAl] using Mh)) (LEM q LN) a9 d6 b0 b1 b2 b3 b4 b5 (ujJ q Qp pos) (uf9 q KG) c5 b6 d0 b7 b8 b9 c4 c0 c6 c1 e0 c8 c2
  .exact Rc1 (z:=q) (BCf q gate.AP7) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c9 (BJo q gate.A5f) (BhQ q gate.Bce) (DZL q (by simpa only [q,AAl] using Mh)) (LEM q LN) a9 d6 b0 b1 b2 b3 b4 b5 (ujK q Qp neg) (uf9 q KG) c5 b6 d0 b7 b8 b9 c4 c0 c6 c1 e0 c8 c2
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rc2 (z:=q) e2 (AmE q KG) b0 b1 b2 b3 b4 b5 (ujJ q Qp pos) c5 b6 c9 b7 b8 b9 c4 c0 c6 c1 c7 c8 c2 c3
  .exact Rc3 (z:=q) e2 (AmE q KG) b0 b1 b2 b3 b4 b5 (ujK q Qp neg) c5 b6 b7 b8 b9 c4 c0 c6 c1 c7 d1 c8 c2 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rc4 (z:=q) d5 d6 b0 b1 b2 b3 b4 d4 b5 (ujJ q Qp pos) (ugA q KG) c5 b6 c9 d0 b7 b8 b9 c4 c0 c1 c7 d1 d2 c2 c3 e4
  .exact Rc5 (z:=q) d5 d6 b0 b1 b2 b3 b4 b5 (ujK q Qp neg) (ugA q KG) c5 b6 c9 d0 b7 b8 b9 c4 c0 d9 c1 c7 d1 d2 c2 c3 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rc6 (z:=q) d5 d4 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c9 e0 (A0J q gate.AhO) (BJo q gate.A5f) (CWR q gate.CWW) (EVz q (by simpa only [q,AAl] using Mh)) (DZL q (by simpa only [q,AAl] using Mh)) (DDr q LN) a9 d6 b0 b1 b2 b3 b4 b5 (ujJ q Qp pos) (ugL q KG) c5 b6 d0 b7 b8 b9 c4 c0 c6 c1 c8 c2 c3
  .exact Rc7 (z:=q) d5 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c9 d9 e0 (A0J q gate.AhO) (Bax q gate.BQn) (CWR q gate.CWW) (EVz q (by simpa only [q,AAl] using Mh)) (DZL q (by simpa only [q,AAl] using Mh)) (DDr q LN) a9 d6 b0 b1 b2 b3 b4 b5 (ujK q Qp neg) (ugL q KG) c5 b6 d0 b7 b8 b9 c4 c0 c6 c1 c8 c2 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rc8 (z:=q) e2 b0 b1 b2 b3 b4 b5 (ujJ q Qp pos) (ugK q KG) c5 b6 b7 b8 b9 c4 c0 c6 c1 c7 d1 c8 c2 c3
  .exact Rc9 (z:=q) e2 b0 b1 b2 b3 b4 b5 (ujK q Qp neg) (ugK q KG) c5 b6 b7 b8 b9 c4 c0 c6 c1 c7 d1 c8 c2 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdA (z:=q) e1 b0 b1 b2 b3 b4 b5 (ujJ q Qp pos) (ugJ q KG) c5 b6 c9 b7 b8 b9 c4 c0 c6 c1 c7 c8 c2 c3
  .exact RdB (z:=q) e1 b0 b1 b2 b3 b4 b5 (ujK q Qp neg) (ugJ q KG) c5 b6 c9 b7 b8 b9 c4 c0 c6 c1 c7 c8 c2 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdC (z:=q) d5 b0 b1 b2 b3 b4 d4 b5 (ujJ q Qp pos) (ugC q KG) c5 b6 c9 d0 b7 b8 b9 c4 c0 c1 c7 d1 d2 c2 c3 d3
  .exact RdD (z:=q) d5 b0 b1 b2 b3 b4 b5 (ujK q Qp neg) (ugC q KG) c5 b6 c9 d0 b7 b8 b9 c4 c0 d9 c1 c7 d1 d2 c2 c3 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdE (z:=q) a9 _g b0 b1 b2 b3 b4 d4 d7 b5 (ujJ q Qp pos) (ugE q KG) b6 c9 b7 b8 b9 d8 c0 c6 c1 c8 c2 c3
  .exact RdF (z:=q) a9 _g b0 b1 b2 b3 b4 d4 d7 b5 (ujK q Qp neg) (ugE q KG) b6 c9 b7 b8 b9 d8 c0 c6 c1 c8 c2 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact R1v (z:=q) _g0 (ug9 q b.Tb) (uwd q b.r2) d7 (uoP q b.r1) e3 c9 b9 d8 (uiN q b.Ox) (uqA q b.hz) c7 d2 (usA q RU.tr.2) (u2A q RU.tr.1) d3 d5 b0 b1 b2 b3 b4 d4 b5 (ujJ q Qp pos) (ugB q KG) b6 d0 b7 b8 (jF q pos) c4 c0 c1 d1 c2 c3
  .exact R1w (z:=q) _g0 b0 b1 c5 c9 c4 (uqA q b.hz) c7 d2 d3 d5 b2 b3 b4 d4 d7 e3 b5 (ujK q Qp neg) (ugB q KG) b6 d0 b7 b8 b9 d8 e5 c0 c1 d1 c2 c3
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact RdG (z:=q) (BW6 q gate.AfW) (BhQ q gate.Bce) (uqA q b.hz) (DUX q LN) (DEs q LN) (LUm q _s) b3 d5 c5 d1 c3 c9 d2 d3 a9 d6 b0 b1 b2 b4 d4 b5 (ujJ q Qp pos) (Atx q b.n3 AQd) b6 d0 b7 b8 b9 (jF q pos) c4 c0 c6 c1 e0 c8 c2
  .exact RdH (z:=q) (BW6 q gate.AfW) (BhQ q gate.Bce) (uqA q b.hz) (DUX q LN) (DEs q LN) (LUm q _s) d5 d1 c3 b4 c9 d2 d3 a9 d6 b0 b1 b2 b3 b5 (ujK q Qp neg) (Atx q b.n3 AQd) c5 b6 d0 b7 b8 b9 c4 c0 d9 c6 c1 e0 c8 c2
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact RdI (z:=q) e1 b0 b1 b2 b3 b4 d4 b5 (ujJ q Qp pos) (umf q Aeu) b6 b7 b8 b9 c4 c0 c6 c1 c7 c8 d2 c2 c3
  .exact RdJ (z:=q) e1 b0 b1 b2 b3 b4 d4 d7 b5 (ujK q Qp neg) (umf q Aeu) b6 b7 b8 b9 d8 c0 c6 c1 c7 c8 d2 c2 c3
theorem SQ3 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 16 d ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 16 d C S74 ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 16 d C ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g2:=Avh q gate.APS
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have c6:=Ac7 q gate.AMo
 have g2:=ALT q gate.AEZ
 have d2:=ATK q gate.AAk
 have f7:=CRa q SP.volume
 have f8:=BfY q SP.Ay6
 have b0:=udf q b.NI
 have d3:=ue8 q r.r3
 have c7:=udr q b.Nh
 have c2:=ud8 q r.r0
 have c3:=uen q r.r4
 have c8:=ueo q b.Ns
 have c9:=ueR q b.Oa
 have b1:=up9 q MG
 have c4:=ueE q r.r6
 have b2:=IAI q AFm
 have d4:=unh q r.bn
 have b3:=uej q LN.cc
 have b4:=udW q r.dn
 have e9:=ujr q Ado
 have f0:=uf5 q r.tn
 have d6:=ugu q r.ht
 have b5:=udy q r.un
 have e2:=ufd q r.ha
 have b6:=ueb q LN.Kw
 have e3:=ufe q r.sn
 have c1:=udX q b.p9
 have c5:=udY q b.Ox
 have d0:=ud3 q b.p8
 have b7:=ueI q LN.xx
 have e4:=ug5 q rfl
 have b9:=udh q b.n0
 have f5:=ueh q b.n1
 have d8:=udt q b.n3
 have d1:=Mys q Ww
 have d9:=Myu q Ww
 have b8:=IBG q Ww
 have c0:=IBI q Ww
 have e0:=HDI q Ww
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R4J (z:=q) a9 c6 (ALT q gate.AEZ) f7 b0 d3 c2 c3 b1 c4 b2 (ujJ q Qp pos) (AlP q mv.tn KG) b3 b4 d6 b5 b6 c1 c5 b7 b9 b8 e0
  .exact R4K (z:=q) a9 c6 f7 b0 d3 c2 c3 b1 c4 b2 (ujK q Qp neg) (AlP q mv.tn KG) b3 b4 d6 b5 e2 b6 e3 c1 c5 b7 b9 b8 e0
 .by_contra! KG
  rcases WX with pos|neg
  .exact R4L (z:=q) e4 (HDY q Ww rfl) a8 d2 b0 c7 c8 c9 b1 b2 (ujJ q Qp pos) (ugb q KG) b3 b4 b5 b6 c1 d0 b7 f5 d8 d1 b8 c0
  .exact R4M (z:=q) e4 (HDY q Ww rfl) a8 d2 b0 c7 c8 c9 b1 b2 (ujK q Qp neg) (ugb q KG) b3 b4 b5 b6 c1 d0 b7 f5 d8 d1 b8 c0
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R4N (z:=q) (by change -20272+(x 4+x 5)≤0;linarith only[SP.low]) (D1h q Mh) (Ah4 q gate.AMw) (LF2 q mv.core.uii.odd) (Epf q Mh) _g2 (HZG q Ww) d2 b5 b6 a8 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (HDY q Ww rfl) (HYH q Ww) c6 f8 b0 c7 c8 c9 b1 b2 (ujJ q Qp pos) d4 b3 b4 e9 f0 c1 d0 b7 e4 b9 d1 d9 b8 c0 (u18 q ⟨ht,KG⟩)
  .exact R4O (z:=q) (by change -20272+(x 4+x 5)≤0;linarith only[SP.low]) (D1h q Mh) (Ah4 q gate.AMw) (Epf q Mh) _g2 (HZG q Ww) d2 b5 b6 a8 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (HDY q Ww rfl) (HYH q Ww) c6 f8 b0 c7 c8 c9 b1 b2 (ujK q Qp neg) d4 b3 b4 e9 f0 c1 d0 b7 e4 b9 d1 d9 b8 c0 (u18 q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=ALT q gate.AEZ
   have _g0:=ATK q gate.AAk
   have _g1:=A0M q gate.AZF
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have a9:=Aso q gate.AOL
   have c6:=Ac7 q gate.AMo
   have e5:=AYa q failB
   have b0:=udf q b.NI
   have e7:=G1b q r.hb
   have c2:=ud8 q r.r0
   have c3:=uen q r.r4
   have b1:=up9 q MG
   have e1:=uuD q mn
   have c4:=ueE q r.r6
   have b2:=IAI q AFm
   have d5:=uft q AIg
   have b3:=uej q LN.cc
   have b4:=udW q r.dn
   have e8:=uid q gm
   have b5:=udy q r.un
   have f3:=ujs q r.ixn
   have e2:=ufd q r.ha
   have f4:=ug3 q jn
   have b6:=ueb q LN.Kw
   have d7:=uge q lm
   have e3:=ufe q r.sn
   have c5:=udY q b.Ox
   have b7:=ueI q LN.xx
   have b9:=udh q b.n0
   have d1:=Mys q Ww
   have d9:=Myu q Ww
   have b8:=IBG q Ww
   have c0:=IBI q Ww
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4P (z:=q) (uiY q bound) (Epf q Mh) (CMY q bad2) (ue8 q r.r3) (umJ q ln) (Agu q failB) (CWa q bad9) (D1h q Mh) (Fof q Mh) (Ah4 q gate.AMw) (BrY q gate.Asj) (DUX q LN) _g (BLA q bad5) (HZG q Ww) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (udr q b.Nh) (ueo q b.Ns) (ueR q b.Oa) _g0 b3 (ugu q r.ht) (udX q b.p9) (ud3 q b.p8) (udt q b.n3) _g1 (HDI q Ww) c2 c4 (ujr q Ado) (uf5 q r.tn) c5 (ug5 q rfl) (HYH q Ww) (FHA q LN) (CRq q lY) a9 c6 e5 b0 e7 c3 b1 e1 b2 (ujJ q Qp pos) d5 b4 e8 b5 f3 e2 f4 b6 d7 e3 (jF q pos) b7 b9 d1 d9 b8 c0
   .exact R4Q (z:=q) (uiY q bound) (BJo q gate.A5f) (Bax q gate.BQn) (Epf q Mh) (Agu q failB) (CWa q bad9) (D1h q Mh) (Fof q Mh) (DUX q LN) (DEs q LN) _g (BLA q bad5) (HZG q Ww) (ue8 q r.r3) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (udr q b.Nh) (ueo q b.Ns) (ueR q b.Oa) _g0 (ugu q r.ht) (udX q b.p9) (ud3 q b.p8) (ueC q b.OY) (udt q b.n3) _g1 (CMY q bad2) (HDI q Ww) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (HYH q Ww) (ujr q Ado) (uf5 q r.tn) (ug5 q rfl) e1 (FHA q LN) (CRq q lY) a9 c6 e5 b0 e7 c2 c3 b1 c4 b2 (ujK q Qp neg) d5 b3 b4 e8 b5 f3 e2 f4 b6 d7 e3 c5 b7 b9 d1 d9 b8 c0
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have a8:=A0M q gate.AZF
   have c6:=Ac7 q gate.AMo
   have e5:=AYa q failB
   have d2:=ATK q gate.AAk
   have b0:=udf q b.NI
   have d3:=ue8 q r.r3
   have c7:=udr q b.Nh
   have f9:=Cfu q r.r1
   have c2:=ud8 q r.r0
   have c3:=uen q r.r4
   have c8:=ueo q b.Ns
   have c9:=ueR q b.Oa
   have b1:=up9 q MG
   have e1:=uuD q mn
   have c4:=ueE q r.r6
   have g0:=uk5 q r.r7
   have b2:=IAI q AFm
   have d4:=unh q r.bn
   have d5:=uft q AIg
   have b3:=uej q LN.cc
   have b4:=udW q r.dn
   have f1:=ulq q jt
   have d6:=ugu q r.ht
   have b5:=udy q r.un
   have f2:=uiE q gn
   have b6:=ueb q LN.Kw
   have d7:=uge q lm
   have c1:=udX q b.p9
   have c5:=udY q b.Ox
   have d0:=ud3 q b.p8
   have b7:=ueI q LN.xx
   have g1:=ueC q b.OY
   have b9:=udh q b.n0
   have d8:=udt q b.n3
   have b8:=IBG q Ww
   have c0:=IBI q Ww
   have e0:=HDI q Ww
   have e6:=CUP q LN
   have f6:=MyS q
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4R (z:=q) a8 c6 e5 d2 b0 d3 c7 f9 c2 c3 c8 c9 b1 e1 c4 g0 b2 (ujJ q Qp pos) (ugM q KG) d4 d5 b3 b4 f1 d6 b5 f2 b6 d7 c1 c5 d0 b7 b9 d8 b8 c0 e0 e6 f6
   .exact R4S (z:=q) a8 c6 e5 d2 b0 d3 c7 c2 c3 c8 c9 b1 c4 b2 (ujK q Qp neg) (ugM q KG) d4 d5 b3 b4 f1 d6 b5 f2 b6 d7 c1 c5 d0 b7 g1 b9 d8 b8 c0 e0 e6
theorem S0G {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 16 d ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 16 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 16 d C S74 ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 16 d C ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Ww
 have _g:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases RU.degrees.AHX with e|e
  .left
   unfold terminalSmall.ut8 at e
   linear_combination e
  .right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have e6:=Ac7 q gate.AMo
 have g1:=ALT q gate.AEZ
 have d8:=Avh q gate.APS
 have d9:=A5e q gate.ATI
 have e0:=ATK q gate.AAk
 have e7:=A4G q gate.AM3
 have b8:=udf q b.NI
 have b9:=udr q b.Nh
 have e8:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have e9:=uwd q b.r2
 have b1:=ueR q b.Oa
 have b2:=up9 q MG
 have c2:=uuD q mn
 have c5:=uiy q b.r0
 have f0:=uoP q b.r1
 have f1:=uiz q b.r3
 have g0:=Ji6 q b.s
 have c9:=uej q LN.cc
 have b3:=udW q (le_refl 0)
 have b7:=uf5 q (le_refl 0)
 have c3:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have c0:=ueb q LN.Kw
 have b5:=udX q b.p9
 have c6:=udY q b.Ox
 have f2:=uiN q b.Ox
 have d4:=ud3 q b.p8
 have f7:=ujf q b.PE
 have f3:=uhS q b.PE
 have c4:=ueI q LN.xx
 have e4:=ueC q b.OY
 have c7:=uuE q rfl
 have e1:=ug5 q rfl
 have b6:=udh q b.n0
 have e5:=ueh q b.n1
 have d1:=udt q b.n3
 have d7:=HZy q _s
 have c8:=IlM q _s
 have c1:=GYB q _s
 have d0:=IBg q _s
 have e2:=M7r q _s rfl (by norm_num [q])
 have d2:=Jto q _s
 have d5:=SIv q _s rfl (by norm_num [q])
 have e3:=SIy q _s rfl
 have f8:=SI7 q (by simpa only [q,AAl] using AVX) rfl (by norm_num [q])
 have d6:=IBM q _s
 have f9:=uwv q shift
 have f4:=uqG q RU.tr.1
 have d3:=uyi q LN
 have f5:=u2A q RU.tr.1
 have f6:=JnP q RU.tr.2
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdK (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c4 (BJo q gate.A5f) (Bax q gate.BQn) (EVz q (by simpa only [q,AAl] using Mh)) (DDr q LN) (DUX q LN) c0 a8 e6 e0 b8 b9 e8 b0 e9 b1 b2 c2 c5 f0 (urw q AFm pos) (ujJ q Qp pos) (ugS q KG) c9 b3 b7 c3 b4 b5 (jF q pos) c6 d4 f7 e1 b6 d1 c1 e3 d6 d3 f4
  .exact RdL (z:=q) (Bax q gate.BQn) (LEk q LN) (DUX q LN) a8 (Bo7 q LN) c0 e6 e0 b8 b9 b0 b1 b2 c2 c5 (urx q AFm neg) (ujK q Qp neg) (ugS q KG) c9 b3 b7 c3 b4 b5 c6 e1 b6 d1 c1 d0 e3 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdM (z:=q) (BCf q gate.AP7) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (BhQ q gate.Bce) c9 b7 d6 (DEu q _s) c1 d3 a9 e7 b8 b9 b0 b1 b2 c2 (urw q AFm pos) (ujJ q Qp pos) (uf9 q KG) b3 c3 b4 c0 b5 d4 c4 c7 b6 c8 e2 d2
  .exact RdN (z:=q) (BCf q gate.AP7) d7 (Bo7 q LN) (uqA q b.hz) d2 (DEu q _s) b2 b7 c1 d3 a9 e7 b8 b9 b0 b1 c5 (urx q AFm neg) (ujK q Qp neg) (uf9 q KG) c9 b3 c3 b4 c0 b5 c6 c4 e4 c7 b6 e5 c8 e2
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdO (z:=q) b7 c0 c8 (DEu q _s) d8 d9 (AmE q KG) b8 b9 b0 b1 b2 c2 (urw q AFm pos) (ujJ q Qp pos) b3 b4 b5 d4 c4 c7 b6 d1 d7 c1 d0 d5
  .exact RdP (z:=q) b7 c0 c8 (DEu q _s) d8 d9 (AmE q KG) b8 b9 b0 b1 b2 c5 (urx q AFm neg) (ujK q Qp neg) c9 b3 b4 b5 c6 c4 c7 b6 d1 d7 c1 d0 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdQ (z:=q) (BJo q gate.A5f) (Bax q gate.BQn) (BhQ q gate.Bce) (EVz q (by simpa only [q,AAl] using Mh)) (HSj q (by simpa only [q,AAl] using Mh)) (DDr q LN) a8 a9 e0 e7 b8 b9 b0 b1 b2 c2 (urw q AFm pos) (ujJ q Qp pos) (ugA q KG) c9 b3 b7 c3 b4 c0 b5 (jF q pos) d4 c4 e1 b6 c8 c1 e3 d6 d3
  .exact RdR (z:=q) (BJo q gate.A5f) (HSj q (by simpa only [q,AAl] using Mh)) b7 (Bo7 q LN) a8 a9 e0 e7 b8 b9 b0 b1 b2 c2 c5 (urx q AFm neg) (ujK q Qp neg) (ugA q KG) c9 b3 c3 b4 c0 b5 c6 c4 e1 b6 c8 c1 d2 e3 d6 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdS (z:=q) c7 a9 e2 d8 b7 d3 (DEu q _s) _g b8 b9 b0 b1 b2 c2 (urw q AFm pos) (ujJ q Qp pos) (ugL q KG) b3 c3 b4 c0 b5 d4 c4 b6 c8 c1 d0 d2
  .exact RdT (z:=q) e4 c7 a9 e2 d8 b7 d3 (DEu q _s) _g b8 b9 b0 b1 b2 c5 (urx q AFm neg) (ujK q Qp neg) (ugL q KG) c9 b3 c3 b4 c0 b5 c6 c4 b6 c8 c1 d0 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdU (z:=q) e5 d2 (CUP q LN) b7 c0 c8 (DEu q _s) d8 d9 b8 b9 b0 b1 b2 c2 (urw q AFm pos) (ujJ q Qp pos) (ugK q KG) b3 b4 b5 d4 c4 c7 b6 d1 d7 c1 d0 d5
  .exact RdV (z:=q) e4 e5 d2 (CUP q LN) b7 c0 c8 (DEu q _s) d8 d9 b8 b9 b0 b1 b2 c5 (urx q AFm neg) (ujK q Qp neg) (ugK q KG) c9 b3 b4 b5 c6 c4 c7 b6 d1 d7 c1 d0 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RdW (z:=q) d9 b7 d8 b8 b9 b0 b1 b2 c2 (urw q AFm pos) (ujJ q Qp pos) (ugJ q KG) b3 b4 c0 b5 d4 c4 c7 b6 d1 d7 c1 d0 d5
  .exact RdX (z:=q) d9 b7 e4 d8 b8 b9 b0 b1 b2 c5 (urx q AFm neg) (ujK q Qp neg) (ugJ q KG) c9 b3 b4 c0 b5 c6 c4 c7 b6 d1 d7 c1 d0 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcV (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c4 (BJo q gate.A5f) (Bax q gate.BQn) (EVz q (by simpa only [q,AAl] using Mh)) (HSj q (by simpa only [q,AAl] using Mh)) (FDk q (by simpa only [q,AAl] using Mh)) (DDr q LN) (uqA q b.hz) (DEs q LN) c0 (Fnw q LN) a8 e6 e0 b8 b9 e8 b0 e9 b1 b2 c2 c5 f0 (urw q AFm pos) (ujJ q Qp pos) (ugC q KG) c9 b3 b7 c3 b4 b5 (jF q pos) c6 f2 d4 f7 e1 b6 d1 c1 e3 d6 d3 f4
  .exact RcW (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c4 (BJo q gate.A5f) (Bax q gate.BQn) (EVz q (by simpa only [q,AAl] using Mh)) (HSj q (by simpa only [q,AAl] using Mh)) (FDk q (by simpa only [q,AAl] using Mh)) (LEk q LN) (DDr q LN) (uqA q b.hz) (DEs q LN) f6 (Bo7 q LN) c0 (Fnw q LN) a8 e6 e0 b8 b9 e8 b0 e9 b1 b2 c2 c5 f0 (urx q AFm neg) (ujK q Qp neg) (ugC q KG) c9 b3 b7 c3 b4 b5 c6 f2 d4 f3 e1 b6 d1 c1 d0 e3 d6 f9 d3 f5 f6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RcX (z:=q) d8 c0 c1 (DEu q _s) d9 b0 b1 b2 c2 c5 (urw q AFm pos) (ujJ q Qp pos) (ugE q KG) b3 c3 b4 b5 (jF q pos) c6 c4 c7 b6 c8 d0 e2 d2 d5
  .exact RcY (z:=q) d8 b0 c5 b7 c0 c1 (DEu q _s) _g d9 b1 b2 c2 f1 (urx q AFm neg) (ujK q Qp neg) (ugE q KG) b3 c3 b4 b5 c6 f3 c4 c7 b6 c8 d0 e2 d2 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R1x (z:=q) (ugu q (by change z+4*0≤x 8;simpa using b.hz)) c4 (Bax q gate.BQn) (EVz q (by simpa only [q,AAl] using Mh)) b8 b9 e8 e9 f0 f1 b7 f2 (uqA q b.hz) c1 f9 (usA q RU.tr.2) f5 (CUP q LN) a8 e0 b0 b1 b2 c2 c5 (urw q AFm pos) (ujJ q Qp pos) (ugB q KG) b3 c3 b4 b5 (jF q pos) c6 b6 d1 d2 d6
  .exact R1y (z:=q) (ugu q (by change z+4*0≤x 8;simpa using b.hz)) c4 (Bax q gate.BQn) (EVz q (by simpa only [q,AAl] using Mh)) b8 b9 c9 b7 (uqA q b.hz) c1 (CUP q LN) a8 e0 b0 b1 b2 c2 c5 f1 (urx q AFm neg) (ujK q Qp neg) (ugB q KG) b3 c3 b4 b5 c6 f3 b6 d1 d2 d6
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact RcZ (z:=q) e8 c5 f0 c6 (BJo q gate.A5f) (Bax q gate.BQn) (BW6 q gate.AfW) (BhQ q gate.Bce) (CRB q gate.CRF) (EVz q (by simpa only [q,AAl] using Mh)) (DZL q (by simpa only [q,AAl] using Mh)) (HRq q LN) (DDr q LN) (HRk q LN) (BYo q RU.tr.1) b1 e0 c9 b7 a8 d6 (DEu q _s) (FHA q LN) a9 e7 b8 b9 b0 b2 c2 (urw q AFm pos) (ujJ q Qp pos) (A4F q b.n3 ARS) (Atx q b.n3 AQd) b3 c3 b4 c0 b5 (jF q pos) d4 c4 c7 b6 e5 c8 f8
  .exact Rca (z:=q) e8 f0 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) f7 e1 (GYB q _s) (Ah4 q gate.AMw) (Bax q gate.BQn) (BW6 q gate.AfW) (BhQ q gate.Bce) (DZL q (by simpa only [q,AAl] using Mh)) (OWX q rfl rfl (by simpa only [q,AAl] using AVX)) (HRq q LN) (HRk q LN) (BYo q RU.tr.1) (Bo7 q LN) c0 d2 a8 d6 (IkN q _s) b1 b7 d0 (Atx q b.n3 AQd) b2 (DEu q _s) (FHA q LN) a9 e0 e7 b8 b9 b0 c5 (urx q AFm neg) (ujK q Qp neg) g0 (A4F q b.n3 ARS) c9 b3 c3 b4 b5 c6 d4 c4 e4 c7 b6 e5 c8 f8
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rcb (z:=q) e6 b1 c0 d1 d0 d2 d9 c5 b7 c6 (LTJ q LN) _g d8 b8 b9 b0 b2 c2 (urw q AFm pos) (ujJ q Qp pos) (umf q Aeu) b3 c3 b4 b5 (jF q pos) d4 c4 c7 b6 d7 c8 c1 d5
  .exact Rcd (z:=q) e6 c0 d1 d0 d2 d9 b7 (LTJ q LN) _g d8 b8 b9 b0 b1 b2 c2 c5 (urx q AFm neg) (ujK q Qp neg) (umf q Aeu) b3 c3 b4 b5 c6 c4 c7 b6 d7 c8 c1 d5
theorem SQ4 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 16 d ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 16 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 16 d C S74 ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 16 d C ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=Ah4 q gate.AMw
 have _g1:=ALT q gate.AEZ
 have _g2:=Aso q gate.AOL
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=A0M q gate.AZF
 have g3:=ALT q gate.AEZ
 have d2:=ATK q gate.AAk
 have f2:=BfY q SP.Ay6
 have b0:=udf q b.NI
 have d7:=ue8 q r.r3
 have b6:=udr q b.Nh
 have c6:=ud8 q r.r0
 have c7:=uen q r.r4
 have c1:=ueo q b.Ns
 have d3:=ueR q b.Oa
 have b7:=up9 q MG
 have b8:=uuD q mn
 have b9:=ueE q r.r6
 have c2:=uej q LN.cc
 have b1:=udW q r.dn
 have e2:=ujr q Ado
 have f6:=uf5 q r.tn
 have b2:=udy q r.un
 have f3:=ujs q r.ixn
 have e4:=ufd q r.ha
 have b3:=ueb q LN.Kw
 have e6:=ufe q r.sn
 have b4:=udX q b.p9
 have c0:=udY q b.Ox
 have c3:=ud3 q b.p8
 have c4:=ueI q LN.xx
 have e1:=ueC q b.OY
 have e7:=ug5 q rfl
 have f8:=uqA q b.hz
 have c5:=udh q b.n0
 have c8:=ueh q b.n1
 have d4:=udt q b.n3
 have e8:=HZy q Ww
 have d5:=IlM q Ww
 have b5:=GYB q Ww
 have c9:=IBg q Ww
 have e9:=Mzp q Ww
 have f9:=SJe q Ww
 have d0:=Jn8 q Ww
 have d1:=IBM q Ww
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R4T (z:=q) (ugu q mv.ht) d4 (DZL q Mh) b9 c0 _g0 d7 c2 (uiY q bound) f3 e4 e6 (DEu q Ww) _g1 b0 b6 c6 c7 b7 b8 (urw q AFm pos) (ujJ q Qp pos) (AlP q mv.tn KG) b1 b2 b3 b4 (jF q pos) c3 c4 c5 c8 d5 b5 c9 f9
  .exact R4U (z:=q) c2 (ugu q mv.ht) d4 (DZL q Mh) _g0 (DEu q Ww) _g1 b0 d7 c6 c7 b7 b8 b9 (urx q AFm neg) (ujK q Qp neg) (AlP q mv.tn KG) b1 b2 e4 b3 e6 b4 c0 c4 c5 c8 d5 b5 c9 f9
 .by_contra! KG
  rcases WX with pos|neg
  .exact R4V (z:=q) a8 d2 b0 b6 c1 d3 b7 b8 (urw q AFm pos) (ujJ q Qp pos) (ugb q KG) b1 e2 b2 b3 b4 c3 c4 e7 c8 d4 e8 b5
  .exact R4W (z:=q) a8 d2 b0 b6 c1 d3 b9 (urx q AFm neg) (ujK q Qp neg) (ugb q KG) c2 b1 e2 b2 f3 b3 b4 c0 c4 e1 e7 c8 d4 e8 b5
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R4X (z:=q) a8 g3 (D1r q SP.size) (uuE q rfl) c5 c8 d4 c9 (M7r q Ww rfl (by norm_num [q,ht,hu])) (Jto q Ww) (DEu q Ww) (Fof q Mh) (CUP q LN) (unh q r.bn) b2 b3 e8 _g2 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) d2 f2 b0 b6 c1 d3 b7 b8 (urw q AFm pos) (ujJ q Qp pos) b1 e2 f6 b4 c3 c4 e7 f8 d5 b5 e9 d0 d1 (uhm q ⟨ht,KG⟩)
  .exact R4Y (z:=q) e1 c8 d4 (Jto q Ww) (IkN q Ww) (Fof q Mh) _g0 (CUP q LN) b7 b8 (uiy q b.r0) (unh q r.bn) f6 _g2 d1 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) d2 f2 b0 b6 c1 d3 b9 (urx q AFm neg) (ujK q Qp neg) c2 b1 e2 b2 f3 b3 b4 c0 c4 e7 f8 e8 d5 b5 e9 d0 (u18 q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have a8:=A0M q gate.AZF
   have a9:=Aso q gate.AOL
   have f0:=Ac7 q gate.AMo
   have f1:=AYa q failB
   have d2:=ATK q gate.AAk
   have g0:=A4G q gate.AM3
   have g4:=Erc q SP.high
   have b0:=udf q b.NI
   have d7:=ue8 q r.r3
   have b6:=udr q b.Nh
   have c6:=ud8 q r.r0
   have c7:=uen q r.r4
   have c1:=ueo q b.Ns
   have b7:=up9 q MG
   have b8:=uuD q mn
   have b9:=ueE q r.r6
   have d8:=unh q r.bn
   have d9:=uft q AIg
   have c2:=uej q LN.cc
   have b1:=udW q r.dn
   have f4:=uiY q bound
   have f5:=uid q gm
   have g1:=ugu q r.ht
   have b2:=udy q r.un
   have e3:=uiE q gn
   have e4:=ufd q r.ha
   have e0:=ug3 q jn
   have b3:=ueb q LN.Kw
   have g2:=umJ q ln
   have e5:=uge q lm
   have e6:=ufe q r.sn
   have b4:=udX q b.p9
   have c0:=udY q b.Ox
   have c3:=ud3 q b.p8
   have c4:=ueI q LN.xx
   have e1:=ueC q b.OY
   have c5:=udh q b.n0
   have c8:=ueh q b.n1
   have d5:=IlM q Ww
   have b5:=GYB q Ww
   have c9:=IBg q Ww
   have e9:=Mzp q Ww
   have d0:=Jn8 q Ww
   have d1:=IBM q Ww
   have d6:=uyi q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4Z (z:=q) (BLA q bad5) (uiy q mv.core.uii.r0) g1 (udt q mv.core.uii.n3) (Agu q failB) (ErY q Mh) (D1h q Mh) (BJo q gate.A5f) (CRB q gate.CRF) (EVy q gate.EGf) (DZL q Mh) (FDk q Mh) (Epf q Mh) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (HRq q LN) (HRk q LN) f0 c6 c7 d8 c2 b2 b3 a9 (HZy q Ww) c9 (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) d2 b5 (CMY q bad2) d7 g0 d5 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) d6 (CRq q lY) a8 f1 g4 b0 b6 c1 b7 b8 b9 (urw q AFm pos) (ujJ q Qp pos) d9 b1 f4 f5 e4 e0 g2 e6 b4 c0 c3 c4 e1 c5 c8 e9 d0 d1
   .exact R4a (z:=q) (udt q mv.core.uii.n3) (Agu q failB) (EVy q gate.EGf) (DZL q Mh) (FDk q Mh) (Epf q Mh) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (HRq q LN) (HRk q LN) a8 (ueR q b.Oa) e1 (HZy q Ww) (ErY q Mh) (D1h q Mh) (Bo7 q LN) (BLA q bad5) (CMY q bad2) (CRq q lY) a9 f0 f1 d2 g0 b0 d7 b6 c6 c7 b7 b8 b9 (urx q AFm neg) (ujK q Qp neg) d8 d9 c2 b1 f4 f5 g1 b2 e3 e0 b3 e5 b4 c0 c3 c4 c5 d5 b5 c9 d0 d1 d6
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=Ah4 q gate.AMw
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have a8:=A0M q gate.AZF
   have a9:=Aso q gate.AOL
   have f0:=Ac7 q gate.AMo
   have f1:=AYa q failB
   have d2:=ATK q gate.AAk
   have f2:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have b6:=udr q b.Nh
   have c6:=ud8 q r.r0
   have c7:=uen q r.r4
   have c1:=ueo q b.Ns
   have d3:=ueR q b.Oa
   have b7:=up9 q MG
   have b8:=uuD q mn
   have b9:=ueE q r.r6
   have d8:=unh q r.bn
   have d9:=uft q AIg
   have c2:=uej q LN.cc
   have b1:=udW q r.dn
   have f7:=ulq q jt
   have b2:=udy q r.un
   have e3:=uiE q gn
   have e0:=ug3 q jn
   have b3:=ueb q LN.Kw
   have e5:=uge q lm
   have b4:=udX q b.p9
   have c0:=udY q b.Ox
   have c3:=ud3 q b.p8
   have c5:=udh q b.n0
   have d4:=udt q b.n3
   have b5:=GYB q Ww
   have c9:=IBg q Ww
   have d0:=Jn8 q Ww
   have d1:=IBM q Ww
   have d6:=uyi q LN
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R3R (z:=q) (ue8 q mv.AAS.lbs) (by change -348500+(x 1+(3*x 4+3*x 5))≤0;linarith only[SP.range]) (D1h q Mh) (Bax q gate.BQn) (HYI q Mh) (ErY q Mh) _g (DUX q LN) a8 a9 f0 f1 d2 f2 b0 b6 c6 c7 c1 d3 b7 b8 b9 (urw q AFm pos) (ujJ q Qp pos) (ugM q KG) d8 d9 c2 b1 f7 b2 e3 e0 b3 e5 b4 (jF q pos) c0 c3 c5 d4 b5 d0 d1 d6
   .exact R3S (z:=q) (ue8 q mv.AAS.lbs) (ufd q mv.ha) (ufe q mv.sn) (by change -348500+(x 1+(3*x 4+3*x 5))≤0;linarith only[SP.range]) (Bax q gate.BQn) (ueI q LN.xx) d1 (HYI q Mh) (ErY q Mh) (D1h q Mh) (IkN q Ww) _g (DUX q LN) (Bo7 q LN) f0 f1 d2 f2 b0 b6 c6 c7 c1 d3 b7 b9 (urx q AFm neg) (ujK q Qp neg) (ugM q KG) d8 d9 c2 b1 f7 b2 e3 e0 b3 e5 b4 c0 c3 c5 d4 b5 c9 d0 d6
end ProximityPrize.SubmissionBinaryLower.ucl
