import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceLift85x0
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
theorem S0W {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 64 d ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 64 d C S74 ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 64 d C ->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using AVX
 have _s1:=by simpa only [q,AAl] using Ww
 have _g:=BCf q gate.AP7
 have _g0:=BrY q gate.Asj
 have _g1:=ALT q gate.AEZ
 have _g2:=Aso q gate.AOL
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CWc rfl).2
 have triple:=LN.BmI rfl
 have Qp:=AD0.1.1
 norm_num at Qp
 have e1:=ALT q gate.AEZ
 have d8:=Avh q gate.APS
 have d3:=A5e q gate.ATI
 have e0:=ATK q gate.AAk
 have d6:=A4G q gate.AM3
 have c2:=Bup q triple
 have c0:=udf q b.NI
 have c1:=udr q b.Nh
 have b0:=ueo q b.Ns
 have b1:=ueR q b.Oa
 have c5:=uiy q b.r0
 have d9:=uiz q b.r3
 have b2:=ume q MG
 have b3:=uph q mn
 have b4:=usm q AvK
 have b5:=udW q (le_refl 0)
 have d4:=uf5 q (le_refl 0)
 have c3:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have c8:=ueb q LN.Kw
 have b7:=udX q b.p9
 have c4:=udY q b.Ox
 have d0:=ud3 q b.p8
 have d7:=uhS q b.PE
 have b9:=udh q b.n0
 have d2:=ueh q b.n1
 have c6:=udt q b.n3
 have c7:=IEy q _s1
 have d1:=MzW q _s1
 have c9:=CBK q _s
 have b8:=uwx q _s
 have d5:=HDF q _s
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rw6 (z:=q) e0 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q Qp pos) (ugS q KG) b5 c3 b6 c8 b7 d0 c6 c7 b8
  .exact Rw7 (z:=q) e0 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q Qp neg) (ugS q KG) b5 c3 b6 c8 b7 c4 c6 c7 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rw9 (z:=q) d2 c9 d4 (ueC q b.OY) (BfV q LN) (BfW q LN) _g (C6n q _s) d6 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q Qp pos) (uf9 q KG) b5 c3 b6 c8 b7 d0 b9 d1 b8
  .exact RxA (z:=q) d2 c9 d4 (ueC q b.OY) (BfV q LN) (BfW q LN) _g (C6n q _s) d6 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q Qp neg) (uf9 q KG) b5 c3 b6 c8 b7 c4 b9 d1 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxB (z:=q) d3 (AmE q KG) c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q Qp pos) b5 c3 b6 b7 d0 b9 c6 c7 b8 d5
  .exact RxC (z:=q) d3 (AmE q KG) c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q Qp neg) b5 c3 b6 b7 c4 b9 c6 c7 b8 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RxD (z:=q) (BhQ q gate.Bce) (OW2 q rfl rfl (by simpa only [q,AAl] using Ww)) (OW3 q rfl rfl (by simpa only [q,AAl] using Ww)) d6 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q Qp pos) (ugA q KG) b5 d4 b6 c8 b7 d0 b9 c7 b8
  .exact RyH (z:=q) _g e0 (uej q LN.cc) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ueI q LN.xx) (ueC q b.OY) (ug5 q rfl) (Dnt q _s) (CBK q _s) (FCt q LN) (HRr q LN) (LEl q LN) (IZ9 q LN) d6 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q Qp neg) (ugA q KG) b5 d4 b6 c8 b7 c4 b9 c7 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact RyI (z:=q) (HDF q _s) (A0J q gate.AhO) (C6n q _s) c9 (CJl q LN) (Bo6 q LN) d8 (uoP q b.r1) d4 c4 d7 d2 _g1 d3 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q Qp pos) (ugL q KG) b5 b6 c8 b7 d0 b9 c7 d1 b8
  .exact RyJ (z:=q) (HDF q _s) (A0J q gate.AhO) (ueC q b.OY) (C6n q _s) c9 (CJl q LN) (Bo6 q LN) d8 (uoP q b.r1) d4 d0 d7 d2 _g1 d3 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q Qp neg) (ugL q KG) b5 b6 c8 b7 c4 b9 c7 d1 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact RyK (z:=q) d3 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q Qp pos) (ugK q KG) b5 c3 b6 b7 d0 b9 c6 c7 b8 d5
  .exact RyL (z:=q) d3 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q Qp neg) (ugK q KG) b5 c3 b6 b7 c4 b9 c6 c7 b8 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RyN (z:=q) d3 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q Qp pos) (ugJ q KG) b5 c3 b6 b7 d0 b9 c6 c7 b8 d5
  .exact RyO (z:=q) d3 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q Qp neg) (ugJ q KG) b5 c3 b6 b7 c4 b9 c6 c7 b8 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RyP (z:=q) e0 d4 b1 (BfV q LN) (BfW q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErU q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErU q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr (HYl q J75 jf75 (by simpa only [q,AAl] using jp75)))) d6 c2 c0 c1 b0 b2 b3 b4 (ui2 q Qp pos) (ugC q KG) b5 c3 b6 c8 b7 (jF q pos) d0 b9 c7 b8
  .exact RyQ (z:=q) e0 d4 (ueC q b.OY) (BfV q LN) (BfW q LN) (Dng q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErU q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErU q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr (HYl q J75 jf75 (by simpa only [q,AAl] using jp75)))) d6 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q Qp neg) (ugC q KG) b5 c3 b6 c8 b7 c4 b9 c7 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact RyR (z:=q) c0 c1 d2 d8 d3 c2 b0 b1 c5 b2 b3 b4 (ui2 q Qp pos) (ugE q KG) b5 b6 b7 (jF q pos) c4 b9 c6 d1 c9 b8
  .exact RyS (z:=q) d2 d8 d3 c2 b0 b1 c5 d9 b2 b3 b4 (ui3 q Qp neg) (ugE q KG) b5 b6 b7 c4 d7 b9 c6 d1 c9 b8
 .by_contra! KG
  rcases WX with pos|neg
  .exact Mw9 (z:=q) e0 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui2 q Qp pos) (ugB q KG) b5 c3 b6 b7 c4 b9 c6 c9 b8
  .exact MxA (z:=q) e0 c2 b0 b1 c5 d9 b2 b3 b4 (ui3 q Qp neg) (ugB q KG) b5 c3 b6 b7 c4 d7 b9 c6 c9 b8
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact RyT (z:=q) (BfN q ARS) (BYn q AQ9) (Foc q (by simpa only [q,mul_zero,add_zero] using Mh)) _g0 _g d4 (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) (C6c q LN) b1 c9 b8 _g2 (FoQ q _s0) (A4F q b.n3 ARS) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d6 c2 c0 c1 b0 b2 b3 b4 (ui2 q Qp pos) (Atx q b.n3 AQd) b5 c3 b6 c8 b7 (jF q pos) d0 b9 d2 d1
  .exact RyU (z:=q) (BfN q ARS) (BYn q AQ9) _g0 (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) (by change ((-1)*q.KN+((-4)*q.KV+(6*q.KL+4*q.xr)))<=0;dsimp only [q];linarith only [LN.xx]) (Foc q _s) (C6n q _s) (ueC q b.OY) d4 (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (Ijc q LN) (EHd q LN) c9 b8 _g2 (FoQ q _s0) (A4F q b.n3 ARS) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d6 c2 c0 c1 b0 b1 b2 b3 b4 (ui3 q Qp neg) (Atx q b.n3 AQd) b5 c3 b6 c8 b7 d0 b9 d2 d1
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact RyV (z:=q) d5 (by change q.dt<=0;norm_num[q]) d8 d3 c2 b0 b1 c5 b2 b3 b4 (ui2 q Qp pos) (ugj q AMA) b5 b6 b7 (jF q pos) c4 b9 c6 d1 c9 b8
  .exact RyW (z:=q) (ug9 q b.Tb) (Epe q gate.Epq) (Ib2 q RU.degrees.first rfl) (BYo q RU.tr.1) d2 d5 (by change q.dt<=0;norm_num[q]) d8 d3 c2 b0 b1 c5 d9 b2 b3 b4 (ui3 q Qp neg) (ugj q AMA) b5 b6 b7 c4 d7 b9 c6 d1 c9 b8
theorem SRK {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 64 d ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip db (2*dt+du) (back+Ov) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 64 d C S74 ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 64 d C ->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g2:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CWc rfl).2
 have triple:=LN.BmI rfl
 have Qp:=AD0.1.1
 norm_num at Qp
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have d9:=Ac7 q gate.AMo
 have e2:=ATK q gate.AAk
 have c3:=Bup q triple
 have b0:=udf q b.NI
 have c7:=ue8 q r.r3
 have b6:=udr q b.Nh
 have f1:=ug9 q b.Tb
 have b8:=ud8 q r.r0
 have c8:=uen q r.r4
 have c9:=ueo q b.Ns
 have d0:=ueR q b.Oa
 have b9:=ueE q r.r6
 have f2:=uk5 q r.r7
 have b1:=ume q MG
 have b2:=uph q mn
 have c4:=usm q AvK
 have f3:=uej q LN.cc
 have d1:=udW q r.dn
 have e0:=ujr q Ado
 have d6:=uf5 q r.tn
 have d3:=ugu q r.ht
 have c5:=udy q r.un
 have d4:=ujs q r.ixn
 have d7:=ufd q r.ha
 have c0:=ueb q LN.Kw
 have d8:=ufe q r.sn
 have b3:=udX q b.p9
 have c1:=udY q b.Ox
 have d2:=ud3 q b.p8
 have f4:=ueI q LN.xx
 have e1:=ug5 q rfl
 have b7:=udh q b.n0
 have c2:=ueh q b.n1
 have b4:=udt q b.n3
 have e8:=MzW q Ww
 have e9:=M7u q Ww
 have c6:=Jns q Ww
 have b5:=uwx q Mh
 have f5:=uyj q RU.tr.1
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact MxQ (z:=q) _g2 (ueC q b.OY) (CJl q LN) (Bo6 q LN) d9 e2 c3 b0 c7 b8 c8 b9 b1 b2 (ui2 q Qp pos) (AlP q mv.tn KG) d3 c5 d7 c0 d8 b3 c1 b7 c2 b4 b5
  .exact MxR (z:=q) _g2 (ueC q b.OY) (CJl q LN) (Bo6 q LN) d9 e2 c3 b0 c7 b8 c8 b9 b1 b2 (ui3 q Qp neg) (AlP q mv.tn KG) d3 c5 d7 c0 d8 b3 c1 b7 c2 b4 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R5n (z:=q) e2 c3 b0 b6 c9 d0 b1 b2 (ui2 q Qp pos) (ugb q KG) d1 d6 c5 c0 b3 d2 c2 b4 b5
  .exact MxP (z:=q) e2 c3 b0 b6 c9 d0 b9 b1 b2 (ui3 q Qp neg) (ugb q KG) d1 e0 d6 d4 c0 b3 c1 e1 c2 b4 b5
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R5o (z:=q) (DZK q Mh) b4 (C6n q Mh) (CBK q Mh) (CJl q LN) (Bo6 q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErU q T75 (by dsimp only [q];linarith only[tc75]) ABf)) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErU q T75 (by dsimp only [q];linarith only[tc75]) ABf)) | z=>exact (Or.inr (HYl q J75 jf75 jp75))) b7 c7 b8 c8 b9 (uiY q bound) d4 d7 d8 c1 c3 b0 b6 c9 d0 b1 b2 c4 (ui2 q Qp pos) d1 e0 d6 c5 c0 b3 d2 e1 c2 e8 e9 c6 b5 (uhm q ⟨ht,KG⟩)
  .exact R5p (z:=q) (DZK q Mh) (ueC q b.OY) b4 (CBK q Mh) (C54 q LN) (C6n q Mh) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErU q T75 (by dsimp only [q];linarith only[tc75]) ABf)) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErU q T75 (by dsimp only [q];linarith only[tc75]) ABf)) | z=>exact (Or.inr (HYl q J75 jf75 jp75))) (uiy q b.r0) b7 c7 b8 c8 b9 (uiY q bound) d7 d8 c3 b0 b6 f1 c9 d0 f2 b1 b2 c4 (ui3 q Qp neg) f3 d1 e0 d6 c5 d4 c0 b3 c1 f4 e1 c2 e8 e9 c6 b5 f5 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AvK:=(LN.CWc rfl).2
   have triple:=LN.BmI rfl
   have Qp:=AD0.1.1
   norm_num at Qp
   have f0:=AYa q failB
   have c3:=Bup q triple
   have b0:=udf q b.NI
   have c7:=ue8 q r.r3
   have b6:=udr q b.Nh
   have b8:=ud8 q r.r0
   have c8:=uen q r.r4
   have b9:=ueE q r.r6
   have b1:=ume q MG
   have b2:=uph q mn
   have c4:=usm q AvK
   have e3:=uft q AIg
   have e4:=uiY q bound
   have e5:=uid q gm
   have d5:=ug3 q jn
   have e6:=umJ q ln
   have b3:=udX q b.p9
   have c1:=udY q b.Ox
   have d2:=ud3 q b.p8
   have b7:=udh q b.n0
   have c2:=ueh q b.n1
   have b4:=udt q b.n3
   have c6:=Jns q Ww
   have b5:=uwx q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R5q (z:=q) (BIZ q Aa6) (Ayw q failB) (DZK q Mh) (ug9 q b.Tb) (ATK q gate.AAk) (uej q LN.cc) (ueI q LN.xx) (CRa q SP.volume) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) (BO5 q RU.tr.1) c8 (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ueb q LN.Kw) (ufe q r.sn) (BLA q bad5) (IEy q Ww) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (ALT q gate.AEZ) (udW q r.dn) (M7u q Ww) (B9U q bad1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (HVg q T75 (by dsimp only [q];linarith only[tc75]) ABf)) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (HVg q T75 (by dsimp only [q];linarith only[tc75]) ABf)) | z=>exact (Or.inr (LNY q J75 jf75 jp75))) (At0 q bad3) (ArN q bad6) (Aru q bad7) f0 c3 b0 c7 b6 b8 b1 b2 c4 (ui2 q Qp pos) e3 e4 e5 d5 e6 b3 (jF q pos) d2 b7 c2 b4 c6 b5
   .exact R5r (z:=q) (BIZ q Aa6) (Ayw q failB) (DZK q Mh) (uej q LN.cc) (udW q r.dn) (ueb q LN.Kw) d2 (ueI q LN.xx) (BLA q bad5) (IEy q Ww) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (Ac7 q gate.AMo) (CRa q SP.volume) (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) (B9U q bad1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (HVg q T75 (by dsimp only [q];linarith only[tc75]) ABf)) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (HVg q T75 (by dsimp only [q];linarith only[tc75]) ABf)) | z=>exact (Or.inr (LNY q J75 jf75 jp75))) (At0 q bad3) (ArN q bad6) (Aru q bad7) f0 c3 b0 c7 b6 b8 c8 b9 b1 b2 c4 (ui3 q Qp neg) e3 e4 e5 d5 e6 b3 c1 b7 c2 b4 c6 b5
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AvK:=(LN.CWc rfl).2
   have triple:=LN.BmI rfl
   have Qp:=AD0.1.1
   norm_num at Qp
   have d9:=Ac7 q gate.AMo
   have c3:=Bup q triple
   have b0:=udf q b.NI
   have b6:=udr q b.Nh
   have b8:=ud8 q r.r0
   have c9:=ueo q b.Ns
   have d0:=ueR q b.Oa
   have b9:=ueE q r.r6
   have b1:=ume q MG
   have b2:=uph q mn
   have c4:=usm q AvK
   have d1:=udW q r.dn
   have d3:=ugu q r.ht
   have c5:=udy q r.un
   have d4:=ujs q r.ixn
   have d5:=ug3 q jn
   have c0:=ueb q LN.Kw
   have b3:=udX q b.p9
   have c1:=udY q b.Ox
   have d2:=ud3 q b.p8
   have b7:=udh q b.n0
   have b4:=udt q b.n3
   have e7:=IEy q Ww
   have c6:=Jns q Ww
   have b5:=uwx q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R5s (z:=q) (AYa q failB) (ue8 q mv.AAS.lbs) (uen q mv.AAS.lk) b9 (uft q AIg) (uiE q gn) (uge q lm) c1 (by change -348500+(x 1+(3*x 4+3*x 5))≤0;linarith only[SP.range]) d9 c3 b0 b6 b8 c9 d0 b1 b2 c4 (ui2 q Qp pos) (ugM q KG) d1 d3 c5 d5 c0 b3 d2 b7 b4 e7 c6 b5
   .exact R5t (z:=q) (AYa q failB) (ue8 q mv.AAS.lbs) b8 (uen q mv.AAS.lk) (uft q AIg) (uiE q gn) (ufd q mv.ha) (uge q lm) (ufe q mv.sn) (by change -348500+(x 1+(3*x 4+3*x 5))≤0;linarith only[SP.range]) d9 c3 b0 b6 c9 d0 b9 b1 b2 c4 (ui3 q Qp neg) (ugM q KG) d1 d3 c5 d4 d5 c0 b3 c1 b7 b4 e7 c6 b5
theorem S1K {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using spprices
 have _g:=BCf q gate.AP7
 have _g0:=ALT q gate.AEZ
 have _g1:=Avh q gate.APS
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have a9:=Aso q gate.AOL
 have e5:=Ac7 q gate.AMo
 have e8:=ALT q gate.AEZ
 have d5:=A5e q gate.ATI
 have e2:=ATK q gate.AAk
 have d7:=A4G q gate.AM3
 have d0:=BK7 q AWJ
 have c0:=udf q b.NI
 have c1:=udr q b.Nh
 have b6:=ueo q b.Ns
 have c2:=ueR q b.Oa
 have c8:=uiy q b.r0
 have d9:=uiz q b.r3
 have b0:=um4 q MG
 have b1:=unM q mn
 have b2:=udW q (le_refl 0)
 have c3:=uf5 q (le_refl 0)
 have c4:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have e3:=ueb q LN.Kw
 have b8:=udX q b.p9
 have c6:=udY q b.Ox
 have c9:=ud3 q b.p8
 have e0:=uhS q b.PE
 have b4:=ueI q LN.xx
 have b9:=ueC q b.OY
 have e6:=ug5 q rfl
 have e4:=uqA q b.hz
 have b5:=udh q b.n0
 have d1:=ueh q b.n1
 have c5:=udt q b.n3
 have d3:=Jnh q _s
 have c7:=M7s q _s
 have d6:=Jni q _s
 have e7:=SIC q _s rfl
 have d4:=IFM q _s
 have d2:=Jtr q _s
 have e1:=M0x q _s
 have b7:=HDJ q _s
 have d8:=MyY q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RyY (z:=q) e2 d0 c0 c1 b6 b0 b1 (ugS q KG) b2 c3 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 c5 b7
  .exact RyZ (z:=q) e2 d0 c0 c1 b6 c2 c8 b0 b1 (ugS q KG) b2 c3 b3 (ues q MO neg) b8 c6 b4 b9 b5 c5 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rya (z:=q) d0 d1 d4 (Cxu q _s) c3 d8 _g d7 c0 c1 b6 b0 b1 (uf9 q KG) b2 c4 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 c7 d6
  .exact Ryb (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) e6 (EpQ q LN) d0 d4 b7 (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) c3 d1 (Cxu q _s) d8 _g d7 c0 c1 b6 c2 c8 b0 b1 (uf9 q KG) b2 c4 b3 (ues q MO neg) b8 c6 b4 b9 b5 c7 d6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ryc (z:=q) d5 d0 (AmE q KG) c0 c1 b6 b0 b1 b2 c4 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 c5 d2 b7
  .exact Ryd (z:=q) d5 d0 (AmE q KG) c0 c1 b6 c2 c8 b0 b1 b2 c4 b3 (ues q MO neg) b8 c6 b4 b9 b5 c5 d2 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rye (z:=q) (CBL q LN) _g d4 (Cxu q _s) d7 d0 c0 c1 b6 b0 b1 (ugA q KG) b2 c3 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 c7 b7
  .exact Ryf (z:=q) (uej q LN.cc) (CBL q LN) _g d4 (Cxu q _s) d7 d0 c0 c1 b6 c2 c8 b0 b1 (ugA q KG) b2 c3 b3 (ues q MO neg) b8 c6 b4 b9 b5 c7 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ryg (z:=q) (Jtr q _s) (A0J q gate.AhO) d4 (CBL q LN) c3 (Cxu q _s) _g1 (DEt q _s) _g0 d5 c0 c1 b6 b0 b1 (ugL q KG) b2 c4 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 d3 c7 b7
  .exact Ryh (z:=q) (Jtr q _s) (A0J q gate.AhO) d4 (CBL q LN) c3 (Cxu q _s) _g1 (DEt q _s) _g0 d5 c0 c1 b6 c2 c8 b0 b1 (ugL q KG) b2 c4 b3 (ues q MO neg) b8 c6 b4 b9 b5 d3 c7 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ryj (z:=q) d5 d0 c0 c1 b6 b0 b1 (ugK q KG) b2 c4 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 c5 d2 b7
  .exact Ryk (z:=q) d5 d0 c0 c1 b6 c2 c8 b0 b1 (ugK q KG) b2 c4 b3 (ues q MO neg) b8 c6 b4 b9 b5 c5 d2 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ryl (z:=q) d5 d0 c0 c1 b6 b0 b1 (ugJ q KG) b2 c4 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 c5 d2 b7
  .exact Rym (z:=q) d5 d0 c0 c1 b6 c2 c8 b0 b1 (ugJ q KG) b2 c4 b3 (ues q MO neg) b8 c6 b4 b9 b5 c5 d2 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ryn (z:=q) d7 d0 c0 c1 b6 b0 b1 (ugC q KG) b2 c3 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 b7
  .exact Ryo (z:=q) (uej q LN.cc) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) e6 (DY7 q LN) d7 d0 c0 c1 b6 c2 c8 b0 b1 (ugC q KG) b2 c3 b3 (ues q MO neg) b8 c6 b4 b9 b5 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ryp (z:=q) d1 d2 (DEt q _s) d5 b6 c2 c8 b0 b1 (ugE q KG) b2 b3 e3 (uer q MO pos) b8 (jF q pos) c6 b4 b5 c5 d3 c7 e1 b7
  .exact Ryq (z:=q) c3 b9 (Cxu q _s) d1 d2 (DEt q _s) d5 b6 c2 c8 d9 b0 b1 (ugE q KG) b2 b3 e3 (ues q MO neg) b8 c6 e0 b4 b5 c5 d3 c7 e1 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2Y (z:=q) _g0 c3 (DEt q _s) e5 e2 b6 c2 c8 b0 b1 (ugB q KG) b2 b3 (uer q MO pos) (jF q pos) c6 b4 e4 b5 d1 c5 d3 d4 b7
  .exact R2Z (z:=q) (Cxu q _s) _g0 c3 c7 (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) (DEt q _s) e5 e2 c2 d9 b0 b1 (ugB q KG) b2 b3 (ues q MO neg) c6 e0 b4 e4 b5 d1 c5 d3 d6 d4 b7
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Ryr (z:=q) c2 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (uiN q b.Ox) e6 (IFM q _s) (EpQ q LN) (DY7 q LN) (BYo q RU.tr.1) (BIb q RU.tr.2) (Cxu q _s) _g c3 c7 b7 (LUO q _s0) (DEt q _s) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d7 c0 c1 b6 b0 b1 (Atx q b.n3 AQd) b2 c4 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b9 b5 d1 d6
  .exact Rys (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (OWL q rfl rfl (by simpa only [q,AAl] using spprices)) (OWM q rfl rfl (by simpa only [q,AAl] using spprices)) _g b1 c3 c7 (LUO q _s0) (DEt q _s) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (A4F q b.n3 ARS) a9 d7 c0 c1 b6 c2 b0 (Atx q b.n3 AQd) b2 c4 b3 (ues q MO neg) b8 c9 b4 b9 e6 b5 d1 d3 d6 e7 d4 b7 d8
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Ryu (z:=q) b9 (Cxu q _s) d1 d2 (DEt q _s) d5 b6 c2 b0 b1 (ugj q AMA) b2 c4 b3 (uer q MO pos) b8 (jF q pos) c9 b4 b5 c5 d3 c7 e1 b7
  .exact Ryv (z:=q) _g1 b9 (Cxu q _s) d1 d2 (DEt q _s) d5 b6 c2 c8 d9 b0 b1 (ugj q AMA) b2 c4 b3 (ues q MO neg) b8 c6 e0 b4 b5 c5 d3 c7 d6 b7
theorem SRV {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=Ah4 q gate.AMw
 have _g0:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f3:=ALT q gate.AEZ
 have d1:=ATK q gate.AAk
 have d0:=BK7 q AWJ
 have b0:=udf q b.NI
 have b7:=ue8 q r.r3
 have c2:=udr q b.Nh
 have c3:=ud8 q r.r0
 have b8:=uen q r.r4
 have d9:=ueo q b.Ns
 have d2:=ueR q b.Oa
 have c6:=ueE q r.r6
 have b1:=um4 q MG
 have b6:=unM q mn
 have b2:=udW q r.dn
 have e0:=ujr q Ado
 have e1:=uf5 q r.tn
 have e8:=ugu q r.ht
 have c7:=udy q r.un
 have e4:=ujs q r.ixn
 have d4:=ufd q r.ha
 have f1:=ueb q LN.Kw
 have d6:=ufe q r.sn
 have b3:=udX q b.p9
 have c8:=udY q b.Ox
 have c4:=ud3 q b.p8
 have b4:=ueI q LN.xx
 have b5:=ueC q b.OY
 have e2:=ug5 q rfl
 have b9:=udh q b.n0
 have c0:=ueh q b.n1
 have c9:=udt q b.n3
 have d7:=Jnh q Mh
 have d8:=Jni q Mh
 have c5:=Jn2 q Mh
 have f2:=M0x q Mh
 have c1:=HDJ q Mh
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R5u (z:=q) (CWR q gate.CWW) (LGD q Mh) (uz4 q r.r5) c3 d2 d4 d6 (uiN q b.Ox) c4 (ujf q b.PE) _g (u2A q RU.tr.1) (Cxu q Mh) (Cio q LN) _g0 d0 b0 b7 c2 b8 b1 b6 (AlP q mv.tn KG) b2 e8 c7 (uer q MO pos) b3 (jF q pos) b4 b5 b9 c0 f2 c1
  .exact R7F (z:=q) (CWR q gate.CWW) (LGD q Mh) (DEt q Mh) _g (HhA q mv.tn KG) (Cxu q Mh) (by change (4*q.cr+((-1)*q.KN+((-2)*q.KV+4*q.KL)))<=0;dsimp only [q];linarith only [LN.cc]) (Cio q LN) _g0 d0 b0 b7 c3 b8 c6 b1 b6 (AlP q mv.tn KG) b2 e8 c7 d4 d6 (ues q MO neg) b3 c8 b4 b5 b9 c0 f2 c1
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7G (z:=q) d1 b0 c2 d9 d2 b1 b6 (ugb q KG) b2 e0 e1 f1 (uer q MO pos) b3 c4 b4 b5 e2 c0 c9 c1
  .exact R7H (z:=q) d1 d0 b0 c2 d9 d2 c6 b1 (ugb q KG) b2 e0 e1 e4 f1 (ues q MO neg) b3 c8 b4 b5 e2 c0 c9 c1
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R7I (z:=q) (HSg q Mh) (HZD q Mh) d2 (Cxu q Mh) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (HZC q Mh) (ug9 q b.Tb) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (IkG q Mh) (BO5 q RU.tr.1) (BMG q RU.tr.2) (Cio q LN) e0 e2 (M7s q Mh) (LTw q Mh) (DEt q Mh) b7 b8 (uiY q bound) e4 d4 d6 b9 (IFM q Mh) (Cxs q LN) d1 d0 b0 c2 d9 b1 b6 b2 e1 c7 (uer q MO pos) b3 (jF q pos) c4 b4 b5 c0 c9 d7 d8 c5 c1 (uhm q ⟨ht,KG⟩)
  .exact R7J (z:=q) (HZD q Mh) (HSg q Mh) e0 e2 (HZC q Mh) (Cxu q Mh) (uiy q b.r0) (IFM q Mh) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (LTw q Mh) (DEt q Mh) (Cxs q LN) d1 d0 b0 c2 d9 d2 c6 b1 b6 b2 e1 c7 e4 (ues q MO neg) b3 c8 b4 b5 c0 c9 d7 d8 c5 c1 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have e3:=AYa q failB
   have b0:=udf q b.NI
   have b7:=ue8 q r.r3
   have c2:=udr q b.Nh
   have c3:=ud8 q r.r0
   have b8:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um4 q MG
   have b6:=unM q mn
   have d3:=uft q AIg
   have b2:=udW q r.dn
   have e5:=uiY q bound
   have e6:=uid q gm
   have f0:=ug3 q jn
   have d5:=uge q lm
   have b3:=udX q b.p9
   have c8:=udY q b.Ox
   have c4:=ud3 q b.p8
   have b4:=ueI q LN.xx
   have b5:=ueC q b.OY
   have b9:=udh q b.n0
   have c0:=ueh q b.n1
   have d7:=Jnh q Mh
   have d8:=Jni q Mh
   have c5:=Jn2 q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R7K (z:=q) (HZC q Mh) (Ayw q failB) (HSg q Mh) (uf5 q r.tn) (Agu q failB) (DEt q Mh) (A6b q AYq) (Cxu q Mh) (HZD q Mh) (udt q b.n3) (IkG q Mh) b8 (ArN q bad6) (Aru q bad7) (HDJ q Mh) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LTx q Mh) (BK7 q AWJ) (LTy q Mh) (Cxs q LN) (B9U q bad1) (At0 q bad3) e3 b0 b7 c2 c3 b1 b6 d3 b2 e5 e6 f0 d5 (uer q MO pos) b3 (jF q pos) c4 b4 b5 b9 c0 d7 d8 c5
   .exact R7L (z:=q) (HZC q Mh) (Ayw q failB) (HSg q Mh) (uf5 q r.tn) (umJ q ln) (Agu q failB) c4 (A6b q AYq) (Cxu q Mh) (HZD q Mh) (IkG q Mh) (udt q b.n3) (ArN q bad6) (Aru q bad7) (LTx q Mh) (HDJ q Mh) (LTy q Mh) (DEt q Mh) (Cxs q LN) (B9U q bad1) (At0 q bad3) e3 b0 b7 c2 c3 b8 c6 b1 b6 d3 b2 e5 e6 f0 d5 (ues q MO neg) b3 c8 b4 b5 b9 c0 d7 d8 c5
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have e3:=AYa q failB
   have d1:=ATK q gate.AAk
   have d0:=BK7 q AWJ
   have b0:=udf q b.NI
   have b7:=ue8 q r.r3
   have c3:=ud8 q r.r0
   have b8:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um4 q MG
   have b6:=unM q mn
   have d3:=uft q AIg
   have b2:=udW q r.dn
   have e7:=ulq q jt
   have c7:=udy q r.un
   have e9:=uiE q gn
   have d4:=ufd q r.ha
   have d5:=uge q lm
   have d6:=ufe q r.sn
   have b3:=udX q b.p9
   have c8:=udY q b.Ox
   have c4:=ud3 q b.p8
   have b4:=ueI q LN.xx
   have b5:=ueC q b.OY
   have b9:=udh q b.n0
   have c9:=udt q b.n3
   have c5:=Jn2 q Mh
   have c1:=HDJ q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R7M (z:=q) e3 d1 d0 b0 b7 c3 b8 b1 b6 (ugM q KG) d3 b2 e7 c7 e9 d5 (uer q MO pos) b3 (jF q pos) c4 b4 b5 b9 c9 c5 c1
   .exact R7N (z:=q) e3 d1 d0 b0 b7 c3 b8 c6 b1 b6 (ugM q KG) d3 b2 e7 c7 e9 d4 d5 d6 (ues q MO neg) b3 c8 b4 b5 b9 c9 c5 c1
theorem O4e {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using spprices
 have _g:=BJq q gate.AY1
 have _g0:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have BF1:=LN.ABP (by decide)
 have g0:=Ac7 q gate.AMo
 have g3:=ALT q gate.AEZ
 have e8:=Avh q gate.APS
 have d6:=A5e q gate.ATI
 have e3:=BCf q gate.AP7
 have f3:=ATK q gate.AAk
 have e1:=A4G q gate.AM3
 have d4:=Bun q BF1
 have b8:=udf q b.NI
 have b9:=udr q b.Nh
 have e4:=ug9 q b.Tb
 have b6:=ueo q b.Ns
 have b7:=ueR q b.Oa
 have c4:=uiy q b.r0
 have e9:=uoP q b.r1
 have f0:=uiz q b.r3
 have b4:=umS q MG
 have c1:=uoQ q mn
 have g1:=ury q ri
 have c8:=uej q LN.cc
 have b0:=udW q (le_refl 0)
 have c5:=uf5 q (le_refl 0)
 have d3:=ui6 q ht
 have b1:=udy q (le_refl 0)
 have c6:=ueb q LN.Kw
 have b5:=udX q b.p9
 have c0:=udY q b.Ox
 have e5:=uiN q b.Ox
 have d5:=ud3 q b.p8
 have f1:=uhS q b.PE
 have b2:=ueI q LN.xx
 have c2:=ueC q b.OY
 have d8:=uuE q rfl
 have e6:=uqA q b.hz
 have b3:=udh q b.n0
 have d9:=ueh q b.n1
 have c9:=udt q b.n3
 have d0:=It4 q _s
 have c7:=It5 q _s
 have c3:=GYC q _s
 have f7:=SIR q _s0
 have d1:=MzX q _s
 have e0:=SIZ q _s rfl (by norm_num [q])
 have d2:=M7z q _s
 have f2:=M0v q _s
 have g2:=uml q RU.tr.1
 have e7:=usA q RU.tr.2
 have d7:=E1t q LN
 have f8:=MyX q LN
 have f4:=uvs q RU.tr.1
 have e2:=SEw q LN
 have f5:=SEx q LN
 have f6:=SEy q LN
 have f9:=SEz q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ryw (z:=q) f3 b8 b9 b6 b7 b4 c1 (ugS q KG) b0 c5 b1 c6 (uer q MO pos) b5 d5 b2 b3 c9 c3 d1
  .exact Ryx (z:=q) f3 b8 b9 b6 b7 c4 (ugS q KG) c8 b0 c5 b1 c6 (ues q MO neg) b5 c0 b2 c2 b3 c9 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ryy (z:=q) (BJo q gate.A5f) b8 d5 (ujf q b.PE) c2 e6 (BrY q gate.Asj) e3 d7 (CHF q LN) e1 b9 e4 b6 b7 c4 e9 b4 c1 (uf9 q KG) c8 b0 c5 b1 (uer q MO pos) b5 (jF q pos) c0 e5 b2 b3 d9 d0 c7 e2 f4 e7
  .exact Ryz (z:=q) (E2A q LN) (DUV q LN) e3 (FHD q LN) e1 b8 b9 b6 b7 c4 b4 (uf9 q KG) c8 b0 c5 b1 (ues q MO neg) b5 c0 b2 c2 b3 d9 d0 c7 f8 d7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ry0 (z:=q) d6 (AmE q KG) b8 b9 b6 b4 c1 b0 d3 b1 c6 (uer q MO pos) b5 (jF q pos) d5 b2 c2 b3 c9 d1 d2
  .exact Ry1 (z:=q) d6 (AmE q KG) b8 b9 b6 b7 c4 b4 c1 b0 d3 b1 c6 (ues q MO neg) b5 c0 b2 c2 b3 c9 d1 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ry2 (z:=q) e3 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (BJo q gate.A5f) (BhQ q gate.Bce) (HSf q _s) (CLr q RU.degrees.AHX rfl) (EpT q LN) e1 d4 b8 b9 e4 b6 b7 c4 e9 b4 c1 (ugA q KG) b0 c5 b1 (uer q MO pos) b5 (jF q pos) c0 e5 b2 b3 d0 c7 c3 d1 f5 g2 e7
  .exact Ry3 (z:=q) e3 (BJo q gate.A5f) (HSf q _s) e1 d4 b8 b9 b6 b7 c4 b4 (ugA q KG) c8 b0 c5 b1 (ues q MO neg) b5 c0 b2 c2 b3 d0 c7 c3 d1 f6 d7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ry5 (z:=q) (M7z q _s) (A0J q gate.AhO) (Ah4 q gate.AMw) _g e8 b7 d4 c3 c8 c2 e2 _g0 d6 b8 b9 b6 b4 c1 (ugL q KG) b0 c5 b1 (uer q MO pos) b5 (jF q pos) d5 b2 d8 b3 d9 d0 c7 e0
  .exact Ry6 (z:=q) (A0J q gate.AhO) d2 (DUV q LN) d7 e8 d4 c2 c3 e2 _g0 d6 b8 b9 b6 b7 c4 b4 (ugL q KG) c8 b0 c5 b1 (ues q MO neg) b5 c0 b2 d8 b3 d9 d0 c7 e0
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rx7 (z:=q) _g d6 b8 b9 b6 b4 c1 (ugK q KG) b0 d3 b1 c6 (uer q MO pos) b5 (jF q pos) d5 b2 c2 b3 c9 d1 d2
  .exact Rx8 (z:=q) _g d6 b8 b9 b6 b7 c4 b4 c1 (ugK q KG) b0 d3 b1 c6 (ues q MO neg) b5 c0 b2 c2 b3 c9 d1 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rx9 (z:=q) _g (HSe q _s) e8 d6 b8 b9 b6 b4 c1 (ugJ q KG) b0 d3 b1 c6 (uer q MO pos) b5 (jF q pos) d5 b2 c2 b3 c9 d1 d2
  .exact RyA (z:=q) _g (HSe q _s) e8 d6 b8 b9 b6 b7 c4 b4 c1 (ugJ q KG) b0 d3 b1 c6 (ues q MO neg) b5 c0 b2 c2 b3 c9 d1 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact RyB (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (BJo q gate.A5f) (HSe q _s) (HSf q _s) b8 c8 e3 (BMG q RU.tr.2) (DPn q LN) (Fn3 q LN) (Daj q LN) (CHF q LN) e1 d4 b9 e4 b6 b7 c4 e9 b4 c1 (ugC q KG) b0 c5 d3 b1 (uer q MO pos) b5 (jF q pos) c0 e5 d5 b2 b3 d0 c7 c3 d1 f5 f4 e7
  .exact RyC (z:=q) c1 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (BJo q gate.A5f) (HSe q _s) (HSf q _s) e3 (DPn q LN) (FHD q LN) (Fn2 q LN) (Fn3 q LN) (LTK q LN) e1 d4 b8 b9 b6 b7 c4 b4 (ugC q KG) c8 b0 c5 d3 b1 (ues q MO neg) b5 c0 b2 c2 b3 d0 c7 c3 d1 f9 d7
 .by_contra! KG
  rcases WX with pos|neg
  .exact RyD (z:=q) d4 c6 f2 d6 b6 b7 c4 b4 c1 (ugE q KG) b0 b1 (uer q MO pos) b5 (jF q pos) c0 b2 d8 b3 c9 c7 c3 d1 e0 d2
  .exact RyE (z:=q) c5 c6 e8 d6 d4 b7 f0 b4 (ugE q KG) c8 b0 b1 (ues q MO neg) b5 c0 f1 b2 d8 b3 c7 c3 e0 d2 f2
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2a (z:=q) g0 f3 d4 b6 b7 c4 b4 c1 (ugB q KG) b0 c5 b1 (uer q MO pos) (jF q pos) c0 b2 e6 b3 c9 c7 c3
  .exact R2b (z:=q) g0 f3 d4 b7 f0 b4 (ugB q KG) g1 c8 b0 b1 (ues q MO neg) c0 f1 b2 e6 b3 c9 c7 c3 d2
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact RyG (z:=q) (Aso q gate.AOL) e4 e5 (ujf q b.PE) e6 c3 (B9C q AQd) (BYn q AQ9) (u2A q RU.tr.1) c5 b7 c8 f6 (ErH q LN) d4 (LUP q _s0) (Atx q b.n3 AQd) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e3 e1 b8 b9 b6 b4 c1 (A4F q b.n3 ARS) b0 d3 b1 c6 (uer q MO pos) b5 (jF q pos) d5 b2 b3 d9 d0 f7
  .exact RzH (z:=q) (B9C q AQd) (BYn q AQ9) c5 e2 (ErH q LN) b4 d4 (LUP q _s0) (Atx q b.n3 AQd) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e3 e1 b8 b9 b6 b7 (A4F q b.n3 ARS) c8 b0 d3 b1 c6 (ues q MO neg) b5 d5 b2 c2 b3 d9 d0 f7
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact RzI (z:=q) d4 c6 (by change q.dt<=0;norm_num[q]) d6 b6 b7 c4 b4 c1 (ugj q AMA) b0 b1 (uer q MO pos) b5 (jF q pos) c0 b2 d8 b3 c9 d0 c7 c3 e0 d2
  .exact RzJ (z:=q) c6 c2 d0 (by change q.dt<=0;norm_num[q]) d6 b7 f0 b4 (umf q Aeu) (ugj q AMA) c8 b0 b1 (ues q MO neg) b5 c0 f1 b2 d8 b3 c9 c7 c3 e0 d2 f2
theorem SRW {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have BF1:=LN.ABP (by decide)
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have h7:=ALT q gate.AEZ
 have d5:=ATK q gate.AAk
 have e3:=Bun q BF1
 have b0:=udf q b.NI
 have c4:=ue8 q r.r3
 have b4:=udr q b.Nh
 have e7:=ug9 q b.Tb
 have c5:=ud8 q r.r0
 have c6:=uen q r.r4
 have e1:=ueo q b.Ns
 have d6:=ueR q b.Oa
 have b5:=ueE q r.r6
 have g6:=uk5 q r.r7
 have b6:=umS q MG
 have d1:=uoQ q mn
 have b7:=uej q LN.cc
 have b1:=udW q r.dn
 have e4:=ujr q Ado
 have e5:=uf5 q r.tn
 have f1:=ugu q r.ht
 have c7:=udy q r.un
 have f3:=ujs q r.ixn
 have g7:=ufd q r.ha
 have b8:=ueb q LN.Kw
 have g8:=ufe q r.sn
 have b2:=udX q b.p9
 have b9:=udY q b.Ox
 have g9:=uiN q b.Ox
 have c1:=ud3 q b.p8
 have h0:=ujf q b.PE
 have b3:=ueI q LN.xx
 have c0:=ueC q b.OY
 have e6:=ug5 q rfl
 have d2:=udh q b.n0
 have c2:=ueh q b.n1
 have c3:=udt q b.n3
 have c8:=It4 q Mh
 have d4:=It5 q Mh
 have d3:=GYC q Mh
 have c9:=Jne q Mh
 have d9:=Mzn q Mh
 have e0:=M0N q Mh
 have f6:=M0v q Mh
 have d0:=JoK q Mh
 have h3:=uml q RU.tr.1
 have h4:=u0O q LN
 have h6:=uyj q RU.tr.1
 have f7:=MyP q RU.tr.2
 have f8:=JnN q LN
 have f9:=Js2 q LN
 have g0:=SE9 q LN
 have g1:=SFA q LN
 have g2:=M7k q LN
 have g3:=SFB q LN
 have g4:=SFC q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7O (z:=q) (Ah4 q gate.AMw) (LGC q Mh) c3 b4 c1 b7 c0 (DPn q LN) _g b0 c4 c5 c6 b5 b6 d1 (AlP q mv.tn KG) b1 f1 c7 b8 (uer q MO pos) b2 (jF q pos) b9 b3 d2 c2 c8 d4 f6
  .exact R7P (z:=q) (CWR q gate.CWW) (LGC q Mh) (Ah4 q gate.AMw) d6 b6 c3 (DPn q LN) _g b0 c4 c5 c6 b5 (AlP q mv.tn KG) b7 b1 f1 c7 g7 b8 g8 (ues q MO neg) b2 b9 b3 c0 d2 c2 c8 d4 f6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7Q (z:=q) d5 b0 b4 e1 d6 b6 d1 (ugb q KG) b1 e5 c7 b8 (uer q MO pos) b2 c1 b3 c2 c3 c8 d3
  .exact R7R (z:=q) d5 b0 b4 e1 d6 b5 (ugb q KG) b7 b1 e4 f3 b8 (ues q MO neg) b2 b9 b3 c0 e6 c2 c3 d3
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R7S (z:=q) (LVN q Mh) (HY7 q Mh) (Fn3 q LN) (HYG q Mh) (LTz q Mh) d5 e3 b0 b4 e7 e1 d6 b6 d1 b7 b1 e4 e5 c7 (uer q MO pos) b2 (jF q pos) g9 c1 h0 b3 c0 e6 d2 c2 c3 c8 d4 d3 c9 d9 e0 d0 f9 g0 g1 h4 h3 f7 (uhm q ⟨ht,KG⟩)
  .exact R7T (z:=q) (LVN q Mh) (Oxs q Mh) (HY7 q Mh) (LVW q Mh) (uiy q b.r0) (HYG q Mh) (LTz q Mh) (HXw q LN) d5 e3 b0 b4 e7 e1 d6 b5 g6 b6 b7 b1 e4 e5 c7 f3 (ues q MO neg) b2 b9 b3 c0 e6 d2 c2 c3 c8 d4 d3 c9 d9 e0 d0 g2 g3 g4 f8 h6 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have BF1:=LN.ABP (by decide)
   have e2:=AYa q failB
   have e3:=Bun q BF1
   have b0:=udf q b.NI
   have c4:=ue8 q r.r3
   have b4:=udr q b.Nh
   have c5:=ud8 q r.r0
   have c6:=uen q r.r4
   have b5:=ueE q r.r6
   have b6:=umS q MG
   have d1:=uoQ q mn
   have d7:=uft q AIg
   have b7:=uej q LN.cc
   have b1:=udW q r.dn
   have e8:=uiY q bound
   have e9:=uid q gm
   have f4:=ug3 q jn
   have b8:=ueb q LN.Kw
   have d8:=uge q lm
   have b2:=udX q b.p9
   have b9:=udY q b.Ox
   have c1:=ud3 q b.p8
   have b3:=ueI q LN.xx
   have c0:=ueC q b.OY
   have c2:=ueh q b.n1
   have c3:=udt q b.n3
   have c8:=It4 q Mh
   have d4:=It5 q Mh
   have c9:=Jne q Mh
   have d9:=Mzn q Mh
   have e0:=M0N q Mh
   have d0:=JoK q Mh
   have h5:=Myb q LN
   have g5:=SFD q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R7U (z:=q) (u3s q ASk) (GYC q Mh) (BIZ q Aa6) (Ayw q failB) (LFA q Mh) (LGA q Mh) (LGB q Mh) (LGT q bprices) (LGU q bprices) (LGV q bprices) (LGW q bprices) (LGX q bprices) (EpT q LN) (BYo q RU.tr.1) (uz4 q r.r5) (uk5 q r.r7) (Agu q failB) (usA q RU.tr.2) (u2A q RU.tr.1) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (HY7 q Mh) (LU0 q Mh) (ug9 q b.Tb) (ueR q b.Oa) (uiN q b.Ox) (ujf q b.PE) (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (ufd q r.ha) (ufe q r.sn) (uf5 q r.tn) c0 (LVW q Mh) (uml q RU.tr.1) (u0O q LN) (Fn3 q LN) (GXJ q LN) (CHF q LN) (udh q b.n0) (HYG q Mh) (M7k q LN) (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) e2 e3 b0 c4 b4 c5 c6 b5 b6 d1 d7 b7 b1 e8 e9 f4 b8 d8 (uer q MO pos) b2 (jF q pos) b9 c1 b3 c2 c3 c8 c9 d9 e0 d0 g5
   .exact R7V (z:=q) (u3s q ASk) (ufd q mv.ha) (ufe q mv.sn) (Ayw q failB) (LGA q Mh) (LGB q Mh) (LGT q bprices) (LGU q bprices) (OWW q bprices) (LGV q bprices) (LGW q bprices) (LGX q bprices) (GYC q Mh) (LFA q Mh) (DUV q LN) (GBl q LN) (Fnx q LN) (Fny q LN) (HY7 q Mh) (Agu q failB) (LU0 q Mh) (ueR q b.Oa) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (uf5 q r.tn) (u0O q LN) (Daj q LN) (udh q b.n0) (HYG q Mh) (Js2 q LN) (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) e2 e3 b0 c4 b4 c5 c6 b5 b6 d7 b7 b1 e8 e9 f4 b8 d8 (ues q MO neg) b2 b9 c1 b3 c0 c2 c3 c8 d4 c9 d9 e0 d0 h5
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have e2:=AYa q failB
   have d5:=ATK q gate.AAk
   have b0:=udf q b.NI
   have c4:=ue8 q r.r3
   have b4:=udr q b.Nh
   have c5:=ud8 q r.r0
   have c6:=uen q r.r4
   have b5:=ueE q r.r6
   have b6:=umS q MG
   have d1:=uoQ q mn
   have d7:=uft q AIg
   have b7:=uej q LN.cc
   have b1:=udW q r.dn
   have f0:=ulq q jt
   have c7:=udy q r.un
   have f2:=uiE q gn
   have b8:=ueb q LN.Kw
   have d8:=uge q lm
   have b2:=udX q b.p9
   have b9:=udY q b.Ox
   have c1:=ud3 q b.p8
   have b3:=ueI q LN.xx
   have c0:=ueC q b.OY
   have d2:=udh q b.n0
   have d3:=GYC q Mh
   have c9:=Jne q Mh
   have f5:=MzX q Mh
   have d0:=JoK q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R7W (z:=q) c4 (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) e2 d5 b0 b4 c5 c6 b5 b6 d1 (ugM q KG) d7 b1 f0 c7 f2 b8 d8 (uer q MO pos) b2 b9 c1 b3 d2 d3 c9 f5 d0
   .exact R7X (z:=q) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) e2 d5 b0 c4 c5 c6 b5 (ugM q KG) d7 b7 b1 f0 c7 f2 b8 d8 (ues q MO neg) b2 b9 c1 b3 c0 d2 d3 c9 f5 d0
theorem Pef {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _g:=ALT q gate.AEZ
 have _g0:=Ac7 q gate.AMo
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have e9:=ALT q gate.AEZ
 have d8:=Avh q gate.APS
 have d5:=A5e q gate.ATI
 have d4:=ATK q gate.AAk
 have e2:=A4G q gate.AM3
 have c0:=udf q b.NI
 have c1:=udr q b.Nh
 have e6:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have e7:=uwd q b.r2
 have b1:=ueR q b.Oa
 have c4:=up9 q MG
 have d7:=uuD q mn
 have c5:=uiy q b.r0
 have e3:=uoP q b.r1
 have d9:=uiz q b.r3
 have e4:=O9L q (by simpa only [q,AAl] using spprices)
 have c2:=uej q LN.cc
 have b2:=udW q (le_refl 0)
 have b3:=uf5 q (le_refl 0)
 have b4:=udy q (le_refl 0)
 have b5:=ueb q LN.Kw
 have b6:=udX q b.p9
 have c6:=udY q b.Ox
 have d3:=ud3 q b.p8
 have e8:=ujf q b.PE
 have e0:=uhS q b.PE
 have b7:=ueI q LN.xx
 have d1:=ueC q b.OY
 have e1:=uqA q b.hz
 have b8:=udh q b.n0
 have c8:=ueh q b.n1
 have c7:=udt q b.n3
 have c9:=HDD q _s
 have b9:=IBj q _s
 have d0:=IBk q _s
 have c3:=HCu q _s
 have e5:=uqG q RU.tr.1
 have d2:=uyi q LN
 have d6:=DUX q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7Y (z:=q) d6 a8 d4 c0 c1 b0 b1 c4 (ugS q KG) c2 b2 b3 b4 b5 (uer q MO pos) b6 (jF q pos) d3 b7 b8 c7 c9 b9 d0 c3 d2
  .exact R7Z (z:=q) e1 (Bax q gate.BQn) d6 a8 d4 c0 c1 b0 b1 c5 (ugS q KG) c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 b7 d1 b8 c7 c9 b9 d0 c3 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7a (z:=q) a9 e2 c0 c1 b0 b1 c4 (uf9 q KG) c2 b2 b3 b4 b5 (uer q MO pos) b6 d3 b7 b8 c8 b9 c3
  .exact R7b (z:=q) (BCf q gate.AP7) c4 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (BJo q gate.A5f) (GSY q _s) (DDr q LN) a9 e2 c0 c1 b0 b1 c5 (uf9 q KG) c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 b7 d1 b8 c8 b9 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7c (z:=q) d5 (AmE q KG) c0 c1 b0 b1 c4 c2 b2 b3 b4 b5 (uer q MO pos) b6 d3 b7 b8 c8 c7 b9 c3
  .exact R7d (z:=q) d5 (AmE q KG) c0 c1 b0 b1 c5 c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 b7 d1 b8 c8 c7 b9 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7e (z:=q) a8 d4 c0 c1 b0 b1 c4 (ugA q KG) c2 b2 b3 b4 b5 (uer q MO pos) b6 (jF q pos) d3 b7 b8 c7 c9 b9 d0 c3 d2
  .exact R7f (z:=q) e1 (Bax q gate.BQn) a8 d4 c0 c1 b0 b1 c5 (ugA q KG) c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 b7 d1 b8 c7 c9 b9 d0 c3 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7g (z:=q) a9 _g c0 c1 b0 b1 c4 (ugL q KG) c2 b2 b3 b4 b5 (uer q MO pos) b6 d3 b7 b8 c8 b9 c3
  .exact R7h (z:=q) a9 _g c0 c1 b0 b1 c5 (ugL q KG) c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 b7 d1 b8 c8 b9 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7i (z:=q) d5 c0 c1 b0 b1 c4 (ugK q KG) c2 b2 b3 b4 b5 (uer q MO pos) b6 d3 b7 b8 c8 c7 b9 c3
  .exact R7j (z:=q) d5 c0 c1 b0 b1 c5 (ugK q KG) c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 b7 d1 b8 c8 c7 b9 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7k (z:=q) d8 d5 c0 c1 b0 b1 c4 (ugJ q KG) c2 b2 b3 b4 b5 (uer q MO pos) b6 d3 b7 b8 c7 b9 c3
  .exact R7l (z:=q) d8 d5 c0 c1 b0 b1 c5 (ugJ q KG) c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 b7 d1 b8 c7 b9 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7m (z:=q) d7 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (uiN q b.Ox) d3 (ug5 q rfl) (LGt q rfl rfl (by simpa only [q,AAl] using Mh)) e1 (DEs q LN) a8 d4 c0 c1 e6 b0 b1 c4 c5 e3 (ugC q KG) c2 b2 b3 b4 b5 (uer q MO pos) b6 (jF q pos) c6 e8 b7 b8 c7 c9 b9 d0 d6 d2 e5
  .exact R7n (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (HCu q _s) (Bax q gate.BQn) (LGt q rfl rfl (by simpa only [q,AAl] using Mh)) e1 (DEs q LN) a8 d4 c0 c1 b0 b1 c4 c5 (ugC q KG) c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 b7 d1 b8 c7 c9 b9 d0 d6 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7o (z:=q) _g0 d0 _g d8 b0 b1 c4 d7 c5 (ugE q KG) b2 b3 b4 b5 (uer q MO pos) b6 (jF q pos) c6 b7 b8 c9 b9 c3
  .exact R7p (z:=q) _g0 d0 _g d8 b0 b1 c4 c5 d9 (ugE q KG) c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 e0 b7 b8 c9 b9 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7q (z:=q) c2 b5 b6 d3 (by change ((-318958000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.Ac6]) (by change ((-294189000000)+(1000000*q.x1+((-78860)*q.Lr+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.A5c]) e1 d0 (Bo7 q LN) a8 d4 c0 c1 b0 b1 c4 d7 c5 (ugB q KG) b2 b3 b4 (uer q MO pos) (jF q pos) c6 b7 b8 c7 c9 b9 c3
  .exact R7r (z:=q) c0 c1 b1 c5 c2 b5 b6 d1 d0 (by change ((-318958000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.Ac6]) (by change ((-294189000000)+(1000000*q.x1+((-78860)*q.Lr+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.A5c]) (Bo7 q LN) a8 d4 b0 e7 c4 d7 e3 d9 (ugB q KG) b2 b3 b4 (ues q MO neg) c6 e0 b7 e1 b8 c7 c9 b9 c3
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact R7s (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (BW6 q gate.AfW) (GSY q _s) d4 c9 b9 a8 c4 d2 a9 e2 c0 c1 b0 b1 (A4F q b.n3 ARS) (Atx q b.n3 AQd) e4 c2 b2 b3 b4 b5 (uer q MO pos) b6 (jF q pos) d3 b7 b8 c8 c3
  .exact R7t (z:=q) c4 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (BW6 q gate.AfW) (GSY q _s) b1 d4 c9 b9 a8 d2 a9 e2 c0 c1 b0 c5 (A4F q b.n3 ARS) (Atx q b.n3 AQd) e4 c2 b2 b3 b4 b5 (ues q MO neg) b6 c6 d3 b7 d1 b8 c8 c3
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact R7u (z:=q) a8 d5 d9 e0 c8 d0 (CUP q LN) d8 c0 c1 b0 b1 c4 d7 c5 (umf q Aeu) (ugj q AMA) b2 b3 b4 b5 (uer q MO pos) b6 c6 b7 b8 c7 b9 c3
  .exact R7v (z:=q) a8 d5 c0 c1 c2 d1 c8 d0 (CUP q LN) d8 b0 b1 c4 d7 c5 d9 (umf q Aeu) (ugj q AMA) b2 b3 b4 b5 (ues q MO neg) b6 c6 e0 b7 b8 c7 b9 c3
theorem O2U {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g4:=ALT q gate.AEZ
 have _g5:=Avh q gate.APS
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=A0M q gate.AZF
 have f9:=ALT q gate.AEZ
 have d6:=ATK q gate.AAk
 have e8:=BfY q SP.Ay6
 have b0:=udf q b.NI
 have e9:=ue8 q r.r3
 have c0:=udr q b.Nh
 have c5:=ud8 q r.r0
 have d7:=uen q r.r4
 have c8:=ueo q b.Ns
 have c1:=ueR q b.Oa
 have c2:=up9 q MG
 have g0:=uuD q mn
 have c3:=ueE q r.r6
 have c6:=unh q r.bn
 have b1:=uej q LN.cc
 have b2:=udW q r.dn
 have c9:=ujr q Ado
 have d0:=uf5 q r.tn
 have f2:=ugu q r.ht
 have b3:=udy q r.un
 have e4:=ujs q r.ixn
 have f3:=ufd q r.ha
 have b4:=ueb q LN.Kw
 have f5:=ufe q r.sn
 have b5:=udX q b.p9
 have c4:=udY q b.Ox
 have c7:=ud3 q b.p8
 have b6:=ueI q LN.xx
 have d9:=ueC q b.OY
 have d1:=ug5 q rfl
 have f6:=uqA q b.hz
 have e6:=udh q b.n0
 have d4:=ueh q b.n1
 have b7:=udt q b.n3
 have d2:=HDD q Mh
 have e0:=Mzm q Mh
 have e1:=Mzr q Mh
 have b8:=IBj q Mh
 have d3:=IBk q Mh
 have e2:=M0r q Mh
 have b9:=HCu q Mh
 have d5:=uyi q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7w (z:=q) _g4 b0 e9 c5 d7 c2 c3 (AlP q mv.tn KG) b1 b2 f2 b3 f3 b4 f5 (uer q MO pos) b5 c4 b6 e6 d4 b7 b8 b9
  .exact R7x (z:=q) _g4 b0 e9 c5 d7 c3 (AlP q mv.tn KG) b1 b2 f2 b3 f3 b4 f5 (ues q MO neg) b5 c4 b6 d9 e6 d4 b7 b8 b9
 .by_contra! KG
  rcases WX with pos|neg
  .exact R7y (z:=q) d0 b8 a8 d6 b0 c0 c8 c1 c2 (ugb q KG) b1 b2 c9 b3 b4 (uer q MO pos) b5 c7 b6 d1 d4 b7 d2 b9
  .exact R7z (z:=q) (uiy q b.r0) (u1h q b.cor) d0 b8 a8 d6 b0 c0 c8 c1 c3 (ugb q KG) b1 b2 c9 b3 e4 b4 (ues q MO neg) b5 c4 b6 d9 d1 d4 b7 d2 b9
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R8A (z:=q) f9 _g5 d4 (Fob q Mh) a8 d6 e8 b0 c0 c8 c1 c2 g0 c6 b1 b2 c9 d0 b3 b4 (uer q MO pos) b5 (jF q pos) c7 b6 d1 f6 b7 d2 e0 e1 b8 d3 e2 b9 d5 (uhm q ⟨ht,KG⟩)
  .exact R8B (z:=q) f9 _g5 (uiy q b.r0) d4 (Fob q Mh) a8 d6 e8 b0 c0 c8 c1 c2 c3 c6 b1 b2 c9 d0 b3 e4 b4 (ues q MO neg) b5 c4 b6 d9 d1 f6 b7 d2 e0 e1 b8 d3 e2 b9 d5 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g0:=ALT q gate.AEZ
   have _g1:=Aso q gate.AOL
   have _g2:=ATK q gate.AAk
   have _g3:=A0M q gate.AZF
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have f8:=Ac7 q gate.AMo
   have e7:=AYa q failB
   have b0:=udf q b.NI
   have c0:=udr q b.Nh
   have c5:=ud8 q r.r0
   have d7:=uen q r.r4
   have c1:=ueR q b.Oa
   have c2:=up9 q MG
   have c3:=ueE q r.r6
   have c6:=unh q r.bn
   have d8:=uft q AIg
   have b1:=uej q LN.cc
   have b2:=udW q r.dn
   have f0:=uiY q bound
   have g1:=uid q gm
   have b3:=udy q r.un
   have e3:=uiE q gn
   have f4:=ug3 q jn
   have b4:=ueb q LN.Kw
   have e5:=uge q lm
   have b5:=udX q b.p9
   have c4:=udY q b.Ox
   have c7:=ud3 q b.p8
   have b6:=ueI q LN.xx
   have e6:=udh q b.n0
   have b7:=udt q b.n3
   have e0:=Mzm q Mh
   have e1:=Mzr q Mh
   have b8:=IBj q Mh
   have d3:=IBk q Mh
   have e2:=M0r q Mh
   have b9:=HCu q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R8C (z:=q) (CWa q bad9) (Ah4 q gate.AMw) (BJo q gate.A5f) (GSY q Mh) _g0 _g1 (Fob q Mh) (ueo q b.Ns) c1 _g2 b1 (ujr q Ado) (ug5 q rfl) _g3 (HDD q Mh) b8 b9 (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [SP.low]) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (BLA q bad5) (ue8 q r.r3) (uuD q (by have v75:=LN.mn;norm_num at v75;exact v75)) f0 (uf5 q r.tn) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (LT0 q Mh) (LT1 q Mh) (Fnw q LN) (CRq q lY) f8 e7 b0 c0 c5 d7 c2 c3 c6 d8 b2 b3 e3 f4 b4 e5 (uer q MO pos) b5 (jF q pos) c4 c7 b6 b7 e0 e1 d3 e2
   .exact R8D (z:=q) (CWa q bad9) (Ah4 q gate.AMw) (BJo q gate.A5f) (GSY q Mh) (ueo q b.Ns) (uiy q b.r0) (uqA q b.hz) (CUP q LN) _g0 _g1 (Fob q Mh) (uf5 q r.tn) (ue8 q r.r3) d7 _g2 (ujr q Ado) b3 (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ueC q b.OY) (ug5 q rfl) _g3 (HDD q Mh) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) c6 (ueh q b.n1) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (BLA q bad5) c2 (LT0 q Mh) (LT1 q Mh) (Fnw q LN) (CMY q bad2) (CRq q lY) f8 e7 b0 c0 c5 c1 c3 d8 b1 b2 f0 g1 f4 b4 (ues q MO neg) b5 c4 c7 b6 e6 b7 e0 e1 b8 e2 b9
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=Ah4 q gate.AMw
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a8:=A0M q gate.AZF
   have e7:=AYa q failB
   have d6:=ATK q gate.AAk
   have e8:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have c0:=udr q b.Nh
   have c5:=ud8 q r.r0
   have c8:=ueo q b.Ns
   have c1:=ueR q b.Oa
   have c2:=up9 q MG
   have c3:=ueE q r.r6
   have c6:=unh q r.bn
   have d8:=uft q AIg
   have b1:=uej q LN.cc
   have b2:=udW q r.dn
   have c9:=ujr q Ado
   have d0:=uf5 q r.tn
   have f1:=ulq q jt
   have b3:=udy q r.un
   have e3:=uiE q gn
   have e4:=ujs q r.ixn
   have b4:=ueb q LN.Kw
   have e5:=uge q lm
   have b5:=udX q b.p9
   have c4:=udY q b.Ox
   have c7:=ud3 q b.p8
   have b6:=ueI q LN.xx
   have d9:=ueC q b.OY
   have d1:=ug5 q rfl
   have b7:=udt q b.n3
   have d2:=HDD q Mh
   have b8:=IBj q Mh
   have d3:=IBk q Mh
   have b9:=HCu q Mh
   have d5:=uyi q LN
   have f7:=MyT q LN
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R8E (z:=q) (ue8 q mv.AAS.lbs) (uen q mv.AAS.lk) (ufd q mv.ha) (ug3 q jn) (ufe q mv.sn) (by change -348500+(x 1+(3*x 4+3*x 5))≤0;linarith only[SP.range]) (LF2 q mv.core.uii.odd) (Bax q gate.BQn) (Fob q Mh) _g (DUX q LN) a8 e7 d6 e8 b0 c0 c5 c8 c1 c2 c3 (ugM q KG) c6 d8 b1 b2 c9 d0 f1 b3 e3 b4 e5 (uer q MO pos) b5 (jF q pos) c4 c7 b6 d1 b7 d2 b8 d3 b9 f7
   .exact R6v (z:=q) (ue8 q mv.AAS.lbs) (uen q mv.AAS.lk) (ufd q mv.ha) (ufe q mv.sn) (by change -348500+(x 1+(3*x 4+3*x 5))≤0;linarith only[SP.range]) (Bax q gate.BQn) (Fob q Mh) _g (DUX q LN) a8 e7 d6 e8 b0 c0 c5 c8 c1 c2 c3 (ugM q KG) c6 d8 b1 b2 c9 d0 f1 b3 e3 e4 b4 e5 (ues q MO neg) b5 c4 c7 b6 d9 d1 b7 d2 b8 d3 b9 d5
theorem S1L {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _g:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have e2:=Ac7 q gate.AMo
 have e3:=ALT q gate.AEZ
 have d2:=A5e q gate.ATI
 have d9:=BCf q gate.AP7
 have e0:=ATK q gate.AAk
 have d4:=A4G q gate.AM3
 have c2:=B9J q AyG
 have c0:=udf q b.NI
 have c1:=udr q b.Nh
 have b7:=ueo q b.Ns
 have c3:=ueR q b.Oa
 have c7:=uiy q b.r0
 have d5:=uiz q b.r3
 have b0:=um5 q MG
 have b6:=unN q mn
 have d6:=ury q ri
 have e1:=uej q LN.cc
 have b1:=udW q (le_refl 0)
 have d3:=uf5 q (le_refl 0)
 have d1:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have b8:=udX q b.p9
 have c5:=udY q b.Ox
 have c8:=ud3 q b.p8
 have d7:=uhS q b.PE
 have b3:=ueI q LN.xx
 have b9:=ueC q b.OY
 have d8:=uqA q b.hz
 have b4:=udh q b.n0
 have c4:=ueh q b.n1
 have c6:=udt q b.n3
 have c9:=Myq q _s
 have d0:=Jts q _s
 have b5:=IBp q _s
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzK (z:=q) e0 c2 c0 c1 b7 b0 b6 (ugS q KG) b1 d3 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c6 b5
  .exact RzL (z:=q) e0 c2 c0 c1 b7 c3 c7 b0 b6 (ugS q KG) b1 d3 b2 (ues q MO neg) b8 c5 b3 b9 b4 c6 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzM (z:=q) d4 c2 c0 c1 b7 b0 b6 (uf9 q KG) b1 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c4 c9 b5
  .exact RzN (z:=q) d9 d1 d4 c2 c0 c1 b7 c3 c7 b0 b6 (uf9 q KG) b1 b2 (ues q MO neg) b8 c5 b3 b9 b4 c4 c9 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzO (z:=q) d2 c2 (AmE q KG) c0 c1 b7 b0 b6 b1 d1 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c6 d0 b5
  .exact RzP (z:=q) d2 c2 (AmE q KG) c0 c1 b7 c3 c7 b0 b6 b1 d1 b2 (ues q MO neg) b8 c5 b3 b9 b4 c6 d0 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzR (z:=q) d9 c2 c0 c1 b7 b0 b6 (ugA q KG) b1 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c4 c9 b5
  .exact RzS (z:=q) d9 c2 c0 c1 b7 c3 c7 b0 b6 (ugA q KG) b1 b2 (ues q MO neg) b8 c5 b3 b9 b4 c4 c9 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzT (z:=q) (Jts q _s) (A0J q gate.AhO) _g d2 c2 c0 c1 b7 b0 b6 (ugL q KG) b1 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c4 c9 b5
  .exact RzU (z:=q) (Jts q _s) (A0J q gate.AhO) (Avh q gate.APS) _g d2 c2 c0 c1 b7 c3 c7 b0 b6 (ugL q KG) b1 b2 (ues q MO neg) b8 c5 b3 b9 b4 c4 c9 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzV (z:=q) d2 c2 c0 c1 b7 b0 b6 (ugK q KG) b1 d1 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c6 d0 b5
  .exact RzW (z:=q) d2 c2 c0 c1 b7 c3 c7 b0 b6 (ugK q KG) b1 d1 b2 (ues q MO neg) b8 c5 b3 b9 b4 c6 d0 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzX (z:=q) d2 c2 c0 c1 b7 b0 b6 (ugJ q KG) b1 d1 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c6 d0 b5
  .exact RzY (z:=q) d2 c2 c0 c1 b7 c3 c7 b0 b6 (ugJ q KG) b1 d1 b2 (ues q MO neg) b8 c5 b3 b9 b4 c6 d0 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzZ (z:=q) d4 c2 c0 c1 b7 b0 b6 (ugC q KG) b1 d3 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 b5
  .exact Rza (z:=q) d4 c2 c0 c1 b7 c3 c7 b0 b6 (ugC q KG) b1 d3 b2 (ues q MO neg) b8 c5 b3 b9 b4 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzc (z:=q) d2 c2 b7 c3 c7 b0 b6 (ugE q KG) d6 b1 b2 (uer q MO pos) b8 (jF q pos) c5 b3 b9 b4 c4 d0 b5
  .exact Rzd (z:=q) d2 c2 b7 c3 c7 d5 b0 b6 (ugE q KG) d6 b1 b2 (ues q MO neg) b8 c5 d7 b3 b9 b4 c4 d0 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2c (z:=q) e2 e0 c2 b7 c3 c7 b0 b6 (ugB q KG) b1 b2 (uer q MO pos) (jF q pos) c5 b3 d8 b4 c4 c6 c9 b5
  .exact R2d (z:=q) e2 e0 c2 c3 d5 b0 (ugB q KG) d6 e1 b1 b2 (ues q MO neg) c5 d7 b3 d8 b4 c4 c6 c9 b5
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rze (z:=q) d9 (BYn q AQ9) (LUQ q (by simpa only [q,mul_zero,add_zero] using spprices)) (usA q RU.tr.2) (u2A q RU.tr.1) (ug9 q b.Tb) c3 d8 (Aso q gate.AOL) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (BO5 q RU.tr.1) d3 b5 (D1a q LN) d4 c2 c0 c1 b7 b0 b6 (Atx q b.n3 AQd) b1 d1 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c4 c9
  .exact Rzf (z:=q) (BfN q ARS) (BYn q AQ9) e1 b5 (A4F q b.n3 ARS) (LUQ q (by simpa only [q,AAl] using spprices)) d4 c2 c0 c1 b7 c3 b0 b6 (Atx q b.n3 AQd) b1 d1 b2 (ues q MO neg) b8 c8 b3 b9 b4 c4 c9
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rzg (z:=q) d2 c2 b7 c3 b0 b6 (ugj q AMA) b1 b2 (uer q MO pos) b8 (jF q pos) c8 b3 b9 b4 c4 c6 d0 b5
  .exact Rzh (z:=q) d2 c2 c3 d5 b0 b6 (umf q Aeu) (ugj q AMA) b1 b2 (ues q MO neg) b8 c5 d7 b3 b9 b4 c4 c6 d0 b5
theorem SRX {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f3:=ALT q gate.AEZ
 have e2:=ATK q gate.AAk
 have c1:=B9J q AyG
 have b0:=udf q b.NI
 have c2:=ue8 q r.r3
 have b9:=udr q b.Nh
 have c4:=ud8 q r.r0
 have c5:=uen q r.r4
 have d4:=ueo q b.Ns
 have d7:=ueR q b.Oa
 have c6:=ueE q r.r6
 have b1:=um5 q MG
 have b2:=unN q mn
 have b3:=udW q r.dn
 have d8:=ujr q Ado
 have d5:=uf5 q r.tn
 have e6:=ugu q r.ht
 have c7:=udy q r.un
 have e8:=ujs q r.ixn
 have d9:=ufd q r.ha
 have e0:=ufe q r.sn
 have b4:=udX q b.p9
 have c8:=udY q b.Ox
 have c9:=ud3 q b.p8
 have b5:=ueI q LN.xx
 have b6:=ueC q b.OY
 have e1:=ug5 q rfl
 have b8:=udh q b.n0
 have c0:=ueh q b.n1
 have d0:=udt q b.n3
 have f0:=Myq q Mh
 have d3:=Mzg q Mh
 have c3:=JoS q Mh
 have b7:=IBp q Mh
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R6w (z:=q) b9 (Ah4 q gate.AMw) _g c1 b0 c2 c4 c5 b1 b2 (AlP q mv.tn KG) b3 e6 c7 (uer q MO pos) b4 (jF q pos) c9 b5 b6 b8 c0 d0 b7
  .exact R6x (z:=q) (CWR q gate.CWW) (OWa q Mh) (uej q LN.cc) (D1a q LN) _g c1 b0 c2 c4 c5 c6 b1 b2 (AlP q mv.tn KG) b3 e6 c7 d9 e0 (ues q MO neg) b4 c8 b5 b6 b8 c0 d0 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact R6y (z:=q) e2 c1 b0 b9 d4 d7 b1 b2 (ugb q KG) b3 d8 d5 (uer q MO pos) b4 c9 b5 b6 e1 c0 d0 b7
  .exact R6z (z:=q) e2 c1 b0 b9 d4 d7 c6 b1 b2 (ugb q KG) b3 d8 d5 e8 (ues q MO neg) b4 c8 b5 b6 e1 c0 d0 b7
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R7A (z:=q) c1 b0 b9 d4 b1 b2 b3 d8 d5 c7 (uer q MO pos) b4 (jF q pos) c9 b5 b6 e1 b8 c0 d0 f0 d3 c3 b7 (uhm q ⟨ht,KG⟩)
  .exact R7B (z:=q) c1 b0 b9 d4 d7 c6 b1 b2 b3 d5 c7 e8 (ues q MO neg) b4 c8 b5 b6 b8 c0 d0 f0 d3 c3 b7 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AyG:=LN.AyG (by decide)
   have d6:=AYa q failB
   have c1:=B9J q AyG
   have b0:=udf q b.NI
   have c2:=ue8 q r.r3
   have b9:=udr q b.Nh
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um5 q MG
   have b2:=unN q mn
   have d1:=uft q AIg
   have b3:=udW q r.dn
   have e3:=uiY q bound
   have e4:=uid q gm
   have e9:=ug3 q jn
   have d2:=uge q lm
   have b4:=udX q b.p9
   have c8:=udY q b.Ox
   have c9:=ud3 q b.p8
   have b5:=ueI q LN.xx
   have b6:=ueC q b.OY
   have b8:=udh q b.n0
   have c0:=ueh q b.n1
   have d3:=Mzg q Mh
   have c3:=JoS q Mh
   have b7:=IBp q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R7C (z:=q) (urv q r.r2) (uz4 q r.r5) (ug9 q b.Tb) (ueR q b.Oa) (ufd q r.ha) (ufe q r.sn) (uiN q b.Ox) (ujf q b.PE) (u2A q RU.tr.1) (ArN q bad6) d6 c1 b0 c2 b9 c4 b1 b2 d1 b3 e3 e4 e9 d2 (uer q MO pos) b4 (jF q pos) c9 b5 b6 b8 c0 d3 c3 b7
   .exact R7D (z:=q) (Aru q bad7) (Ayw q failB) c9 (Agu q failB) (ArN q bad6) d6 c1 b0 c2 b9 c4 c5 c6 b1 b2 d1 b3 e3 e4 e9 d2 (ues q MO neg) b4 c8 b5 b6 b8 c0 d3 c3 b7
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AyG:=LN.AyG (by decide)
   have d6:=AYa q failB
   have e2:=ATK q gate.AAk
   have f2:=A4G q gate.AM3
   have c1:=B9J q AyG
   have f1:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have c2:=ue8 q r.r3
   have b9:=udr q b.Nh
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um5 q MG
   have b2:=unN q mn
   have d1:=uft q AIg
   have b3:=udW q r.dn
   have e5:=ulq q jt
   have c7:=udy q r.un
   have e7:=uiE q gn
   have d9:=ufd q r.ha
   have d2:=uge q lm
   have e0:=ufe q r.sn
   have b4:=udX q b.p9
   have c8:=udY q b.Ox
   have b5:=ueI q LN.xx
   have b6:=ueC q b.OY
   have b8:=udh q b.n0
   have c3:=JoS q Mh
   have b7:=IBp q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R7E (z:=q) d6 e2 c1 f1 b0 c2 b9 c5 b1 b2 (ugM q KG) d1 b3 e5 c7 e7 d2 (uer q MO pos) b4 (jF q pos) b5 b6 b8 c3 b7
   .exact R8P (z:=q) d6 f2 c1 f1 b0 c2 c4 c5 c6 b1 b2 (ugM q KG) d1 b3 e5 c7 e7 d9 d2 e0 (ues q MO neg) b4 c8 b5 b6 b8 c3 b7
end ProximityPrize.SubmissionBinaryLower.ucl
