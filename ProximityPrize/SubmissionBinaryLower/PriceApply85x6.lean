import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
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
theorem S0H {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 16 d ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 16 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 16 d C S74 ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 16 d C ->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Ww
 have _g:=Cp5 q gate.BTg
 have _g0:=ALT q gate.AEZ
 have _g1:=BrY q gate.Asj
 have _g2:=Ac7 q gate.AMo
 have _g3:=BCf q gate.AP7
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Qp:=AD0.1.1
 norm_num at Qp
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have f2:=ALT q gate.AEZ
 have d9:=Avh q gate.APS
 have e0:=A5e q gate.ATI
 have e1:=ATK q gate.AAk
 have e6:=A4G q gate.AM3
 have c5:=udf q b.NI
 have c6:=udr q b.Nh
 have d6:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have e2:=uwd q b.r2
 have b1:=ueR q b.Oa
 have b2:=up9 q MG
 have c4:=uuD q mn
 have b3:=uiy q b.r0
 have d7:=uoP q b.r1
 have e3:=uiz q b.r3
 have f1:=Ji6 q b.s
 have d0:=uej q LN.cc
 have b4:=udW q (le_refl 0)
 have b5:=uf5 q (le_refl 0)
 have d3:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have b7:=ueb q LN.Kw
 have b8:=udX q b.p9
 have b9:=udY q b.Ox
 have d8:=ud3 q b.p8
 have e7:=uhS q b.PE
 have c0:=ueI q LN.xx
 have c8:=uuE q rfl
 have e4:=ug5 q rfl
 have c1:=udh q b.n0
 have d4:=ueh q b.n1
 have c9:=udt q b.n3
 have c2:=HeY q _s
 have c3:=HZx q _s
 have c7:=SIp q _s rfl (by norm_num [q])
 have e8:=SIh q (by simpa only [q,AAl] using AVX)
 have e5:=SIi q _s rfl
 have d5:=SJZ q _s rfl (by norm_num [q])
 have d1:=JoM q _s
 have e9:=uml q RU.tr.1
 have f0:=uqG q RU.tr.1
 have d2:=uyi q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rce (z:=q) (Bo7 q LN) (DEs q LN) b5 (DAb q _s) d0 (uqA q b.hz) b3 b9 (HX0 q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErQ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErQ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr (HYc q J75 jf75 (by simpa only [q,AAl] using jp75)))) a8 e1 c5 c6 b0 b1 b2 c4 (ujJ q Qp pos) (ugS q KG) b4 d3 b6 b7 b8 d8 c0 e4 c1 c9 c2 c3 c7 e5 d1 d2
  .exact Rcf (z:=q) _g1 (Bo7 q LN) (DEs q LN) b5 (DAb q _s) d0 (uqA q b.hz) d6 d7 e2 e3 e9 (EHc q (by rcases RU.degrees.first with e|e;left;unfold terminalSmall.CBI at e;linarith only[e];right;unfold terminalSmall.CBJ at e;linarith only[e])) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (HX0 q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErQ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErQ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr (HYc q J75 jf75 (by simpa only [q,AAl] using jp75)))) a8 e1 c5 c6 b0 b1 b2 c4 b3 (ujK q Qp neg) (ugS q KG) b4 d3 b6 b7 b8 b9 c0 e4 c1 c9 c2 c3 c7 e5 d1 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdc (z:=q) d6 e2 d7 c8 c7 (CUN q RU.tr.2) (usA q RU.tr.2) (u2A q RU.tr.1) (Bo7 q LN) d8 (DAb q _s) (by change q.dt<=0;norm_num[q]) _g3 d0 d2 a9 e6 c5 c6 b0 b1 b2 c4 b3 (ujJ q Qp pos) (uf9 q KG) b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 c3
  .exact Rdd (z:=q) c8 c7 (Bo7 q LN) c4 (DAb q _s) (by change q.dt<=0;norm_num[q]) _g3 d2 a9 e6 c5 c6 b0 b1 b2 b3 (ujK q Qp neg) (uf9 q KG) d0 b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rde (z:=q) d3 c7 (CUP q LN) d9 b5 _g c3 e0 (AmE q KG) c5 c6 b0 b1 b2 c4 b3 (ujJ q Qp pos) b4 b6 b7 b8 b9 c0 c8 c1 d4 c9 c2 d5 d1
  .exact Rdf (z:=q) d3 c7 (CUP q LN) d9 d0 b5 _g c3 e0 (AmE q KG) c5 c6 b0 b1 b2 c4 b3 (ujK q Qp neg) b4 b6 b7 b8 b9 c0 c8 c1 d4 c9 c2 d5 d1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdg (z:=q) e6 d6 d7 b5 (uqA q b.hz) c9 (DAb q _s) (CUN q RU.tr.2) (usA q RU.tr.2) (u2A q RU.tr.1) (Bo7 q LN) a8 e1 c5 c6 b0 b1 b2 c4 b3 (ujJ q Qp pos) (ugA q KG) d0 b4 d3 b6 b7 b8 b9 d8 c0 c8 c1 c2 c3 c7 d1 d2
  .exact Rdh (z:=q) b5 c9 (DAb q _s) (IFL q _s) _g1 (Bo7 q LN) a8 e1 c5 c6 d6 b0 e2 b1 b2 c4 b3 d7 (ujK q Qp neg) (ugA q KG) d0 b4 d3 b6 b7 b8 b9 c0 c8 c1 c2 c3 c7 d1 d2 f0
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdi (z:=q) a9 _g0 c5 c6 b0 b1 b2 c4 b3 (ujJ q Qp pos) (ugL q KG) b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 c3
  .exact Rdj (z:=q) a9 _g0 c5 c6 b0 b1 b2 b3 (ujK q Qp neg) (ugL q KG) d0 b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 c3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdk (z:=q) d3 c7 (CUP q LN) d9 _g b5 c3 e0 c5 c6 b0 b1 b2 c4 b3 (ujJ q Qp pos) (ugK q KG) b4 b6 b7 b8 b9 c0 c8 c1 d4 c9 c2 d5 d1
  .exact Rdl (z:=q) d3 c7 (CUP q LN) d9 _g d0 b5 c3 e0 c5 c6 b0 b1 b2 c4 b3 (ujK q Qp neg) (ugK q KG) b4 b6 b7 b8 b9 c0 c8 c1 d4 c9 c2 d5 d1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdm (z:=q) d3 d4 c7 (CUP q LN) b5 c3 d9 e0 c5 c6 b0 b1 b2 c4 b3 (ujJ q Qp pos) (ugJ q KG) b4 b6 b7 b8 b9 c0 c8 c1 c9 c2 d5 d1
  .exact Rdn (z:=q) d3 d4 c7 (CUP q LN) d0 b5 c3 d9 e0 c5 c6 b0 b1 b2 c4 b3 (ujK q Qp neg) (ugJ q KG) b4 b6 b7 b8 b9 c0 c8 c1 c9 c2 d5 d1
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdo (z:=q) d0 (uqA q b.hz) (CUN q RU.tr.2) (usA q RU.tr.2) (DUX q LN) (DUU q RU.tr.1) (CHE q RU.tr.2) (Bo7 q LN) (DEs q LN) b5 (DAb q _s) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErQ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErQ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr (HYc q J75 jf75 (by simpa only [q,AAl] using jp75)))) a8 e1 c5 c6 d6 b0 e2 b1 b2 c4 b3 d7 e3 (ujJ q Qp pos) (ugC q KG) b4 d3 b6 b7 b8 b9 d8 c0 e4 c1 c9 c2 c3 c7 e5 d1 d2 e9
  .exact Rdp (z:=q) d6 e2 d7 d0 (uqA q b.hz) (CUN q RU.tr.2) (usA q RU.tr.2) (u2A q RU.tr.1) (DUX q LN) (CHE q RU.tr.2) (Bo7 q LN) (DEs q LN) b5 (DAb q _s) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErQ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErQ q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr (HYc q J75 jf75 (by simpa only [q,AAl] using jp75)))) a8 e1 c5 c6 b0 b1 b2 c4 b3 (ujK q Qp neg) (ugC q KG) b4 d3 b6 b7 b8 b9 c0 e4 c1 c9 c2 c3 c7 e5 d1 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdq (z:=q) c9 c3 d1 (DAb q _s) d9 e0 b0 b1 b2 c4 b3 (ujJ q Qp pos) (ugE q KG) b4 b5 b6 b7 b8 (jF q pos) b9 c0 c8 c1 c2 c7 d5
  .exact Rdr (z:=q) b0 c4 b3 c9 d1 (DAb q _s) d9 e0 b1 b2 e3 (ujK q Qp neg) (ugE q KG) d0 b4 b5 b6 b7 b8 b9 e7 c0 c8 c1 c2 c3 c7 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R1z (z:=q) (Bax q gate.BQn) d6 e2 e3 b5 (uiN q b.Ox) c8 (uqA q b.hz) c9 c3 d1 (usA q RU.tr.2) (u2A q RU.tr.1) (CHE q RU.tr.2) (Bo7 q LN) b3 b8 b9 (DAb q _s) (IFL q _s) a8 e1 c5 c6 b0 b1 b2 c4 (ujJ q Qp pos) (ugB q KG) b4 d3 b6 b7 (jF q pos) d8 c0 e4 c1 c2 c7 e5
  .exact R2A (z:=q) (Bax q gate.BQn) c5 c6 d0 b5 b8 (uqA q b.hz) c9 c3 (DAb q _s) d1 (Bo7 q LN) c8 (IFL q _s) a8 e1 b0 b1 b2 c4 b3 d7 e3 (ujK q Qp neg) (ugB q KG) b4 d3 b6 b7 b9 e7 c0 e4 c1 c2 c7 e5
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rds (z:=q) d6 e2 b3 d7 b9 (uiN q b.Ox) c8 c7 (B9C q AQd) (Ah4 q gate.AMw) _g1 (usA q RU.tr.2) (u2A q RU.tr.1) (CHE q RU.tr.2) (Bo7 q LN) b1 e1 a8 (by change q.dt<=0;norm_num[q]) (DAb q _s) (Atx q b.n3 AQd) _g0 d0 d2 a9 e6 c5 c6 b0 b2 c4 (ujJ q Qp pos) (A4F q b.n3 ARS) b4 b5 b6 b7 b8 (jF q pos) d8 c0 c1 d4 c2 c3 e8
  .exact Rdt (z:=q) (BW6 q gate.AfW) (BhQ q gate.Bce) (CRB q gate.CRF) (DZL q (by simpa only [q,AAl] using Mh)) (DDr q LN) a9 (uqA q b.hz) (DUX q LN) (Bo7 q LN) (DEs q LN) b2 e1 c8 c3 c7 a8 (by change q.dt<=0;norm_num[q]) (Atx q b.n3 AQd) _g0 d8 d2 e6 c5 c6 b0 b1 c4 b3 (ujK q Qp neg) f1 (A4F q b.n3 ARS) d0 b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 e8
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rdu (z:=q) _g2 c5 c6 b3 b9 c9 (by change q.dt<=0;norm_num[q]) (DAb q _s) d4 e0 d2 d9 b0 b1 b2 c4 (ujJ q Qp pos) (umf q Aeu) (ugj q AMA) b4 b5 b6 b7 b8 (jF q pos) d8 c0 c8 c1 c2 c3 d5
  .exact Rdv (z:=q) _g2 c5 c6 c9 (by change q.dt<=0;norm_num[q]) (DAb q _s) d0 d4 e0 d1 d2 d9 b0 b1 b2 c4 b3 e3 (ujK q Qp neg) (umf q Aeu) (ugj q AMA) b4 b5 b6 b7 b8 b9 e7 c0 c8 c1 c2 c3 d5
theorem SQ5 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 16 d ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 16 d C S74 ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 16 d C ->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g3:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Qp:=AD0.1.1
 norm_num at Qp
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=A0M q gate.AZF
 have g5:=ALT q gate.AEZ
 have d2:=ATK q gate.AAk
 have e8:=BfY q SP.Ay6
 have b7:=udf q b.NI
 have b8:=udr q b.Nh
 have g2:=ug9 q b.Tb
 have c7:=ud8 q r.r0
 have c8:=uen q r.r4
 have c5:=ueo q b.Ns
 have b0:=ueR q b.Oa
 have b1:=up9 q MG
 have b9:=uuD q mn
 have c0:=ueE q r.r6
 have g3:=uk5 q r.r7
 have f0:=uej q LN.cc
 have b2:=udW q r.dn
 have f2:=ujr q Ado
 have e7:=uf5 q r.tn
 have e0:=ugu q r.ht
 have b6:=udy q r.un
 have d0:=ujs q r.ixn
 have e2:=ufd q r.ha
 have c6:=ueb q LN.Kw
 have e3:=ufe q r.sn
 have b3:=udX q b.p9
 have c1:=udY q b.Ox
 have c9:=ud3 q b.p8
 have b4:=ueI q LN.xx
 have f6:=ug5 q rfl
 have c2:=udh q b.n0
 have e4:=ueh q b.n1
 have b5:=udt q b.n3
 have c3:=HeY q Ww
 have c4:=HZx q Ww
 have f7:=DAb q Ww
 have d7:=Myv q Ww
 have f8:=IFL q Ww
 have d9:=JoM q Ww
 have g4:=uyj q RU.tr.1
 have f9:=SEB q RU.tr.2
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R3T (z:=q) b7 (ue8 q mv.AAS.lbs) e2 e3 (Ah4 q gate.AMw) (DZL q Mh) _g3 c7 c8 b0 b1 b9 c0 (ujJ q Qp pos) (AlP q mv.tn KG) b2 e0 b6 c6 b3 c1 c9 b4 c2 e4 b5 c3 c4
  .exact R3U (z:=q) b7 (ue8 q mv.AAS.lbs) b9 (Ah4 q gate.AMw) (DZL q Mh) _g3 c7 c8 b0 b1 c0 (ujK q Qp neg) (AlP q mv.tn KG) f0 b2 e0 b6 e2 c6 e3 b3 c1 b4 c2 e4 b5 c3 c4
 .by_contra! KG
  rcases WX with pos|neg
  .exact R3V (z:=q) a8 d2 b7 b8 b0 b1 b9 (ujJ q Qp pos) (ugb q KG) b2 e7 b6 c6 b3 (jF q pos) b4 e4 b5 c3 c4
  .exact R3W (z:=q) a8 d2 b7 b8 c5 b0 b1 c0 (ujK q Qp neg) (ugb q KG) f0 b2 f2 b6 d0 c6 b3 c1 b4 f6 e4 b5 c3 c4
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R3X (z:=q) b6 (uqA q mv.core.uii.hz) (by change -348500+(x 1+(3*x 4+3*x 5))≤0;linarith only[SP.range]) (by change -20272+(x 4+x 5)≤0;linarith only[SP.low]) e8 b7 b8 c5 b0 b1 b9 (ujJ q Qp pos) b2 f2 e7 c6 b3 c9 b4 f6 c2 b5 f7 d7 f8 d9 (u18 q ⟨ht,KG⟩)
  .exact R3Y (z:=q) (uiy q mv.core.uii.r0) f2 f6 (uqA q mv.core.uii.hz) (by change -348500+(x 1+(3*x 4+3*x 5))≤0;linarith only[SP.range]) (by change -20272+(x 4+x 5)≤0;linarith only[SP.low]) e8 b7 b8 g2 c5 b0 b1 b9 c0 g3 (ujK q Qp neg) b2 e7 b6 d0 c6 b3 c1 b4 c2 b5 f7 d7 f8 d9 g4 f9 (u18 q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g0:=Ah4 q gate.AMw
   have _g1:=BrY q gate.Asj
   have _g2:=Avh q gate.APS
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have a8:=A0M q gate.AZF
   have e5:=Ac7 q gate.AMo
   have e6:=AYa q failB
   have d2:=ATK q gate.AAk
   have b7:=udf q b.NI
   have e9:=ue8 q r.r3
   have b8:=udr q b.Nh
   have c7:=ud8 q r.r0
   have c8:=uen q r.r4
   have c5:=ueo q b.Ns
   have b0:=ueR q b.Oa
   have b1:=up9 q MG
   have b9:=uuD q mn
   have c0:=ueE q r.r6
   have d3:=unh q r.bn
   have d4:=uft q AIg
   have b2:=udW q r.dn
   have f1:=uid q gm
   have b6:=udy q r.un
   have e1:=uiE q gn
   have d0:=ujs q r.ixn
   have f4:=ug3 q jn
   have c6:=ueb q LN.Kw
   have d5:=uge q lm
   have b3:=udX q b.p9
   have c1:=udY q b.Ox
   have c9:=ud3 q b.p8
   have b4:=ueI q LN.xx
   have c2:=udh q b.n0
   have b5:=udt q b.n3
   have c3:=HeY q Ww
   have c4:=HZx q Ww
   have d6:=LWt q Ww
   have d7:=Myv q Ww
   have d8:=Mzq q Ww
   have d1:=uyi q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R3Z (z:=q) (Agu q failB) (FDk q Mh) (Epf q Mh) _g0 _g1 (Bo7 q LN) (DEs q LN) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) _g2 (BLA q bad5) (ErY q Mh) (Fof q Mh) (uf5 q r.tn) (D1h q Mh) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (CWa q bad9) d0 (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (HX0 q LN) (CMY q bad2) (HYI q Mh) (CRq q lY) a8 e5 e6 d2 b7 e9 b8 c7 c8 c5 b0 b1 b9 c0 (ujJ q Qp pos) d3 d4 b2 f1 b6 f4 c6 d5 b3 c1 c9 b4 c2 b5 c3 c4 d6 d7 d8 d1
   .exact R3a (z:=q) (Agu q failB) (FDk q Mh) (Epf q Mh) _g0 _g1 (Bo7 q LN) (DEs q LN) (uiy q b.r0) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) _g2 (BLA q bad5) (ErY q Mh) (Fof q Mh) (uf5 q r.tn) (D1h q Mh) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (CWa q bad9) e9 (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (HX0 q LN) (CMY q bad2) (HYI q Mh) (CRq q lY) a8 e5 e6 d2 b7 b8 c7 c8 c5 b0 b1 b9 c0 (ujK q Qp neg) d3 d4 b2 f1 b6 e1 d0 f4 c6 d5 b3 c1 c9 b4 c2 b5 c3 c4 d6 d7 d8 d1
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have a8:=A0M q gate.AZF
   have e5:=Ac7 q gate.AMo
   have e6:=AYa q failB
   have d2:=ATK q gate.AAk
   have e8:=BfY q SP.Ay6
   have b7:=udf q b.NI
   have g1:=G1b q r.hb
   have b8:=udr q b.Nh
   have c7:=ud8 q r.r0
   have c8:=uen q r.r4
   have c5:=ueo q b.Ns
   have b0:=ueR q b.Oa
   have b1:=up9 q MG
   have b9:=uuD q mn
   have c0:=ueE q r.r6
   have d3:=unh q r.bn
   have d4:=uft q AIg
   have b2:=udW q r.dn
   have f3:=ulq q jt
   have e0:=ugu q r.ht
   have b6:=udy q r.un
   have e1:=uiE q gn
   have d0:=ujs q r.ixn
   have e2:=ufd q r.ha
   have f5:=umJ q ln
   have d5:=uge q lm
   have e3:=ufe q r.sn
   have b3:=udX q b.p9
   have c1:=udY q b.Ox
   have c9:=ud3 q b.p8
   have b4:=ueI q LN.xx
   have c2:=udh q b.n0
   have b5:=udt q b.n3
   have c3:=HeY q Ww
   have c4:=HZx q Ww
   have d6:=LWt q Ww
   have d8:=Mzq q Ww
   have d9:=JoM q Ww
   have d1:=uyi q LN
   have g0:=MyT q LN
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4l (z:=q) (ue8 q r.r3) (ErY q Mh) (ueb q LN.Kw) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) e5 e6 d2 e8 b7 b8 c7 c8 c5 b0 b1 b9 c0 (ujJ q Qp pos) (ugM q KG) d3 d4 b2 f3 b6 e1 e2 f5 d5 e3 b3 (jF q pos) c1 c9 b4 c2 b5 c3 c4 d6 d8 d9 d1
   .exact R4m (z:=q) (EVy q gate.EGf) (FDk q Mh) (uej q LN.cc) (D1h q Mh) (ue8 q r.r3) (ErY q Mh) d1 (ueb q LN.Kw) c9 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e5 e6 d2 b7 g1 b8 c7 c8 c5 b0 b1 b9 c0 (ujK q Qp neg) (ugM q KG) d3 d4 b2 f3 e0 b6 e1 d0 e2 f5 d5 e3 b3 c1 b4 c2 b5 c3 c4 d6 d8 d9 g0
theorem S0I {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 2048 d ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 2048 d C S74 ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 2048 d C ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Ww
 have _s0:=by simpa only [q,AAl] using Mh
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have e3:=Ac7 q gate.AMo
 have e4:=ALT q gate.AEZ
 have d1:=A5e q gate.ATI
 have e2:=BCf q gate.AP7
 have d6:=ATK q gate.AAk
 have d5:=A4G q gate.AM3
 have c1:=B9J q AyG
 have b9:=udf q b.NI
 have c0:=udr q b.Nh
 have b0:=ueo q b.Ns
 have c2:=ueR q b.Oa
 have c5:=uiy q b.r0
 have e0:=uiz q b.r3
 have b1:=um5 q MG
 have b2:=unN q mn
 have d7:=H9q q AFm
 have b3:=udW q (le_refl 0)
 have d3:=uf5 q (le_refl 0)
 have d2:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have b5:=udX q b.p9
 have c6:=udY q b.Ox
 have c4:=ud3 q b.p8
 have e1:=uhS q b.PE
 have c3:=ueI q LN.xx
 have b8:=ueC q b.OY
 have d8:=ug5 q rfl
 have b6:=udh q b.n0
 have c7:=ueh q b.n1
 have c8:=udt q b.n3
 have d0:=FHm q _s0
 have d9:=M7p q _s rfl
 have c9:=JnZ q _s0
 have d4:=E1u q _s0
 have b7:=uwy q _s0
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdw (z:=q) b6 (FHP q _s) a8 d6 c1 b9 c0 b0 b1 b2 (ugS q KG) d7 (ujR q Qp pos) b3 d3 b4 b5 (jF q pos) c4 c3 b8 d8 c8 d9 b7
  .exact Rdx (z:=q) c4 b6 (FHP q _s) a8 d6 c1 b9 c0 b0 c2 c5 b1 b2 (ugS q KG) d7 (ujS q Qp neg) b3 d3 b4 b5 c6 c3 b8 d8 c8 d9 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmR (z:=q) d5 c1 b9 c0 b0 b1 b2 (uf9 q KG) (ujR q Qp pos) b3 b4 b5 (jF q pos) c4 b8 b6 c7 d0 b7
  .exact JmS (z:=q) d5 c1 b9 c0 b0 c2 c5 b1 b2 (uf9 q KG) (ujS q Qp neg) b3 b4 b5 c6 b8 b6 c7 d0 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmT (z:=q) d1 c1 (AmE q KG) b9 c0 b0 b1 b2 (ujR q Qp pos) b3 d2 b4 b5 (jF q pos) c4 c3 b8 b6 c8 c9 b7
  .exact JmU (z:=q) d1 c1 (AmE q KG) b9 c0 b0 c2 c5 b1 b2 (ujS q Qp neg) b3 d2 b4 b5 c6 c3 b8 b6 c8 c9 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmV (z:=q) d5 c1 b9 c0 b0 b1 b2 (ugA q KG) (ujR q Qp pos) b3 d3 b4 b5 (jF q pos) c4 b8 b6 d0 b7
  .exact JmW (z:=q) e2 d5 c1 b9 c0 b0 c2 c5 b1 b2 (ugA q KG) (ujS q Qp neg) b3 d3 b4 b5 c6 b8 b6 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmX (z:=q) _g d1 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (ugL q KG) b3 b4 b5 (jF q pos) c4 b8 b6 c7 d0 b7
  .exact JmY (z:=q) _g d1 c1 b9 c0 b0 c2 c5 b1 b2 (ujS q Qp neg) (ugL q KG) b3 b4 b5 c6 b8 b6 c7 d0 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmZ (z:=q) d1 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (ugK q KG) b3 d2 b4 b5 (jF q pos) c4 c3 b8 b6 c8 c9 b7
  .exact Jma (z:=q) d1 c1 b9 c0 b0 c2 c5 b1 b2 (ujS q Qp neg) (ugK q KG) b3 d2 b4 b5 c6 c3 b8 b6 c8 c9 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jmb (z:=q) d1 c1 b9 c0 b0 b1 b2 (ugJ q KG) (ujR q Qp pos) b3 d2 b4 b5 (jF q pos) c4 c3 b8 b6 c8 c9 b7
  .exact Jmc (z:=q) d1 c1 b9 c0 b0 c2 c5 b1 b2 (ugJ q KG) (ujS q Qp neg) b3 d2 b4 b5 c6 c3 b8 b6 c8 c9 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rdy (z:=q) d6 d5 d3 (FHP q _s) a9 e3 c1 b9 c0 b0 b1 b2 d7 (ujR q Qp pos) (ugC q KG) b3 d2 b4 b5 (jF q pos) c4 c3 b8 d8 b6 d9 b7
  .exact Rdz (z:=q) d6 d5 d3 (FHP q _s) a9 e3 c1 b9 c0 b0 c2 b1 b2 d7 (ujS q Qp neg) (ugC q KG) b3 d2 b4 b5 c4 c3 b8 d8 b6 d9 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact Mw5 (z:=q) d1 c1 b0 c2 c5 b1 b2 (ujR q Qp pos) (ugE q KG) b3 b4 b5 (jF q pos) c6 c3 b8 b6 c7 c9 d4 b7
  .exact Mw6 (z:=q) d1 c1 b0 c2 c5 e0 b1 b2 (ujS q Qp neg) (ugE q KG) b3 b4 b5 c6 e1 c3 b8 b6 c7 c9 d4 b7
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmC (z:=q) d6 c1 b9 c0 b0 c2 c5 b1 b2 (ujR q Qp pos) (ugB q KG) b3 b4 b5 c6 b6 c8 d0 d4 b7
  .exact JmD (z:=q) d6 c1 b0 c2 c5 e0 b1 b2 (ujS q Qp neg) (ugB q KG) b3 b4 b5 c6 e1 b6 c8 d0 d4 b7
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Jly (z:=q) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e2 (FoL q _s1) d5 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (Atx q b.n3 AQd) b3 b4 b5 (jF q pos) c4 b8 b6 c7 d0 b7
  .exact Jlz (z:=q) d2 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e2 (FoL q _s1) d5 c1 b9 c0 b0 c2 b1 b2 (ujS q Qp neg) (Atx q b.n3 AQd) b3 b4 b5 c4 b8 b6 c7 d0 b7
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Jl0 (z:=q) d1 c1 b0 c2 b1 b2 (ujR q Qp pos) (ugj q AMA) b3 b4 b5 (jF q pos) c4 c3 b8 b6 c7 c9 d4 b7
  .exact Jl1 (z:=q) d1 c1 b0 c2 c5 e0 b1 b2 (ujS q Qp neg) (ugj q AMA) b3 b4 b5 c6 e1 c3 b8 b6 c7 c9 d4 b7
theorem SQ6 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 2048 d ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 2048 d C S74 ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 2048 d C ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have e1:=Ac7 q gate.AMo
 have e4:=ATK q gate.AAk
 have c1:=B9J q AyG
 have b4:=udf q b.NI
 have d1:=ue8 q r.r3
 have b5:=udr q b.Nh
 have c7:=ud8 q r.r0
 have d2:=uen q r.r4
 have d0:=ueo q b.Ns
 have d3:=ueR q b.Oa
 have c8:=ueE q r.r6
 have b0:=um5 q MG
 have b1:=unN q mn
 have c2:=H9q q AFm
 have b6:=udW q r.dn
 have d8:=uf5 q r.tn
 have d5:=ugu q r.ht
 have b9:=udy q r.un
 have f2:=ujs q r.ixn
 have e6:=ufd q r.ha
 have e8:=ufe q r.sn
 have b2:=udX q b.p9
 have c9:=udY q b.Ox
 have f3:=uiN q b.Ox
 have c3:=ud3 q b.p8
 have c4:=ueI q LN.xx
 have b3:=ueC q b.OY
 have b7:=udh q b.n0
 have c0:=ueh q b.n1
 have b8:=udt q b.n3
 have e9:=FHm q Mh
 have d7:=M0n q Ww
 have e0:=E1u q Mh
 have c5:=uwy q Mh
 have c6:=E15 q Mh
 have e3:=JtM q Mh
 have f4:=uml q RU.tr.1
 have f1:=usA q RU.tr.2
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmE (z:=q) e1 e4 c1 b4 d1 d2 b0 b1 (ujR q Qp pos) (AlP q mv.tn KG) d5 b9 e6 e8 b2 (jF q pos) b3 b7 c0 b8 e0
  .exact JmF (z:=q) e1 e4 c1 b4 d1 c7 d2 c8 b0 b1 (ujS q Qp neg) (AlP q mv.tn KG) d5 b9 e6 e8 b2 c9 b3 b7 c0 b8 e0
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmG (z:=q) e4 c1 b4 b5 d0 b0 b1 (ugb q KG) (ujR q Qp pos) b6 d8 b9 b2 (jF q pos) c3 b3 c0 b8 e0
  .exact MxF (z:=q) e4 c1 b4 b5 d0 d3 c8 b0 b1 (ugb q KG) (ujS q Qp neg) b6 d8 b9 f2 b2 c9 b3 c0 b8 e0
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R4n (z:=q) c1 b5 d0 d3 b0 b1 c2 (ujR q Qp pos) b6 d8 b9 b2 (jF q pos) f3 c3 c4 b3 b7 c0 e9 d7 c5 c6 e3 f4 f1 (uhm q ⟨ht,KG⟩)
  .exact R4o (z:=q) c1 b4 b5 d0 d3 b0 b1 c2 (ujS q Qp neg) b6 d8 b9 b2 c3 c4 b3 b7 c0 e9 d7 c5 c6 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AyG:=LN.AyG (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have e2:=AYa q failB
   have c1:=B9J q AyG
   have b4:=udf q b.NI
   have d1:=ue8 q r.r3
   have b5:=udr q b.Nh
   have c7:=ud8 q r.r0
   have d2:=uen q r.r4
   have c8:=ueE q r.r6
   have b0:=um5 q MG
   have b1:=unN q mn
   have c2:=H9q q AFm
   have d4:=uft q AIg
   have b6:=udW q r.dn
   have e5:=uiY q bound
   have d9:=uiE q gn
   have e7:=ug3 q jn
   have d6:=uge q lm
   have b2:=udX q b.p9
   have c9:=udY q b.Ox
   have c3:=ud3 q b.p8
   have c4:=ueI q LN.xx
   have b3:=ueC q b.OY
   have b7:=udh q b.n0
   have c0:=ueh q b.n1
   have b8:=udt q b.n3
   have d7:=M0n q Ww
   have c5:=uwy q Mh
   have c6:=E15 q Mh
   have e3:=JtM q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4p (z:=q) (Ayw q failB) (Agu q failB) (FHP q Ww) (A6b q AYq) (IFN q Mh) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (uf5 q r.tn) (D1b q LN) b5 (ug9 q b.Tb) (uiN q b.Ox) b7 c0 (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (ArN q bad6) (ueR q b.Oa) c8 (ufd q r.ha) (ufe q r.sn) c9 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uml q RU.tr.1) (At0 q bad3) (Aru q bad7) e2 c1 b4 d1 c7 d2 b0 b1 c2 (ujR q Qp pos) d4 b6 e5 d9 e7 d6 b2 c3 c4 b3 b8 d7 c5 c6 e3
   .exact R4q (z:=q) (uf5 q mv.tn) (Ayw q failB) (Agu q failB) (FHP q Ww) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (ufd q r.ha) (ufe q r.sn) b8 (A6b q AYq) (IFN q Mh) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (D1b q LN) (ArN q bad6) (Aru q bad7) e2 c1 b4 d1 b5 c7 d2 c8 b0 b1 c2 (ujS q Qp neg) d4 b6 e5 e7 d6 b2 c9 c4 b3 b7 c0 d7 c5 c6
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AyG:=LN.AyG (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have e1:=Ac7 q gate.AMo
   have e2:=AYa q failB
   have c1:=B9J q AyG
   have b4:=udf q b.NI
   have b5:=udr q b.Nh
   have c7:=ud8 q r.r0
   have d0:=ueo q b.Ns
   have d3:=ueR q b.Oa
   have c8:=ueE q r.r6
   have b0:=um5 q MG
   have b1:=unN q mn
   have c2:=H9q q AFm
   have d4:=uft q AIg
   have b6:=udW q r.dn
   have d5:=ugu q r.ht
   have b9:=udy q r.un
   have d9:=uiE q gn
   have d6:=uge q lm
   have b2:=udX q b.p9
   have c9:=udY q b.Ox
   have c3:=ud3 q b.p8
   have c4:=ueI q LN.xx
   have b3:=ueC q b.OY
   have b7:=udh q b.n0
   have b8:=udt q b.n3
   have f0:=SG2 q Ww
   have c5:=uwy q Mh
   have c6:=E15 q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4r (z:=q) (uf5 q r.tn) (FHP q Ww) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (JtM q Mh) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [SP.low]) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change (q.MI+(q.Lr+(-1)*q.x8))<=0;dsimp only [q];ring_nf<;>norm_num) (M7p q Ww rfl) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) e1 e2 c1 b4 b5 c7 d0 b0 b1 c2 (ujR q Qp pos) (ugM q KG) d4 b6 d5 b9 d9 d6 b2 (jF q pos) c3 c4 b3 b7 b8 f0 c5 c6
   .exact R4s (z:=q) (ue8 q r.r3) (uen q r.r4) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) e1 e2 c1 b4 b5 c7 d3 c8 b0 b1 c2 (ujS q Qp neg) (ugM q KG) d4 b6 d5 b9 d9 d6 b2 c9 c3 c4 b3 b7 b8 f0 c5 c6
theorem S0J {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 2048 d ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 2048 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .WV 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 2048 d C S74 ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 2048 d C ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using AVX
 have _g:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have e2:=Ac7 q gate.AMo
 have e3:=ALT q gate.AEZ
 have d1:=A5e q gate.ATI
 have e1:=BCf q gate.AP7
 have d6:=ATK q gate.AAk
 have d4:=A4G q gate.AM3
 have c1:=B9J q AyG
 have b9:=udf q b.NI
 have c0:=udr q b.Nh
 have b0:=ueo q b.Ns
 have c2:=ueR q b.Oa
 have c3:=uiy q b.r0
 have d9:=uiz q b.r3
 have b1:=um5 q MG
 have b2:=unN q mn
 have b3:=udW q (le_refl 0)
 have d5:=uf5 q (le_refl 0)
 have d2:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have b5:=udX q b.p9
 have c4:=udY q b.Ox
 have c5:=ud3 q b.p8
 have e0:=uhS q b.PE
 have c7:=ueI q LN.xx
 have b7:=ueC q b.OY
 have d7:=ug5 q rfl
 have b8:=udh q b.n0
 have c8:=ueh q b.n1
 have c6:=udt q b.n3
 have d0:=FHm q _s
 have d8:=Jtg q (by simpa only [q,AAl] using Ww) rfl
 have c9:=JnZ q _s
 have d3:=E1u q _s
 have b6:=uwy q _s
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RtP (z:=q) (by have h76:=AD0.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.KN+((-4)*q.KV+14*q.KL))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.KW+(8*q.Kp+(3*q.KN+(8*q.Ku+((-12)*q.KV+14*q.KL)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(GXT q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,AAl] using jp75)),⟨(GXU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,AAl] using jp75)),(GXV q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,AAl] using jp75))⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(GXW q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,AAl] using jp75)),⟨(GXX q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,AAl] using jp75)),(GXY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,AAl] using jp75))⟩⟩)) | z=>exact (Or.inr (Or.inr ⟨(GXZ q J75 jf75 (by simpa only [q,AAl] using jp75)),⟨(GXa q J75 jf75 (by simpa only [q,AAl] using jp75)),(GXb q J75 jf75 (by simpa only [q,AAl] using jp75))⟩⟩))) a8 d6 c1 b9 c0 b0 b1 b2 (ugS q KG) (ujR q Qp pos) b3 d5 b4 b5 (jF q pos) c5 b7 d7 c6 d8 b6
  .exact RtQ (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) b8 (Bax q gate.BQn) (OWZ q rfl rfl (by simpa only [q,AAl] using Ww)) (D1b q LN) a8 d6 c1 b9 c0 b0 c2 c3 b1 b2 (ugS q KG) (ujS q Qp neg) b3 d5 b4 b5 c4 b7 d7 c6 d8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmR (z:=q) d4 c1 b9 c0 b0 b1 b2 (uf9 q KG) (ujR q Qp pos) b3 b4 b5 (jF q pos) c5 b7 b8 c8 d0 b6
  .exact JmS (z:=q) d4 c1 b9 c0 b0 c2 c3 b1 b2 (uf9 q KG) (ujS q Qp neg) b3 b4 b5 c4 b7 b8 c8 d0 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmT (z:=q) d1 c1 (AmE q KG) b9 c0 b0 b1 b2 (ujR q Qp pos) b3 d2 b4 b5 (jF q pos) c5 c7 b7 b8 c6 c9 b6
  .exact JmU (z:=q) d1 c1 (AmE q KG) b9 c0 b0 c2 c3 b1 b2 (ujS q Qp neg) b3 d2 b4 b5 c4 c7 b7 b8 c6 c9 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmV (z:=q) d4 c1 b9 c0 b0 b1 b2 (ugA q KG) (ujR q Qp pos) b3 d5 b4 b5 (jF q pos) c5 b7 b8 d0 b6
  .exact JmW (z:=q) e1 d4 c1 b9 c0 b0 c2 c3 b1 b2 (ugA q KG) (ujS q Qp neg) b3 d5 b4 b5 c4 b7 b8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmX (z:=q) _g d1 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (ugL q KG) b3 b4 b5 (jF q pos) c5 b7 b8 c8 d0 b6
  .exact JmY (z:=q) _g d1 c1 b9 c0 b0 c2 c3 b1 b2 (ujS q Qp neg) (ugL q KG) b3 b4 b5 c4 b7 b8 c8 d0 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmZ (z:=q) d1 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (ugK q KG) b3 d2 b4 b5 (jF q pos) c5 c7 b7 b8 c6 c9 b6
  .exact Jma (z:=q) d1 c1 b9 c0 b0 c2 c3 b1 b2 (ujS q Qp neg) (ugK q KG) b3 d2 b4 b5 c4 c7 b7 b8 c6 c9 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jmb (z:=q) d1 c1 b9 c0 b0 b1 b2 (ugJ q KG) (ujR q Qp pos) b3 d2 b4 b5 (jF q pos) c5 c7 b7 b8 c6 c9 b6
  .exact Jmc (z:=q) d1 c1 b9 c0 b0 c2 c3 b1 b2 (ugJ q KG) (ujS q Qp neg) b3 d2 b4 b5 c4 c7 b7 b8 c6 c9 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RtR (z:=q) (uqA q b.hz) (BJo q gate.A5f) (Bax q gate.BQn) (ug9 q b.Tb) c2 c1 a8 (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (BO5 q RU.tr.1) a9 e2 d6 b9 c0 b0 b1 b2 (ujR q Qp pos) (ugC q KG) b3 d2 b4 b5 (jF q pos) c5 b7 d7 b8 d8 b6
  .exact RtS (z:=q) d4 d5 c1 c5 a8 c6 (by have h76:=AD0.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.KN+((-4)*q.KV+14*q.KL))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.KW+(8*q.Kp+(3*q.KN+(8*q.Ku+((-12)*q.KV+14*q.KL)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(GXT q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,AAl] using jp75)),⟨(GXU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,AAl] using jp75)),(GXV q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,AAl] using jp75))⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(GXW q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,AAl] using jp75)),⟨(GXX q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,AAl] using jp75)),(GXY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,AAl] using jp75))⟩⟩)) | z=>exact (Or.inr (Or.inr ⟨(GXZ q J75 jf75 (by simpa only [q,AAl] using jp75)),⟨(GXa q J75 jf75 (by simpa only [q,AAl] using jp75)),(GXb q J75 jf75 (by simpa only [q,AAl] using jp75))⟩⟩))) a9 e2 d6 b9 c0 b0 c2 c3 b1 b2 (ujS q Qp neg) (ugC q KG) b3 d2 b4 b5 c4 b7 d7 b8 d8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Mw5 (z:=q) d1 c1 b0 c2 c3 b1 b2 (ujR q Qp pos) (ugE q KG) b3 b4 b5 (jF q pos) c4 c7 b7 b8 c8 c9 d3 b6
  .exact Mw6 (z:=q) d1 c1 b0 c2 c3 d9 b1 b2 (ujS q Qp neg) (ugE q KG) b3 b4 b5 c4 e0 c7 b7 b8 c8 c9 d3 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmC (z:=q) d6 c1 b9 c0 b0 c2 c3 b1 b2 (ujR q Qp pos) (ugB q KG) b3 b4 b5 c4 b8 c6 d0 d3 b6
  .exact JmD (z:=q) d6 c1 b0 c2 c3 d9 b1 b2 (ujS q Qp neg) (ugB q KG) b3 b4 b5 c4 e0 b8 c6 d0 d3 b6
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Jly (z:=q) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e1 (FoL q _s0) d4 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (Atx q b.n3 AQd) b3 b4 b5 (jF q pos) c5 b7 b8 c8 d0 b6
  .exact Jlz (z:=q) d2 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e1 (FoL q _s0) d4 c1 b9 c0 b0 c2 b1 b2 (ujS q Qp neg) (Atx q b.n3 AQd) b3 b4 b5 c5 b7 b8 c8 d0 b6
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Jl0 (z:=q) d1 c1 b0 c2 b1 b2 (ujR q Qp pos) (ugj q AMA) b3 b4 b5 (jF q pos) c5 c7 b7 b8 c8 c9 d3 b6
  .exact Jl1 (z:=q) d1 c1 b0 c2 c3 d9 b1 b2 (ujS q Qp neg) (ugj q AMA) b3 b4 b5 c4 e0 c7 b7 b8 c8 c9 d3 b6
theorem SQ7 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 2048 d ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 2048 .WV ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .WV db (2*dt+du) (back+Ov) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .WV 2048 d C S74 ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .WV 2048 d C ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have e0:=Ac7 q gate.AMo
 have e2:=ATK q gate.AAk
 have c0:=B9J q AyG
 have f4:=urv q r.r2
 have b5:=udf q b.NI
 have c8:=ue8 q r.r3
 have b6:=udr q b.Nh
 have f5:=ug9 q b.Tb
 have c6:=ud8 q r.r0
 have c9:=uen q r.r4
 have d0:=ueo q b.Ns
 have d1:=ueR q b.Oa
 have c1:=ueE q r.r6
 have b0:=um5 q MG
 have b1:=unN q mn
 have b7:=udW q r.dn
 have e5:=ujr q Ado
 have d7:=uf5 q r.tn
 have d3:=ugu q r.ht
 have b9:=udy q r.un
 have e7:=ujs q r.ixn
 have e8:=ufd q r.ha
 have f0:=ufe q r.sn
 have b2:=udX q b.p9
 have c2:=udY q b.Ox
 have f7:=uiN q b.Ox
 have c3:=ud3 q b.p8
 have f8:=ujf q b.PE
 have d5:=ueI q LN.xx
 have b3:=ueC q b.OY
 have f1:=ug5 q rfl
 have b8:=udh q b.n0
 have c4:=ueh q b.n1
 have b4:=udt q b.n3
 have d8:=Mzt q Ww
 have d6:=M0D q Ww
 have c7:=E1u q Mh
 have c5:=uwy q Mh
 have f9:=uml q RU.tr.1
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmE (z:=q) e0 e2 c0 b5 c8 c9 b0 b1 (ujR q Qp pos) (AlP q mv.tn KG) d3 b9 e8 f0 b2 (jF q pos) b3 b8 c4 b4 c7
  .exact JmF (z:=q) e0 e2 c0 b5 c8 c6 c9 c1 b0 b1 (ujS q Qp neg) (AlP q mv.tn KG) d3 b9 e8 f0 b2 c2 b3 b8 c4 b4 c7
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmG (z:=q) e2 c0 b5 b6 d0 b0 b1 (ugb q KG) (ujR q Qp pos) b7 d7 b9 b2 (jF q pos) c3 b3 c4 b4 c7
  .exact MxF (z:=q) e2 c0 b5 b6 d0 d1 c1 b0 b1 (ugb q KG) (ujS q Qp neg) b7 d7 b9 e7 b2 c2 b3 c4 b4 c7
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R4t (z:=q) (HYR q Ww) b8 b4 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (FHm q Mh) c0 f4 b6 f5 d1 b0 b1 (Ji4 q AFm pos) (ujR q Qp pos) b7 e5 d7 b9 b2 (jF q pos) f7 c3 f8 d5 b3 f1 c4 d8 d6 c7 c5 f9 (uhm q ⟨ht,KG⟩)
  .exact R4u (z:=q) (uiz q b.r3) (by change (q.LU+((-1)*q.KN+(-2)*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.Ov+(-50)*q.dt)<=0;dsimp only [q];linarith only [ASk]) (FHm q Mh) (IFN q Mh) (BMG q RU.tr.2) (D1b q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(GXT q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(GXU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(GXV q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(GXW q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(GXX q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(GXY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact (Or.inr (Or.inr ⟨(GXZ q J75 jf75 jp75),⟨(GXa q J75 jf75 jp75),(GXb q J75 jf75 jp75)⟩⟩))) (uiy q b.r0) (HYR q Ww) b8 b4 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) c0 b5 b6 d0 d1 c1 b0 b1 (Ji5 q AFm neg) (ujS q Qp neg) b7 e5 d7 b9 e7 b2 c2 d5 b3 f1 c4 d8 d6 c7 c5 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AyG:=LN.AyG (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have e1:=AYa q failB
   have c0:=B9J q AyG
   have b5:=udf q b.NI
   have c8:=ue8 q r.r3
   have b6:=udr q b.Nh
   have c6:=ud8 q r.r0
   have c9:=uen q r.r4
   have c1:=ueE q r.r6
   have b0:=um5 q MG
   have b1:=unN q mn
   have f6:=ury q ri
   have d2:=uft q AIg
   have b7:=udW q r.dn
   have e3:=uiY q bound
   have e4:=uid q gm
   have e9:=ug3 q jn
   have d4:=uge q lm
   have b2:=udX q b.p9
   have c2:=udY q b.Ox
   have c3:=ud3 q b.p8
   have d5:=ueI q LN.xx
   have b3:=ueC q b.OY
   have b8:=udh q b.n0
   have c4:=ueh q b.n1
   have b4:=udt q b.n3
   have d8:=Mzt q Ww
   have d9:=M0B q Ww
   have d6:=M0D q Ww
   have f3:=IFN q Mh
   have c5:=uwy q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4v (z:=q) c4 (FHm q Mh) (E1u q Mh) (Ayw q failB) (LGs q Ww) (E15 q Mh) (Agu q failB) f3 (D1b q LN) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(GXT q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(GXU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(GXV q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(GXW q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(GXX q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(GXY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact (Or.inr (Or.inr ⟨(GXZ q J75 jf75 jp75),⟨(GXa q J75 jf75 jp75),(GXb q J75 jf75 jp75)⟩⟩))) b6 (ug9 q b.Tb) (uiN q b.Ox) (ujf q b.PE) d6 (HYR q Ww) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (A6b q AYq) (ueR q b.Oa) c1 (uiy q b.r0) c2 (uml q RU.tr.1) (ArN q bad6) (Aru q bad7) e1 c0 b5 c8 c6 c9 b0 b1 (Ji4 q AFm pos) (ujR q Qp pos) f6 d2 b7 e3 e4 e9 d4 b2 c3 d5 b3 b8 b4 d8 c5
   .exact R4w (z:=q) (Aru q bad7) (Ayw q failB) (LGs q Ww) (Agu q failB) c3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact (Or.inl ⟨(GXT q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(GXU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(GXV q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact (Or.inr (Or.inl ⟨(GXW q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(GXX q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(GXY q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact (Or.inr (Or.inr ⟨(GXZ q J75 jf75 jp75),⟨(GXa q J75 jf75 jp75),(GXb q J75 jf75 jp75)⟩⟩))) (HYR q Ww) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (ArN q bad6) c0 (uf5 q r.tn) b4 (E15 q Mh) (D1a q LN) (A6b q AYq) e1 b5 c8 b6 c6 c9 c1 b0 b1 (Ji5 q AFm neg) (ujS q Qp neg) d2 b7 e3 e4 e9 d4 b2 c2 d5 b3 b8 c4 d9 d6 f3 c5
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AyG:=LN.AyG (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have e0:=Ac7 q gate.AMo
   have e1:=AYa q failB
   have c0:=B9J q AyG
   have b5:=udf q b.NI
   have b6:=udr q b.Nh
   have c6:=ud8 q r.r0
   have d0:=ueo q b.Ns
   have d1:=ueR q b.Oa
   have c1:=ueE q r.r6
   have b0:=um5 q MG
   have b1:=unN q mn
   have d2:=uft q AIg
   have b7:=udW q r.dn
   have d3:=ugu q r.ht
   have b9:=udy q r.un
   have e6:=uiE q gn
   have d4:=uge q lm
   have b2:=udX q b.p9
   have c2:=udY q b.Ox
   have c3:=ud3 q b.p8
   have b3:=ueC q b.OY
   have b8:=udh q b.n0
   have b4:=udt q b.n3
   have f2:=SG0 q Ww
   have d9:=M0B q Ww
   have c5:=uwy q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R4x (z:=q) (ue8 q r.r3) (uen q r.r4) (ueI q LN.xx) (ug5 q rfl) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (E15 q Mh) (Jtg q Ww rfl) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) e0 e1 c0 b5 b6 c6 d0 b0 b1 (Ji4 q AFm pos) (ujR q Qp pos) (ugM q KG) d2 b7 d3 b9 e6 d4 b2 (jF q pos) c3 b3 b8 b4 f2 d9 c5
   .exact R4y (z:=q) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (ueI q LN.xx) (ug5 q rfl) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (E15 q Mh) (Jtg q Ww rfl) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) e0 e1 c0 b5 b6 c6 d1 c1 b0 b1 (Ji5 q AFm neg) (ujS q Qp neg) (ugM q KG) d2 b7 d3 b9 e6 d4 b2 c2 c3 b3 b8 b4 f2 d9 c5
theorem S0K {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 2048 d ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 2048 d C S74 ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 2048 d C ->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using AVX
 have _g:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have e1:=ALT q gate.AEZ
 have d1:=A5e q gate.ATI
 have e0:=BCf q gate.AP7
 have d6:=ATK q gate.AAk
 have d7:=A4G q gate.AM3
 have c1:=B9J q AyG
 have b9:=udf q b.NI
 have c0:=udr q b.Nh
 have b0:=ueo q b.Ns
 have c2:=ueR q b.Oa
 have c4:=uiy q b.r0
 have d8:=uiz q b.r3
 have b1:=um5 q MG
 have b2:=unN q mn
 have b3:=udW q (le_refl 0)
 have d3:=uf5 q (le_refl 0)
 have d2:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have b5:=udX q b.p9
 have c5:=udY q b.Ox
 have c6:=ud3 q b.p8
 have d9:=uhS q b.PE
 have c3:=ueI q LN.xx
 have b8:=ueC q b.OY
 have b7:=udh q b.n0
 have c7:=ueh q b.n1
 have c8:=udt q b.n3
 have d0:=FHm q _s
 have d4:=LXJ q (by simpa only [q,AAl] using Ww)
 have c9:=JnZ q _s
 have d5:=E1u q _s
 have b6:=uwy q _s
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuC (z:=q) c3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErV q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErV q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr (HYm q J75 jf75 (by simpa only [q,AAl] using jp75)))) d6 c1 b9 c0 b0 b1 b2 (ugS q KG) (ujR q Qp pos) b3 d3 b4 b5 (jF q pos) c6 b8 c8 d4 b6
  .exact RuD (z:=q) d2 b7 (HXt q LN) (D1a q LN) c3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErV q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErV q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr (HYm q J75 jf75 (by simpa only [q,AAl] using jp75)))) d6 c1 b9 c0 b0 c2 c4 b1 b2 (ugS q KG) (ujS q Qp neg) b3 d3 b4 b5 c5 b8 c8 d4 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmR (z:=q) d7 c1 b9 c0 b0 b1 b2 (uf9 q KG) (ujR q Qp pos) b3 b4 b5 (jF q pos) c6 b8 b7 c7 d0 b6
  .exact JmS (z:=q) d7 c1 b9 c0 b0 c2 c4 b1 b2 (uf9 q KG) (ujS q Qp neg) b3 b4 b5 c5 b8 b7 c7 d0 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmT (z:=q) d1 c1 (AmE q KG) b9 c0 b0 b1 b2 (ujR q Qp pos) b3 d2 b4 b5 (jF q pos) c6 c3 b8 b7 c8 c9 b6
  .exact JmU (z:=q) d1 c1 (AmE q KG) b9 c0 b0 c2 c4 b1 b2 (ujS q Qp neg) b3 d2 b4 b5 c5 c3 b8 b7 c8 c9 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmV (z:=q) d7 c1 b9 c0 b0 b1 b2 (ugA q KG) (ujR q Qp pos) b3 d3 b4 b5 (jF q pos) c6 b8 b7 d0 b6
  .exact JmW (z:=q) e0 d7 c1 b9 c0 b0 c2 c4 b1 b2 (ugA q KG) (ujS q Qp neg) b3 d3 b4 b5 c5 b8 b7 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmX (z:=q) _g d1 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (ugL q KG) b3 b4 b5 (jF q pos) c6 b8 b7 c7 d0 b6
  .exact JmY (z:=q) _g d1 c1 b9 c0 b0 c2 c4 b1 b2 (ujS q Qp neg) (ugL q KG) b3 b4 b5 c5 b8 b7 c7 d0 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmZ (z:=q) d1 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (ugK q KG) b3 d2 b4 b5 (jF q pos) c6 c3 b8 b7 c8 c9 b6
  .exact Jma (z:=q) d1 c1 b9 c0 b0 c2 c4 b1 b2 (ujS q Qp neg) (ugK q KG) b3 d2 b4 b5 c5 c3 b8 b7 c8 c9 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Jmb (z:=q) d1 c1 b9 c0 b0 b1 b2 (ugJ q KG) (ujR q Qp pos) b3 d2 b4 b5 (jF q pos) c6 c3 b8 b7 c8 c9 b6
  .exact Jmc (z:=q) d1 c1 b9 c0 b0 c2 c4 b1 b2 (ugJ q KG) (ujS q Qp neg) b3 d2 b4 b5 c5 c3 b8 b7 c8 c9 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuE (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) c3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErV q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErV q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr ⟨(HYm q J75 jf75 (by simpa only [q,AAl] using jp75)),⟨LGY q rfl rfl J75 (by simpa only [q,AAl] using jp75),LGZ q rfl rfl J75 (by simpa only [q,AAl] using jp75)⟩⟩)) d6 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (ugC q KG) b3 d3 b4 b5 (jF q pos) c6 b8 b7 d4 b6
  .exact RuF (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) c2 d8 d9 c3 c8 c7 (EHc q (by rcases RU.degrees.first with e|e;left;unfold terminalSmall.CBI at e;linarith only[e];right;unfold terminalSmall.CBJ at e;linarith only[e])) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (Owp q LN) (D1b q LN) (by have h76:=AD0.1.1;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (86016+(4*q.sr+((-21)*q.KN+((-42)*q.KV+84*q.KL))))<=0;dsimp only [q];linarith only [h76];right;change (86016+(4*q.sr+((-24)*q.KW+(48*q.Kp+(27*q.KN+(48*q.Ku+((-90)*q.KV+84*q.KL)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErV q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | d=>obtain ⟨T75,tc75,ABf⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (ErV q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,AAl] using ABf))) | z=>exact (Or.inr ⟨(HYm q J75 jf75 (by simpa only [q,AAl] using jp75)),⟨LGY q rfl rfl J75 (by simpa only [q,AAl] using jp75),LGZ q rfl rfl J75 (by simpa only [q,AAl] using jp75)⟩⟩)) d6 c1 b9 c0 b0 c4 b1 b2 (ujS q Qp neg) (ugC q KG) b3 d3 b4 b5 c5 c6 b8 b7 d4 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuG (z:=q) d1 b0 c2 c4 b1 b2 (ujR q Qp pos) (ugE q KG) b3 b4 b5 (jF q pos) c5 c3 b8 b7 c7 d4 c9 d5 b6
  .exact RuH (z:=q) d1 b0 c2 c4 d8 b1 b2 (ujS q Qp neg) (ugE q KG) b3 b4 b5 c5 d9 c3 b8 b7 c7 d4 c9 d5 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmC (z:=q) d6 c1 b9 c0 b0 c2 c4 b1 b2 (ujR q Qp pos) (ugB q KG) b3 b4 b5 c5 b7 c8 d0 d5 b6
  .exact JmD (z:=q) d6 c1 b0 c2 c4 d8 b1 b2 (ujS q Qp neg) (ugB q KG) b3 b4 b5 c5 d9 b7 c8 d0 d5 b6
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Jly (z:=q) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e0 (FoL q _s0) d7 c1 b9 c0 b0 b1 b2 (ujR q Qp pos) (Atx q b.n3 AQd) b3 b4 b5 (jF q pos) c6 b8 b7 c7 d0 b6
  .exact Jlz (z:=q) d2 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e0 (FoL q _s0) d7 c1 b9 c0 b0 c2 b1 b2 (ujS q Qp neg) (Atx q b.n3 AQd) b3 b4 b5 c6 b8 b7 c7 d0 b6
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Jl0 (z:=q) d1 c1 b0 c2 b1 b2 (ujR q Qp pos) (ugj q AMA) b3 b4 b5 (jF q pos) c6 c3 b8 b7 c7 c9 d5 b6
  .exact Jl1 (z:=q) d1 c1 b0 c2 c4 d8 b1 b2 (ujS q Qp neg) (ugj q AMA) b3 b4 b5 c5 d9 c3 b8 b7 c7 c9 d5 b6
theorem SQ8 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 2048 d ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .skip 2048 d C S74 ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .skip 2048 d C ->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f2:=Ac7 q gate.AMo
 have c5:=ATK q gate.AAk
 have c6:=B9J q AyG
 have b4:=udf q b.NI
 have c8:=ue8 q r.r3
 have b7:=udr q b.Nh
 have f4:=ug9 q b.Tb
 have c7:=ud8 q r.r0
 have c2:=uen q r.r4
 have d5:=ueo q b.Ns
 have c9:=ueR q b.Oa
 have c3:=ueE q r.r6
 have b0:=um5 q MG
 have b1:=unN q mn
 have b5:=udW q r.dn
 have e4:=ujr q Ado
 have d6:=uf5 q r.tn
 have e6:=ugu q r.ht
 have b8:=udy q r.un
 have e8:=ujs q r.ixn
 have d7:=ufd q r.ha
 have d8:=ufe q r.sn
 have b2:=udX q b.p9
 have c4:=udY q b.Ox
 have f5:=uiN q b.Ox
 have d2:=ud3 q b.p8
 have f6:=ujf q b.PE
 have b9:=ueI q LN.xx
 have b3:=ueC q b.OY
 have f0:=ug5 q rfl
 have d3:=udh q b.n0
 have b6:=ueh q b.n1
 have d9:=udt q b.n3
 have d4:=Mzh q Ww
 have e0:=E1u q Mh
 have c0:=uwy q Mh
 have c1:=JoN q Ww
 have f7:=uml q RU.tr.1
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmE (z:=q) f2 c5 c6 b4 c8 c2 b0 b1 (ujR q Qp pos) (AlP q mv.tn KG) e6 b8 d7 d8 b2 (jF q pos) b3 d3 b6 d9 e0
  .exact JmF (z:=q) f2 c5 c6 b4 c8 c7 c2 c3 b0 b1 (ujS q Qp neg) (AlP q mv.tn KG) e6 b8 d7 d8 b2 c4 b3 d3 b6 d9 e0
 .by_contra! KG
  rcases WX with pos|neg
  .exact JmG (z:=q) c5 c6 b4 b7 d5 b0 b1 (ugb q KG) (ujR q Qp pos) b5 d6 b8 b2 (jF q pos) d2 b3 b6 d9 e0
  .exact R4z (z:=q) c5 c6 b4 b7 d5 c9 c3 b0 b1 (ugb q KG) (ujS q Qp neg) b5 e4 d6 e8 b2 c4 b3 f0 b6 d9 e0
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R5A (z:=q) c5 c6 f4 d5 c9 b0 b1 (ujR q Qp pos) b5 e4 d6 b8 b2 (jF q pos) f5 d2 f6 b9 b3 f0 b6 d4 c0 c1 f7 (u18 q ⟨ht,KG⟩)
  .exact R5B (z:=q) (uiy q mv.core.uii.r0) d9 (E1u q Mh) (OXI q Ww) c5 c6 b4 b7 d5 c9 c3 b0 b1 (ujS q Qp neg) b5 d6 b8 e8 b2 c4 b9 b3 b6 d4 c0 c1 (u18 q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AyG:=LN.AyG (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have e1:=AYa q failB
   have c6:=B9J q AyG
   have b4:=udf q b.NI
   have c8:=ue8 q r.r3
   have b7:=udr q b.Nh
   have c7:=ud8 q r.r0
   have c2:=uen q r.r4
   have c3:=ueE q r.r6
   have b0:=um5 q MG
   have b1:=unN q mn
   have d0:=uft q AIg
   have b5:=udW q r.dn
   have e2:=uiY q bound
   have e3:=uid q gm
   have d7:=ufd q r.ha
   have e9:=ug3 q jn
   have d1:=uge q lm
   have d8:=ufe q r.sn
   have b2:=udX q b.p9
   have c4:=udY q b.Ox
   have b9:=ueI q LN.xx
   have b3:=ueC q b.OY
   have b6:=ueh q b.n1
   have d4:=Mzh q Ww
   have c0:=uwy q Mh
   have c1:=JoN q Ww
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R5C (z:=q) (E15 q Mh) (Agu q failB) (BIZ q Aa6) (At0 q bad3) (ArN q bad6) (Aru q bad7) e1 c6 b4 c8 b7 c2 b0 b1 (ujR q Qp pos) d0 b5 e2 e3 e9 d1 b2 b9 b3 b6 d4 c0 c1
   .exact R5D (z:=q) (ArN q bad6) b7 (uf5 q mv.tn) (BIZ q Aa6) (Ayw q failB) (A6b q AYq) (Aru q bad7) e1 c6 b4 c8 c7 c2 c3 b0 b1 (ujS q Qp neg) d0 b5 e2 e3 d7 e9 d1 d8 b2 c4 b9 b3 b6 d4 c0 c1
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Qp:=AD0.1.1
   norm_num at Qp
   have e1:=AYa q failB
   have c5:=ATK q gate.AAk
   have f3:=BfY q SP.Ay6
   have b4:=udf q b.NI
   have b7:=udr q b.Nh
   have c7:=ud8 q r.r0
   have c2:=uen q r.r4
   have c9:=ueR q b.Oa
   have c3:=ueE q r.r6
   have b0:=um5 q MG
   have b1:=unN q mn
   have d0:=uft q AIg
   have b5:=udW q r.dn
   have e5:=ulq q jt
   have b8:=udy q r.un
   have e7:=uiE q gn
   have d1:=uge q lm
   have b2:=udX q b.p9
   have c4:=udY q b.Ox
   have d2:=ud3 q b.p8
   have b9:=ueI q LN.xx
   have b3:=ueC q b.OY
   have d3:=udh q b.n0
   have f1:=LXJ q Ww
   have c0:=uwy q Mh
   have c1:=JoN q Ww
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R5E (z:=q) e1 c5 f3 b4 b7 c7 c2 b0 b1 (ujR q Qp pos) (ugM q KG) d0 b5 e5 b8 e7 d1 b2 (jF q pos) d2 b9 b3 d3 f1 c0 c1
   .exact R5F (z:=q) e1 c5 f3 b4 b7 c7 c9 c3 b0 b1 (ujS q Qp neg) (ugM q KG) d0 b5 e5 b8 e7 d1 b2 c4 d2 b9 b3 d3 f1 c0 c1
theorem S0L {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 256 d ->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 256 d C S74 ->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 256 d C ->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :AZj x z:=by
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Ww
 have _s0:=by simpa only [q,AAl] using Mh
 have _s1:=by simpa only [q,AAl] using AVX
 have _g:=Avh q gate.APS
 have _g0:=BJq q gate.AY1
 have _g1:=BCf q gate.AP7
 have _g2:=Cp5 q gate.BTg
 have _g3:=ALT q gate.AEZ
 have _g4:=Aso q gate.AOL
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Azf:=LN.Azf (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have e6:=ALT q gate.AEZ
 have d6:=A5e q gate.ATI
 have e2:=ATK q gate.AAk
 have d8:=A4G q gate.AM3
 have c5:=Buo q Azf
 have c1:=udf q b.NI
 have c2:=udr q b.Nh
 have b0:=ueo q b.Ns
 have b8:=ueR q b.Oa
 have d1:=uiy q b.r0
 have e1:=uiz q b.r3
 have b1:=um2 q MG
 have b9:=upi q mn
 have b2:=IAQ q AFm
 have d2:=uej q LN.cc
 have b3:=udW q (le_refl 0)
 have c3:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have c6:=ueb q LN.Kw
 have b5:=udX q b.p9
 have c8:=udY q b.Ox
 have c7:=ud3 q b.p8
 have d9:=uhS q b.PE
 have b6:=ueI q LN.xx
 have d7:=ueC q b.OY
 have b7:=udh q b.n0
 have d5:=ueh q b.n1
 have c9:=udt q b.n3
 have e3:=LW1 q _s0
 have d0:=MzU q _s
 have c4:=Jnk q _s
 have d3:=MzV q _s
 have e4:=Mz9 q _s
 have d4:=GBW q _s0
 have c0:=Bix q _s0
 have e0:=DKR q _s0
 have e5:=IBK q _s0
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuI (z:=q) b7 (by change (-1)*q.dt<=0;norm_num[q]) e2 c5 c1 c2 b0 b8 b1 b9 b2 (ujL q Qp pos) (ugS q KG) b3 b4 c6 b5 c7 b6 c9 e3 c4 c0
  .exact RuJ (z:=q) d1 c8 b7 (by change (-1)*q.dt<=0;norm_num[q]) e2 c5 c1 c2 b0 b8 b1 b9 b2 (ujM q Qp neg) (ugS q KG) b3 b4 c6 b5 c7 b6 c9 e3 c4 c0
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuK (z:=q) b8 (CW0 q _s0) (by change (-1)*q.dt<=0;norm_num[q]) (DEy q _s) b6 (CME q _s0) c0 _g1 c5 (DKO q _s0) (FHB q LN) d8 c1 c2 b0 b1 b9 b2 (ujL q Qp pos) (uf9 q KG) b3 c3 b4 b5 (jF q pos) c7 b7 d5 d0 d3
  .exact RuL (z:=q) (CW0 q _s0) (by change (-1)*q.dt<=0;norm_num[q]) (DEy q _s) b6 (CME q _s0) c0 c5 (DKO q _s0) (FHB q LN) d8 c1 c2 b0 b8 b1 b2 (ujM q Qp neg) (uf9 q KG) d2 b3 c3 b4 b5 c7 b7 d5 d0 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuN (z:=q) _g b8 d2 (uiN q b.Ox) (GXd q _s) (usA q RU.tr.2) (u2A q RU.tr.1) (DUT q LN) d5 (EHm q _s) c6 c0 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) d6 (AmE q KG) c1 c2 b0 b1 b9 b2 (ujL q Qp pos) b3 c3 b4 b5 (jF q pos) c7 b6 d7 b7 c9 c4 d4
  .exact RuO (z:=q) c5 d2 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (uf5 q le_rfl) (ug5 q rfl) (BmF q gate.BmK) (DmU q _s0) (DzG q LN) _g0 d5 (GXd q _s) (EHm q _s) c6 c0 d6 (AmE q KG) c1 c2 b0 b8 d1 b1 b9 b2 (ujM q Qp neg) b3 c3 b4 b5 c8 b6 d7 b7 c9 c4 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuP (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (Cwt q _s0) (CLr q RU.degrees.AHX rfl) (Fj2 q LN) (DzG q LN) (BIb q RU.tr.2) _g1 c5 b8 d2 (uiN q b.Ox) (CME q _s0) (CMB q _s0) (usA q RU.tr.2) (u2A q RU.tr.1) (DUT q LN) (DEy q _s) b7 (by change (-1)*q.dt<=0;norm_num[q]) d8 c1 c2 b0 b1 b9 b2 (ujL q Qp pos) (ugA q KG) b3 c3 b4 c6 b5 (jF q pos) c7 b6 d0 c4 d3 c0
  .exact RuQ (z:=q) (Cwt q _s0) _g1 c5 d1 d2 c8 (CW0 q _s0) (CME q _s0) (CMB q _s0) (Cfv q LN) (DUT q LN) (DEy q _s) b9 (by change (-1)*q.dt<=0;norm_num[q]) d8 c1 c2 b0 b8 b1 b2 (ujM q Qp neg) (ugA q KG) b3 c3 b4 c6 b5 c7 b6 b7 d0 c4 d3 c0
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuR (z:=q) (A0J q gate.AhO) c5 d2 (uf5 q (le_refl 0)) (CW0 q _s0) (CME q _s0) (DKO q _s0) (CMB q _s0) (Cfv q LN) (DUT q LN) (HZE q _s) (DEy q _s) _g (uoP q b.r1) c6 c8 d9 c0 _g3 d6 c1 c2 b0 b8 b1 b9 b2 (ujL q Qp pos) (ugL q KG) b3 c3 b4 b5 c7 b6 b7 d0 c4 d3
  .exact RuS (z:=q) (A0J q gate.AhO) c5 b9 (uf5 q (le_refl 0)) (CW0 q _s0) (CME q _s0) (DKO q _s0) (CMB q _s0) (Cfv q LN) (DUT q LN) (HZE q _s) (DEy q _s) _g (uoP q b.r1) c6 c8 d9 c0 _g3 d6 c1 c2 b0 b8 b1 b2 (ujM q Qp neg) (ugL q KG) d2 b3 c3 b4 b5 c7 b6 b7 d0 c4 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuT (z:=q) c5 b8 d2 (uf5 q (le_refl 0)) (uiN q b.Ox) d5 _g0 (usA q RU.tr.2) (u2A q RU.tr.1) (E14 q LN) (DUT q LN) c6 c0 (HZE q _s) (GXd q _s) (EHm q _s) _g2 _g (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) d6 c1 c2 b0 b1 b9 b2 (ujL q Qp pos) (ugK q KG) b3 c3 b4 b5 (jF q pos) c7 b6 d7 b7 c9 c4 d4
  .exact RuU (z:=q) c5 d2 (uf5 q (le_refl 0)) (uiN q b.Ox) d5 (CW0 q _s0) (CME q _s0) _g0 (CUN q RU.tr.2) (u2A q RU.tr.1) (E14 q LN) (Cfv q LN) (DUU q RU.tr.1) (DUT q LN) (FmF q gate.FkE) c6 c0 (HZE q _s) (GXd q _s) (EHm q _s) _g2 _g d6 c1 c2 b0 b8 d1 b1 b9 b2 (ujM q Qp neg) (ugK q KG) b3 c3 b4 b5 c8 b6 d7 b7 c9 c4 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuV (z:=q) (DzQ q gate.DzX) (DmU q _s0) _g0 c5 (EHm q _s) _g c6 c0 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) d6 c1 c2 b0 b1 b9 b2 (ujL q Qp pos) (ugJ q KG) b3 c3 b4 b5 (jF q pos) c7 b6 d7 b7 c9 c4 d4
  .exact RuW (z:=q) d5 (DEy q _s) (GXd q _s) (Cfv q LN) (DUT q LN) c5 d2 (EHm q _s) _g c6 c0 d6 c1 c2 b0 b8 d1 b1 b9 b2 (ujM q Qp neg) (ugJ q KG) b3 c3 b4 b5 c8 b6 d7 b7 c9 c4 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact RuY (z:=q) (Cwt q _s0) b8 c5 (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (DEy q _s) (CMB q _s0) (CW0 q _s0) d2 (CME q _s0) (ug9 q b.Tb) (uoP q b.r1) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (FHB q LN) (Fn1 q LN) c6 c0 (by change (-1)*q.dt<=0;norm_num[q]) d8 c1 c2 b0 b1 b9 b2 (ujL q Qp pos) (ugC q KG) b3 c3 b4 b5 (jF q pos) c7 b6 b7 d0 c4 d3
  .exact RuZ (z:=q) (CME q _s0) (Cwt q _s0) (CW0 q _s0) (OxZ q _s) c5 (FHB q LN) d1 b9 c6 c8 c0 (by change (-1)*q.dt<=0;norm_num[q]) d8 c1 c2 b0 b8 b1 b2 (ujM q Qp neg) (ugC q KG) d2 b3 c3 b4 b5 c7 b6 b7 d0 c4 d3
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rua (z:=q) d4 (EHm q _s) d3 (FoH q _s) d6 c5 b0 b8 d1 b1 b9 b2 (ujL q Qp pos) (ugE q KG) b3 b4 b5 (jF q pos) c8 b6 b7 c9 d0 c4 c0 e0
  .exact Rub (z:=q) d4 (EHm q _s) d3 (FoH q _s) d6 c5 b0 b8 d1 e1 b1 b9 b2 (ujM q Qp neg) (ugE q KG) b3 b4 b5 c8 d9 b6 b7 c9 d0 c4 c0 e0
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2C (z:=q) c1 c2 c9 e2 c5 b0 b8 d1 b1 b9 b2 (ujL q Qp pos) (ugB q KG) b3 b4 b5 (jF q pos) c8 b6 b7 e4 c0 e0 e5
  .exact R2D (z:=q) c9 e2 c5 b0 b8 d1 e1 b1 b9 b2 (ujM q Qp neg) (ugB q KG) b3 b4 b5 c8 d9 b6 b7 e4 c0 e0 e5
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Ruc (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c6 (uiN q b.Ox) (ug5 q rfl) (CME q _s0) (Bix q _s0) (BhQ q gate.Bce) (CLr q RU.degrees.AHX rfl) (BYo q RU.tr.1) (BIb q RU.tr.2) b8 _g1 c5 b6 _g4 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (FoH q _s) (FoM q _s1) d8 c1 c2 b0 b1 b9 b2 (ujL q Qp pos) (Atx q b.n3 AQd) b3 c3 b4 b5 (jF q pos) c7 b7 d5 d0 d3
  .exact Rud (z:=q) b9 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (CW0 q _s0) (CME q _s0) (BhQ q gate.Bce) (DzG q LN) _g1 c5 b6 _g4 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (FoH q _s) (FoM q _s1) d8 c1 c2 b0 b8 b1 b2 (ujM q Qp neg) (Atx q b.n3 AQd) d2 b3 c3 b4 b5 c7 b7 d5 d0 d3
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rue (z:=q) c1 c2 d4 (DKO q _s0) (DEy q _s) (EHm q _s) c6 c7 d6 c5 b0 b8 d1 b1 b9 b2 (ujL q Qp pos) (ugj q AMA) b3 c3 b4 b5 (jF q pos) c8 b6 b7 c9 d0 c4 c0
  .exact Ruf (z:=q) d4 (DKO q _s0) (DEy q _s) (EHm q _s) c6 d6 c5 b0 b8 d1 e1 b1 b9 b2 (ujM q Qp neg) (ugj q AMA) b3 c3 b4 b5 c8 d9 b6 b7 c9 d0 c4 c0
theorem SQ9 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (joint cr xr sr mix:ℚ) (LN:ACL 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (Mh:(∀ d:Ka,TE .g 256 d ->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (AD0:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (AVX:(∀ (d:Ka) (C S74:ℤ),uiA .aux 256 d C S74 ->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (Ww:∀ (d:Ka) (C:ℤ),udV .aux 256 d C ->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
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
 have Azf:=LN.Azf (by decide)
 have Qp:=AD0.1.1
 norm_num at Qp
 have AFm:=AD0.1.2
 norm_num at AFm
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g3:=Ac7 q gate.AMo
 have c8:=ATK q gate.AAk
 have c4:=Buo q Azf
 have b0:=udf q b.NI
 have d2:=ue8 q r.r3
 have b5:=udr q b.Nh
 have f0:=ug9 q b.Tb
 have c5:=ud8 q r.r0
 have d3:=uen q r.r4
 have c9:=ueo q b.Ns
 have c6:=ueR q b.Oa
 have d4:=ueE q r.r6
 have b1:=um2 q MG
 have b9:=upi q mn
 have b6:=IAQ q AFm
 have d5:=uej q LN.cc
 have b7:=udW q r.dn
 have e5:=ujr q Ado
 have d9:=uf5 q r.tn
 have f4:=ugu q r.ht
 have c3:=udy q r.un
 have g6:=ujs q r.ixn
 have f5:=ufd q r.ha
 have c0:=ueb q LN.Kw
 have f7:=ufe q r.sn
 have b2:=udX q b.p9
 have d0:=udY q b.Ox
 have f8:=uiN q b.Ox
 have c1:=ud3 q b.p8
 have f9:=ujf q b.PE
 have b3:=ueI q LN.xx
 have d7:=ueC q b.OY
 have e6:=ug5 q rfl
 have b8:=udh q b.n0
 have c2:=ueh q b.n1
 have b4:=udt q b.n3
 have g0:=MzU q Ww
 have e0:=Jnk q Ww
 have g1:=MzV q Ww
 have e7:=Myx q Ww
 have e1:=Mzw q Ww
 have e2:=Mzx q Ww
 have e8:=M0G q Ww
 have c7:=Bix q Mh
 have e9:=M0i q Ww
 have g2:=DKR q Mh
 have d8:=M1I q Ww
 have d1:=FWw q LN
 have g9:=GBV q RU.tr.2
 have e4:=M7i q RU.tr.1
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R5G (z:=q) _g0 b3 (CME q Mh) (CW0 q Mh) b6 (DEy q Ww) d1 g3 c8 c4 b0 d2 d3 b1 b9 (ujL q Qp pos) (AlP q mv.tn KG) f4 c3 f5 c0 f7 b2 (jF q pos) b8 c2 b4 g2
  .exact R5H (z:=q) _g0 b3 (CME q Mh) (CW0 q Mh) b6 (DEy q Ww) d1 g3 c8 c4 b0 d2 c5 d3 d4 b1 b9 (ujM q Qp neg) (AlP q mv.tn KG) f4 c3 f5 c0 f7 b2 d0 b8 c2 b4 g2
 .by_contra! KG
  rcases WX with pos|neg
  .exact R5I (z:=q) c8 b0 b5 c9 c6 b1 b9 (ujL q Qp pos) (ugb q KG) b7 e5 d9 c0 b2 c1 b3 e6 c2 b4 c7
  .exact R5J (z:=q) c8 b0 b5 c9 c6 d4 b1 b9 (ujM q Qp neg) (ugb q KG) b7 d9 c3 g6 c0 b2 d0 b3 c2 b4 c7
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R5K (z:=q) (uwd q mv.core.uii.r2) (uiy q mv.core.uii.r0) d0 (CME q Mh) (DKO q Mh) (Fkl q Mh) (HYS q Ww) (DEy q Ww) e4 f0 f8 f9 (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (CW0 q Mh) (IFA q Mh) e4 c8 c4 b0 b5 c9 c6 b1 b9 b6 (ujL q Qp pos) d5 b7 e5 d9 c3 c0 b2 (jF q pos) c1 b3 d7 e6 b8 c2 b4 g0 e0 g1 e7 e1 e8 c7 e9 d8 d1 (uhm q ⟨ht,KG⟩)
  .exact R5L (z:=q) (uoP q b.r1) (DEy q Ww) (uiy q b.r0) d1 (Fn1 q LN) b4 (DKO q Mh) (HYS q Ww) (FoH q Ww) g0 c8 c4 b0 b5 f0 c9 c6 b1 b9 b6 (ujM q Qp neg) d5 b7 e5 d9 c3 c0 b2 (u6I q neg) d0 f8 c1 f9 b3 d7 e6 b8 c2 g1 e1 e2 c7 d8 e4 g9 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=M7i q RU.tr.1
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Azf:=LN.Azf (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have g4:=AYa q failB
   have c4:=Buo q Azf
   have b0:=udf q b.NI
   have d2:=ue8 q r.r3
   have b5:=udr q b.Nh
   have c5:=ud8 q r.r0
   have d3:=uen q r.r4
   have b1:=um2 q MG
   have b6:=IAQ q AFm
   have f1:=uft q AIg
   have d5:=uej q LN.cc
   have b7:=udW q r.dn
   have f2:=uiY q bound
   have f3:=uid q gm
   have g5:=uiE q gn
   have d6:=ug3 q jn
   have g7:=umJ q ln
   have f6:=uge q lm
   have b2:=udX q b.p9
   have c1:=ud3 q b.p8
   have b3:=ueI q LN.xx
   have d7:=ueC q b.OY
   have b8:=udh q b.n0
   have c2:=ueh q b.n1
   have b4:=udt q b.n3
   have e7:=Myx q Ww
   have e1:=Mzw q Ww
   have e2:=Mzx q Ww
   have g8:=Mz9 q Ww
   have e8:=M0G q Ww
   have e9:=M0i q Ww
   have e3:=M05 q Ww
   have d8:=M1I q Ww
   have d1:=FWw q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R5M (z:=q) (DEy q Ww) _g (ug9 q b.Tb) (uiN q b.Ox) (ujf q b.PE) (CME q Mh) (HYS q Ww) (ueE q r.r6) (upi q (by have v75:=LN.mn;norm_num at v75;exact v75)) (udY q b.Ox) (by change (232783872+((-208)*q.KW+((-228)*q.Kp+((-253)*q.KN+((-380)*q.Ku+(132*q.KV+((-6)*q.KL+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))<=0;dsimp only [q];have Zt:=ri;unfold ufj Nc QY LV at Zt;linarith only [Zt]) (FoH q Ww) (Bix q Mh) (ufd q r.ha) (ufe q r.sn) _g (At0 q bad3) (A6b q AYq) (ArN q bad6) (Aru q bad7) g4 c4 b0 d2 b5 c5 d3 b1 b6 (ujL q Qp pos) f1 d5 b7 f2 f3 g5 d6 f6 b2 c1 b3 d7 b8 c2 b4 e7 e2 g8 e8 e9 e3 d8 d1
   .exact R5N (z:=q) (DKO q Mh) (Ayw q failB) (Fkl q Mh) (At0 q bad3) f6 d8 (Agu q failB) (BIZ q Aa6) d3 c4 (uf5 q r.tn) (ueb q LN.Kw) (ArN q bad6) (Aru q bad7) (HYS q Ww) (A6b q AYq) g4 b0 d2 b5 c5 b1 b6 (ujM q Qp neg) f1 d5 b7 f2 f3 d6 g7 b2 (u6I q neg) c1 b3 d7 b8 c2 b4 e1 e2
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Azf:=LN.Azf (by decide)
   have Qp:=AD0.1.1
   norm_num at Qp
   have AFm:=AD0.1.2
   norm_num at AFm
   have c8:=ATK q gate.AAk
   have c4:=Buo q Azf
   have b0:=udf q b.NI
   have b5:=udr q b.Nh
   have c5:=ud8 q r.r0
   have c9:=ueo q b.Ns
   have c6:=ueR q b.Oa
   have d4:=ueE q r.r6
   have b1:=um2 q MG
   have b9:=upi q mn
   have b6:=IAQ q AFm
   have b7:=udW q r.dn
   have c3:=udy q r.un
   have d6:=ug3 q jn
   have c0:=ueb q LN.Kw
   have b2:=udX q b.p9
   have d0:=udY q b.Ox
   have c1:=ud3 q b.p8
   have b3:=ueI q LN.xx
   have b8:=udh q b.n0
   have b4:=udt q b.n3
   have e0:=Jnk q Ww
   have c7:=Bix q Mh
   have e3:=M05 q Ww
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R5O (z:=q) (ue8 q r.r3) (uen q r.r4) d4 (uft q AIg) (ujr q Ado) (ufd q r.ha) (ufe q r.sn) d0 (ug5 q rfl) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) c8 c4 b0 b5 c5 c9 c6 b1 b9 b6 (ujL q Qp pos) (ugM q KG) b7 c3 d6 c0 b2 c1 b3 b8 b4 e0 c7 e3
   .exact R5P (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q AIg) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) c8 c4 b0 b5 c5 c6 d4 b1 b9 b6 (ujM q Qp neg) (ugM q KG) b7 c3 d6 c0 b2 d0 c1 b3 b8 b4 e0 c7 e3
end ProximityPrize.SubmissionBinaryLower.ucl
