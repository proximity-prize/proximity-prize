import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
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
theorem Syc {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,AAl] using Mh
 have _g:=BCf q gate.AP7
 have _g0:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have a9:=Aso q gate.AOL
 have e3:=ALT q gate.AEZ
 have d8:=Avh q gate.APS
 have d1:=A5e q gate.ATI
 have d9:=ATK q gate.AAk
 have e0:=A4G q gate.AM3
 have c1:=udf q b.NI
 have c2:=udr q b.Nh
 have b0:=ueo q b.Ns
 have b1:=ueR q b.Oa
 have d4:=uiy q b.r0
 have d5:=uiz q b.r3
 have b2:=um4 q MG
 have c3:=unM q mn
 have e2:=u1h q b.cor
 have c7:=uej q LN.cc
 have b3:=udW q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have b6:=um6 q MO
 have b7:=udX q b.p9
 have d6:=udY q b.Ox
 have c4:=ud3 q b.p8
 have d7:=uhS q b.PE
 have c5:=ueC q b.OY
 have d2:=ug5 q rfl
 have b8:=udh q b.n0
 have c6:=ueh q b.n1
 have c8:=udt q b.n3
 have b9:=IlW q _s
 have c0:=IBh q _s
 have e1:=SH4 q _s rfl
 have d3:=SIH q _s rfl
 have c9:=M0L q _s
 have d0:=Jtv q _s
 constructor
 .by_contra! KG
  exact R9E (z:=q) (A0M q gate.AZF) c7 (uqA q b.hz) (CBL q LN) (FoV q _s) (EHl q _s) d9 c1 c2 b0 b1 b2 c3 (ugS q KG) b3 b4 b5 b6 b7 c4 c5 c8 b9 c0 c9
 .by_contra! KG
  exact R9F (z:=q) _g (EHl q _s) e0 c9 (Cio q LN) c0 (HDX q _s) (FHK q _s) a9 c1 c2 b0 b1 b2 c3 (uf9 q KG) b3 b4 b5 b6 b7 c4 c5 d2 b8 c6 b9 e1 d3
 .by_contra! KG
  exact R9G (z:=q) d8 d1 (AmE q KG) c1 c2 b0 b1 b2 c7 b3 b4 b5 b6 b7 c4 b8 c8 b9 c0 d0
 .by_contra! KG
  exact R9H (z:=q) (BJo q gate.A5f) (BhQ q gate.Bce) (EpQ q LN) c7 (uqA q b.hz) (BrY q gate.Asj) (LFC q _s) _g b8 c6 (EHl q _s) (FHK q _s) (Cio q LN) (HDX q _s) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a9 e0 c1 c2 b0 b1 b2 c3 (ugA q KG) b3 b4 b5 b6 b7 c4 c5 d2 b9 c0 d3 c9
 .by_contra! KG
  exact R9I (z:=q) (Jtv q _s) (A0J q gate.AhO) c7 (EHl q _s) (CBL q LN) (FHK q _s) d8 (by change ((-1048576)+(1024*q.joint+((-1)*q.KV+q.KL)))<=0;dsimp only [q];linarith only [LN.AWJ (by decide)]) _g0 d1 c1 c2 b0 b1 b2 c3 (ugL q KG) b3 b4 b5 b6 b7 c4 c5 b8 c6 b9 c0
 .by_contra! KG
  exact R9J (z:=q) (FoV q _s) (BJq q gate.AY1) d1 c1 c2 b0 b1 b2 (ugK q KG) c7 b3 b4 b5 b6 b7 c4 c5 b8 c6 c0 c9 d0
 .by_contra! KG
  exact R9K (z:=q) (BJq q gate.AY1) (EHl q _s) (FoV q _s) d8 c1 c2 b0 b1 b2 (ugJ q KG) b3 b4 b5 b6 b7 c4 c5 b8 c8 b9 c0 c9 d0
 .by_contra! KG
  exact R9L (z:=q) (EHl q _s) (Cio q LN) d9 e0 c1 c2 b0 b1 b2 c3 (ugC q KG) b3 b4 b5 b6 b7 c4 c5 b8 b9 c0
 .by_contra! KG
  exact R9M (z:=q) d1 b0 b1 d4 d5 b2 c3 e2 (ugE q KG) b3 b4 b5 b6 b7 d6 d7 b8 c6 b9 c0 d0
 .by_contra! KG
  exact R1H (z:=q) d9 (FoV q _s) _g0 c6 (HDX q _s) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) d8 d1 b0 b1 d4 d5 b2 c3 (ugB q KG) b3 b4 b5 b6 b7 d6 d7 d2 b8 c8 b9 c0 d3
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  exact R9N (z:=q) e0 c7 (uf5 q le_rfl) (LFC q _s) (BhQ q gate.Bce) (EpQ q LN) (FHK q _s) (EHl q _s) _g (HDX q _s) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (Ow9 q (by simpa only [q,AAl] using spprices)) a9 c1 c2 b0 b1 b2 c3 (Atx q b.n3 AQd) b3 b4 b5 b6 b7 c4 c5 d2 b8 c6 b9 e1 d3
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  exact R9O (z:=q) d1 b0 b1 d4 d5 b2 c3 (ugj q AMA) b3 b4 b5 b6 b7 d6 d7 b8 c6 c8 b9 c0 d0
theorem SQW {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have e0:=ATK q gate.AAk
 have d7:=BK7 q AWJ
 have d8:=BfY q SP.Ay6
 have f6:=Erc q SP.high
 have b0:=udf q b.NI
 have d0:=ue8 q r.r3
 have b6:=udr q b.Nh
 have c0:=ud8 q r.r0
 have d1:=uen q r.r4
 have c5:=ueo q b.Ns
 have c6:=ueR q b.Oa
 have d2:=ueE q r.r6
 have b1:=um4 q MG
 have b2:=unM q mn
 have c7:=udW q r.dn
 have d3:=ugu q r.ht
 have c1:=udy q r.un
 have e5:=ufd q r.ha
 have e7:=ufe q r.sn
 have b3:=um6 q MO
 have b4:=udX q b.p9
 have c8:=udY q b.Ox
 have b7:=ud3 q b.p8
 have c2:=ueI q LN.xx
 have b5:=ueC q b.OY
 have b8:=udh q b.n0
 have d5:=ueh q b.n1
 have f1:=IlW q Mh
 have b9:=IBh q Mh
 have f2:=HDX q Mh
 have d6:=Mzs q Mh
 have c3:=JnU q Mh
 have c9:=Mz1 q Mh
 have d9:=M0L q Mh
 have c4:=Jn3 q Mh
 constructor
 .by_contra! KG
  exact O8q (z:=q) (Ah4 q gate.AMw) (LEh q Mh) (ALT q gate.AEZ) (udt q b.n3) (FoV q Mh) (EHl q Mh) (FHK q Mh) (Ac7 q gate.AMo) e0 b9 (LUZ q Mh) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.he.1 | done)⟩;norm_num [Ka.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (Cxs q LN) a9 f6 b0 d0 c0 d1 d2 b1 b2 (AlP q mv.tn KG) d3 c1 e5 e7 b3 b4 c8 b5 b8 d5 f2 c9
 .by_contra! KG
  exact O8r (z:=q) a8 e0 d7 d8 b0 b6 c5 c6 b1 b2 (ugb q KG) c7 c1 b3 b4 b7 b5 d5 c9 d9
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact O8s (z:=q) (ujr q (by change x 8-z-(2*dt+du)≤x 8-z;linarith only[mv.tn,mv.un])) (ug5 q rfl) (LEh q Mh) (DY7 q LN) (EHl q Mh) (Ij4 q Mh) (ug9 q b.Tb) (uiN q b.Ox) (ujf q b.PE) (LUt q Mh) (uiy q b.r0) c8 (FoV q Mh) (BO5 q RU.tr.1) c6 (udt q b.n3) (Jtv q Mh) (LUZ q Mh) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (FHK q Mh) (Cxs q LN) d7 b0 b6 c5 b1 b2 c7 c1 b3 b4 b7 c2 b5 b8 d5 f1 b9 d6 c3 d9 c4 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have f5:=AYa q failB
   have d7:=BK7 q AWJ
   have b0:=udf q b.NI
   have d0:=ue8 q r.r3
   have b6:=udr q b.Nh
   have e1:=ug9 q b.Tb
   have c0:=ud8 q r.r0
   have d1:=uen q r.r4
   have d2:=ueE q r.r6
   have b1:=um4 q MG
   have b2:=unM q mn
   have e2:=uft q AIg
   have e3:=uiY q bound
   have e4:=uid q gm
   have d4:=ug3 q jn
   have e6:=umJ q ln
   have b3:=um6 q MO
   have b4:=udX q b.p9
   have c8:=udY q b.Ox
   have e8:=uiN q b.Ox
   have b7:=ud3 q b.p8
   have e9:=ujf q b.PE
   have c2:=ueI q LN.xx
   have b5:=ueC q b.OY
   have b8:=udh q b.n0
   have f0:=udt q b.n3
   have b9:=IBh q Mh
   have d6:=Mzs q Mh
   have c3:=JnU q Mh
   have c4:=Jn3 q Mh
   have f3:=uml q RU.tr.1
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   exact O8t (z:=q) (uej q LN.cc) (uf5 q mv.tn) (IlW q Mh) (Ayw q failB) (EpQ q LN) (DY7 q LN) (At0 q bad3) (Agu q failB) (ueh q b.n1) (OxQ q Mh) (EHl q Mh) (LUt q Mh) (Ij4 q Mh) (udW q r.dn) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (ArN q bad6) (Aru q bad7) (FHK q Mh) (ufd q r.ha) (ufe q r.sn) (Cxs q LN) (A6b q AYq) f5 d7 b0 d0 b6 e1 c0 d1 d2 b1 b2 e2 e3 e4 d4 e6 b3 b4 c8 e8 b7 e9 c2 b5 b8 f0 b9 d6 c3 c4 f3
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have f4:=Ac7 q gate.AMo
   have d8:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have b6:=udr q b.Nh
   have c0:=ud8 q r.r0
   have c5:=ueo q b.Ns
   have c6:=ueR q b.Oa
   have b1:=um4 q MG
   have b2:=unM q mn
   have c7:=udW q r.dn
   have d3:=ugu q r.ht
   have c1:=udy q r.un
   have d4:=ug3 q jn
   have b3:=um6 q MO
   have b4:=udX q b.p9
   have b7:=ud3 q b.p8
   have c2:=ueI q LN.xx
   have b5:=ueC q b.OY
   have b8:=udh q b.n0
   have b9:=IBh q Mh
   have c3:=JnU q Mh
   have c9:=Mz1 q Mh
   have c4:=Jn3 q Mh
   by_contra! KG
   exact O8u (z:=q) (ue8 q r.r3) (uen q r.r4) (ueE q r.r6) (uft q AIg) (udY q b.Ox) (udt q b.n3) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) (Ij4 q Mh) f4 d8 b0 b6 c0 c5 c6 b1 b2 (ugM q KG) c7 d3 c1 d4 b3 b4 b7 c2 b5 b8 b9 c3 c9 c4
theorem O4S {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,AAl] using Mh
 have _g:=BJq q gate.AY1
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have BF1:=LN.ABP (by decide)
 have a9:=Aso q gate.AOL
 have f9:=ALT q gate.AEZ
 have d6:=A5e q gate.ATI
 have e0:=BCf q gate.AP7
 have f0:=ATK q gate.AAk
 have e1:=A4G q gate.AM3
 have c4:=Bun q BF1
 have b9:=udf q b.NI
 have c0:=udr q b.Nh
 have f1:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have b1:=ueR q b.Oa
 have d7:=uiy q b.r0
 have f2:=uoP q b.r1
 have e4:=uiz q b.r3
 have b2:=umS q MG
 have d1:=uoQ q mn
 have c1:=uej q LN.cc
 have b3:=udW q (le_refl 0)
 have c8:=uf5 q (le_refl 0)
 have c5:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have d2:=ueb q LN.Kw
 have b5:=um6 q MO
 have b6:=udX q b.p9
 have d8:=udY q b.Ox
 have f3:=uiN q b.Ox
 have c2:=ud3 q b.p8
 have f4:=ujf q b.PE
 have e5:=uhS q b.PE
 have f5:=ueI q LN.xx
 have d3:=ueC q b.OY
 have f6:=ug5 q rfl
 have b7:=udh q b.n0
 have c3:=ueh q b.n1
 have c9:=udt q b.n3
 have b8:=HeZ q _s
 have d0:=IlK q _s
 have d4:=IlL q _s
 have c6:=LW4 q _s
 have f7:=SIn q (by simpa only [q,AAl] using spprices) rfl
 have d5:=M72 q _s
 have f8:=uww q RU.tr.2
 have e6:=u2A q RU.tr.1
 have e2:=SFE q LN
 have e7:=DUV q LN
 have c7:=E1t q LN
 have d9:=GBl q LN
 have e8:=MyW q LN
 have e3:=SFF q LN
 have e9:=MyX q LN
 constructor
 .by_contra! KG
  exact R8F (z:=q) f0 c4 b9 c0 b0 b1 b2 (ugS q KG) c1 b3 c8 b4 d2 b5 b6 c2 b7 c9 b8
 .by_contra! KG
  exact R8G (z:=q) (E18 q LN) e0 d9 (FHE q LN) (CHF q LN) e1 c4 b9 c0 f1 b0 b1 d7 f2 b2 d1 (uf9 q KG) c1 b3 c8 c5 b4 b5 b6 d8 f3 c2 f4 d3 b7 c3 b8 d0 d4 c6 e2 e7 c7 d9 e6 f8
 .by_contra! KG
  exact R8H (z:=q) d6 c4 (AmE q KG) b9 c0 b0 b1 b2 c1 b3 c5 b4 d2 b5 b6 c2 b7 c9 b8 d5
 .by_contra! KG
  exact R8I (z:=q) e0 e1 c4 b9 c0 b0 b1 b2 (ugA q KG) c1 b3 c8 b4 b5 b6 c2 d3 b7 c3 b8 d0 d4 c6 e8 c7
 .by_contra! KG
  exact R8J (z:=q) (M72 q _s) _g (A0J q gate.AhO) c7 (Avh q gate.APS) c4 c8 d3 c3 d4 e2 (ALT q gate.AEZ) d6 b9 c0 b0 b1 b2 (ugL q KG) c1 b3 c5 b4 d2 b5 b6 c2 b7 b8 d0 c6
 .by_contra! KG
  exact R8K (z:=q) d0 _g d6 c4 b9 c0 b0 b1 b2 (ugK q KG) c1 b3 c5 b4 d2 b5 b6 c2 b7 c3 b8 d5
 .by_contra! KG
  exact R8L (z:=q) d7 d8 (OWH q _s) _g d6 c4 b9 c0 b0 b1 b2 (ugJ q KG) c1 b3 c5 b4 d2 b5 b6 c2 b7 c9 b8 d5
 .by_contra! KG
  exact R8M (z:=q) f5 (IbP q _s) d0 e3 e0 e1 c4 b9 c0 b0 b1 b2 d1 (ugC q KG) c1 b3 c8 b4 b5 b6 c2 d3 b7 c3 b8 d4 c6 e3 c7
 .by_contra! KG
  exact R8N (z:=q) d6 c4 b0 b1 d7 e4 b2 d1 (ugE q KG) b3 c5 b4 b5 b6 d8 e5 b7 c3 c9 b8 d5
 .by_contra! KG
  exact R1I (z:=q) f0 c4 b9 c0 b0 b1 d7 b2 d1 (ugB q KG) b3 b4 b5 b6 d8 b7 c3 c9 b8 c6
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  exact R8O (z:=q) (BfN q ARS) (BYn q AQ9) c4 (FHE q LN) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) e0 a9 e1 b9 c0 b0 b1 b2 (A4F q b.n3 ARS) c1 b3 c8 c5 b4 b5 b6 c2 f5 d3 f6 b7 c3 b8 d0 d4 c6 f7 e9 c7 d9
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  exact RWb (z:=q) c6 (Ijv q _s) d6 c4 b0 b1 d7 e4 b2 d1 (ugj q AMA) b3 c5 b4 b5 b6 d8 e5 b7 c3 c9 b8 d5
theorem SQX {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have BF1:=LN.ABP (by decide)
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=Aso q gate.AOL
 have d8:=ATK q gate.AAk
 have c0:=Bun q BF1
 have b0:=udf q b.NI
 have c1:=ue8 q r.r3
 have d2:=udr q b.Nh
 have d9:=ug9 q b.Tb
 have c2:=ud8 q r.r0
 have c3:=uen q r.r4
 have e9:=ueo q b.Ns
 have f0:=ueR q b.Oa
 have c4:=ueE q r.r6
 have b1:=umS q MG
 have f5:=uoQ q mn
 have b2:=uej q LN.cc
 have b3:=udW q r.dn
 have f1:=ujr q Ado
 have f9:=uf5 q r.tn
 have g1:=ugu q r.ht
 have d3:=udy q r.un
 have c5:=ufd q r.ha
 have c6:=ueb q LN.Kw
 have c7:=ufe q r.sn
 have b4:=um6 q MO
 have b5:=udX q b.p9
 have b6:=udY q b.Ox
 have e3:=uiN q b.Ox
 have d4:=ud3 q b.p8
 have e4:=ujf q b.PE
 have e5:=ueI q LN.xx
 have d5:=ueC q b.OY
 have f2:=ug5 q rfl
 have b7:=udh q b.n0
 have c8:=ueh q b.n1
 have c9:=udt q b.n3
 have b8:=HeZ q Mh
 have d0:=IlK q Mh
 have d6:=IlL q Mh
 have g3:=LW4 q Mh
 have d1:=Jnl q Mh
 have g6:=SI3 q Mh
 have e6:=M0H q Mh
 have e7:=M0T q Mh
 have b9:=uml q RU.tr.1
 have g7:=SFo q LN
 have f3:=JnT q LN
 have g8:=FWv q LN
 have d7:=u0O q LN
 constructor
 .by_contra! KG
  exact O8v (z:=q) (CWR q gate.CWW) (Dyv q LN) (EpT q LN) (EGM q LN) (GRU q LN) (LEN q LN) (Ah4 q gate.AMw) d5 d7 (ALT q gate.AEZ) b3 c9 d6 (Ijv q Mh) c0 f3 a9 d8 b0 c1 c2 c3 c4 b1 (AlP q mv.tn KG) b2 g1 d3 c5 c6 c7 b4 b5 b6 b7 c8 b8 d0 g6
 .by_contra! KG
  exact O8w (z:=q) d8 c0 b0 d2 e9 f0 b1 (ugb q KG) b2 b3 f1 c6 b4 b5 d4 f2 c8 c9 d0
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact O8x (z:=q) (u3s q ASk) (LGQ q Mh) (IbP q Mh) (OWN q bprices) (LGR q bprices) (LGS q bprices) (BYo q RU.tr.1) (Oxa q Mh) (LUs q Mh) (by change (q.LU+((-1)*q.KN+(-2)*q.La))<=0;dsimp only [q];linarith only [b.PE]) b9 (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (HX2 q LN) (CHF q LN) (Ijw q Mh) (uoP q b.r1) (uiy q b.r0) b6 (Ijv q Mh) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (LUa q Mh) d8 c0 b0 d2 d9 e9 f0 b1 f5 b2 b3 f1 f9 d3 c6 b4 b5 e3 d4 e4 e5 d5 f2 b7 c8 c9 b8 d0 d6 g3 d1 e6 e7 g7 f3 g8 d7 b9 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have BF1:=LN.ABP (by decide)
   have e8:=AYa q failB
   have c0:=Bun q BF1
   have b0:=udf q b.NI
   have c1:=ue8 q r.r3
   have d2:=udr q b.Nh
   have f4:=uz4 q r.r5
   have d9:=ug9 q b.Tb
   have c2:=ud8 q r.r0
   have c3:=uen q r.r4
   have c4:=ueE q r.r6
   have b1:=umS q MG
   have e0:=uft q AIg
   have b2:=uej q LN.cc
   have b3:=udW q r.dn
   have f7:=uiY q bound
   have f8:=uid q gm
   have e1:=uiE q gn
   have c5:=ufd q r.ha
   have g2:=ug3 q jn
   have e2:=uge q lm
   have c7:=ufe q r.sn
   have b4:=um6 q MO
   have b5:=udX q b.p9
   have b6:=udY q b.Ox
   have e3:=uiN q b.Ox
   have d4:=ud3 q b.p8
   have e4:=ujf q b.PE
   have e5:=ueI q LN.xx
   have d5:=ueC q b.OY
   have b7:=udh q b.n0
   have c8:=ueh q b.n1
   have c9:=udt q b.n3
   have b8:=HeZ q Mh
   have d0:=IlK q Mh
   have d6:=IlL q Mh
   have g4:=SHW q Mh
   have d1:=Jnl q Mh
   have g5:=SIx q Mh
   have e6:=M0H q Mh
   have e7:=M0T q Mh
   have b9:=uml q RU.tr.1
   have d7:=u0O q LN
   have g9:=SFp q LN
   have h0:=Myb q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   exact O8y (z:=q) (u3s q ASk) (Ayw q failB) (LGQ q Mh) (IbP q Mh) (LGR q bprices) (OWO q bprices) (LGS q bprices) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (GRT q LN) (At0 q bad3) (Cfu q r.r1) (uk5 q r.r7) (uf5 q r.tn) (Agu q failB) (BIZ q Aa6) (LUs q Mh) b9 (CHF q LN) (Ijw q Mh) (uoQ q (by have v75:=LN.mn;norm_num at v75;exact v75)) (LUa q Mh) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueb q LN.Kw) b9 (A6b q AYq) (ArN q bad6) (Aru q bad7) e8 c0 b0 c1 d2 f4 d9 c2 c3 c4 b1 e0 b2 b3 f7 f8 e1 c5 g2 e2 c7 b4 b5 b6 e3 d4 e4 e5 d5 b7 c8 c9 b8 d0 d6 g4 d1 g5 e6 e7 g9 h0 d7 b9
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have BF1:=LN.ABP (by decide)
   have e8:=AYa q failB
   have d8:=ATK q gate.AAk
   have c0:=Bun q BF1
   have b0:=udf q b.NI
   have c1:=ue8 q r.r3
   have c2:=ud8 q r.r0
   have c3:=uen q r.r4
   have c4:=ueE q r.r6
   have b1:=umS q MG
   have f6:=unh q r.bn
   have e0:=uft q AIg
   have b2:=uej q LN.cc
   have b3:=udW q r.dn
   have g0:=ulq q jt
   have d3:=udy q r.un
   have e1:=uiE q gn
   have c5:=ufd q r.ha
   have c6:=ueb q LN.Kw
   have e2:=uge q lm
   have c7:=ufe q r.sn
   have b4:=um6 q MO
   have b5:=udX q b.p9
   have b6:=udY q b.Ox
   have b7:=udh q b.n0
   have b8:=HeZ q Mh
   have d1:=Jnl q Mh
   by_contra! KG
   exact O8z (z:=q) (udt q b.n3) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (Ijw q Mh) e8 d8 c0 b0 c1 c2 c3 c4 b1 (ugM q KG) f6 e0 b2 b3 g0 d3 e1 c5 c6 e2 c7 b4 b5 b6 b7 b8 d1
theorem Syd {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,AAl] using Mh
 have _g:=BCf q gate.AP7
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have e4:=ALT q gate.AEZ
 have e0:=Avh q gate.APS
 have d1:=A5e q gate.ATI
 have e1:=ATK q gate.AAk
 have d9:=A4G q gate.AM3
 have c9:=B9J q AyG
 have c2:=udf q b.NI
 have c3:=udr q b.Nh
 have b0:=ueo q b.Ns
 have b1:=ueR q b.Oa
 have d5:=uiy q b.r0
 have d6:=uiz q b.r3
 have b2:=um5 q MG
 have c1:=unN q mn
 have d2:=uej q LN.cc
 have b3:=udW q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have b6:=um6 q MO
 have b7:=udX q b.p9
 have d7:=udY q b.Ox
 have c4:=ud3 q b.p8
 have d8:=uhS q b.PE
 have b8:=ueI q LN.xx
 have c5:=ueC q b.OY
 have d3:=ug5 q rfl
 have b9:=udh q b.n0
 have c6:=ueh q b.n1
 have c8:=udt q b.n3
 have c7:=O1H q _s
 have d4:=O1L q _s
 have e2:=SG3 q _s rfl
 have e3:=SJk q _s rfl
 have c0:=M0M q _s
 have d0:=M74 q _s
 constructor
 .by_contra! KG
  exact RWc (z:=q) b9 c8 (by change (-1)*q.dt<=0;norm_num[q]) (EX3 q _s) a8 e1 c9 c2 c3 b0 b1 b2 c1 (ugS q KG) b3 b4 b5 b6 b7 c4 b8 c5 d3 d4 e3 c0
 .by_contra! KG
  exact RWd (z:=q) d4 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 d9 c9 c2 c3 b0 b1 b2 c1 (uf9 q KG) b3 b4 b5 b6 b7 c4 b8 c5 d3 c7 e2 c0
 .by_contra! KG
  exact RWe (z:=q) e0 d1 (AmE q KG) c2 c3 b0 b1 b2 d2 b3 b4 b5 b6 b7 c4 b8 b9 c8 c0 d0
 .by_contra! KG
  exact RWf (z:=q) _g b9 c6 (by change (-1)*q.dt<=0;norm_num[q]) (EX3 q _s) d9 c9 c2 c3 b0 b1 b2 c1 (ugA q KG) b3 b4 b5 b6 b7 c4 b8 c5 c7 d4 c0
 .by_contra! KG
  exact RWg (z:=q) e0 c6 (EX3 q _s) (ALT q gate.AEZ) d1 c9 c2 c3 b0 b1 b2 c1 (ugL q KG) b3 b4 b5 b6 b7 c4 b8 c5 b9 c7 c0
 .by_contra! KG
  exact RWh (z:=q) c9 c7 (EX3 q _s) d1 c2 c3 b0 b1 b2 (ugK q KG) d2 b3 b4 b5 b6 b7 c4 b8 c5 b9 c6 c0 d0
 .by_contra! KG
  exact RWi (z:=q) d1 c9 c8 (EX3 q _s) e0 c2 c3 b0 b1 b2 c1 (ugJ q KG) b3 b4 b5 b6 b7 c4 b8 c5 d3 b9 c7 e3 c0 d0
 .by_contra! KG
  exact RWj (z:=q) _g c1 b9 c6 (by change (-1)*q.dt<=0;norm_num[q]) (EX3 q _s) (D1b q LN) c9 a9 d9 c2 c3 b0 b1 b2 (ugC q KG) d2 b3 b4 b5 b6 b7 c4 b8 c5 d3 c7 d4 e2 c0
 .by_contra! KG
  exact RWk (z:=q) d1 b0 b1 d5 d6 b2 c1 (ugE q KG) b3 b4 b5 b6 b7 d7 d8 b8 b9 c6 c8 c0 d0
 .by_contra! KG
  exact R1J (z:=q) e1 b0 b1 d5 d6 b2 c1 (ugB q KG) b3 b4 b5 b6 b7 d7 d8 b8 b9 c6 c8 c0
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  exact RWl (z:=q) (B9C q AQd) _g (EX3 q _s) e1 d2 (D1a q LN) d9 c9 c2 c3 b0 b1 b2 c1 (Atx q b.n3 AQd) b3 b4 b5 b6 b7 c4 c5 b9 c6 c7
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  exact RWm (z:=q) d1 b0 b1 d5 d6 b2 c1 (ugj q AMA) b3 b4 b5 b6 b7 d7 d8 b8 b9 c6 c8 c0 d0
theorem SQY {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AyG:=LN.AyG (by decide)
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have f3:=Ac7 q gate.AMo
 have c9:=ATK q gate.AAk
 have d9:=B9J q AyG
 have b0:=udf q b.NI
 have b7:=ue8 q r.r3
 have c7:=udr q b.Nh
 have b8:=ud8 q r.r0
 have d0:=uen q r.r4
 have e1:=ueo q b.Ns
 have e2:=ueR q b.Oa
 have b9:=ueE q r.r6
 have b1:=um5 q MG
 have c0:=unN q mn
 have b2:=udW q r.dn
 have e6:=ujr q Ado
 have c1:=udy q r.un
 have d2:=ufd q r.ha
 have d4:=ufe q r.sn
 have b3:=um6 q MO
 have b4:=udX q b.p9
 have c2:=udY q b.Ox
 have c8:=ud3 q b.p8
 have b5:=ueI q LN.xx
 have b6:=ueC q b.OY
 have f0:=ug5 q rfl
 have c3:=udh q b.n0
 have c4:=ueh q b.n1
 have c5:=udt q b.n3
 have f1:=SI6 q Mh
 have d5:=M0M q Mh
 have d6:=Mzf q Mh
 have c6:=Jn9 q Mh
 have d7:=SJT q Mh
 constructor
 .by_contra! KG
  exact Oy9 (z:=q) (Ah4 q gate.AMw) (BW6 q gate.AfW) (uej q LN.cc) b2 (D1a q LN) (ALT q gate.AEZ) c0 c5 (EX3 q Mh) d9 (by change (4*q.dt+(q.Lr+(-1)*q.x8))<=0;dsimp only [q];linarith only [mv.ht]) (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (OxF q Mh) a9 f3 c9 b0 b7 b8 d0 b9 b1 (AlP q mv.tn KG) c1 d2 d4 b3 b4 c2 b5 b6 c3 c4 f1 d5 d7
 .by_contra! KG
  exact OzA (z:=q) c9 b0 c7 e1 e2 b1 c0 (ugb q KG) b2 c1 b3 b4 c8 b5 b6 c4 c5 d5 d7
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact OzB (z:=q) (LUb q Mh) (JtL q Mh) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (EX3 q Mh) (Oxr q Mh) (BMG q RU.tr.2) (D1b q LN) a8 c9 d9 b0 c7 e1 e2 b1 c0 b2 e6 c1 b3 b4 c8 b5 b6 f0 c4 c5 d5 d6 c6 d7 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AyG:=LN.AyG (by decide)
   have e0:=AYa q failB
   have f4:=D1r q SP.size
   have d9:=B9J q AyG
   have b0:=udf q b.NI
   have b7:=ue8 q r.r3
   have c7:=udr q b.Nh
   have b8:=ud8 q r.r0
   have b9:=ueE q r.r6
   have b1:=um5 q MG
   have c0:=unN q mn
   have d1:=uft q AIg
   have b2:=udW q r.dn
   have e4:=uiY q bound
   have e5:=uid q gm
   have e9:=ug3 q jn
   have d3:=uge q lm
   have b3:=um6 q MO
   have b4:=udX q b.p9
   have c2:=udY q b.Ox
   have c8:=ud3 q b.p8
   have b5:=ueI q LN.xx
   have b6:=ueC q b.OY
   have c3:=udh q b.n0
   have c4:=ueh q b.n1
   have d6:=Mzf q Mh
   have c6:=Jn9 q Mh
   have d8:=JtL q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   exact OzC (z:=q) (ug9 q b.Tb) (ueo q b.Ns) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (A6b q AYq) (ArN q bad6) (M74 q Mh) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (by change ((-1)*q.ix+q.sl)<=0;dsimp only [q];linarith only [mv.si]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (LUb q Mh) (uiy q b.r0) (DPl q RU.tr.1) (At0 q bad3) e0 f4 d9 b0 b7 c7 b8 b9 b1 c0 d1 b2 e4 e5 e9 d3 b3 b4 c2 c8 b5 b6 c3 c4 d6 c6 d8
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have a8:=A0M q gate.AZF
   have e0:=AYa q failB
   have c9:=ATK q gate.AAk
   have b0:=udf q b.NI
   have b7:=ue8 q r.r3
   have b8:=ud8 q r.r0
   have d0:=uen q r.r4
   have b9:=ueE q r.r6
   have b1:=um5 q MG
   have d1:=uft q AIg
   have e3:=uej q LN.cc
   have b2:=udW q r.dn
   have e7:=ulq q jt
   have c1:=udy q r.un
   have e8:=uiE q gn
   have d2:=ufd q r.ha
   have d3:=uge q lm
   have d4:=ufe q r.sn
   have b3:=um6 q MO
   have b4:=udX q b.p9
   have c2:=udY q b.Ox
   have b5:=ueI q LN.xx
   have b6:=ueC q b.OY
   have c3:=udh q b.n0
   have c5:=udt q b.n3
   have f2:=SJl q Mh
   have c6:=Jn9 q Mh
   have d8:=JtL q Mh
   by_contra! KG
   exact OzD (z:=q) (Ac7 q gate.AMo) (ALT q gate.AEZ) (B9J q AyG) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [SP.low]) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) a8 e0 c9 b0 b7 b8 d0 b9 b1 (ugM q KG) d1 e3 b2 e7 c1 e8 d2 d3 d4 b3 b4 c2 b5 b6 c3 c5 f2 c6 d8
theorem O4T {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,AAl] using Mh
 have _g:=BCf q gate.AP7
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
 have Azf:=LN.Azf (by decide)
 have e9:=ALT q gate.AEZ
 have d2:=A5e q gate.ATI
 have e4:=ATK q gate.AAk
 have d7:=A4G q gate.AM3
 have c5:=Buo q Azf
 have b8:=udf q b.NI
 have b9:=udr q b.Nh
 have e5:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have b1:=ueR q b.Oa
 have d3:=uiy q b.r0
 have e0:=uiz q b.r3
 have b2:=um2 q MG
 have c6:=upi q mn
 have c0:=uej q LN.cc
 have b3:=udW q (le_refl 0)
 have c3:=uf5 q (le_refl 0)
 have c9:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have d4:=ueb q LN.Kw
 have b5:=um6 q MO
 have b6:=udX q b.p9
 have d5:=udY q b.Ox
 have e6:=uiN q b.Ox
 have c1:=ud3 q b.p8
 have e7:=ujf q b.PE
 have d6:=uhS q b.PE
 have c7:=ueC q b.OY
 have b7:=udh q b.n0
 have c4:=ueh q b.n1
 have c8:=udt q b.n3
 have c2:=Js9 q _s
 have d0:=M73 q _s
 have d1:=JtO q _s
 have e8:=uwv q shift
 have e1:=u2A q RU.tr.1
 have e2:=DUU q RU.tr.1
 have d8:=SFG q LN
 have d9:=DUT q LN
 have e3:=JnP q RU.tr.2
 constructor
 .by_contra! KG
  exact RWn (z:=q) e4 b8 b9 b0 b1 b2 (ugS q KG) c0 b3 c3 b4 b5 b6 c1 c7 b7 c8 d1
 .by_contra! KG
  exact RWo (z:=q) _g (GXf q _s) d7 c5 b8 b9 e5 b0 b1 d3 b2 c6 (uf9 q KG) c0 b3 c3 b4 b5 b6 d5 e6 c1 e7 d6 c7 b7 c4 c2 e8 e2 d8 d9 e1 e3
 .by_contra! KG
  exact RWp (z:=q) d2 (AmE q KG) b8 b9 b0 b1 b2 c0 b3 c9 b4 b5 b6 c1 c7 b7 c8 d0 d1
 .by_contra! KG
  exact RWq (z:=q) d7 c5 b8 b9 b0 b1 b2 (ugA q KG) c0 b3 c3 b4 d4 b5 b6 c1 b7 c2 d1
 .by_contra! KG
  exact RWr (z:=q) (M73 q _s) (BJq q gate.AY1) (A0J q gate.AhO) (Avh q gate.APS) c6 c7 (GXf q _s) (Cfv q LN) (ALT q gate.AEZ) d2 c5 b8 b9 b0 b1 b2 (ugL q KG) c0 b3 c3 b4 d4 b5 b6 c1 b7 c4 c2
 .by_contra! KG
  exact RWs (z:=q) (BJq q gate.AY1) d2 c5 b8 b9 b0 b1 b2 (ugK q KG) c0 b3 c9 b4 d4 b5 b6 c1 b7 c4 c2 d0
 .by_contra! KG
  exact RWt (z:=q) d2 b8 b9 b0 b1 b2 (ugJ q KG) c0 b3 c9 b4 b5 b6 c1 c7 b7 c8 d0 d1
 .by_contra! KG
  exact RWu (z:=q) d7 c5 b8 b9 b0 b1 b2 (ugC q KG) c0 b3 c3 b4 d4 b5 b6 c1 b7 c2 d1
 .by_contra! KG
  exact RWv (z:=q) d2 c5 b0 b1 d3 e0 b2 c6 (ugE q KG) b3 c9 b4 b5 b6 d5 d6 b7 c4 c8 c2 d0
 .by_contra! KG
  exact R1K (z:=q) e4 c5 b8 b9 b0 b1 d3 b2 c6 (ugB q KG) b3 c3 b4 b5 b6 d5 b7 c4 c8 c2
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  exact RWw (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (ug5 q rfl) (BJo q gate.A5f) (OWb q rfl rfl (by simpa only [q,AAl] using spprices)) (OWc q rfl rfl (by simpa only [q,AAl] using spprices)) (GXf q _s) (A4F q b.n3 ARS) (Aso q gate.AOL) (OxA q (by simpa only [q,AAl] using spprices)) _g (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d7 c5 b8 b9 b0 b1 b2 c6 (Atx q b.n3 AQd) c0 b3 c3 b4 b5 b6 c1 c7 b7 c4 c2 d8 d9
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  exact RWx (z:=q) d2 c5 b0 b1 d3 e0 b2 c6 (ugj q AMA) b3 c9 b4 b5 b6 d5 d6 b7 c4 c8 c2 d0
theorem SQZ {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Azf:=LN.Azf (by decide)
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f8:=ALT q gate.AEZ
 have e0:=ATK q gate.AAk
 have e1:=Buo q Azf
 have b0:=udf q b.NI
 have b8:=ue8 q r.r3
 have c7:=udr q b.Nh
 have b9:=ud8 q r.r0
 have c0:=uen q r.r4
 have e2:=ueo q b.Ns
 have e3:=ueR q b.Oa
 have d1:=ueE q r.r6
 have b1:=um2 q MG
 have c1:=uej q LN.cc
 have b2:=udW q r.dn
 have e8:=ujr q Ado
 have e4:=uf5 q r.tn
 have f0:=ugu q r.ht
 have c2:=udy q r.un
 have d3:=ufd q r.ha
 have d4:=ueb q LN.Kw
 have d6:=ufe q r.sn
 have b3:=um6 q MO
 have b4:=udX q b.p9
 have c8:=udY q b.Ox
 have c9:=ud3 q b.p8
 have c3:=ueI q LN.xx
 have b6:=ueC q b.OY
 have f4:=ug5 q rfl
 have b7:=udh q b.n0
 have c4:=ueh q b.n1
 have b5:=udt q b.n3
 have d7:=LW9 q Mh
 have d8:=Js9 q Mh
 have c5:=Jn5 q Mh
 have c6:=Joc q Mh
 have d0:=FWw q LN
 constructor
 .by_contra! KG
  exact OzE (z:=q) e3 (BW6 q gate.AfW) (CRB q gate.CRF) (CWR q gate.CWW) (OWd q Mh) (OWe q Mh) (LGa q Mh) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (Fj2 q LN) (Ah4 q gate.AMw) (GXf q Mh) b6 d0 (ALT q gate.AEZ) e1 b0 b8 b9 c0 d1 b1 (AlP q mv.tn KG) c1 b2 f0 c2 d3 d4 d6 b3 b4 c8 b7 c4 b5 d8
 .by_contra! KG
  exact OzF (z:=q) e0 e1 b0 c7 e2 e3 b1 (ugb q KG) c1 b2 e4 c2 d4 b3 b4 c9 c4 b5 d8
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact OzG (z:=q) (ug9 q b.Tb) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (GXf q Mh) (uiy q b.r0) (upi q (by have hv:=LN.mn;norm_num at hv;exact hv)) c8 (LVT q Mh) (Oxt q Mh) (BO5 q RU.tr.1) (Fn1 q LN) (LUc q Mh) e1 b0 c7 e2 e3 b1 c1 b2 e8 e4 c2 d4 b3 b4 c9 c3 b6 f4 b7 c4 b5 d7 d8 c5 c6 d0 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have d9:=AYa q failB
   have b0:=udf q b.NI
   have b8:=ue8 q r.r3
   have c7:=udr q b.Nh
   have b9:=ud8 q r.r0
   have c0:=uen q r.r4
   have b1:=um2 q MG
   have d2:=uft q AIg
   have c1:=uej q LN.cc
   have b2:=udW q r.dn
   have e6:=uiY q bound
   have e7:=uid q gm
   have f2:=ug3 q jn
   have f3:=umJ q ln
   have d5:=uge q lm
   have b3:=um6 q MO
   have b4:=udX q b.p9
   have c9:=ud3 q b.p8
   have c3:=ueI q LN.xx
   have b6:=ueC q b.OY
   have b7:=udh q b.n0
   have c4:=ueh q b.n1
   have b5:=udt q b.n3
   have d7:=LW9 q Mh
   have f5:=SI2 q Mh
   have f6:=SJb q Mh
   have c5:=Jn5 q Mh
   have c6:=Joc q Mh
   have d0:=FWw q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   exact OzH (z:=q) (u3s q ASk) (Agu q failB) (Ayw q failB) (LGa q Mh) (OWf q bprices) (CG1 q mv.AAS.fst) (BIb q RU.tr.2) (ueR q b.Oa) (CUN q RU.tr.2) (DUT q LN) (LVT q Mh) (BO5 q RU.tr.1) (ug9 q b.Tb) (A6b q AYq) (Js9 q Mh) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (LUc q Mh) (ueE q r.r6) (upi q (by have v75:=LN.mn;norm_num at v75;exact v75)) (udY q b.Ox) (Buo q Azf) (uf5 q r.tn) (OxG q Mh) (JtO q Mh) (ujr q Ado) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (by change ((-1)*q.ix+q.sl)<=0;dsimp only [q];linarith only [mv.si]) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (DPl q RU.tr.1) (At0 q bad3) (ArN q bad6) (Aru q bad7) d9 b0 b8 c7 b9 c0 b1 d2 c1 b2 e6 e7 f2 f3 d5 b3 b4 c9 c3 b6 b7 c4 b5 d7 f5 f6 c5 c6 d0
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have d9:=AYa q failB
   have e0:=ATK q gate.AAk
   have b0:=udf q b.NI
   have b8:=ue8 q r.r3
   have b9:=ud8 q r.r0
   have c0:=uen q r.r4
   have d1:=ueE q r.r6
   have b1:=um2 q MG
   have e5:=upi q mn
   have d2:=uft q AIg
   have b2:=udW q r.dn
   have e9:=ulq q jt
   have c2:=udy q r.un
   have f1:=uiE q gn
   have d3:=ufd q r.ha
   have d5:=uge q lm
   have d6:=ufe q r.sn
   have b3:=um6 q MO
   have b4:=udX q b.p9
   have c8:=udY q b.Ox
   have c3:=ueI q LN.xx
   have b6:=ueC q b.OY
   have b7:=udh q b.n0
   have b5:=udt q b.n3
   have c5:=Jn5 q Mh
   have f7:=JtO q Mh
   have c6:=Joc q Mh
   by_contra! KG
   exact OzI (z:=q) d9 e0 b0 b8 b9 c0 d1 b1 e5 (ugM q KG) d2 b2 e9 c2 f1 d3 d5 d6 b3 b4 c8 c3 b6 b7 b5 c5 f7 c6
theorem PeV {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,AAl] using Mh
 have _g:=Avh q gate.APS
 have _g0:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CLy rfl).2
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have f6:=Ac7 q gate.AMo
 have f7:=ALT q gate.AEZ
 have d7:=A5e q gate.ATI
 have f3:=BCf q gate.AP7
 have e6:=ATK q gate.AAk
 have e8:=A4G q gate.AM3
 have c4:=udf q b.NI
 have c5:=udr q b.Nh
 have e9:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have b1:=ueR q b.Oa
 have d2:=uiy q b.r0
 have b2:=umC q MG
 have d8:=uon q mn
 have e2:=uoP q b.r1
 have e3:=uiz q b.r3
 have d3:=upJ q AvK
 have c6:=uej q LN.cc
 have b3:=udW q (le_refl 0)
 have c9:=uf5 q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have b8:=ueb q LN.Kw
 have b6:=um6 q MO
 have b7:=udX q b.p9
 have d4:=udY q b.Ox
 have c7:=ud3 q b.p8
 have f0:=ujf q b.PE
 have e4:=uhS q b.PE
 have c8:=ueI q LN.xx
 have d9:=ueC q b.OY
 have b9:=ug5 q rfl
 have c0:=udh q b.n0
 have d0:=ueh q b.n1
 have d1:=udt q b.n3
 have e0:=It2 q _s
 have f1:=LW0 q _s
 have c1:=SHl q _s rfl
 have f4:=SG4 q (by simpa only [q,AAl] using spprices) rfl
 have d5:=M7t q _s
 have e5:=Myo q _s
 have c2:=Jnq q _s
 have d6:=Mzk q _s
 have c3:=Job q _s
 have f5:=uml q RU.tr.1
 have f2:=uqG q RU.tr.1
 have e1:=IBa q LN
 have e7:=u7N q LN
 constructor
 .by_contra! KG
  exact RWy (z:=q) (DEx q _s) a8 e6 c4 c5 b0 b1 b2 (ugS q KG) c6 b3 b4 b5 b8 b6 b7 c7 c8 b9 d1 c1 c2 c3
 .by_contra! KG
  exact RWz (z:=q) (HZL q _s) (DEx q _s) a9 f3 c4 c5 e9 b0 b1 d2 b2 e2 (uf9 q KG) c6 b3 c9 b4 b5 b8 b6 b7 d4 c7 f0 c8 d9 b9 c0 d0 e0 c1 c3 e1 f5
 .by_contra! KG
  exact RW0 (z:=q) _g (DEx q _s) d7 (AmE q KG) c4 c5 b0 b1 b2 c6 b3 b4 b5 b8 b6 b7 c7 b9 c0 d1 c1 c2 d6
 .by_contra! KG
  exact RW1 (z:=q) (FXG q _s) (uwt q LN) b8 d9 c0 e0 c9 c2 (DEx q _s) f7 (CWp q LN) a9 e6 e8 c4 c5 b0 b1 b2 (ugA q KG) c6 b3 b4 b5 b6 b7 c7 c8 b9 f1 c1 d5 c3
 .by_contra! KG
  exact RW2 (z:=q) (LW0 q _s) (HZL q _s) (Ah4 q gate.AMw) (A0J q gate.AhO) c2 (DEx q _s) (EXw q LN) _g c9 d9 d3 (FXG q _s) e1 _g0 d7 c4 c5 b0 b1 b2 (ugL q KG) c6 b3 b4 b5 b8 b6 b7 c7 c8 c0 d0 d5 c3
 .by_contra! KG
  exact RW3 (z:=q) _g c8 c3 (DEx q _s) d7 c4 c5 b0 b1 b2 (ugK q KG) c6 b3 b4 b5 b8 b6 b7 c7 b9 c0 c1 d5 c2 d6
 .by_contra! KG
  exact RW4 (z:=q) _g (DEx q _s) d7 c4 c5 b0 b1 b2 (ugJ q KG) c6 b3 b4 b5 b8 b6 b7 c7 b9 c0 d1 c1 c2 d6
 .by_contra! KG
  exact RW5 (z:=q) e5 (DEx q _s) a9 _g0 e6 e8 c4 c5 b0 b1 b2 (ugC q KG) c6 b3 c9 b4 b5 b8 b6 b7 c7 c8 b9 c0 e0 f1 c1 d5 c2 c3 e7
 .by_contra! KG
  exact RW6 (z:=q) d3 b8 c2 c3 (DEx q _s) d7 b0 b1 d2 b2 d8 e3 (ugE q KG) b3 b4 b5 b6 b7 d4 e4 b9 c0 d0 d1 c1 d6
 .by_contra! KG
  exact R1L (z:=q) e2 d3 c9 c2 c3 (DEx q _s) f6 e6 b0 b1 d2 b2 d8 e3 (ugB q KG) b3 b4 b5 b6 b7 d4 e4 b9 c0 d0 d1 c1
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  exact RW7 (z:=q) f3 (FXG q _s) (BfN q ARS) (BYn q AQ9) (BrY q gate.Asj) (HZL q _s) (Oxy q _s) e5 (DEx q _s) (EXw q LN) (CWp q LN) (Cp6 q LN) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d8 a9 e8 c4 c5 e9 b0 b1 d2 b2 e2 d3 (A4F q b.n3 ARS) (Atx q b.n3 AQd) c6 b3 c9 b4 b5 b8 b6 b7 d4 c7 f0 c8 d9 b9 c0 d0 e0 c1 f4 c3 e7 f2
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  exact RW8 (z:=q) c6 c9 d9 (Epe q gate.Epq) (IbD q gate.Ibx) (BmF q gate.BmK) (OKS q LN) (EVg q LN) (Cpp q LN) c8 c2 (HZL q _s) (BJq q gate.AY1) (DEx q _s) (CWp q LN) b8 _g d0 d1 (FXG q _s) e1 d7 b0 b1 d2 b2 d8 e3 d3 (ugj q AMA) b3 b4 b5 b6 b7 d4 e4 b9 c0 c1 d5 e5 d6 c3
theorem O2M {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have DIO:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  .exact .inl h
  .rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   .exact .inr (.inr (.inl z0))
   .exact .inr (.inr (.inr (.inr (LN.Epr rfl h z0))))
   .exact .inr (.inr (.inr (.inl z0)))
  .exact .inr (.inl h)
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have f1:=Ac7 q gate.AMo
 have g2:=ALT q gate.AEZ
 have e7:=ATK q gate.AAk
 have b0:=udf q b.NI
 have d3:=ue8 q r.r3
 have b8:=udr q b.Nh
 have c2:=ud8 q r.r0
 have d4:=uen q r.r4
 have c9:=ueo q b.Ns
 have d0:=ueR q b.Oa
 have d5:=ueE q r.r6
 have b9:=umC q MG
 have f2:=unh q r.bn
 have b1:=uej q LN.cc
 have b2:=udW q r.dn
 have f5:=ujr q Ado
 have e8:=uf5 q r.tn
 have c3:=ugu q r.ht
 have c4:=udy q r.un
 have f6:=ufd q r.ha
 have b3:=ueb q LN.Kw
 have f7:=ufe q r.sn
 have b4:=um6 q MO
 have b5:=udX q b.p9
 have e0:=udY q b.Ox
 have c0:=ud3 q b.p8
 have b6:=ueI q LN.xx
 have c5:=ueC q b.OY
 have f8:=ug5 q rfl
 have c1:=udh q b.n0
 have e1:=ueh q b.n1
 have c6:=udt q b.n3
 have d1:=It2 q Mh
 have e2:=LW7 q Mh
 have b7:=FXG q Mh
 have e9:=Myo q Mh
 have e3:=Jnq q Mh
 have e4:=Myw q Mh
 have f9:=Mzk q Mh
 have f0:=SJ1 q Mh
 have c7:=JoW q Mh
 have e5:=JtN q Mh
 have c8:=Job q Mh
 have d2:=uwt q LN
 have g0:=u4R q DIO
 have g1:=u4S q LN
 constructor
 .by_contra! KG
  exact OzJ (z:=q) g2 b6 d1 c8 b2 c5 (DEx q Mh) d2 f1 e7 b0 d3 c2 d4 d5 b9 (AlP q mv.tn KG) b1 c3 c4 f6 b3 f7 b4 b5 e0 c1 e1 c6 b7 f0
 .by_contra! KG
  exact OzK (z:=q) e8 c5 (DEx q Mh) a8 e7 b0 b8 c9 d0 (ugb q KG) b1 b2 c4 b3 b4 b5 c0 b6 e1 c6 b7 e9 f0 c8
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact OzL (z:=q) a8 a9 f1 (ALT q gate.AEZ) e7 b0 b8 c9 d0 b9 f2 b1 b2 f5 e8 c4 b3 b4 b5 c0 b6 c5 f8 c1 e1 c6 d1 e2 b7 e9 e3 e4 f9 c7 e5 c8 d2 g0 g1 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have a9:=Aso q gate.AOL
   have e6:=AYa q failB
   have b0:=udf q b.NI
   have d3:=ue8 q r.r3
   have b8:=udr q b.Nh
   have c2:=ud8 q r.r0
   have d4:=uen q r.r4
   have d5:=ueE q r.r6
   have b9:=umC q MG
   have d6:=uft q AIg
   have b1:=uej q LN.cc
   have b2:=udW q r.dn
   have f3:=uiY q bound
   have f4:=uid q gm
   have c3:=ugu q r.ht
   have d7:=uiE q gn
   have d8:=ug3 q jn
   have b3:=ueb q LN.Kw
   have d9:=uge q lm
   have b4:=um6 q MO
   have b5:=udX q b.p9
   have e0:=udY q b.Ox
   have c0:=ud3 q b.p8
   have b6:=ueI q LN.xx
   have c5:=ueC q b.OY
   have c1:=udh q b.n0
   have c6:=udt q b.n3
   have e2:=LW7 q Mh
   have b7:=FXG q Mh
   have e4:=Myw q Mh
   have c7:=JoW q Mh
   have e5:=JtN q Mh
   have c8:=Job q Mh
   have d2:=uwt q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   exact OzM (z:=q) (ug9 q mv.core.uii.Tb) (ueR q mv.core.uii.Oa) (ufd q mv.ha) (ufe q mv.sn) (uiN q mv.core.uii.Ox) (uhS q mv.core.uii.PE) (OWG q Mh) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (EVg q LN) (Cpp q LN) (BYo q RU.tr.1) (BIb q RU.tr.2) (LEm q LN) (B9U q bad1) (umJ q ln) (Agu q failB) (CWa q bad9) (Bxw q bad11) (DEx q Mh) (BrY q gate.Asj) (ErI q LN) (Fn4 q LN) (Cp6 q LN) (ATK q gate.AAk) (OxH q Mh) (Fnv q LN) (BLA q bad5) (At0 q bad3) (CRq q lY) a9 e6 b0 d3 b8 c2 d4 d5 b9 d6 b1 b2 f3 f4 c3 d7 d8 b3 d9 b4 b5 e0 c0 b6 c5 c1 c6 e2 b7 e4 c7 e5 c8 d2
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have a8:=A0M q gate.AZF
   have e6:=AYa q failB
   have b0:=udf q b.NI
   have b8:=udr q b.Nh
   have c2:=ud8 q r.r0
   have c9:=ueo q b.Ns
   have d0:=ueR q b.Oa
   have b9:=umC q MG
   have d6:=uft q AIg
   have b1:=uej q LN.cc
   have b2:=udW q r.dn
   have c3:=ugu q r.ht
   have c4:=udy q r.un
   have d7:=uiE q gn
   have d8:=ug3 q jn
   have b3:=ueb q LN.Kw
   have d9:=uge q lm
   have b4:=um6 q MO
   have b5:=udX q b.p9
   have c0:=ud3 q b.p8
   have b6:=ueI q LN.xx
   have c1:=udh q b.n0
   have d1:=It2 q Mh
   have b7:=FXG q Mh
   have e3:=Jnq q Mh
   have c7:=JoW q Mh
   by_contra! KG
   exact OzN (z:=q) (ue8 q r.r3) (JtN q Mh) (ALT q gate.AEZ) (uen q r.r4) (ueE q r.r6) (udY q b.Ox) (M7t q Mh) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) a8 e6 b0 b8 c2 c9 d0 b9 (ugM q KG) d6 b1 b2 c3 c4 d7 d8 b3 d9 b4 b5 c0 b6 c1 d1 b7 e3 c7
end ProximityPrize.SubmissionBinaryLower.ucl
