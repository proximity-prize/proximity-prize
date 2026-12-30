import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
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
theorem O4f {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using spprices
 have _g:=BJq q gate.AY1
 have _g0:=Avh q gate.APS
 have _g1:=Ah4 q gate.AMw
 have _g2:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Azf:=LN.Azf (by decide)
 have a9:=Aso q gate.AOL
 have f3:=Ac7 q gate.AMo
 have f5:=ALT q gate.AEZ
 have d7:=A5e q gate.ATI
 have d9:=BCf q gate.AP7
 have e8:=ATK q gate.AAk
 have e1:=A4G q gate.AM3
 have d0:=Buo q Azf
 have b9:=udf q b.NI
 have c0:=udr q b.Nh
 have f1:=ug9 q b.Tb
 have b0:=ueo q b.Ns
 have b8:=ueR q b.Oa
 have c5:=uiy q b.r0
 have f4:=uoP q b.r1
 have e4:=uiz q b.r3
 have b5:=um2 q MG
 have c1:=upi q mn
 have c9:=uej q LN.cc
 have b1:=udW q (le_refl 0)
 have c6:=uf5 q (le_refl 0)
 have d1:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have c3:=ueb q LN.Kw
 have b6:=udX q b.p9
 have c7:=udY q b.Ox
 have e5:=uiN q b.Ox
 have d2:=ud3 q b.p8
 have f2:=ujf q b.PE
 have e6:=uhS q b.PE
 have b3:=ueI q LN.xx
 have c2:=ueC q b.OY
 have d3:=ug5 q rfl
 have e7:=uqA q b.hz
 have b7:=udh q b.n0
 have d6:=ueh q b.n1
 have c8:=udt q b.n3
 have b4:=HZ0 q _s
 have c4:=LXE q _s
 have d4:=SIA q _s rfl
 have d5:=IE2 q _s
 have e2:=M0K q _s
 have e0:=DUT q LN
 have e9:=uvs q RU.tr.1
 have e3:=u0M q RU.tr.2
 have d8:=JnR q LN
 have f0:=SE0 q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzi (z:=q) e8 b9 c0 b0 b8 b5 c1 (ugS q KG) b1 c6 b2 c3 (uer q MO pos) b6 d2 b3 c2 c8 b4 e2
  .exact Rzj (z:=q) e8 d0 b9 c0 b0 b8 c5 (ugS q KG) c9 b1 c6 b2 c3 (ues q MO neg) b6 c7 b3 c2 c8 b4 e2
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzk (z:=q) c5 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c7 (DzG q LN) d9 e3 a9 e1 d0 b9 c0 f1 b0 b8 f4 b5 c1 (uf9 q KG) c9 b1 c6 b2 (uer q MO pos) b6 (jF q pos) e5 d2 f2 b3 c2 d3 b7 d6 b4 d4 d8 e0 e9 e3
  .exact Rzl (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) d9 a9 e1 d0 b9 c0 b0 b8 c5 b5 (uf9 q KG) c9 b1 c6 d1 b2 (ues q MO neg) b6 c7 b3 c2 d3 b7 d6 b4 d4 f0
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzn (z:=q) d7 (AmE q KG) b9 c0 b0 b5 c1 b1 d1 b2 (uer q MO pos) b6 (jF q pos) d2 b3 c2 b7 c8 b4 c4 d5
  .exact Rzo (z:=q) d7 (AmE q KG) b9 c0 b0 b8 c5 b5 c1 b1 d1 b2 (ues q MO neg) b6 c7 b3 c2 b7 c8 b4 c4 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzp (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) d3 (Fj2 q LN) e1 b8 c9 e5 c2 (Dam q _s) (usA q RU.tr.2) (u2A q RU.tr.1) (Cfv q LN) e0 d9 d0 b9 c0 b0 b5 c1 (ugA q KG) b1 c6 b2 c3 (uer q MO pos) b6 (jF q pos) d2 b3 b7 b4 c4
  .exact Rzq (z:=q) a9 b5 c1 e7 (Dam q _s) (Cfv q LN) d9 d0 b9 c0 b0 b8 c5 (ugA q KG) c9 b1 c6 b2 c3 (ues q MO neg) b6 c7 b3 c2 b7 b4 c4
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzr (z:=q) (IE2 q _s) (A0J q gate.AhO) _g1 _g c2 d8 _g0 d0 c9 d6 _g2 d7 b9 c0 b0 b8 b5 c1 (ugL q KG) b1 c6 b2 c3 (uer q MO pos) b6 d2 b3 d3 b7 b4 c4 d4
  .exact Rzs (z:=q) (IE2 q _s) (A0J q gate.AhO) _g1 _g b5 d8 _g0 d0 d6 _g2 d7 b9 c0 b0 b8 c5 (ugL q KG) c9 b1 c6 b2 c3 (ues q MO neg) b6 c7 b3 c2 d3 b7 b4 c4 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzt (z:=q) c3 (Dam q _s) _g d7 b9 c0 b0 b5 c1 (ugK q KG) b1 d1 b2 (uer q MO pos) b6 (jF q pos) d2 b3 c2 b7 c8 b4 c4 d5
  .exact Rzu (z:=q) c3 (Dam q _s) _g d7 b9 c0 b0 b8 c5 b5 c1 (ugK q KG) b1 d1 b2 (ues q MO neg) b6 c7 b3 c2 b7 c8 b4 c4 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzv (z:=q) _g0 c3 (Dam q _s) d7 b9 c0 b0 b5 c1 (ugJ q KG) b1 d1 b2 (uer q MO pos) b6 (jF q pos) d2 b3 c2 b7 c8 b4 c4 d5
  .exact Rzw (z:=q) _g0 c3 (Dam q _s) d7 b9 c0 b0 b8 c5 b5 c1 (ugJ q KG) b1 d1 b2 (ues q MO neg) b6 c7 b3 c2 b7 c8 b4 c4 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rzy (z:=q) c6 (Dam q _s) b8 d9 d0 f0 e1 b9 c0 b0 b5 c1 (ugC q KG) b1 d1 b2 c3 (uer q MO pos) b6 (jF q pos) d2 b3 c2 b7 b4 c4
  .exact Rzz (z:=q) c6 (Dam q _s) d9 d0 d8 e1 b9 c0 b0 b8 c5 b5 (ugC q KG) c9 b1 d1 b2 c3 (ues q MO neg) b6 c7 b3 c2 b7 b4 c4
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rz0 (z:=q) d6 c4 d5 d7 d0 b0 b8 c5 b5 c1 (ugE q KG) b1 b2 c3 (uer q MO pos) b6 (jF q pos) c7 b3 d3 b7 c8 b4 d4 e2
  .exact Rz1 (z:=q) c9 d6 c4 d5 d7 d0 b0 b8 c5 e4 b5 c1 (ugE q KG) b1 b2 c3 (ues q MO neg) b6 c7 e6 b3 d3 b7 c8 b4 d4 e2
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2e (z:=q) f3 e8 d0 b0 b8 c5 b5 c1 (ugB q KG) b1 c6 b2 (uer q MO pos) (jF q pos) c7 b3 e7 b7 c8 b4 c4
  .exact R2f (z:=q) f3 e8 d0 b0 b8 c5 e4 b5 (ugB q KG) c9 b1 c6 b2 (ues q MO neg) c7 e6 b3 e7 b7 c8 b4 c4
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact Rz2 (z:=q) (BfN q ARS) (BYn q AQ9) (Dam q _s) (A4F q b.n3 ARS) (LUR q _s0) b9 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 d9 e1 d0 c0 f1 b0 b8 b5 c1 (Atx q b.n3 AQd) c9 b1 c6 d1 b2 c3 (uer q MO pos) b6 (jF q pos) e5 d2 f2 b3 c2 d3 b7 d6 b4 d4 d8 e0 e9 e3
  .exact Rz3 (z:=q) (BfN q ARS) (BYn q AQ9) (Dam q _s) (A4F q b.n3 ARS) (LUR q _s0) d9 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 e1 d0 b9 c0 b0 b8 b5 c1 (Atx q b.n3 AQd) c9 b1 c6 d1 b2 (ues q MO neg) b6 d2 b3 c2 d3 b7 d6 b4 d4 d8 e0
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact Rz4 (z:=q) c4 (by change q.dt<=0;norm_num[q]) d7 d0 b0 b8 c5 b5 c1 (ugj q AMA) b1 b2 c3 (uer q MO pos) b6 (jF q pos) c7 b3 d3 b7 c8 b4 d4 d5
  .exact Rz5 (z:=q) d1 _g0 d6 d7 d0 b0 b8 c5 e4 b5 (ugj q AMA) c9 b1 b2 c3 (ues q MO neg) b6 c7 e6 b3 d3 b7 c8 b4 d4 d5
theorem SRY {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have Azf:=LN.Azf (by decide)
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f8:=ALT q gate.AEZ
 have e1:=ATK q gate.AAk
 have c9:=Buo q Azf
 have b0:=udf q b.NI
 have d2:=ue8 q r.r3
 have b5:=udr q b.Nh
 have c3:=ud8 q r.r0
 have d3:=uen q r.r4
 have d6:=ueo q b.Ns
 have c7:=ueR q b.Oa
 have b8:=ueE q r.r6
 have b6:=um2 q MG
 have d0:=upi q mn
 have b9:=uej q LN.cc
 have b1:=udW q r.dn
 have d8:=ujr q Ado
 have d7:=uf5 q r.tn
 have d4:=ugu q r.ht
 have c4:=udy q r.un
 have e5:=ujs q r.ixn
 have f6:=ufd q r.ha
 have c8:=ueb q LN.Kw
 have f7:=ufe q r.sn
 have b2:=udX q b.p9
 have c0:=udY q b.Ox
 have c5:=ud3 q b.p8
 have b3:=ueI q LN.xx
 have c1:=ueC q b.OY
 have d9:=ug5 q rfl
 have b7:=udh q b.n0
 have d1:=ueh q b.n1
 have c2:=udt q b.n3
 have b4:=HZ0 q Mh
 have e8:=SIB q Mh
 have c6:=Jnv q Mh
 have e9:=IE2 q Mh
 have f1:=Jtt q Mh
 have e0:=FWw q LN
 have f3:=E14 q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R8Q (z:=q) (Ah4 q gate.AMw) c3 b8 c0 e0 _g0 c9 b0 d2 b5 d3 b6 d0 (AlP q mv.tn KG) b1 d4 c4 c8 (uer q MO pos) b2 (jF q pos) b3 b7 d1 c2 b4
  .exact R8R (z:=q) (Ah4 q gate.AMw) b6 e0 _g0 c9 b0 d2 c3 d3 b8 (AlP q mv.tn KG) b9 b1 d4 c4 f6 c8 f7 (ues q MO neg) b2 c0 b3 c1 b7 d1 c2 b4
 .by_contra! KG
  rcases WX with pos|neg
  .exact R8S (z:=q) e1 c9 b0 b5 d6 c7 b6 (ugb q KG) b9 b1 d7 c4 c8 (uer q MO pos) b2 c5 b3 d1 c2 b4
  .exact R8T (z:=q) e1 c9 b0 b5 d6 c7 b8 (ugb q KG) b9 b1 d8 d7 e5 c8 (ues q MO neg) b2 c0 b3 c1 d9 d1 c2 b4
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R8U (z:=q) (HYh q Mh) b9 c1 (HYg q Mh) (HYf q Mh) (LVK q Mh) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (ug9 q b.Tb) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (BO5 q RU.tr.1) (BMG q RU.tr.2) (FoD q Mh) (HYJ q Mh) e1 c9 b0 b5 d6 c7 b6 d0 b1 d8 d7 c4 (uer q MO pos) b2 (jF q pos) c5 b3 d9 b7 d1 c2 b4 e8 c6 e9 f1 f3 (uhm q ⟨ht,KG⟩)
  .exact R8V (z:=q) d0 (Ij3 q Mh) (HYh q Mh) (HYg q Mh) (HYf q Mh) (LVK q Mh) (uiy q b.r0) (FoD q Mh) (HYJ q Mh) e1 c9 b0 b5 d6 c7 b8 b6 b9 b1 d8 d7 c4 e5 (ues q MO neg) b2 c0 b3 c1 d9 b7 d1 c2 b4 e8 c6 e9 f1 e0 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have Azf:=LN.Azf (by decide)
   have f4:=AYa q failB
   have c9:=Buo q Azf
   have b0:=udf q b.NI
   have d2:=ue8 q r.r3
   have b5:=udr q b.Nh
   have c3:=ud8 q r.r0
   have d3:=uen q r.r4
   have b8:=ueE q r.r6
   have b6:=um2 q MG
   have d0:=upi q mn
   have e2:=uft q AIg
   have b9:=uej q LN.cc
   have b1:=udW q r.dn
   have e3:=uiY q bound
   have e4:=uid q gm
   have d5:=ug3 q jn
   have c8:=ueb q LN.Kw
   have e6:=uge q lm
   have b2:=udX q b.p9
   have c0:=udY q b.Ox
   have c5:=ud3 q b.p8
   have b3:=ueI q LN.xx
   have c1:=ueC q b.OY
   have b7:=udh q b.n0
   have c2:=udt q b.n3
   have b4:=HZ0 q Mh
   have c6:=Jnv q Mh
   have f2:=SJz q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R8W (z:=q) (BIZ q Aa6) (Ayw q failB) (LF8 q Mh) (LF9 q Mh) (At0 q bad3) (Aru q bad7) (Agu q failB) (HYh q Mh) (HYf q Mh) (Dam q Mh) (HYg q Mh) (Ij3 q Mh) (ug9 q b.Tb) (ueR q b.Oa) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (ufd q r.ha) (ufe q r.sn) (BO5 q RU.tr.1) (ueh q b.n1) (ArN q bad6) (Jtt q Mh) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (HYK q Mh) (uf5 q r.tn) (FoD q Mh) d2 (HYJ q Mh) (LT2 q Mh) (FWw q LN) (A6b q AYq) f4 c9 b0 b5 c3 d3 b6 d0 e2 b1 e3 e4 d5 c8 e6 (uer q MO pos) b2 (jF q pos) c5 b3 b7 c2 b4 c6 f2
   .exact R8X (z:=q) (Ayw q failB) (LF8 q Mh) (LF9 q Mh) (HYf q Mh) (Dam q Mh) (HYg q Mh) (Ij3 q Mh) (Agu q failB) (At0 q bad3) (Aru q bad7) (HYh q Mh) b5 (ueh q b.n1) (ArN q bad6) (Jtt q Mh) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (HYK q Mh) (uf5 q r.tn) (FoD q Mh) (HYJ q Mh) (LT2 q Mh) b6 (FWw q LN) (A6b q AYq) f4 c9 b0 d2 c3 d3 b8 e2 b9 b1 e3 e4 d5 c8 e6 (ues q MO neg) b2 c0 c5 b3 c1 b7 c2 b4 c6 f2
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have a9:=Aso q gate.AOL
   have f5:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have b5:=udr q b.Nh
   have c3:=ud8 q r.r0
   have c7:=ueR q b.Oa
   have b8:=ueE q r.r6
   have b6:=um2 q MG
   have d0:=upi q mn
   have b9:=uej q LN.cc
   have b1:=udW q r.dn
   have d4:=ugu q r.ht
   have c4:=udy q r.un
   have d5:=ug3 q jn
   have b2:=udX q b.p9
   have c0:=udY q b.Ox
   have c5:=ud3 q b.p8
   have b3:=ueI q LN.xx
   have c1:=ueC q b.OY
   have b7:=udh q b.n0
   have b4:=HZ0 q Mh
   have e7:=LXE q Mh
   have c6:=Jnv q Mh
   have f0:=M0K q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R8Y (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q AIg) (ueb q LN.Kw) (udt q b.n3) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (HYK q Mh) (FoD q Mh) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) a9 f5 b0 b5 c3 c7 b8 b6 d0 (ugM q KG) b1 d4 c4 d5 (uer q MO pos) b2 c0 c5 b3 c1 b7 b4 e7 c6 f0
   .exact R8Z (z:=q) (ATK q gate.AAk) (ufd q r.ha) (ufe q r.sn) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (Dam q Mh) (ue8 q r.r3) (uen q r.r4) (uft q AIg) (ueb q LN.Kw) (udt q b.n3) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (HYK q Mh) (FoD q Mh) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) a9 f5 b0 b5 c3 c7 b8 b6 (ugM q KG) b9 b1 d4 c4 d5 (ues q MO neg) b2 c0 c5 b3 c1 b7 b4 e7 c6 f0
theorem Peg {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using spprices
 have _g:=ALT q gate.AEZ
 have _g0:=BJq q gate.AY1
 have _g1:=BCf q gate.AP7
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CLy rfl).2
 have a8:=A0M q gate.AZF
 have a9:=Aso q gate.AOL
 have f8:=Ac7 q gate.AMo
 have f9:=ALT q gate.AEZ
 have f0:=Avh q gate.APS
 have d5:=A5e q gate.ATI
 have d8:=ATK q gate.AAk
 have e6:=A4G q gate.AM3
 have c0:=udf q b.NI
 have b9:=udr q b.Nh
 have e7:=ug9 q b.Tb
 have b4:=ueo q b.Ns
 have f5:=uwd q b.r2
 have b0:=ueR q b.Oa
 have c1:=uiy q b.r0
 have c4:=umC q MG
 have d3:=uon q mn
 have e8:=uoP q b.r1
 have f1:=uiz q b.r3
 have d0:=upJ q AvK
 have f6:=u1h q b.cor
 have c5:=uej q LN.cc
 have b1:=udW q (le_refl 0)
 have e2:=uf5 q (le_refl 0)
 have b5:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have b3:=ueb q LN.Kw
 have b6:=udX q b.p9
 have b8:=udY q b.Ox
 have e4:=uiN q b.Ox
 have d6:=ud3 q b.p8
 have f2:=uhS q b.PE
 have c2:=ueI q LN.xx
 have c8:=ueC q b.OY
 have d9:=ug5 q rfl
 have e9:=uqA q b.hz
 have b7:=udh q b.n0
 have d1:=ueh q b.n1
 have c7:=udt q b.n3
 have e0:=O1W q _s rfl
 have f7:=SIY q _s0
 have c6:=Jnp q _s
 have c3:=M0F q _s
 have d4:=M0a q _s
 have c9:=FXI q _s
 have d2:=M00 q _s
 have e5:=JoL q _s
 have f3:=uml q RU.tr.1
 have e1:=usA q RU.tr.2
 have e3:=IBa q LN
 have d7:=u7N q LN
 have f4:=JnQ q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rz6 (z:=q) d3 d0 c8 a8 d8 c0 b9 b4 b0 c4 (ugS q KG) c5 b1 b5 b2 b3 (uer q MO pos) b6 d6 c2 d9 c7 e0 c6 d2
  .exact Ry7 (z:=q) d8 c0 b9 b4 b0 c1 (ugS q KG) f6 c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 c2 c8 c7 c6 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact Ry9 (z:=q) _g1 (EXw q LN) a9 e6 c0 b9 e7 b4 f5 b0 c1 c4 d3 e8 d0 (uf9 q KG) b1 b5 b2 b3 (uer q MO pos) b6 (jF q pos) b8 e4 d6 d9 b7 d1 e0 c3 c9 d7 f3 e1
  .exact RzA (z:=q) _g (M7q q _s) _g1 (ErE q LN) a9 e6 c0 b9 b4 b0 c1 c4 (uf9 q KG) c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 c2 c8 d9 b7 d1 e0 c3 c9 d7
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzB (z:=q) d5 (AmE q KG) c0 b9 b4 b0 c1 c4 d0 b1 b5 b2 b3 (uer q MO pos) b6 b8 c2 b7 c7 c6 d4 c9
  .exact RzC (z:=q) d5 (AmE q KG) c0 b9 b4 b0 c1 f6 c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 c2 c8 b7 c7 c6 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzD (z:=q) e9 (u2A q RU.tr.1) (EOn q LN) (ErI q LN) a9 d8 e6 c0 b9 e7 b4 f5 b0 c1 c4 d3 e8 d0 (ugA q KG) b1 b5 b2 b3 (uer q MO pos) b6 (jF q pos) b8 e4 d6 d9 b7 d1 e0 c6 c3 c9 d2 e3 f3 e1
  .exact RzE (z:=q) _g1 (BJo q gate.A5f) (IbE q _s) (EXw q LN) a9 d8 e6 c0 b9 b4 b0 c1 (ugA q KG) c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 c2 c8 d9 b7 d1 e0 c6 c3 c9 d2 e3
 .by_contra! KG
  rcases WX with pos|neg
  .exact RzF (z:=q) (EXw q LN) f0 d3 d0 (by change q.dt<=0;norm_num[q]) c5 c3 d7 _g d5 c0 b9 b4 b0 c4 (ugL q KG) b1 e2 b2 b3 (uer q MO pos) b6 (jF q pos) d6 c2 b7 d1 c9 d2
  .exact RzG (z:=q) (EXw q LN) f0 c4 c9 (by change q.dt<=0;norm_num[q]) d7 _g d5 c0 b9 b4 b0 c1 (ugL q KG) c5 b1 e2 b2 b3 (ues q MO neg) b6 b8 c2 c8 b7 d1 c3 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0H (z:=q) d5 c0 b9 b4 b0 c1 c4 d0 (ugK q KG) b1 b5 b2 b3 (uer q MO pos) b6 b8 c2 b7 c6 d4 c9 e5
  .exact R0I (z:=q) d5 c0 b9 b4 b0 c1 (ugK q KG) c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 c2 c8 b7 c6 c3 d4 e5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0K (z:=q) d5 c0 b9 b4 b0 c1 c4 d0 (ugJ q KG) b1 b5 b2 b3 (uer q MO pos) b6 b8 c2 b7 c7 c6 d4 c9
  .exact R0L (z:=q) d5 c0 b9 b4 b0 c1 (ugJ q KG) c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 c2 c8 b7 c7 c6 c3 d4
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0M (z:=q) e6 (BJo q gate.A5f) (IbE q _s) a8 d8 c0 b9 e7 b4 b0 c1 c4 d3 e8 d0 (ugC q KG) b1 b5 b2 b3 (uer q MO pos) b6 (jF q pos) b8 e4 d6 d9 b7 c7 e0 c6 c3 c9 d2 f4 f3 e1
  .exact R0N (z:=q) e6 (BJo q gate.A5f) (IbE q _s) a8 d8 c0 b9 b4 b0 c1 (ugC q KG) c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 c2 c8 d9 b7 c7 e0 c6 c3 c9 d2 f4
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0O (z:=q) d5 b4 b0 c1 c4 d3 d0 (ugE q KG) b1 b5 b2 b3 (uer q MO pos) b6 (jF q pos) b8 b7 c6 c3 d4 e5
  .exact R0P (z:=q) f0 d5 b0 f1 (ugE q KG) c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 f2 c2 c8 b7 d1 c3 d4 d2
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2h (z:=q) f8 d8 b4 b0 c1 c4 d3 d0 (ugB q KG) b1 b5 b2 b3 (uer q MO pos) (jF q pos) b8 e9 b7 c7 c6 c3
  .exact R2i (z:=q) f8 d8 b4 b0 c4 e8 f1 (ugB q KG) c5 b1 b5 b2 b3 (ues q MO neg) b8 f2 c2 e9 b7 c7 c6 c3
 .by_contra! KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact R0Q (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) d9 (FXI q _s) (LU9 q _s) (BW6 q gate.AfW) (GRo q LN) (LEL q LN) (LFh q LN) a8 a9 e9 (Fod q _s) c4 e2 b3 d1 (LUS q _s0) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d8 c7 e3 e6 c0 b9 b4 b0 d3 (A4F q b.n3 ARS) (Atx q b.n3 AQd) c5 b1 b5 b2 (uer q MO pos) b6 d6 c2 c8 b7 f7 c3
  .exact R0R (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) d9 (FXI q _s) (Fod q _s) (BW6 q gate.AfW) (GRo q LN) (ONK q LN) (LEL q LN) (LFh q LN) (LU9 q _s) b0 e2 b3 (LUS q _s0) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) d8 c7 e3 e6 c0 b9 b4 c1 (A4F q b.n3 ARS) (Atx q b.n3 AQd) c5 b1 b5 b2 (ues q MO neg) b6 b8 d6 c2 c8 b7 d1 f7 c3
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact R0S (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) d9 (A0J q gate.AhO) (LF5 q _s) (LF6 q _s) (LF7 q _s) (umf q Aeu) e2 e4 _g0 e1 (u2A q RU.tr.1) (Dtm q LN) (CHE q RU.tr.2) (EHb q LN) (EVk q LN) c0 b9 (HY8 q _s) c9 d2 d6 d1 c7 d7 f0 d5 b4 b0 c1 c4 d3 d0 (ugj q AMA) b1 b5 b2 b3 (uer q MO pos) b6 (jF q pos) b8 b7 c3 d4 e5
  .exact R0T (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) d9 (A0J q gate.AhO) (Fkh q gate.Fk7) (LF5 q _s) (LF6 q _s) (LF7 q _s) b9 e7 e2 e4 (IkH q _s) _g0 (CUN q RU.tr.2) e1 (u2A q RU.tr.1) (Dtm q LN) (EHb q LN) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (EVk q LN) (HY8 q _s) d1 c9 d2 c4 b4 c1 d3 d0 c7 d7 f0 d5 b0 f1 (umf q Aeu) (ugj q AMA) c5 b1 b5 b2 b3 (ues q MO neg) b6 b8 f2 c2 c8 b7 c3 d4 e5
theorem O2V {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g5:=ALT q gate.AEZ
 have DIO:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  .exact .inl h
  .rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   .exact .inr (.inr (.inl z0))
   .exact .inr (.inr (.inr (.inr (LN.Epr rfl h z0))))
   .exact .inr (.inr (.inr (.inl z0)))
  .exact .inr (.inl h)
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CLy rfl).2
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=A0M q gate.AZF
 have d4:=Ac7 q gate.AMo
 have h4:=ALT q gate.AEZ
 have d5:=ATK q gate.AAk
 have h3:=CRa q SP.volume
 have b0:=udf q b.NI
 have d6:=ue8 q r.r3
 have b7:=udr q b.Nh
 have h0:=ug9 q b.Tb
 have c5:=ud8 q r.r0
 have c6:=uen q r.r4
 have e7:=ueo q b.Ns
 have c7:=ueR q b.Oa
 have b8:=ueE q r.r6
 have c2:=umC q MG
 have d0:=uon q mn
 have f4:=uk5 q r.r7
 have c3:=upJ q AvK
 have f5:=unh q r.bn
 have b4:=uej q LN.cc
 have b1:=udW q r.dn
 have f0:=ujr q Ado
 have e8:=uf5 q r.tn
 have d8:=ugu q r.ht
 have b5:=udy q r.un
 have g0:=ujs q r.ixn
 have g1:=ufd q r.ha
 have b2:=ueb q LN.Kw
 have g3:=ufe q r.sn
 have b3:=udX q b.p9
 have b9:=udY q b.Ox
 have c8:=ud3 q b.p8
 have b6:=ueI q LN.xx
 have c0:=ueC q b.OY
 have f1:=ug5 q rfl
 have c1:=udh q b.n0
 have d3:=ueh q b.n1
 have c4:=udt q b.n3
 have d1:=IlX q Mh
 have f2:=M7q q Mh
 have c9:=Jng q Mh
 have e0:=Jnp q Mh
 have e1:=M0A q Mh
 have f3:=M0F q Mh
 have g4:=M0a q Mh
 have g5:=SJw q Mh
 have e2:=M0j q Mh
 have e3:=FXI q Mh
 have e4:=M00 q Mh
 have e5:=JoL q Mh
 have e6:=M1E q Mh
 have d2:=uwt q LN
 have g6:=u4R q DIO
 have g7:=u4S q LN
 have g8:=GBV q RU.tr.2
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R8a (z:=q) d3 (HY8 q Mh) (IkH q Mh) (Fod q Mh) d4 b4 (Ij1 q Mh) e4 d2 (EXw q LN) _g5 b0 d6 c5 c6 b8 c2 c3 (AlP q mv.tn KG) b1 d8 b5 g1 b2 g3 (uer q MO pos) b3 b9 b6 c0 c1 c4 g5 e5
  .exact R8b (z:=q) (Cfu q r.r1) (uz4 q r.r5) (usA q RU.tr.2) (u2A q RU.tr.1) (EOn q LN) c7 c2 d0 c3 d3 (by change (q.LU+((-1)*q.KN+(-2)*q.La))<=0;dsimp only [q];linarith only [b.PE]) (IkH q Mh) d4 (HY8 q Mh) (Fod q Mh) (Ij1 q Mh) f4 d2 g8 (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (ErI q LN) _g5 h3 b0 d6 c5 c6 b8 (AlP q mv.tn KG) b4 b1 d8 b5 g1 b2 g3 (ues q MO neg) b3 b9 b6 c0 c1 c4 g5 e5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R8c (z:=q) (Ij1 q Mh) a8 d5 b0 b7 e7 c7 (ugb q KG) b4 b1 f0 e8 b2 (uer q MO pos) b3 (jF q pos) c8 b6 f1 d3 c4 f2 e4
  .exact R8d (z:=q) d5 b0 b7 e7 c7 b8 (ugb q KG) b4 b1 e8 b5 g0 b2 (ues q MO neg) b3 b9 b6 c0 d3 c4 f3 e4
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R8e (z:=q) d4 d5 b0 b7 e7 c7 c2 d0 c3 f5 b4 b1 f0 e8 b5 b2 (uer q MO pos) b3 (jF q pos) c8 b6 c0 f1 c1 d3 c4 d1 f2 c9 e0 e1 f3 g4 e2 e3 e4 e6 d2 g6 g7 (uhm q ⟨ht,KG⟩)
  .exact R8f (z:=q) a8 d4 d5 b0 b7 h0 e7 c7 b8 c2 f4 c3 f5 b4 b1 f0 e8 b5 g0 b2 (ues q MO neg) b3 b9 b6 c0 f1 c1 d3 c4 d1 f2 c9 e0 e1 f3 g4 e2 e3 e4 e6 d2 g6 g7 g8 (uhm q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g0:=Ah4 q gate.AMw
   have _g1:=ALT q gate.AEZ
   have _g2:=ATK q gate.AAk
   have _g3:=Avh q gate.APS
   have _g4:=A0M q gate.AZF
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AvK:=(LN.CLy rfl).2
   have a9:=Aso q gate.AOL
   have d4:=Ac7 q gate.AMo
   have e9:=AYa q failB
   have g9:=BfY q SP.Ay6
   have b0:=udf q b.NI
   have d6:=ue8 q r.r3
   have b7:=udr q b.Nh
   have c5:=ud8 q r.r0
   have c6:=uen q r.r4
   have c7:=ueR q b.Oa
   have b8:=ueE q r.r6
   have c2:=umC q MG
   have d0:=uon q mn
   have c3:=upJ q AvK
   have d7:=uft q AIg
   have b4:=uej q LN.cc
   have b1:=udW q r.dn
   have f6:=uiY q bound
   have f7:=uid q gm
   have d8:=ugu q r.ht
   have b5:=udy q r.un
   have g2:=ug3 q jn
   have b2:=ueb q LN.Kw
   have d9:=uge q lm
   have b3:=udX q b.p9
   have b9:=udY q b.Ox
   have c8:=ud3 q b.p8
   have b6:=ueI q LN.xx
   have c0:=ueC q b.OY
   have c1:=udh q b.n0
   have c4:=udt q b.n3
   have d1:=IlX q Mh
   have c9:=Jng q Mh
   have e1:=M0A q Mh
   have e2:=M0j q Mh
   have e6:=M1E q Mh
   have d2:=uwt q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R8g (z:=q) (Bxw q bad11) (LEb q Mh) (LEg q Mh) (LF4 q Mh) (HSd q Mh) _g4 (uk5 q r.r7) (umJ q ln) (Agu q failB) (CWa q bad9) (LVX q Mh) _g0 (HRz q Mh) (usA q RU.tr.2) (u2A q RU.tr.1) (EOn q LN) (Cip q LN) c0 d6 (ug9 q b.Tb) (by change ((-1)*q.LU+(q.KN+2*q.La))<=0;dsimp only [q];linarith only [b.PE]) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) (by change (1+(2*q.LU+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.AAS.BgV]) (ufd q r.ha) (ufe q r.sn) (ueo q b.Ns) _g3 (unh q r.bn) (BO5 q RU.tr.1) (CWp q LN) (Cp6 q LN) _g1 (LT3 q Mh) _g2 (ujr q Ado) (ug5 q rfl) (FXI q Mh) (HYL q Mh) (LT4 q Mh) (Fnu q LN) (Fnv q LN) (BLA q bad5) (B9U q bad1) (At0 q bad3) (CMY q bad2) (CRq q lY) a9 d4 e9 g9 b0 b7 c5 c6 c7 b8 c2 d0 c3 d7 b4 b1 f6 f7 d8 b5 g2 b2 d9 (uer q MO pos) b3 (jF q pos) b9 c8 b6 c1 c4 d1 c9 e1 e2 e6 d2
   .exact R8h (z:=q) (Bxw q bad11) (Fki q gate.Fk8) (CWR q gate.CWW) (LF4 q Mh) (HSd q Mh) (OWr q bprices) (OWs q bprices) (GRN q LN) (EVg q LN) (Cpp q LN) (LEm q LN) _g4 (umJ q ln) _g0 (HRz q Mh) (LEb q Mh) (LEg q Mh) (usA q RU.tr.2) (EOn q LN) (Cip q LN) (EVk q LN) (LG0 q LN) (Agu q failB) c3 (LVX q Mh) (ug9 q b.Tb) (uk5 q r.r7) (by change (3+(5*q.ix+((-2)*q.x1+(q.LS+2*q.LU))))<=0;dsimp only [q];linarith only [mv.AAS.CZw]) d0 (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (CWa q bad9) (by change (q.LH+((-2)*q.Kp+((-2)*q.KN+((-2)*q.La+((-1)*q.Ku+q.KV)))))<=0;dsimp only [q];linarith only [b.Ox]) (by change (q.LU+((-1)*q.KN+(-2)*q.La))<=0;dsimp only [q];linarith only [b.PE]) (ufd q r.ha) (ufe q r.sn) _g3 (uiy q b.r0) (GBV q RU.tr.2) (EHc q (by rcases RU.degrees.first with e|e;left;unfold terminalSmall.CBI at e;linarith only[e];right;unfold terminalSmall.CBJ at e;linarith only[e])) (Bjs q (by rcases RU.degrees.AHX with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BO5 q RU.tr.1) (BMG q RU.tr.2) (CWp q LN) (Cp6 q LN) _g1 (LT3 q Mh) (LT4 q Mh) _g2 (ujr q Ado) (ug5 q rfl) (FXI q Mh) (HYL q Mh) (Fnu q LN) (Fnv q LN) (BLA q bad5) (B9U q bad1) (At0 q bad3) (CMY q bad2) (CRq q lY) a9 d4 e9 g9 b0 d6 b7 c5 c6 c7 b8 c2 d7 b4 b1 f6 f7 d8 b5 g2 b2 d9 (ues q MO neg) b3 b9 c8 b6 c0 c1 c4 d1 c9 e1 e2 e6 d2
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=ALT q gate.AEZ
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AvK:=(LN.CLy rfl).2
   have a8:=A0M q gate.AZF
   have e9:=AYa q failB
   have d5:=ATK q gate.AAk
   have b0:=udf q b.NI
   have b7:=udr q b.Nh
   have c5:=ud8 q r.r0
   have c6:=uen q r.r4
   have b8:=ueE q r.r6
   have c2:=umC q MG
   have d0:=uon q mn
   have c3:=upJ q AvK
   have d7:=uft q AIg
   have b4:=uej q LN.cc
   have b1:=udW q r.dn
   have f8:=ulq q jt
   have b5:=udy q r.un
   have f9:=uiE q gn
   have b2:=ueb q LN.Kw
   have d9:=uge q lm
   have b3:=udX q b.p9
   have b9:=udY q b.Ox
   have c8:=ud3 q b.p8
   have b6:=ueI q LN.xx
   have c0:=ueC q b.OY
   have c1:=udh q b.n0
   have d1:=IlX q Mh
   have c9:=Jng q Mh
   have e0:=Jnp q Mh
   have e3:=FXI q Mh
   have e5:=JoL q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R8i (z:=q) b6 (Fod q Mh) (HRz q Mh) (EVy q gate.EGf) (HSd q Mh) _g (ue8 q r.r3) b8 (ufd q r.ha) (ufe q r.sn) b9 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (HYL q Mh) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e9 d5 b0 b7 c5 c6 c2 d0 c3 (ugM q KG) d7 b1 f8 b5 f9 b2 d9 (uer q MO pos) b3 (jF q pos) c8 c1 c9 e0 e3 e5
   .exact R8j (z:=q) (Fod q Mh) (HRz q Mh) (EVy q gate.EGf) (HSd q Mh) _g (ue8 q r.r3) (ufd q r.ha) (ufe q r.sn) e3 (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (HYL q Mh) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e9 d5 b0 b7 c5 c6 b8 (ugM q KG) d7 b4 b1 f8 b5 f9 b2 d9 (ues q MO neg) b3 b9 c8 b6 c0 c1 d1 c9 e0 e5
theorem O4g {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using spprices
 have _g:=Avh q gate.APS
 have _g0:=ALT q gate.AEZ
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have a9:=Aso q gate.AOL
 have e6:=Ac7 q gate.AMo
 have f4:=ALT q gate.AEZ
 have d5:=A5e q gate.ATI
 have d9:=BCf q gate.AP7
 have e7:=ATK q gate.AAk
 have e0:=A4G q gate.AM3
 have c9:=BK7 q AWJ
 have c3:=udf q b.NI
 have c2:=udr q b.Nh
 have b7:=ueo q b.Ns
 have b9:=ueR q b.Oa
 have c5:=uiy q b.r0
 have e3:=uiz q b.r3
 have b0:=um3 q MG
 have b1:=un3 q mn
 have d7:=uej q LN.cc
 have b2:=udW q (le_refl 0)
 have d1:=uf5 q (le_refl 0)
 have c6:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c0:=ueb q LN.Kw
 have b8:=udX q b.p9
 have c7:=udY q b.Ox
 have e4:=uiN q b.Ox
 have d4:=ud3 q b.p8
 have e5:=uhS q b.PE
 have b4:=ueI q LN.xx
 have c1:=ueC q b.OY
 have d2:=ug5 q rfl
 have f0:=uqA q b.hz
 have b5:=udh q b.n0
 have d6:=ueh q b.n1
 have c8:=udt q b.n3
 have e1:=SHj q _s rfl
 have c4:=Js6 q _s
 have d8:=SIO q _s rfl
 have f1:=Myp q _s
 have d3:=Jtq q _s
 have e2:=M0w q _s
 have b6:=IBo q _s
 have e8:=uws q RU.tr.1
 have e9:=usA q RU.tr.2
 have f2:=uvs q RU.tr.1
 have f3:=u0M q RU.tr.2
 have d0:=JnS q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0V (z:=q) c0 c1 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) e6 e7 c9 c3 c2 b7 b9 b0 b1 (ugS q KG) b2 d1 b3 (uer q MO pos) b8 d4 b4 d2 b5 c8 d8 b6
  .exact R0W (z:=q) c0 c1 e6 e7 c9 c3 c2 b7 b9 c5 b0 b1 (ugS q KG) b2 d1 b3 (ues q MO neg) b8 c7 b4 d2 b5 c8 d8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0X (z:=q) (BhQ q gate.Bce) (LGf q rfl rfl (by simpa only [q,AAl] using Mh)) d9 d1 c1 (C6d q _s) a9 e0 c9 c2 b9 b0 b1 (uf9 q KG) b2 c6 b3 (uer q MO pos) b8 (jF q pos) e4 b4 d2 b5 d6 e1 c4 b6 d0 f2 e9
  .exact R0Y (z:=q) (BhQ q gate.Bce) (LGf q rfl rfl (by simpa only [q,AAl] using Mh)) d9 d1 c1 (C6d q _s) d7 a9 e0 c9 c3 c2 b7 b9 c5 b0 b1 (uf9 q KG) b2 c6 b3 (ues q MO neg) b8 c7 b4 d2 b5 d6 e1 c4 f1 b6 d0
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0Z (z:=q) d5 (AmE q KG) c3 c2 b7 b0 b1 b2 c6 b3 c0 (uer q MO pos) b8 (jF q pos) d4 b4 c1 b5 c8 d3 b6
  .exact R0a (z:=q) d5 (AmE q KG) c3 c2 b7 b9 c5 b0 b1 b2 c6 b3 c0 (ues q MO neg) b8 c7 b4 c1 b5 c8 d3 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0b (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (BhQ q gate.Bce) (HSc q _s) (CLr q RU.degrees.AHX rfl) (DzH q LN) e0 c9 (C6d q _s) (Dgr q LN) e4 b9 e8 e9 c0 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 d9 c3 c2 b7 b0 b1 (ugA q KG) b2 d1 b3 (uer q MO pos) b8 (jF q pos) d4 b4 c1 d2 b5 c4 d8 b6
  .exact R0c (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (BJo q gate.A5f) (HSc q _s) e0 (C6d q _s) d7 c9 d0 c0 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 d9 c3 c2 b7 b9 c5 b0 b1 (ugA q KG) b2 d1 b3 (ues q MO neg) b8 c7 b4 c1 d2 b5 c4 d8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0d (z:=q) (Jtq q _s) (A0J q gate.AhO) d1 d6 (C6d q _s) c9 d7 d0 _g _g0 d5 c3 c2 b7 b0 b1 (ugL q KG) b2 c6 b3 c0 (uer q MO pos) b8 (jF q pos) d4 b4 c1 b5 c4 b6
  .exact R0e (z:=q) (Jtq q _s) (BJq q gate.AY1) (A0J q gate.AhO) d1 d6 (C6d q _s) c9 d7 d0 _g _g0 d5 c3 c2 b7 b9 c5 b0 b1 (ugL q KG) b2 c6 b3 c0 (ues q MO neg) b8 c7 b4 c1 b5 c4 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0g (z:=q) d5 c3 c2 b7 b0 b1 (ugK q KG) b2 c6 b3 c0 (uer q MO pos) b8 (jF q pos) d4 b4 c1 b5 c8 d3 b6
  .exact R0h (z:=q) _g d5 c3 c2 b7 b9 c5 b0 b1 (ugK q KG) b2 c6 b3 c0 (ues q MO neg) b8 c7 b4 c1 b5 c8 d3 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0i (z:=q) d5 c3 c2 b7 b0 b1 (ugJ q KG) b2 c6 b3 c0 (uer q MO pos) b8 (jF q pos) d4 b4 c1 b5 c8 d3 b6
  .exact R0j (z:=q) (BJq q gate.AY1) _g d5 c3 c2 b7 b9 c5 b0 b1 (ugJ q KG) b2 c6 b3 c0 (ues q MO neg) b8 c7 b4 c1 b5 c8 d3 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0k (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (C6d q _s) (BJo q gate.A5f) (HSc q _s) c1 b9 d7 d0 e0 c0 (by have h:=Mh ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Ka.X7,Ka.val];first | exact u.q.hc | done)⟩;norm_num [Ka.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 d9 c9 c3 c2 b7 b0 b1 (ugC q KG) b2 d1 b3 (uer q MO pos) b8 (jF q pos) d4 b4 d2 b5 c4 d8 b6
  .exact R0l (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (C6d q _s) (BJo q gate.A5f) (HSc q _s) d7 d0 e0 c0 c1 a9 d9 c9 c3 c2 b7 b9 c5 b0 b1 (ugC q KG) b2 d1 b3 (ues q MO neg) b8 c7 b4 d2 b5 c4 d8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0m (z:=q) d5 b7 b9 c5 b0 b1 (ugE q KG) b2 b3 c0 (uer q MO pos) b8 (jF q pos) c7 b4 b5 c8 c4 d3 e2 b6
  .exact R0n (z:=q) d5 b7 b9 c5 e3 b0 b1 (ugE q KG) b2 b3 c0 (ues q MO neg) b8 c7 e5 b4 b5 c8 c4 d3 e2 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2j (z:=q) e6 e7 c9 b7 b9 c5 b0 b1 (ugB q KG) b2 b3 (uer q MO pos) (jF q pos) c7 b4 f0 b5 d6 c8 c4 b6
  .exact R2k (z:=q) e6 e7 c9 b7 b9 c5 e3 b0 b1 (ugB q KG) b2 b3 (ues q MO neg) c7 e5 b4 f0 b5 d6 c8 c4 b6
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact R0o (z:=q) d1 (C6d q _s) (A4F q b.n3 ARS) c0 (LUT q _s0) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 d9 e0 c9 c2 b9 b0 b1 (Atx q b.n3 AQd) b2 c6 b3 (uer q MO pos) b8 (jF q pos) e4 b4 c1 d2 b5 d6 e1 c4 d8 b6 d0 e8 f3
  .exact R0p (z:=q) (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) (C6d q _s) (GRS q LN) d9 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (LUT q _s0) (A4F q b.n3 ARS) a9 e0 c9 c3 c2 b7 b9 b0 b1 (Atx q b.n3 AQd) d7 b2 c6 b3 (ues q MO neg) b8 d4 b4 c1 d2 b5 d6 e1 c4 f1 b6 d0
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact R0r (z:=q) c6 d4 d5 c9 b7 b9 c5 b0 b1 (ugj q AMA) b2 b3 c0 (uer q MO pos) b8 (jF q pos) c7 b4 b5 c4 d3 e2 b6
  .exact R0s (z:=q) _g c6 c1 c8 d5 c9 b7 b9 c5 e3 b0 b1 (ugj q AMA) b2 b3 c0 (ues q MO neg) b8 c7 e5 b4 b5 c4 d3 e2 b6
theorem SRZ {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have b:=mv.core.uii
 have r:=mv.A90
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=ALT q gate.AEZ
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AWJ:=LN.AWJ (by decide)
 have Ado:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g8:=ALT q gate.AEZ
 have d0:=ATK q gate.AAk
 have c1:=BK7 q AWJ
 have g2:=urv q r.r2
 have b0:=udf q b.NI
 have d1:=ue8 q r.r3
 have b6:=udr q b.Nh
 have e8:=ug9 q b.Tb
 have c7:=ud8 q r.r0
 have c2:=uen q r.r4
 have d9:=ueo q b.Ns
 have e0:=ueR q b.Oa
 have c3:=ueE q r.r6
 have g3:=uk5 q r.r7
 have b1:=um3 q MG
 have b7:=un3 q mn
 have e7:=uej q LN.cc
 have b2:=udW q r.dn
 have e1:=ujr q Ado
 have e2:=uf5 q r.tn
 have f2:=ugu q r.ht
 have c8:=udy q r.un
 have f3:=ujs q r.ixn
 have g4:=ufd q r.ha
 have e3:=ueb q LN.Kw
 have g5:=ufe q r.sn
 have b3:=udX q b.p9
 have c4:=udY q b.Ox
 have g6:=uiN q b.Ox
 have c5:=ud3 q b.p8
 have f5:=ujf q b.PE
 have b4:=ueI q LN.xx
 have d5:=ueC q b.OY
 have e4:=ug5 q rfl
 have b8:=udh q b.n0
 have c9:=ueh q b.n1
 have b9:=udt q b.n3
 have d6:=LWz q Mh
 have d7:=MzG q Mh
 have f6:=Js6 q Mh
 have f8:=Myp q Mh
 have c6:=Jnu q Mh
 have d8:=M0d q Mh
 have e5:=M0w q Mh
 have b5:=IBo q Mh
 have g7:=uww q RU.tr.2
 have f9:=uqG q RU.tr.1
 have g0:=uws q RU.tr.1
 have c0:=FWu q LN
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R8k (z:=q) (Ah4 q gate.AMw) (C6d q Mh) (LVQ q Mh) e7 c1 c0 _g0 b0 d1 b6 c2 b1 b7 (AlP q mv.tn KG) b2 f2 c8 e3 (uer q MO pos) b3 (jF q pos) b4 d5 b8 c9 e5 b5
  .exact R8l (z:=q) b9 (CWR q gate.CWW) (C6d q Mh) (LVQ q Mh) e7 c0 _g0 c1 b0 d1 c7 c2 c3 b1 (AlP q mv.tn KG) b2 f2 c8 g4 e3 g5 (ues q MO neg) b3 c4 b4 d5 b8 c9 e5 b5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R8m (z:=q) d0 b0 b6 d9 e0 b1 b7 (ugb q KG) b2 e1 e2 e3 (uer q MO pos) b3 c5 b4 d5 e4 c9 b9 b5
  .exact R8n (z:=q) d0 c1 b0 b6 d9 e0 c3 b1 (ugb q KG) b2 e1 e2 f3 e3 (ues q MO neg) b3 c4 b4 d5 e4 c9 b9 b5
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R8o (z:=q) (C6d q Mh) (HZF q Mh) (LVF q Mh) (HYM q Mh) d0 c1 g2 b0 b6 e8 d9 e0 b1 b7 b2 e1 e2 c8 (uer q MO pos) b3 (jF q pos) g6 c5 f5 b4 e4 b8 c9 b9 d6 d7 f6 f8 c6 d8 e5 b5 c0 f9 (utf q ⟨ht,KG⟩)
  .exact R8p (z:=q) (C6d q Mh) (IkM q Mh) (HZF q Mh) (LVF q Mh) (uiy q b.r0) e1 e4 (HYM q Mh) (LT5 q Mh) d0 c1 b0 b6 e8 d9 e0 c3 g3 b1 b7 e7 b2 e2 c8 f3 (ues q MO neg) b3 c4 f5 b4 d5 b8 c9 b9 d6 d7 f6 f8 c6 d8 e5 b5 c0 g0 g7 (utf q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have e6:=AYa q failB
   have c1:=BK7 q AWJ
   have b0:=udf q b.NI
   have d1:=ue8 q r.r3
   have b6:=udr q b.Nh
   have c7:=ud8 q r.r0
   have c2:=uen q r.r4
   have c3:=ueE q r.r6
   have b1:=um3 q MG
   have b7:=un3 q mn
   have d2:=uft q AIg
   have b2:=udW q r.dn
   have e9:=uiY q bound
   have f0:=uid q gm
   have d3:=uiE q gn
   have f4:=ug3 q jn
   have d4:=uge q lm
   have b3:=udX q b.p9
   have c4:=udY q b.Ox
   have c5:=ud3 q b.p8
   have b4:=ueI q LN.xx
   have b8:=udh q b.n0
   have b9:=udt q b.n3
   have d6:=LWz q Mh
   have d7:=MzG q Mh
   have c6:=Jnu q Mh
   have d8:=M0d q Mh
   have b5:=IBo q Mh
   have c0:=FWu q LN
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R8q (z:=q) (uej q LN.cc) (ueC q mv.core.uii.OY) (Ayw q failB) (LF3 q Mh) (At0 q bad3) (uf5 q r.tn) (umJ q ln) (Agu q failB) (C6d q Mh) (HZF q Mh) (LVO q Mh) (IkM q Mh) (ueh q b.n1) (LT6 q Mh) (Aru q bad7) (HYM q Mh) (A6b q AYq) (ArN q bad6) e6 c1 b0 d1 b6 c7 c2 b1 b7 d2 b2 e9 f0 d3 f4 d4 (uer q MO pos) b3 (jF q pos) c5 b4 b8 b9 d6 d7 c6 d8 b5 c0
   .exact R8r (z:=q) (Ayw q failB) (LF3 q Mh) (At0 q bad3) (uf5 q r.tn) (umJ q ln) (Agu q failB) (Fnz q LN) (C6d q Mh) (HZF q Mh) (uej q LN.cc) (LVO q Mh) (IkM q Mh) (Js6 q Mh) (ueC q b.OY) (ueh q b.n1) (LT6 q Mh) (Aru q bad7) (LT5 q Mh) (HYM q Mh) (A6b q AYq) (ArN q bad6) e6 c1 b0 d1 b6 c7 c2 c3 b1 b7 d2 b2 e9 f0 d3 f4 d4 (ues q MO neg) b3 c4 c5 b4 b8 b9 d6 d7 c6 d8 b5 c0
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AWJ:=LN.AWJ (by decide)
   have g1:=Ac7 q gate.AMo
   have e6:=AYa q failB
   have d0:=ATK q gate.AAk
   have c1:=BK7 q AWJ
   have b0:=udf q b.NI
   have b6:=udr q b.Nh
   have c7:=ud8 q r.r0
   have c2:=uen q r.r4
   have c3:=ueE q r.r6
   have b1:=um3 q MG
   have b7:=un3 q mn
   have d2:=uft q AIg
   have b2:=udW q r.dn
   have f1:=ulq q jt
   have c8:=udy q r.un
   have d3:=uiE q gn
   have d4:=uge q lm
   have b3:=udX q b.p9
   have c4:=udY q b.Ox
   have c5:=ud3 q b.p8
   have b4:=ueI q LN.xx
   have b8:=udh q b.n0
   have b9:=udt q b.n3
   have f7:=SIP q Mh
   have c6:=Jnu q Mh
   have b5:=IBo q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R8s (z:=q) (ue8 q r.r3) (uf5 q r.tn) (ufd q r.ha) (ueb q LN.Kw) (ufe q r.sn) (ueC q b.OY) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) g1 e6 d0 c1 b0 b6 c7 c2 c3 b1 b7 (ugM q KG) d2 b2 f1 c8 d3 d4 (uer q MO pos) b3 c4 c5 b4 b8 b9 f7 c6 b5
   .exact R8t (z:=q) (ue8 q r.r3) (uf5 q r.tn) (ufd q r.ha) (ueb q LN.Kw) (ufe q r.sn) (ueC q b.OY) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) g1 e6 d0 c1 b0 b6 c7 c2 c3 b1 b7 (ugM q KG) d2 b2 f1 c8 d3 d4 (ues q MO neg) b3 c4 c5 b4 b8 b9 f7 c6 b5
theorem Peh {x:ℕ->ℚ} {z back:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (b:BAw x z)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):AZj x z:=by
 obtain ⟨joint,cr,xr,sr,LN,MO,AD1,bprices,Mh,spprices⟩:=w
 let q:KP:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have WX:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,AAl] using Mh
 have _s0:=by simpa only [q,AAl] using spprices
 have _g:=ALT q gate.AEZ
 have _g0:=BJq q gate.AY1
 have _g1:=BCf q gate.AP7
 have _g2:=HXz q gate.BTg
 have ht:(0:ℚ)=0:=rfl
 have mn:=LN.mn
 norm_num at mn
 have MG:=LN.AKC (by decide)
 norm_num at MG
 have AvK:=(LN.CWc rfl).2
 have triple:=LN.BmI rfl
 have a9:=Aso q gate.AOL
 have e6:=Ac7 q gate.AMo
 have f2:=ALT q gate.AEZ
 have e1:=Avh q gate.APS
 have d6:=A5e q gate.ATI
 have e0:=ATK q gate.AAk
 have e2:=A4G q gate.AM3
 have c9:=Bup q triple
 have b8:=udf q b.NI
 have b9:=udr q b.Nh
 have b4:=ueo q b.Ns
 have b7:=ueR q b.Oa
 have d0:=uiy q b.r0
 have f0:=uoP q b.r1
 have e4:=uiz q b.r3
 have b5:=ume q MG
 have c2:=uph q mn
 have c0:=usm q AvK
 have d1:=uej q LN.cc
 have b0:=udW q (le_refl 0)
 have b1:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have c3:=ueb q LN.Kw
 have b3:=udX q b.p9
 have c5:=udY q b.Ox
 have d3:=ud3 q b.p8
 have e5:=uhS q b.PE
 have c6:=ueI q LN.xx
 have c4:=ueC q b.OY
 have d4:=ug5 q rfl
 have d2:=uqA q b.hz
 have c1:=udh q b.n0
 have d7:=ueh q b.n1
 have c7:=udt q b.n3
 have e7:=O1F q _s
 have d8:=HZ2 q _s
 have e8:=O1M q _s
 have e3:=SHh q _s rfl
 have e9:=SIQ q _s rfl
 have d9:=SIW q _s rfl
 have d5:=M0C q _s
 have c8:=M70 q _s
 have b6:=HDG q _s
 have f1:=JoI q _s
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0t (z:=q) b7 (uiN q b.Ox) d2 (Cir q _s) (usA q RU.tr.2) (u2A q RU.tr.1) e0 b8 b9 b4 b5 c2 c0 (ugS q KG) b0 b1 b2 c3 (uer q MO pos) b3 (jF q pos) d3 c4 c7 e7 d5
  .exact R0u (z:=q) b5 c2 c0 d2 b6 (Cir q _s) (CJl q LN) (Bo6 q LN) e0 c9 b8 b9 b4 b7 d0 (ugS q KG) d1 b0 b1 b2 c3 (ues q MO neg) b3 c5 c6 c4 c7 e7 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0v (z:=q) b7 _g1 d1 c6 d2 (by change (-1)*q.dt<=0;norm_num[q]) (Cir q _s) d8 (BfV q LN) (BfW q LN) a9 c9 b8 b9 b4 b5 c2 c0 (uf9 q KG) b0 b1 b2 c3 (uer q MO pos) b3 (jF q pos) d3 d4 c1 d7 e9 d9
  .exact R0w (z:=q) _g1 d2 (by change (-1)*q.dt<=0;norm_num[q]) (Cir q _s) d8 (BfV q LN) (BfW q LN) a9 c9 b8 b9 b4 b7 d0 (uf9 q KG) d1 b0 b1 b2 c3 (ues q MO neg) b3 c5 c6 c4 d4 c1 d7 e9 d9
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0x (z:=q) d6 (AmE q KG) b8 b9 b4 b5 c2 c0 b0 b1 b2 c3 (uer q MO pos) b3 (jF q pos) d3 c4 c1 c7 c8 b6
  .exact R0y (z:=q) d6 (AmE q KG) b8 b9 b4 b7 d0 b5 c2 c0 b0 b1 b2 c3 (ues q MO neg) b3 c5 c4 c1 c7 c8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0z (z:=q) c1 (HZ2 q _s) (BJo q gate.A5f) (GSX q _s) b7 e0 c6 d2 c7 b6 (Cir q _s) c4 (BfV q LN) (BfW q LN) a9 e2 c9 b8 b9 b4 b5 c2 c0 (ugA q KG) b0 b1 b2 c3 (uer q MO pos) b3 (jF q pos) d3 d4 e3 d9 d5
  .exact R00 (z:=q) (HZ2 q _s) (BJo q gate.A5f) (GSX q _s) e0 d2 c7 b6 (Cir q _s) b5 c2 c0 (BfV q LN) (BfW q LN) a9 e2 c9 b8 b9 b4 b7 d0 (ugA q KG) d1 b0 b1 b2 c3 (ues q MO neg) b3 c5 c6 c4 d4 e3 d9 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R02 (z:=q) d0 d1 (ujr q (by change x 8-z-(2*0+0)≤x 8-z;simp)) c5 (uiN q b.Ox) c4 d4 (A0J q gate.AhO) (GSW q gate.Fk9) (CWR q gate.CWW) (FCt q LN) (HRr q LN) (BYo q RU.tr.1) (BIb q RU.tr.2) (Ah4 q gate.AMw) _g0 b7 c6 (by change (-1)*q.dt<=0;norm_num[q]) (Cir q _s) e1 c9 _g d6 b8 b9 b4 b5 c2 c0 (ugL q KG) b0 b1 b2 c3 (uer q MO pos) b3 (jF q pos) d3 c1 d8 d5 b6
  .exact R03 (z:=q) d7 c8 (CJl q LN) (Bo6 q LN) b6 (by change (-1)*q.dt<=0;norm_num[q]) (Cir q _s) e1 _g d6 c9 b8 b9 b4 b7 d0 (ugL q KG) d1 b0 b1 b2 c3 (ues q MO neg) b3 c5 c6 c4 c1 d8 d5
 .by_contra! KG
  rcases WX with pos|neg
  .exact R04 (z:=q) _g0 d6 b8 b9 b4 b5 c2 c0 (ugK q KG) b0 b1 b2 c3 (uer q MO pos) b3 (jF q pos) d3 c4 c1 c7 c8 b6
  .exact R05 (z:=q) _g0 d6 b8 b9 b4 b7 d0 b5 c2 c0 (ugK q KG) b0 b1 b2 c3 (ues q MO neg) b3 c5 c4 c1 c7 c8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R06 (z:=q) _g0 (HSb q _s) e1 (uiN q b.Ox) (usA q RU.tr.2) (u2A q RU.tr.1) _g2 d6 b8 b9 b7 b5 c2 c0 (ugJ q KG) b0 b1 b2 c3 (uer q MO pos) b3 (jF q pos) c4 c1 c7 c8 b6
  .exact Rz7 (z:=q) _g0 (HSb q _s) e1 d1 c6 _g2 d6 b8 b9 b4 b7 d0 b5 c2 c0 (ugJ q KG) b0 b1 b2 c3 (ues q MO neg) b3 c5 c4 c1 c7 c8 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact Rz8 (z:=q) (BJo q gate.A5f) (GSX q _s) b7 e2 d2 b6 (Cir q _s) d5 c4 (BfV q LN) (BfW q LN) a9 e6 e0 c9 b8 b9 b4 b5 c2 c0 (ugC q KG) b0 b1 b2 c3 (uer q MO pos) b3 (jF q pos) d3 d4 c1 e3
  .exact Rz9 (z:=q) (HZ2 q _s) (BJo q gate.A5f) (BhQ q gate.Bce) (GSX q _s) b5 e2 d2 (Cir q _s) d5 c0 (BfV q LN) (BfW q LN) a9 e6 e0 c9 b8 b9 b4 b7 d0 (ugC q KG) d1 b0 b1 b2 (ues q MO neg) b3 c5 c6 c4 d4 c1 e3 b6
 .by_contra! KG
  rcases WX with pos|neg
  .exact R0A (z:=q) a9 _g c9 b4 b7 d0 b5 c2 c0 (ugE q KG) b0 b1 b2 (uer q MO pos) b3 (jF q pos) c5 c1 d7 c8 b6
  .exact R0B (z:=q) a9 _g c9 b7 e4 b5 (ugE q KG) d1 b0 b1 b2 (ues q MO neg) b3 c5 e5 c6 c1 d7 c8 b6 f1
 .by_contra! KG
  rcases WX with pos|neg
  .exact R2l (z:=q) e6 e0 c9 b4 b7 d0 b5 c2 c0 (ugB q KG) b0 b1 b2 (uer q MO pos) b3 (jF q pos) c5 c7 e8 c8 b6
  .exact R2m (z:=q) e6 e0 c9 b4 b7 f0 e4 b5 (ugB q KG) d1 b0 b1 b2 (ues q MO neg) c5 e5 c6 d2 c7 e8 c8 b6
 .by_contra! KG
  have ARS:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  have AQ9:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) KG
  have AQd:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) KG)
  rcases WX with pos|neg
  .exact R0D (z:=q) _g1 b7 d1 c6 (LGi q rfl rfl (by simpa only [q,AAl] using spprices)) (A4F q b.n3 ARS) d7 (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) (LUU q _s0) a9 e2 c9 b8 b9 b4 b5 c2 c0 (Atx q b.n3 AQd) b0 b1 b2 (uer q MO pos) b3 (jF q pos) d3 d4 c1 d8 d9 b6
  .exact R0E (z:=q) (uf5 q le_rfl) c3 (OW4 q rfl rfl (by simpa only [q,AAl] using spprices)) (LGi q rfl rfl (by simpa only [q,AAl] using spprices)) _g1 d2 (Cir q _s) (EHd q LN) d7 (LUU q _s0) (A4F q b.n3 ARS) (by change (5242880+((-4)*q.KW+((-2)*q.Kp+((-10)*q.KN+((-8)*q.Ku+(q.KV+(11*q.KL+(2*q.MD+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [AQ9,b.n3]) a9 e2 c9 b8 b9 b4 b7 (Atx q b.n3 AQd) d1 b0 b1 b2 (ues q MO neg) b3 d3 c6 c4 d4 c1 d8 d9 b6
 .by_contra! KG
  obtain ⟨AMA,Aeu⟩:=KG
  rcases WX with pos|neg
  .exact R0F (z:=q) e1 d6 c9 b4 b7 d0 b5 c2 c0 (umf q Aeu) (ugj q AMA) b0 b1 b2 (uer q MO pos) b3 (jF q pos) c5 c1 c8 b6
  .exact R0G (z:=q) e1 d6 c9 b4 d0 e4 b5 (umf q Aeu) (ugj q AMA) d1 b0 b1 b2 (ues q MO neg) b3 c5 e5 c6 c1 c7 c8 b6
theorem O2W {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ} (RU:Geo74 x) (gate:AMn x z)
 (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db) (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (ri:ufj x) (le:AfX x)
 (w:uiR .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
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
 have AvK:=(LN.CWc rfl).2
 have triple:=LN.BmI rfl
 have a9:=Aso q gate.AOL
 have f4:=ALT q gate.AEZ
 have f3:=ATK q gate.AAk
 have c2:=Bup q triple
 have b0:=udf q b.NI
 have d3:=ue8 q r.r3
 have b3:=udr q b.Nh
 have c3:=ud8 q r.r0
 have d4:=uen q r.r4
 have d1:=ueo q b.Ns
 have c8:=ueR q b.Oa
 have b4:=ueE q r.r6
 have b5:=ume q MG
 have c4:=uph q mn
 have b7:=usm q AvK
 have c5:=uej q LN.cc
 have b8:=udW q r.dn
 have d9:=uf5 q r.tn
 have d5:=ugu q r.ht
 have b9:=udy q r.un
 have e4:=ujs q r.ixn
 have e5:=ufd q r.ha
 have b1:=ueb q LN.Kw
 have e7:=ufe q r.sn
 have b2:=udX q b.p9
 have b6:=udY q b.Ox
 have c6:=ud3 q b.p8
 have c0:=ueI q LN.xx
 have c9:=ueC q b.OY
 have d0:=udh q b.n0
 have d2:=ueh q b.n1
 have c7:=Jnr q Mh
 have e9:=SJB q Mh
 have e0:=M0C q Mh
 have d8:=HDG q Mh
 have c1:=JoI q Mh
 constructor
 .by_contra! KG
  rcases WX with pos|neg
  .exact R8u (z:=q) (udt q mv.core.uii.n3) (GSW q gate.Fk9) (CWR q gate.CWW) (OW5 q Mh) b3 c5 c6 c0 c9 (Cir q Mh) (Ah4 q gate.AMw) (C54 q LN) e5 e7 (FoE q Mh) a9 _g c2 b0 d3 c3 d4 b4 b5 c4 b7 (AlP q mv.tn KG) b8 d5 b9 b1 (uer q MO pos) b2 (jF q pos) b6 d0 d2 c1
  .exact R8v (z:=q) b7 (udt q b.n3) (Cir q Mh) (CJl q LN) (Bo6 q LN) c9 (FoE q Mh) a9 _g c2 b0 d3 c3 d4 b4 b5 (AlP q mv.tn KG) c5 b8 d5 b9 e5 b1 e7 (ues q MO neg) b2 b6 c0 d0 d2 c1
 .by_contra! KG
  rcases WX with pos|neg
  .exact R8w (z:=q) c5 c0 (uqA q b.hz) (Cir q Mh) (udt q b.n3) (LT7 q Mh) f3 c2 b0 b3 d1 c8 b5 c4 b7 (ugb q KG) b8 d9 b9 b1 (uer q MO pos) b2 c6 d2 e0 c1
  .exact R8x (z:=q) c9 (uqA q b.hz) (Cir q Mh) (uiy q b.r0) (udt q b.n3) (LT7 q Mh) f3 c2 b0 b3 d1 c8 b4 b5 (ugb q KG) c5 b8 d9 b9 e4 b1 (ues q MO neg) b2 b6 c0 d2 e0 c1
 .intro hd ht hu hi
  by_contra lY
  obtain ⟨h1,h2⟩:=not_or.mp lY
  have KG:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases WX with pos|neg
  .exact R8y (z:=q) (udt q b.n3) (uqA q b.hz) (Cir q Mh) (BfV q LN) (BfW q LN) c1 (FoF q Mh) c4 d9 (FoE q Mh) (HYN q Mh) c2 b0 b3 d1 c8 b5 b7 b8 b9 b1 (uer q MO pos) b2 (jF q pos) c6 c0 d0 d2 c7 e9 e0 d8 (utf q ⟨ht,KG⟩)
  .exact R8z (z:=q) (udt q b.n3) (M75 q Mh) (M70 q Mh) (uqA q b.hz) (Cir q Mh) (BfV q LN) (BfW q LN) (uiy q b.r0) c1 (FoF q Mh) d9 (FoE q Mh) (HYN q Mh) c2 b0 b3 d1 c8 b4 c5 b8 b9 e4 b1 (ues q MO neg) b2 b6 c0 c9 d0 d2 c7 e9 e0 d8 (utf q ⟨ht,KG⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AvK:=(LN.CWc rfl).2
   have triple:=LN.BmI rfl
   have f2:=AYa q failB
   have c2:=Bup q triple
   have b0:=udf q b.NI
   have d3:=ue8 q r.r3
   have b3:=udr q b.Nh
   have c3:=ud8 q r.r0
   have d4:=uen q r.r4
   have b4:=ueE q r.r6
   have b5:=ume q MG
   have c4:=uph q mn
   have b7:=usm q AvK
   have e1:=uft q AIg
   have c5:=uej q LN.cc
   have e2:=uiY q bound
   have e3:=uid q gm
   have d6:=ug3 q jn
   have b1:=ueb q LN.Kw
   have e6:=umJ q ln
   have b2:=udX q b.p9
   have b6:=udY q b.Ox
   have c6:=ud3 q b.p8
   have c0:=ueI q LN.xx
   have c9:=ueC q b.OY
   have d7:=udt q b.n3
   have c7:=Jnr q Mh
   have d8:=HDG q Mh
   have c1:=JoI q Mh
   by_contra! KG
   obtain ⟨lY,bad1,bad2,bad3,AYq,bad5,bad6,bad7,Aa6,bad9,bad10,bad11⟩:=KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R9A (z:=q) (BLA q bad5) (B9U q bad1) (ueR q mv.core.uii.Oa) (u3s q ASk) (ufd q mv.ha) (ufe q mv.sn) (uiN q mv.core.uii.Ox) (Ayw q failB) (GSX q Mh) (HSb q Mh) (LGj q bprices) (LGk q bprices) (LGl q bprices) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (IZ9 q LN) (BYo q RU.tr.1) (BIb q RU.tr.2) c5 (ugu q r.ht) c0 c9 (BIZ q Aa6) (Bxw q bad11) (Cir q Mh) (C54 q LN) (Agu q failB) b4 b6 d4 (udW q r.dn) (udh q b.n0) (ueh q b.n1) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (HYN q Mh) (FoF q Mh) (FoE q Mh) (Bo6 q LN) (FG9 q LN) (At0 q bad3) (ArN q bad6) (Aru q bad7) f2 c2 b0 d3 b3 c3 b5 c4 b7 e1 e2 e3 d6 b1 e6 (uer q MO pos) b2 (jF q pos) c6 d7 c7 d8 c1
   .exact R9B (z:=q) (u3s q ASk) (ugu q mv.ht) (BIZ q Aa6) (Bxw q bad11) (Cir q Mh) (Ayw q failB) (HSb q Mh) (OWA q Mh) (LGj q bprices) (LGk q bprices) (OW6 q bprices) (LGl q bprices) (CG1 q mv.AAS.fst) (Bxv q mv.AAS.sh) (BmM q RU.degrees.polar) (Fj5 q LN) (uiE q gn) (C54 q LN) (Agu q failB) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (udh q b.n0) (ueh q b.n1) (HYN q Mh) (FoF q Mh) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) b3 (udW q r.dn) (FoE q Mh) (Bo6 q LN) (FG9 q LN) (At0 q bad3) (ArN q bad6) (Aru q bad7) f2 c2 b0 d3 c3 d4 b4 e1 c5 e2 e3 d6 b1 e6 (ues q MO neg) b2 b6 c6 c0 c9 d7 c7 d8 c1
  .let q:KP:=⟨0,back,Ov,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=LN.mn
   norm_num at mn
   have MG:=LN.AKC (by decide)
   norm_num at MG
   have AvK:=(LN.CWc rfl).2
   have triple:=LN.BmI rfl
   have f1:=Ac7 q gate.AMo
   have c2:=Bup q triple
   have b0:=udf q b.NI
   have b3:=udr q b.Nh
   have c3:=ud8 q r.r0
   have d1:=ueo q b.Ns
   have c8:=ueR q b.Oa
   have b4:=ueE q r.r6
   have b5:=ume q MG
   have c4:=uph q mn
   have b7:=usm q AvK
   have b8:=udW q r.dn
   have d5:=ugu q r.ht
   have b9:=udy q r.un
   have d6:=ug3 q jn
   have b1:=ueb q LN.Kw
   have b2:=udX q b.p9
   have b6:=udY q b.Ox
   have c6:=ud3 q b.p8
   have d0:=udh q b.n0
   have d7:=udt q b.n3
   have e8:=SHi q Mh
   have c7:=Jnr q Mh
   have f0:=M75 q Mh
   by_contra! KG
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact R9C (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q AIg) (ufd q r.ha) (ufe q r.sn) (HDG q Mh) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [SP.low]) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (FoF q Mh) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) f1 c2 b0 b3 c3 c8 b4 b5 c4 b7 (ugM q KG) b8 d5 b9 d6 b1 (uer q MO pos) b2 b6 c6 d0 d7 e8 c7 f0
   .exact R9D (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q AIg) (ufd q r.ha) (ufe q r.sn) (HDG q Mh) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [SP.low]) (by change ((-348500)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [SP.range]) (FoF q Mh) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (AYa q failB) f1 c2 b0 b3 c3 d1 c8 b4 b5 c4 b7 (ugM q KG) b8 d5 b9 d6 b1 (ues q MO neg) b2 b6 d0 d7 e8 c7 f0
end ProximityPrize.SubmissionBinaryLower.ucl
