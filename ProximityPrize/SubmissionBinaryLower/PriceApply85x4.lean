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
import ProximityPrize.SubmissionBinaryLower.TZH4New66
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
import ProximityPrize.SubmissionBinaryLower.G5Gates77Bridge
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem wcc (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
section
open uga FQ RationalRows
private theorem packedMode1024 (z:wb9)
 (jet:u1Y 1024 .psi z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14
  ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
  (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr z.mix z.back) :
 seen (coords z) g5D125:=by
 obtain ⟨mode,J,⟨jf,⟨d,minD,_,_,je,jd,_⟩,_⟩,pay⟩:=jet
 norm_num at minD
 cases mode with
 | e =>
  have b:J+4096<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19)):=by linear_combination je rfl+2*minD
  exact Or.inl ⟨⟨VrU z J b pay,⟨VfF z J b pay,FFk z J b pay⟩⟩,⟨VlJ z J b pay,⟨Voh z J b pay,jKg z J b pay⟩⟩⟩
 | d =>
  have b:J+2048<=(2*(z.x18-z.x19)+(z.x15-2*z.x19)):=by linear_combination jd rfl+minD
  exact Or.inr (Or.inl ⟨jgT z J b pay,⟨Fvo z J b pay,FrX z J b pay⟩⟩)
 | z =>
  have b:J<=0:=jf
  exact Or.inr (Or.inr ⟨Fi5 z J b pay,jky z J b pay⟩)
end
theorem Vlz {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23))
 :Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a215:=VZM q tFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a500:=uAwc q (by simpa only [q,wcc] using prices)
 have a516:=uAwf q (by simpa only [q,wcc] using prices)
 have a783:=uCLd q (by simpa only [q,wcc] using prices)
 have a837:=uAyY q (by simpa only [q,wcc] using prices)
 have a861:=uAgS q (by simpa only [q,wcc] using prices)
 have a905:=VXt q (by simpa only [q,wcc] using prices)
 have a994:=uww q geo.tr.2
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1085:=uAeu q geo.tr.1
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 have a1112:=uCFr q band
 have a1113:=uCFs q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB30 (z:=q) ⟨⟨⟨⟨⟨(wei q gate.crossFour68),⟨a19,(wii q gate.cross15)⟩⟩,⟨⟨(qDQ q (by simpa only [q,wcc] using prices)),a861⟩,⟨a500,a331⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,(ubz q pos)⟩⟩,⟨⟨a300,(g5ofgzerodtrev q rfl)⟩,⟨a174,a175⟩⟩⟩,⟨⟨a122,⟨a330,a332⟩⟩,⟨⟨(ugS q bad),(g5ofgplain_hz q b.hz)⟩,⟨a905,a215⟩⟩⟩⟩⟩,⟨(g5geog5D123 q geo.tr.1),(g5bandg5D203 q band)⟩⟩
  ·let wG761:=(g5NeedG761_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uB31 (z:=q) ⟨⟨⟨⟨⟨wG761.1,⟨wG761.2,(qDQ q (by simpa only [q,wcc] using prices))⟩⟩,⟨a861,⟨a500,a331⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨a300,⟨(g5ofgzerodtrev q rfl),a293⟩⟩⟩,⟨⟨a174,⟨a175,(ugS q bad)⟩⟩,⟨(g5ofgplain_hz q b.hz),⟨a905,a215⟩⟩⟩⟩⟩,(g5bandg5D203 q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB32 (z:=q) a20 a30 a118 a130 a174 a175 a215 (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a330 a337 a348 a349 a516 a905 a1112 a1099 a1011
  ·exact uB33 (z:=q) a18 (by change (-1)*q.dt<=0;norm_num[q]) (qjx q (by simpa only [q,wcc] using prices)) a20 a30 a115 a118 a122 a127 a130 a134 a174 a175 a215 (uf9 q bad) a293 a294 a300 a302 a320 a327 a330 a331 a332 a337 a341 a348 a349 a516 a905 a1085 a1112 a1013 a994
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB34 (z:=q) a13 (weX q bad) a115 a118 a127 a174 a175 a215 a294 a300 a302 a307 a320 (ubz q pos) a331 a341 a348 a350 a500 a783
  ·exact uB35 (z:=q) a13 (weX q bad) a115 a118 a127 a130 a134 a174 a175 a215 a294 a300 a302 a307 a320 a327 a341 a348 a350 a500 a783
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB36 (z:=q) ⟨⟨⟨⟨⟨a20,⟨a30,(wg1 q gate.crossPlus73)⟩⟩,⟨(qDQ q (by simpa only [q,wcc] using prices)),⟨a861,a500⟩⟩⟩,⟨⟨a331,⟨a127,a130⟩⟩,⟨a115,⟨a118,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a302,(ubz q pos)⟩⟩,⟨a300,⟨a174,a175⟩⟩⟩,⟨⟨a122,⟨a330,a332⟩⟩,⟨⟨(ugA q bad),(g5ofgplain_hz q b.hz)⟩,⟨a905,a215⟩⟩⟩⟩⟩,⟨a1013,(g5bandg5D203 q band)⟩⟩
  ·exact uB37 (z:=q) a175 (qjx q (by simpa only [q,wcc] using prices)) a293 a1112 a20 a30 a115 a118 a127 a130 a174 a215 (ugA q bad) a294 a300 a302 a307 a320 a331 a341 a500 a861 a905
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB38 (z:=q) a293 a1112 (wdJ q gate.cross3) a349 (wcX q gate.crossFour73) a13 a30 a115 a118 a127 a174 a175 a215 (ugL q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a348 a516 a905
  ·exact uB39 (z:=q) (qjx q (by simpa only [q,wcc] using prices)) a293 a1112 (wdJ q gate.cross3) a349 (wcX q gate.crossFour73) a13 a30 a115 a118 a127 a130 a174 a215 (ugL q bad) a294 a300 a302 a307 a320 a331 a337 a341 a348 a516 a905
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4A (z:=q) (wdJ q gate.cross3) a330 a130 a1010 a1011 a13 a115 a118 a127 a174 a175 a215 (ugK77_weak q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a341 a348 a350 a500 a783
  ·exact uB4B (z:=q) (wdJ q gate.cross3) a905 a293 a30 a1112 a13 a115 a118 a127 a130 a134 a174 a175 a215 (ugK77_weak q bad) a294 a300 a302 a307 a320 a327 a341 a348 a350 a500 a783
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4C (z:=q) (wdJ q gate.cross3) a13 a115 a118 a127 a174 a175 a215 (ugJ77_weak q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a341 a348 a350 a500 a783
  ·exact uB4D (z:=q) ⟨⟨⟨⟨⟨a13,a30⟩,⟨a783,⟨a500,a327⟩⟩⟩,⟨⟨a348,a127⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a350,a320⟩,⟨a294,⟨a341,a302⟩⟩⟩,⟨⟨a300,⟨a293,a134⟩⟩,⟨a174,⟨(ugJ77_weak q bad),a215⟩⟩⟩⟩⟩,(g5bandg5D203 q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4E (z:=q) a337 (wg1 q gate.crossPlus73) (by change (-1)*q.dt<=0;norm_num[q]) (qDQ q (by simpa only [q,wcc] using prices)) a30 a1112 a20 a115 a118 a127 a174 a175 a215 (ugC q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a341 a348 a500 a905
  ·exact uB4F (z:=q) a337 (wg1 q gate.crossPlus73) (by change (-1)*q.dt<=0;norm_num[q]) (qDQ q (by simpa only [q,wcc] using prices)) a293 a30 a1112 a20 a115 a118 a127 a130 a174 a175 a215 (ugC q bad) a294 a300 a302 a307 a320 a331 a341 a348 a500 a905
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4G (z:=q) a349 a13 a30 a127 a130 a134 a174 a175 (ugE q bad) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a337 a348 a516 a783 a861 a905
  ·exact uB4H (z:=q) a349 a905 a13 a30 a127 a134 a140 a174 a175 a215 (ugE q bad) a294 a300 a302 a320 a327 a333 a337 a348 a350 a516 a783 a837 a861
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBta (z:=q) a349 a19 a30 a127 a130 a134 a174 a175 (ugB q bad) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a337 a348 a350 a516 a905
  ·exact uBtb (z:=q) a349 a19 a30 a127 a130 a134 a140 a174 a175 a215 (ugB q bad) a294 a300 a302 a320 a327 a333 a337 a348 a350 a516 a905
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4I (z:=q) (xQI q (by simpa only [q,wcc] using spprices)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a18 a20 a30 a118 a130 a174 a175 a215 (wet q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a330 a337 a341 a348 a349 a516 a905 a1112 a1010 a1111
  ·exact uB4J (z:=q) a18 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (xQI q (by simpa only [q,wcc] using spprices)) (wfc q b.n3 badx23) a20 a30 a115 a118 a127 a130 a174 a215 (wet q b.n3 badx6) a293 a294 a300 a302 a320 a331 a337 a341 a348 a349 a516 a905 a1113
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4K (z:=q) a115 a118 a349 a13 a30 a127 a130 a134 a174 a175 a215 (ugj q badL) a294 a300 a302 a307 a320 (ubz q pos) a327 a337 a348 a516 a783 a905
  ·exact uB4L (z:=q) a349 a13 a30 a127 a134 a140 a174 a175 a215 (ugj q badL) a294 a300 a302 a307 a320 a327 a333 a337 a348 a516 a783 a837 a905
theorem uCYJ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a116:=Fsq q r.hb
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a215:=VZM q tFee
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a516:=uAwf q prices
 have a680:=uAxR q prices
 have a762:=uAf8 q prices
 have a837:=uAyY q prices
 have a861:=uAgS q prices
 have a905:=VXt q prices
 have a966:=uml q geo.tr.1
 have a998:=VTp q band
 have a1009:=uCEj q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuX (z:=q) ⟨⟨⟨⟨⟨a10,⟨a19,a30⟩⟩,⟨(Vuh q prices),⟨a861,(qjx q prices)⟩⟩⟩,⟨⟨a348,⟨a115,a350⟩⟩,⟨a320,⟨a302,(ubz q pos)⟩⟩⟩⟩,⟨⟨⟨a349,⟨a293,a305⟩⟩,⟨a313,⟨a126,(ue8 q r.r3)⟩⟩⟩,⟨⟨a174,⟨a175,a301⟩⟩,⟨(ugD q bad),⟨a905,a215⟩⟩⟩⟩⟩,(g5bandg5D203 q band)⟩
  ·exact uBuY (z:=q) (ue8 q r.r3) (ud8 q r.r0) a341 (Vuh q prices) a175 (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) a130 a966 a998 (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) a10 a19 a30 a115 a116 a126 a127 a133 a174 a215 (ugD q bad) a293 a301 a302 a305 a313 a320 a327 a348 a349 a350 a837 a861
 ·by_contra! bad
  exact uBuZ (z:=q) a19 a30 a115 a118 a127 a130 a174 a215 (ugb q bad) a294 a298 a302 a307 a320 a331 a341 a349 a350 a861
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBua (z:=q) a19 a30 a115 a118 a122 a127 a130 a174 a215 a293 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a350 a516 a680 a762 a861 a905 a1009 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBub (z:=q) a19 a30 a115 a118 a127 a130 a174 a215 a293 a294 a297 a298 a302 a320 a331 a337 a341 a346 a348 a349 a350 a516 a680 a762 a861 a905 a998 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine512:=band.fine512 (by decide)
   have a17:=wef q failB
   have a30:=wic q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a215:=VZM q tFee
   have a285:=uft q boost0
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a443:=xRb q prices
   have a680:=uAxR q prices
   have a762:=uAf8 q prices
   have a910:=uCL5 q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuc (z:=q) ⟨⟨(g5ofgmove_tn q r.tn),(wix q failB)⟩,⟨(wth q bad8),(g5ofgmove_r5 q r.r5)⟩⟩ (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (qjx q prices) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (udt q b.n3) (wjt q bad4) (xVb q prices) (uml q geo.tr.1) (uen q r.r4) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (udW q r.dn) (ufd q r.ha) (ufe q r.sn) (VXt q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wiC q bad3) (uej q band.cc) (whI q bad7) (VTp q band) (wg9 q bad6) a17 a30 a115 a117 a118 a125 a174 a215 a285 a295 a296 a306 a307 a311 a320 (ubz q pos) a331 a337 a341 a348 a349 a443 a680 a762 a910
   ·exact uBud (z:=q) ⟨(g5ofgmove_tn q r.tn),⟨(wix q failB),(wth q bad8)⟩⟩ (un3 q mn) (udt q b.n3) (FtU q prices) (qjx q prices) (wjt q bad4) (xVb q prices) (uCEj q band) (uen q r.r4) (udW q r.dn) (ufd q r.ha) (ufe q r.sn) (VXt q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wiC q bad3) (uej q band.cc) (whI q bad7) (VTp q band) (wg9 q bad6) a17 a30 a115 a117 a118 a125 a133 a174 a215 a285 a295 a296 a306 a307 a311 a320 a327 a331 a337 a341 a348 a349 a443 a680 a762 a910
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=wei q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a215:=VZM q tFee
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a443:=xRb q prices
   have a500:=uAwc q prices
   have a762:=uAf8 q prices
   have a861:=uAgS q prices
   by_contra! bad
   exact uBue (z:=q) (uen q r.r4) (uft q boost0) (uCL5 q prices) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) a10 a115 a118 a125 a130 a133 a174 a175 a215 (ugM q bad) a294 a301 a302 a306 a320 a327 a331 a337 a341 a348 a350 a443 a500 a762 a861
theorem stf64 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23))
 :Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have triple:=band.triple64x73 rfl
 have a9:=wg1 q gate.crossPlus73
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a65:=wmZ q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a170:=VNw q tFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a454:=uAwS q (by simpa only [q,wcc] using prices)
 have a575:=uCJ2 q (by simpa only [q,wcc] using prices) rfl
 have a718:=Xop q (by simpa only [q,wcc] using prices)
 have a787:=uCLh q (by simpa only [q,wcc] using prices)
 have a844:=uCLv q (by simpa only [q,wcc] using prices)
 have a865:=jUV q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  exact uB4M (z:=q) a19 a65 a115 a118 a127 a130 a143 a170 (ugS q bad) a293 a294 a300 a302 a307 a320 a331 a350 a454 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4N (z:=q) a20 a293 a337 a144 (ueC q b.p14) a844 (wky q band) (wkt q band) a9 a65 a115 a118 a127 a130 a143 a159 a170 (uf9 q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a346 a348 a575 a718 a865
  ·exact uB4O (z:=q) a144 a159 (ueC q b.p14) a844 a20 (wky q band) (wkt q band) (zka q band) a9 a65 a115 a118 a127 a130 a143 a170 (uf9 q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a575 a718 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4P (z:=q) ⟨⟨⟨⟨⟨a13,(weX q bad)⟩,⟨a65,⟨(qBF q (by simpa only [q,wcc] using prices)),a331⟩⟩⟩,⟨⟨a348,⟨a127,a115⟩⟩,⟨a118,⟨a350,a320⟩⟩⟩⟩,⟨⟨⟨a294,(ueC q b.p14)⟩,⟨a302,⟨(ubz q pos),a300⟩⟩⟩,⟨⟨a293,⟨a143,a144⟩⟩,⟨a787,⟨a844,a170⟩⟩⟩⟩⟩,⟨(wky q band),(g5bandg5D204 q band)⟩⟩
  ·exact uB4Q (z:=q) ⟨⟨⟨⟨⟨⟨a13,⟨(weX q bad),a65⟩⟩,⟨(qBF q (by simpa only [q,wcc] using prices)),⟨a327,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨(ueC q b.p14),a302⟩⟩,⟨a300,⟨a293,a134⟩⟩⟩,⟨⟨a143,⟨a144,a787⟩⟩,⟨⟨a865,a844⟩,⟨a718,a170⟩⟩⟩⟩⟩,(wkt q band)⟩,⟨(wky q band),(g5bandg5D204 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4R (z:=q) ⟨⟨⟨⟨⟨⟨a19,⟨a20,a65⟩⟩,⟨⟨(wii q gate.cross15),a9⟩,⟨a575,a327⟩⟩⟩,⟨⟨⟨a331,a348⟩,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨(ueC q b.p14),⟨a302,(ubz q pos)⟩⟩,⟨⟨a346,a300⟩,⟨a293,a134⟩⟩⟩,⟨⟨⟨a143,(g5ofgplain_p16 q b.p16)⟩,⟨a144,a159⟩⟩,⟨⟨(ugA q bad),a865⟩,⟨a844,a170⟩⟩⟩⟩⟩,⟨(wkt q band),(wky q band)⟩⟩,⟨(g5geog5D123 q geo.tr.1),⟨(g5geog5D128 q geo.tr.2),(g5bandg5D204 q band)⟩⟩⟩
  ·exact uB4S (z:=q) ⟨⟨⟨⟨⟨⟨a19,⟨a20,a65⟩⟩,⟨(wii q gate.cross15),⟨a9,a575⟩⟩⟩,⟨⟨a331,⟨a348,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,(ueC q b.p14)⟩⟩,⟨⟨a302,a346⟩,⟨a300,a293⟩⟩⟩,⟨⟨a143,⟨a144,a159⟩⟩,⟨⟨(ugA q bad),a865⟩,⟨a844,a170⟩⟩⟩⟩⟩,(wkt q band)⟩,⟨(wky q band),(g5bandg5D204 q band)⟩⟩
 ·by_contra! bad
  let wG789:=(g5NeedG789_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
  exact uB4T (z:=q) ⟨wG789.1,wG789.2⟩ a12 a787 (by change q.dt<=0;norm_num[q]) (ueC q b.p14) a349 (wky q band) (wkt q band) (wcX q gate.crossFour73) a13 a65 a115 a118 a127 a130 a143 a170 (ugL q bad) a293 a294 a302 a307 a320 a331 a348 a718 a844 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4U (z:=q) (ugK77 q bad) a12 a293 a718 a865 a144 (qBF q (by simpa only [q,wcc] using prices)) (ueC q b.p14) (wky q band) (wkt q band) (g5EvenOk q gate.crossEven75) a13 a65 a115 a118 a127 a130 a143 a170 (ugK77_weak q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a787 a844
  ·exact uB4V (z:=q) (ugK77 q bad) a12 a331 a718 a865 (qBF q (by simpa only [q,wcc] using prices)) (ueC q b.p14) a144 (wl1 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (wky q band) (wkt q band) (g5EvenOk q gate.crossEven75) a13 a65 a115 a118 a127 a130 a134 a143 a170 (ugK77_weak q bad) a293 a294 a300 a302 a307 a320 a327 a348 a350 a787 a844
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4W (z:=q) a12 (qBF q (by simpa only [q,wcc] using prices)) a293 a718 a865 (wky q band) (wkt q band) (g5EvenOk q gate.crossEven75) a13 a65 a115 a118 a127 a130 a143 a170 (ugJ77_weak q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a787 a844
  ·exact uB4X (z:=q) a12 (qBF q (by simpa only [q,wcc] using prices)) a331 a718 a865 (wky q band) (wkt q band) (g5EvenOk q gate.crossEven75) a13 a65 a115 a118 a127 a130 a134 a143 a170 (ugJ77_weak q bad) a293 a294 a300 a302 a307 a320 a327 a348 a350 a787 a844
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4Y (z:=q) a130 a293 a348 (ueC q b.p14) (wky q band) (wkt q band) a19 a20 a65 a115 a118 a127 a143 a144 a170 (ugC q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a844 a865
  ·exact uB4Z (z:=q) a348 (ueC q b.p14) (wky q band) (wkt q band) a19 a20 a65 a115 a118 a127 a130 a143 a170 (ugC q bad) a293 a294 a300 a302 a307 a320 a331 a844 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4a (z:=q) a12 a13 a65 a127 a130 a134 a143 a144 (ugE q bad) a294 a302 (ukz q fee pos) a320 (ubz q pos) a327 a348 a350 a718 a844 a865
  ·exact uB4b (z:=q) a12 a13 a65 a127 a130 a134 a140 a143 a144 a170 (ugE q bad) a294 a302 a320 a327 a333 a348 a350 a718 a844 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtd (z:=q) a12 a130 a134 a327 (uqA q b.hz) a348 a454 a293 (wzB q band) a19 a65 a115 a118 a127 a143 a144 a170 (ugB q bad) a294 a300 a302 a320 (ubz q pos) a331 a350 a718 a844 a865
  ·let wG1441:=(g5NeedG1441_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,0,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uBte (z:=q) wG1441 (wei q gate.crossFour68) a140 a333 (uqA q b.hz) a348 a454 a293 (wzB q band) a19 a65 a115 a118 a127 a130 a134 a143 a144 a170 (ugB q bad) a294 a300 a302 a320 a327 a350 a718 a844 a865
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4c (z:=q) ⟨(g3variation q bad).2.1,(g3variation q bad).1⟩ (wfc q b.n3 badx23) a130 a293 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (xRl q (by simpa only [q,wcc] using spprices)) a9 a20 a65 a115 a118 a127 a143 a144 a159 a170 (wet q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a346 a348 a349 a575 a718
  ·exact uB4d (z:=q) ⟨(g3variation q bad).2.1,(g3variation q bad).1⟩ (wfc q b.n3 badx23) (ueC q b.p14) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (xRl q (by simpa only [q,wcc] using spprices)) a9 a20 a65 a115 a118 a127 a130 a143 a170 (wet q b.n3 badx6) a293 a294 a300 a302 a320 a331 a337 a346 a348 a349 a575 a718
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4e (z:=q) (g5ofG77_gplaneh25 q gate.g77) a12 a331 a13 a65 a127 a130 a134 a143 a144 a170 (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a348 a350 a718 a787 a844
  ·exact uB4f (z:=q) ⟨⟨a293,a865⟩,(wzB q band)⟩ a12 a13 a65 a127 a130 a134 a140 a143 a144 a170 (ugj q badL) a294 a300 a302 a320 a327 a333 a348 a350 a718 a787 a844
theorem FzW {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23))
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have triple:=band.triple64x73 rfl
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=wii q gate.cross15
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a65:=wmZ q triple
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a170:=VNw q tFee
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a461:=uAwV q prices
 have a576:=uCJ3 q prices
 have a718:=Xop q prices
 have a733:=uCLR q prices
 have a865:=jUV q prices
 have a896:=uAys q prices
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuf (z:=q) (qDk q prices) a19 (xNx q prices) a10 a65 a115 a117 a126 a143 a144 a159 a170 (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a348 a349 a350 a576 a733 a865
  ·exact uBug (z:=q) (qDk q prices) a19 a341 (xNx q prices) a10 a65 a115 a117 a125 a126 a133 a143 a170 (ugD q bad) a293 a301 a302 a305 a313 a320 a327 a337 a348 a349 a350 a576 a733 a865
 ·by_contra! bad
  exact uBuh (z:=q) a307 a341 a8 a19 a65 a115 a118 a127 a130 a143 a170 (ugb q bad) a293 a294 a298 a302 a320 a331 a337 a349 a350 a733 a865
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBui (z:=q) ⟨⟨⟨⟨⟨a65,⟨a896,(Vtb q prices)⟩⟩,⟨a307,⟨a331,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨a350,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨(ubz q pos),a346⟩⟩,⟨a349,⟨a298,a293⟩⟩⟩,⟨⟨a143,⟨a297,(xQO q prices)⟩⟩,⟨a865,⟨a718,a170⟩⟩⟩⟩⟩,(uhm q ⟨ht,bad⟩)⟩
  ·exact uBuj (z:=q) ⟨⟨⟨⟨⟨a65,⟨a896,(Vtb q prices)⟩⟩,⟨a307,⟨a331,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨a350,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a341,a302⟩⟩,⟨a346,⟨a349,a298⟩⟩⟩,⟨⟨a293,⟨a143,a297⟩⟩,⟨⟨(xQO q prices),a865⟩,⟨a718,a170⟩⟩⟩⟩⟩,(uhm q ⟨ht,bad⟩)⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have triple:=band.triple64x73 rfl
   have a17:=wef q failB
   have a65:=wmZ q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a170:=VNw q tFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a461:=uAwV q prices
   have a896:=uAys q prices
   have a930:=Vtb q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuk (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),(zin q bad1)⟩,⟨(wiC q bad3),⟨(wg9 q bad6),a65⟩⟩⟩,⟨⟨(whI q bad7),(xHS q bad11)⟩,⟨(FtF q prices),⟨a930,(qBw q prices)⟩⟩⟩⟩,⟨⟨⟨a327,(g5ofgplain_p8 q b.p8)⟩,⟨a348,⟨(ueR q b.p17),a115⟩⟩⟩,⟨⟨a118,⟨a350,a320⟩⟩,⟨a341,⟨(ubz q pos),(ueh q b.n1)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(uf5 q r.tn),a293⟩,⟨a133,⟨a305,a313⟩⟩⟩,⟨⟨a126,⟨a117,a125⟩⟩,⟨a143,⟨a285,(g5ofgplain_p12 q b.p12)⟩⟩⟩⟩,⟨⟨⟨a312,a306⟩,⟨(by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]),⟨(g5ofgplain_p13rev q b.p13),a295⟩⟩⟩,⟨⟨a296,⟨(wix q failB),(Xop q prices)⟩⟩,⟨(g5ofgmove_r5 q r.r5),⟨(g5ofgmove_r2 q r.r2),a170⟩⟩⟩⟩⟩⟩,⟨(wiv q geo.tr.1),(wzB q band)⟩⟩
   ·let wG165:=(ex.G165 j l g jn jt jo ln lm gn gm w77)
    exact uBul (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),(zin q bad1)⟩,⟨(wiC q bad3),(wg9 q bad6)⟩⟩,⟨⟨a65,(whI q bad7)⟩,⟨(xHS q bad11),⟨wG165.1,wG165.2.1⟩⟩⟩⟩,⟨⟨⟨wG165.2.2,a930⟩,⟨(qBw q prices),a327⟩⟩,⟨⟨a348,a115⟩,⟨a118,⟨a350,a320⟩⟩⟩⟩⟩,⟨⟨⟨⟨a341,(ueh q b.n1)⟩,⟨a293,a133⟩⟩,⟨⟨a305,a313⟩,⟨a126,⟨a117,a125⟩⟩⟩⟩,⟨⟨⟨a143,a285⟩,⟨a312,a306⟩⟩,⟨⟨a295,a296⟩,⟨(wth q bad8),⟨(Xop q prices),a170⟩⟩⟩⟩⟩⟩,(g5bandg5D204 q band)⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have tFee:=tight rfl
   norm_num at tFee
   have triple:=band.triple64x73 rfl
   have a8:=wii q gate.cross15
   have a17:=wef q failB
   have a43:=wkr q fit.area
   have a65:=wmZ q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a144:=uph q mn
   have a159:=usm q cutX
   have a170:=VNw q tFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a454:=uAwS q prices
   have a579:=uCJ6 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBum (z:=q) a293 (jUV q prices) (Vtb q prices) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (qBw q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 a17 a43 a65 a115 a117 a126 a143 a144 a159 a170 (ugM q bad) a285 a294 a299 a301 a302 a303 a305 a307 a312 a313 a320 (ubz q pos) a348 a454 a579
   ·exact uBun (z:=q) (udr q b.p10) (ud3 q b.p8) (jUV q prices) (Vtb q prices) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCLv q prices) (qBw q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 a17 a43 a65 a115 a117 a125 a126 a133 a143 a170 (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a454 a579
theorem uDfX {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a227:=XhN q mFee
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a389:=xhL q (by simpa only [q,wcc] using prices)
 have a399:=qzL q (by simpa only [q,wcc] using prices)
 have a435:=xm7 q (by simpa only [q,wcc] using duo)
 have a740:=uAf6 q (by simpa only [q,wcc] using prices)
 have a951:=uwz q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugS q bad) (ujP q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a389 a951
  ·exact uAdY (z:=q) a19 a115 a118 a127 a130 a134 a189 a190 (ugS q bad) (ujQ q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a389 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4g (z:=q) a298 (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) a20 a30 a115 a118 a127 a189 a190 a227 (uf9 q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a435 a951
  ·exact uB4h (z:=q) a298 (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) a20 a30 a115 a118 a127 a130 a189 a190 a227 (uf9 q bad) (ujQ q gFee neg) a294 a300 a302 a320 a331 a341 a348 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (weX q bad) a115 a118 a127 a189 a190 (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAda (z:=q) a13 a30 (weX q bad) a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4i (z:=q) (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) a18 a30 a115 a118 a127 a189 a190 a227 (ugA q bad) (ujP q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a435 a951
  ·exact uB4j (z:=q) (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) a18 a30 a115 a118 a127 a130 a189 a190 a227 (ugA q bad) (ujQ q gFee neg) a294 a298 a302 a320 a331 a341 a348 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4k (z:=q) (wdJ q gate.cross3) a298 (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) (wcX q gate.crossFour73) a13 a30 a115 a118 a127 a189 a190 a227 (ujP q gFee pos) (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a435 a951
  ·exact uB4l (z:=q) (wdJ q gate.cross3) a298 (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) (wcX q gate.crossFour73) a13 a30 a115 a118 a127 a130 a189 a190 a227 (ujQ q gFee neg) (ugL q bad) a294 a300 a302 a320 a331 a341 a348 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAdc (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) a13 a30 a115 a118 a127 a189 a190 (ugJ77_weak q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAde (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugJ77_weak q bad) (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4m (z:=q) a18 (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) a20 a30 a115 a118 a127 a189 a190 a227 (ujP q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a435 a951
  ·exact uB4n (z:=q) a18 (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) a20 a30 a115 a118 a127 a130 a134 a189 a190 a227 (ujQ q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a341 a348 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4o (z:=q) a337 a349 a740 (zUX q (by simpa only [q,wcc] using prices)) (wwc q (by simpa only [q,wcc] using duo)) a13 a30 a127 a130 a134 a189 a190 a227 (ujP q gFee pos) (ugE q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a348 a350 a435 a951
  ·exact uB4p (z:=q) a337 a740 (zUX q (by simpa only [q,wcc] using prices)) (zhu q (by simpa only [q,wcc] using duo)) (wwc q (by simpa only [q,wcc] using duo)) a13 a30 a127 a130 a134 a140 a189 a190 a227 (ujQ q gFee neg) (ugE q bad) a294 a300 a302 a307 a320 a327 a333 a348 a350 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAte (z:=q) a19 a30 a115 a118 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a349 a350 a399 a951
  ·exact uAtf (z:=q) a19 a30 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a349 a350 a399 a951
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4q (z:=q) a18 a298 a341 (zUX q (by simpa only [q,wcc] using prices)) (wwc q (by simpa only [q,wcc] using duo)) (zTU q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a20 a30 a115 a118 a127 a189 a190 a227 (ujP q gFee pos) (wet q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a348 a349 a435 a951
  ·exact uB4r (z:=q) a18 a298 a341 (zUX q (by simpa only [q,wcc] using prices)) (wwc q (by simpa only [q,wcc] using duo)) (zTU q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a20 a30 a115 a118 a127 a130 a189 a190 a227 (ujQ q gFee neg) (wet q b.n3 badx6) a294 a300 a302 a320 a331 a348 a349 a435 a951
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4s (z:=q) a127 a298 a331 a349 (zUX q (by simpa only [q,wcc] using prices)) (wwc q (by simpa only [q,wcc] using duo)) a13 a30 a115 a118 a130 a189 a190 a227 (ujP q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a341 a348 a350 a435 a951
  ·exact uB4t (z:=q) a298 a349 (zUX q (by simpa only [q,wcc] using prices)) (wwc q (by simpa only [q,wcc] using duo)) a13 a30 a127 a130 a134 a140 a189 a190 a227 (ujQ q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a341 a348 a350 a435 a951
theorem uCYK {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a30:=wic q fine512
 have a114:=urv q r.r2
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a189:=um4 q cut
 have a190:=unM q mn
 have a227:=XhN q mFee
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a435:=xm7 q duo
 have a902:=uAgi q duo
 have a951:=uwz q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuo (z:=q) (wei q gate.crossFour68) a19 a305 a313 (zUX q prices) (wcX q gate.crossFour73) a30 a115 a117 a118 a126 a189 a190 (ujP q gFee pos) (ugD q bad) a294 a301 a302 a320 (ubz q pos) a341 a348 a349 a350 a951
  ·exact uAti (z:=q) (wei q gate.crossFour68) a19 (zUX q prices) (wcX q gate.crossFour73) a30 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugD q bad) a294 a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtj (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugb q bad) (ujP q gFee pos) a294 a298 a302 a307 a320 a331 a341 a349 a350 a951
  ·exact uAtk (z:=q) a19 a115 a118 a127 a130 a133 a189 a190 (ugb q bad) (ujQ q gFee neg) a294 a298 a302 a304 a307 a320 a327 a341 a349 a350 a951
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBup (z:=q) (uoP q b.r1) a348 (zUX q prices) (xUM q prices) (zEl q prices) (zhu q duo) (wwc q duo) a30 a114 a115 a118 a122 a127 a130 a189 a190 a227 (ujP q gFee pos) a294 a297 a298 a302 a307 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a349 a350 a435 a902 a951 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBuq (z:=q) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (wu3 q band) (uiy q b.r0) a327 a348 (zUX q prices) (xUM q prices) a297 a346 (zhu q duo) (wwc q duo) a30 a115 a118 a127 a130 a189 a190 a227 (ujQ q gFee neg) a294 a298 a302 a307 a320 a331 a337 a341 a349 a350 a435 a902 a951 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=wef q failB
   have a30:=wic q fine512
   have a114:=urv q r.r2
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a121:=uz4 q r.r5
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a227:=XhN q mFee
   have a285:=uft q boost0
   have a295:=uiY q bound
   have a296:=uid q gm
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a435:=xm7 q duo
   have a902:=uAgi q duo
   have a951:=uwz q prices
   have a966:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBur (z:=q) (udW q r.dn) (zEl q prices) (zhu q duo) (wwc q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (wjt q bad4) a17 a30 a114 a117 a121 a122 a130 a189 a190 a227 (ujP q gFee pos) a285 a295 a296 a305 a306 a311 a313 a320 (ubz q pos) a330 a331 a332 a337 a341 a348 a349 a350 a435 a902 a951 a966
   ·exact uBus (z:=q) ⟨(g5ofgmove_tn q r.tn),⟨(g5ofgwork5 q gn),(wix q failB)⟩⟩ a117 (udW q r.dn) (zUX q prices) (zEl q prices) (zhu q duo) (wwc q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (wjt q bad4) a17 a30 a115 a118 a125 a126 a133 a189 a190 a227 (ujQ q gFee neg) a285 a295 a296 a306 a311 a320 a327 a331 a337 a341 a348 a349 a350 a435 a902 a951
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=wef q failB
   have a20:=wge q gate.wr72
   have a43:=wkr q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a227:=XhN q mFee
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a298:=uf5 q r.tn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a902:=uAgi q duo
   have a951:=uwz q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBut (z:=q) a17 a20 a43 a115 a117 a126 a189 a190 a227 (ujP q gFee pos) (ugM q bad) a284 a285 a294 a298 a299 a302 a303 a307 a312 a320 a337 a341 a348 a902 a951
   ·exact uBuu (z:=q) a17 a20 a43 a115 a117 a125 a126 a133 a189 a190 a227 (ujQ q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a341 a348 a902 a951
theorem uDfY {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have a9:=wg1 q gate.crossPlus73
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a389:=xhL q (by simpa only [q,wcc] using prices)
 have a399:=qzL q (by simpa only [q,wcc] using prices)
 have a496:=uAwb q (by simpa only [q,wcc] using duo)
 have a518:=uAwg q (by simpa only [q,wcc] using duo)
 have a529:=uCJT q (by simpa only [q,wcc] using duo) rfl
 have a740:=uAf6 q (by simpa only [q,wcc] using prices)
 have a949:=zUX q (by simpa only [q,wcc] using prices)
 have a951:=uwz q (by simpa only [q,wcc] using prices)
 have a1114:=uCFt q band
 have a1115:=uAvf q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugS q bad) (ujP q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a389 a951
  ·exact uAdY (z:=q) a19 a115 a118 a127 a130 a134 a189 a190 (ugS q bad) (ujQ q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a389 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4u (z:=q) a18 a298 a349 (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) a130 a1114 (wiv q geo.tr.1) a20 a30 a115 a118 a127 a189 a190 (uf9 q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a518 a949
  ·exact uB4v (z:=q) a951 (xWx q (by simpa only [q,wcc] using duo)) a18 a30 a9 a20 a115 a118 a127 a130 a134 a189 a190 (Xlf q mFee neg) (uf9 q bad) (ujQ q gFee neg) a294 a298 a302 a320 a327 a337 a346 a348 a349 a399 a496 a529 a949 a1114
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (weX q bad) a115 a118 a127 a189 a190 (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAda (z:=q) a13 a30 (weX q bad) a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4w (z:=q) a949 a18 a30 a115 a118 a127 a189 a190 (ugA q bad) (ujP q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a348 a518 a951
  ·exact uB4x (z:=q) a949 a18 a30 a115 a118 a127 a130 a134 a189 a190 (ugA q bad) (ujQ q gFee neg) a294 a298 a302 a320 a327 a337 a341 a348 a518 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4y (z:=q) (wdJ q gate.cross3) a298 a349 (wcX q gate.crossFour73) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugL q bad) a294 a302 a320 (ubz q pos) a331 a337 a341 a348 a518 a949 a951
  ·let wG829:=(g5NeedG829_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uB4z (z:=q) ⟨wG829.1,wG829.2⟩ (wdJ q gate.cross3) a298 a349 (wcX q gate.crossFour73) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugL q bad) a294 a302 a320 a327 a337 a341 a348 a518 a949 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAdc (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) a13 a30 a115 a118 a127 a189 a190 (ugJ77_weak q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAde (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugJ77_weak q bad) (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB40 (z:=q) a949 a18 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a348 a518 a951
  ·exact uB41 (z:=q) a949 a18 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a337 a341 a348 a518 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB42 (z:=q) a307 a349 a30 a13 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a348 a350 a496 a518 a740 a949 a951
  ·exact uB43 (z:=q) a307 a349 a30 a13 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a348 a350 a496 a518 a740 a949 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtf (z:=q) a298 a30 a349 a19 a115 a118 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugB q bad) a294 a302 a320 a327 a337 a348 a350 a399 a496 a949 a951
  ·exact uBtg (z:=q) a298 a30 a349 a19 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a337 a348 a350 a399 a496 a949 a951
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB44 (z:=q) a341 a18 a30 (zTU q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a518 a9 a20 a115 a118 a127 a189 a190 (uAZk q mFee pos) (ujP q gFee pos) (wet q b.n3 badx6) a294 a298 a300 a302 a320 (ubz q pos) a331 a337 a346 a348 a349 a496 a529 a949 a1115
  ·exact uB45 (z:=q) a341 a18 a30 (zTU q (by simpa only [q,wcc] using spduo)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a518 a9 a20 a115 a118 a127 a130 a189 a190 (Xlf q mFee neg) (ujQ q gFee neg) (wet q b.n3 badx6) a294 a298 a300 a302 a320 a331 a337 a346 a348 a349 a399 a496 a529 a949 a1115
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB46 (z:=q) a341 (by change q.dt<=0;norm_num[q]) a298 a30 a13 a127 a130 a189 a190 (ujP q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a331 a337 a348 a350 a496 a518 a740 a949 a951
  ·exact uB47 (z:=q) a341 a349 (by change q.dt<=0;norm_num[q]) a298 a30 a13 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a348 a350 a496 a518 a740 a949 a951
theorem uCYL {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a189:=um4 q cut
 have a190:=unM q mn
 have a275:=ury q ri
 have a294:=udW q r.dn
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a399:=qzL q prices
 have a496:=uAwb q duo
 have a518:=uAwg q duo
 have a661:=uAxK q duo
 have a779:=uAx5 q prices
 have a894:=uCL4 q duo
 have a949:=zUX q prices
 have a951:=uwz q prices
 have a954:=xUM q prices
 have a994:=uww q geo.tr.2
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1012:=uCEk q band
 have a1013:=u2A q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuv (z:=q) a10 a19 a30 a115 a117 a126 a189 a190 (ujP q gFee pos) (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a949
  ·exact uBuw (z:=q) a10 a19 a30 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugD q bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a949
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBux (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugb q bad) (ujP q gFee pos) a294 a298 a302 a307 a320 a331 a341 a349 a350 a949
  ·exact uBuy (z:=q) a19 a115 a118 a127 a130 a133 a189 a190 (ugb q bad) (ujQ q gFee neg) a294 a298 a302 a304 a307 a320 a327 a341 a349 a350 a949
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuz (z:=q) ⟨⟨⟨⟨⟨a30,⟨(uAZk q mFee pos),a954⟩⟩,⟨⟨a331,a348⟩,⟨a127,a130⟩⟩⟩,⟨⟨a115,⟨a118,a350⟩⟩,⟨⟨a337,a320⟩,⟨a294,a302⟩⟩⟩⟩,⟨⟨⟨(ubz q pos),⟨a349,a298⟩⟩,⟨⟨a190,a189⟩,⟨a122,a330⟩⟩⟩,⟨⟨(g5ofgplain_p13rev q b.p13),⟨(qx2 q duo),a275⟩⟩,⟨⟨(zEl q prices),(ujP q gFee pos)⟩,⟨a949,(g5ofgmove_r2 q r.r2)⟩⟩⟩⟩⟩,⟨a1010,(uhm q ⟨ht,bad⟩)⟩⟩
  ·exact uBu0 (z:=q) ⟨⟨⟨⟨⟨a30,(Xlf q mFee neg)⟩,⟨a954,⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨a349,⟨a298,(uiy q b.r0)⟩⟩⟩,⟨⟨a190,⟨a189,(by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h])⟩⟩,⟨(qx2 q duo),⟨(ujQ q gFee neg),a949⟩⟩⟩⟩⟩,(uhm q ⟨ht,bad⟩)⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=wef q failB
   have a30:=wic q fine512
   have a114:=urv q r.r2
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a121:=uz4 q r.r5
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a661:=uAxK q duo
   have a779:=uAx5 q prices
   have a951:=uwz q prices
   have a954:=xUM q prices
   have a966:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu1 (z:=q) ⟨⟨⟨⟨⟨(wjt q bad4),⟨a30,(uAZk q mFee pos)⟩⟩,⟨⟨a954,a348⟩,⟨a130,a350⟩⟩⟩,⟨⟨a337,⟨a320,a294⟩⟩,⟨⟨(ubz q pos),a305⟩,⟨a313,a190⟩⟩⟩⟩,⟨⟨⟨a117,⟨a189,a285⟩⟩,⟨⟨a312,a306⟩,⟨a330,a303⟩⟩⟩,⟨⟨a295,⟨a951,(by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h])⟩⟩,⟨⟨(wix q failB),(qx2 q duo)⟩,⟨(zEl q prices),(ujP q gFee pos)⟩⟩⟩⟩⟩,⟨a966,(usA q geo.tr.2)⟩⟩
   ·exact uBu2 (z:=q) ⟨⟨(whI q bad7),⟨(g5ofgmove_tn q r.tn),(ueh q b.n1)⟩⟩,(packedMode1024 q jw)⟩ (wix q failB) (udr q b.p10) (xUn q duo) (zEl q prices) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (wg9 q bad6) (qx2 q duo) (zeZ q band) (wjt q bad4) a17 a30 a115 a117 a125 a126 a133 a189 a190 (Xlf q mFee neg) (ujQ q gFee neg) a285 a294 a295 a303 a305 a306 a312 a313 a320 a327 a337 a348 a350 a661 a779 a951 a954
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a951:=uwz q prices
   have a954:=xUM q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu3 (z:=q) a17 a19 a115 a117 a118 a126 a189 a190 (ujP q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a307 a312 a320 a337 a341 a348 a350 a951 a954
   ·exact uAtl (z:=q) a17 a19 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a341 a348 a350 a951 a954
theorem uDfZ {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a389:=xhL q (by simpa only [q,wcc] using prices)
 have a399:=qzL q (by simpa only [q,wcc] using prices)
 have a526:=uAwi q (by simpa only [q,wcc] using duo)
 have a740:=uAf6 q (by simpa only [q,wcc] using prices)
 have a951:=uwz q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugS q bad) (ujP q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a389 a951
  ·exact uAdY (z:=q) a19 a115 a118 a127 a130 a134 a189 a190 (ugS q bad) (ujQ q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a389 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB48 (z:=q) a20 a30 a115 a118 a127 a189 a190 (uf9 q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a526 a951
  ·exact uB49 (z:=q) a18 a298 (Vh3 q (by simpa only [q,wcc] using prices)) a349 (zUX q (by simpa only [q,wcc] using prices)) (wu3 q band) a20 a30 a115 a118 a127 a130 a134 a189 a190 (uf9 q bad) (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (weX q bad) a115 a118 a127 a189 a190 (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAda (z:=q) a13 a30 (weX q bad) a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5A (z:=q) a18 a30 a115 a118 a127 a189 a190 (ugA q bad) (ujP q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a348 a526 a951
  ·exact uB5B (z:=q) a18 a30 a115 a118 a127 a130 a134 a189 a190 (ugA q bad) (ujQ q gFee neg) a294 a298 a302 a320 a327 a337 a341 a348 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5C (z:=q) (wcX q gate.crossFour73) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a526 a951
  ·exact uB5D (z:=q) (wcX q gate.crossFour73) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugL q bad) a294 a300 a302 a320 a327 a337 a341 a348 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAdc (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) a13 a30 a115 a118 a127 a189 a190 (ugJ77_weak q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAde (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugJ77_weak q bad) (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5E (z:=q) a20 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a348 a526 a951
  ·exact uB5F (z:=q) a20 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a337 a341 a348 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5G (z:=q) a13 a30 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugE q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a337 a348 a350 a526 a951
  ·exact uB5H (z:=q) a13 a30 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugE q bad) a294 a300 a302 a307 a320 a327 a333 a337 a348 a350 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAte (z:=q) a19 a30 a115 a118 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a349 a350 a399 a951
  ·exact uAtf (z:=q) a19 a30 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a349 a350 a399 a951
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5I (z:=q) ⟨⟨(g5ofgplain_r1 q b.r1),(g3variation q bad).2.1⟩,⟨(g3variation q bad).1,a399⟩⟩ (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) a130 (wiv q geo.tr.1) (wfc q b.n3 badx23) a18 a341 (zUX q (by simpa only [q,wcc] using prices)) (zTU q (by simpa only [q,wcc] using spduo)) a20 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (wet q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a337 a348 a349 a526 a951
  ·exact uB5J (z:=q) (zGJ q badx23) (zGZ q bad75) a399 (wfc q b.n3 badx23) a18 a341 (zUX q (by simpa only [q,wcc] using prices)) (zTU q (by simpa only [q,wcc] using spduo)) a20 a30 a115 a118 a127 a130 a189 a190 (ujQ q gFee neg) (wet q b.n3 badx6) a294 a300 a302 a320 a331 a337 a348 a349 a526 a951
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5K (z:=q) a13 a30 a115 a118 a130 a189 a190 (ujP q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a337 a341 a348 a350 a526 a951
  ·exact uB5L (z:=q) a13 a30 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a341 a348 a350 a526 a951
theorem uCYM {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a189:=um4 q cut
 have a190:=unM q mn
 have a294:=udW q r.dn
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a526:=uAwi q duo
 have a810:=uAyI q duo
 have a951:=uwz q prices
 have a954:=xUM q prices
 have a994:=uww q geo.tr.2
 have a1014:=xY2 q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBu4 (z:=q) (wei q gate.crossFour68) a19 a305 a313 (zUX q prices) (wcX q gate.crossFour73) a30 a115 a117 a125 a126 a189 a190 (ujP q gFee pos) (ugD q bad) a294 a301 a302 a320 (ubz q pos) a331 a341 a348 a349 a350 a951
  ·exact uAti (z:=q) (wei q gate.crossFour68) a19 (zUX q prices) (wcX q gate.crossFour73) a30 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugD q bad) a294 a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtj (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugb q bad) (ujP q gFee pos) a294 a298 a302 a307 a320 a331 a341 a349 a350 a951
  ·exact uAtk (z:=q) a19 a115 a118 a127 a130 a133 a189 a190 (ugb q bad) (ujQ q gFee neg) a294 a298 a302 a304 a307 a320 a327 a341 a349 a350 a951
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBu5 (z:=q) a348 a350 (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEg q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEg q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z =>exact (Or.inr (qzS q J75 jf75 jp75))) a30 a115 a118 a127 a189 a190 (ujP q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a349 a526 a810 a951 a954 (uhm q ⟨ht,bad⟩)
  ·exact uBu6 (z:=q) ⟨⟨⟨⟨⟨a810,a30⟩,⟨a954,⟨a327,a307⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,a294⟩,⟨a341,⟨a302,a349⟩⟩⟩,⟨⟨a298,⟨(uiy q b.r0),a190⟩⟩,⟨a189,⟨(ujQ q gFee neg),(zUX q prices)⟩⟩⟩⟩⟩,(uhm q ⟨ht,bad⟩)⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=wef q failB
   have a30:=wic q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a810:=uAyI q duo
   have a951:=uwz q prices
   have a954:=xUM q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu7 (z:=q) ⟨⟨⟨⟨⟨a810,⟨(wiC q bad3),(wjt q bad4)⟩⟩,⟨⟨a30,(wg9 q bad6)⟩,⟨(whI q bad7),a954⟩⟩⟩,⟨⟨a348,⟨a115,a118⟩⟩,⟨⟨a350,a337⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨a190,⟨a126,a117⟩⟩,⟨⟨a189,a285⟩,⟨a312,a306⟩⟩⟩,⟨⟨a295,⟨a296,(g5ofgwork3 q ln)⟩⟩,⟨⟨a951,(wix q failB)⟩,⟨(zEl q prices),(ujP q gFee pos)⟩⟩⟩⟩⟩,(zeZ q band)⟩
   ·exact uBu8 (z:=q) (ueh q b.n1) (zUX q prices) (ufd q r.ha) (ufe q r.sn) (whI q bad7) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEg q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zEg q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z =>exact (Or.inr (qzS q J75 jf75 jp75))) (wjt q bad4) (zEl q prices) (zeZ q band) (wg9 q bad6) a17 a30 a115 a117 a118 a125 a126 a133 a189 a190 (ujQ q gFee neg) a285 a294 a295 a296 a306 a312 a320 a327 a337 a341 a348 a350 a810 a951 a954
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a951:=uwz q prices
   have a954:=xUM q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu9 (z:=q) a17 a19 a115 a117 a125 a126 a189 a190 (ujP q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a307 a312 a320 a331 a337 a341 a348 a350 a951 a954
   ·exact uAtl (z:=q) a17 a19 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a341 a348 a350 a951 a954
end ProximityPrize.SubmissionBinaryLower.ucl
