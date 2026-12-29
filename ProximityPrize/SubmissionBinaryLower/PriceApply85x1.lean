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
private theorem packedEven1024 (z:wb9)
 (prices : ∀ d:Line53,ub6 .even 1024 d->0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) gp1024x0:=by
 have p:=prices _ (evenPrice1024)
 change 7340032+((-3)*z.back+((-14)*z.cr+((18)*z.db+((46)*z.dt+((18)*z.du+((7)*z.x10+((-14)*z.x14+((-32)*z.x15+((-32)*z.x17+((7)*z.x18+((25)*z.x19)))))))))))<=0
 norm_num [Line53.total,Line53.offset] at p
 linear_combination p
private theorem packedEven128 (z:wb9)
 (prices : ∀ d:Line53,ub6 .even 128 d->0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) gp128x2:=by
 have p:=prices _ (evenPrice128)
 change 14680064+((-6)*z.back+((-28)*z.cr+((37)*z.db+((87)*z.dt+((37)*z.du+((14)*z.x10+((-28)*z.x14+((-65)*z.x15+((-65)*z.x17+((14)*z.x18+((51)*z.x19)))))))))))<=0
 norm_num [Line53.total,Line53.offset] at p
 linear_combination p
private theorem packedCrO (z:wb9) (ha:z.x20=z.x8-z.x27)
 (prices : ∀ d:Line53,ub6 .even 1024 d->0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) grateuCrOQ1024:=by
 have p:=prices ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩
  ⟨by decide,by decide,by decide,by rw [if_pos rfl];exact ⟨rfl,rfl,uCrO (by decide)⟩⟩
 change 87509736357888+((-41635942)*z.cr+((626069764)*z.db+((-19457315324)*z.dt+((292188610)*z.du+((-212085398)*z.joint+((-83484739)*z.x10+((-166911676)*z.x14+((146534294)*z.x15+((-125219132)*z.x17+((83455788)*z.x18+((-501743508)*z.x19+((-15738126)*z.x20+((-418396952)*z.x4+((-269493570)*z.x5+((499859522)*z.x6)))))))))))))))<=0
 rw [ha]
 norm_num [Line53.total,Line53.offset] at p
 linear_combination 2*p
end
theorem FlN {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a402:=xOO q (by simpa only [q,wcc] using prices)
 have a538:=uAwl q (by simpa only [q,wcc] using prices)
 have a539:=uAwm q (by simpa only [q,wcc] using prices)
 have a795:=uCLl q (by simpa only [q,wcc] using prices)
 have a942:=VJt q (by simpa only [q,wcc] using prices)
 have a1091:=uCFa q band
 constructor
 ·by_contra! bad
  exact uB0i (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugS q bad) a294 a298 a302 a317 a320 a331 a341 a348 a350 a402 a942
 ·by_contra! bad
  exact uB0j (z:=q) (zrN q band) a18 a298 (zDK q (by simpa only [q,wcc] using prices)) a293 a20 a115 a118 a127 a130 a174 a175 (uf9 q bad) a294 a300 a302 a317 a320 a331 a341 a348 a349 a402 a538 a539 a942 a1091
 ·by_contra! bad
  exact uB0k (z:=q) a13 (weX q bad) a115 a118 a127 a130 a174 a293 a294 a300 a302 a317 a320 a331 a341 a348 a350 a402 a795 a942
 ·by_contra! bad
  exact uB0l (z:=q) a349 (zDK q (by simpa only [q,wcc] using prices)) a18 a115 a118 a127 a130 a174 a175 (ugA q bad) a294 a298 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0m (z:=q) ⟨a293,(zrN q band)⟩ (wdJ q gate.cross3) a298 a349 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (zDK q (by simpa only [q,wcc] using prices)) (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a174 a175 (ugL q bad) a294 a300 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0n (z:=q) a349 (zDK q (by simpa only [q,wcc] using prices)) a13 a115 a118 a127 a130 a174 (ugK77_weak q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a402 a539 a795 a942
 ·by_contra! bad
  exact uB0o (z:=q) a13 a115 a118 a127 a130 a174 a175 (ugJ77_weak q bad) a294 a300 a302 a317 a320 a331 a341 a348 a350 a402 a795 a942
 ·by_contra! bad
  exact uB0p (z:=q) a349 (zDK q (by simpa only [q,wcc] using prices)) a18 a115 a118 a127 a130 a174 a175 (ugC q bad) a294 a298 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0q (z:=q) a13 a127 a130 a134 a140 a174 a175 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a402 a795 a942
 ·by_contra! bad
  exact uBtF (z:=q) a298 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a19 a115 a118 a127 a130 a134 a174 a175 (ugB q bad) a294 a302 a317 a320 a327 a348 a349 a350 a402 a539 a942
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0r (z:=q) a18 a298 a341 a942 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))<=0;dsimp only [q];linarith only [band.fine512 (by decide)]) (by change (q.joint+((-1)*q.x15+2*q.x19))<=0;dsimp only [q];linarith only [band.cap]) (FZV q (by simpa only [q,wcc] using spprices)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a20 a115 a118 a127 a130 a174 a175 (wet q b.n3 badx6) a294 a300 a302 a317 a320 a331 a348 a349 a538 a539
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0s (z:=q) a13 a127 a130 a134 a140 a174 a175 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a402 a795 a942
theorem uCXt {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a402:=xOO q prices
 have a538:=uAwl q prices
 have a539:=uAwm q prices
 have a893:=uAgc q prices
 have a919:=uAy4 q prices
 have a942:=VJt q prices
 have a977:=jRL q band
 have a978:=uAvj q
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  exact Fz7 (z:=q) (zDK q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a293 a977 (wcX q gate.crossFour73) a115 a117 a125 a126 a133 a174 a175 (ugD q bad) a294 a301 a302 a305 a313 a317 a320 a327 a341 a348 a349 a350 a402 a942
 ·by_contra! bad
  exact Vki (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugb q bad) a294 a298 a302 a317 a320 a331 a341 a349 a350 a402 a942
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact FSU (z:=q) ⟨⟨⟨⟨⟨a19,⟨a30,a893⟩⟩,⟨⟨(Vd3 q prices),a942⟩,⟨a327,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a346,a349⟩⟩,⟨⟨a298,(uiy q b.r0)⟩,⟨a174,a175⟩⟩⟩,⟨⟨⟨(ug9 q b.p12),(by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16])⟩,⟨(by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]),a297⟩⟩,⟨⟨a317,(xWG q prices)⟩,⟨(xUa q prices),(zDK q prices)⟩⟩⟩⟩⟩,⟨(uhm q ⟨ht,bad⟩),(wiv q geo.tr.1)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=wef q failB
   have a30:=wic q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a275:=ury q ri
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a460:=uAwU q prices
   have a893:=uAgc q prices
   have a919:=uAy4 q prices
   have a942:=VJt q prices
   have a977:=jRL q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact FR5 (z:=q) ⟨⟨⟨⟨⟨⟨⟨a17,(wiC q bad3)⟩,⟨(wg9 q bad6),⟨(whI q bad7),a919⟩⟩⟩,⟨⟨a893,(Vd3 q prices)⟩,⟨a942,⟨a327,a331⟩⟩⟩⟩,⟨⟨⟨a348,a115⟩,⟨(udr q b.p10),⟨a350,a337⟩⟩⟩,⟨⟨a320,a294⟩,⟨a293,⟨a133,(ufd q r.ha)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(ufe q r.sn),a126⟩,⟨a117,⟨a125,a174⟩⟩⟩,⟨⟨a175,a285⟩,⟨(ug9 q b.p12),⟨a312,a306⟩⟩⟩⟩,⟨⟨⟨(by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]),(by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13])⟩,⟨a295,⟨a317,a296⟩⟩⟩,⟨⟨a311,(wix q failB)⟩,⟨(xWG q prices),⟨(xUa q prices),(zDK q prices)⟩⟩⟩⟩⟩⟩,(zKY q band)⟩,⟨(wiv q geo.tr.1),a977⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=wef q failB
   have a20:=wge q gate.wr72
   have a30:=wic q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a298:=uf5 q r.tn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a460:=uAwU q prices
   have a893:=uAgc q prices
   have a942:=VJt q prices
   by_contra! bad
   exact Fkk (z:=q) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (wdN q gate.short41b) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a17 a20 a30 a115 a117 a125 a126 a133 a174 (ugM q bad) a285 a294 a298 a299 a302 a303 a307 a312 a317 a320 a327 a337 a341 a348 a460 a893 a942
theorem sta64 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23))
 :Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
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
 have a264:=u1h q b.cor
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a317:=um6 q fee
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
 have a373:=Vj2 q (by simpa only [q,wcc] using prices)
 have a453:=uCIi q (by simpa only [q,wcc] using prices)
 have a573:=uCJ0 q (by simpa only [q,wcc] using prices) rfl
 have a625:=uAw5 q (by simpa only [q,wcc] using prices)
 have a752:=uAxp q (by simpa only [q,wcc] using prices)
 have a800:=uAyE q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  exact uB0t (z:=q) a19 a65 a115 a118 a127 a130 a143 (ugS q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a373
 ·by_contra! bad
  exact uB0u (z:=q) a9 a65 a115 a118 a127 a130 a143 (uf9 q bad) a293 a294 a300 a302 a307 a317 a320 a331 a337 a348 a453 a625 a752
 ·by_contra! bad
  exact uB0v (z:=q) ⟨a65,(zLZ q (by simpa only [q,wcc] using prices))⟩ a12 a13 (weX q bad) a115 a118 a127 a130 a143 a293 a294 a300 a302 a317 a320 a331 a348 a350 a752 a800
 ·by_contra! bad
  exact uB0w (z:=q) a9 a20 a65 a115 a118 a127 a130 a143 (ugA q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a373 a625
 ·by_contra! bad
  exact uB0x (z:=q) ⟨⟨⟨⟨(wcX q gate.crossFour73),a65⟩,⟨(FyJ q (by simpa only [q,wcc] using prices)),⟨a752,(zLZ q (by simpa only [q,wcc] using prices))⟩⟩⟩,⟨⟨a307,a331⟩,⟨a348,⟨a127,a130⟩⟩⟩⟩,⟨⟨⟨a115,a118⟩,⟨a337,⟨a320,a294⟩⟩⟩,⟨⟨a302,⟨a300,a293⟩⟩,⟨a143,⟨a317,(ugL q bad)⟩⟩⟩⟩⟩
 ·by_contra! bad
  exact uB0y (z:=q) (ugK77 q bad) a134 a327 a65 (zLZ q (by simpa only [q,wcc] using prices)) a350 a373 (g5EvenOk q gate.crossEven75) a12 a13 a115 a118 a127 a130 a143 (ugK77_weak q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a752 a800
 ·by_contra! bad
  exact uB0z (z:=q) a13 a65 (zLZ q (by simpa only [q,wcc] using prices)) a12 a115 a118 a127 a130 a143 (ugJ77_weak q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a373 a752 a800
 ·by_contra! bad
  exact uB00 (z:=q) a19 a350 a752 (wky q band) (wkt q band) a9 a20 a65 a115 a118 a127 a130 a143 (ugC q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a373 a625
 ·by_contra! bad
  exact uB01 (z:=q) a13 a127 a130 a134 a140 a143 a144 a264 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a752 a800
 ·by_contra! bad
  exact uBtH (z:=q) a140 a333 (uqA q b.hz) (uCJ1 q (by simpa only [q,wcc] using prices)) (zLZ q (by simpa only [q,wcc] using prices)) a293 a337 (wei q gate.crossFour68) (wzB q band) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ugB q bad) a294 a300 a302 a317 a320 a327 a348 a350 a453 a752
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB02 (z:=q) ⟨⟨⟨⟨(uCJ1 q (by simpa only [q,wcc] using prices)),a20⟩,⟨a65,⟨a9,(FNY q (by simpa only [q,wcc] using spprices))⟩⟩⟩,⟨⟨a752,⟨a331,a348⟩⟩,⟨a127,⟨a130,a115⟩⟩⟩⟩,⟨⟨⟨a118,a337⟩,⟨a320,⟨a294,a302⟩⟩⟩,⟨⟨a300,⟨a349,a293⟩⟩,⟨a143,⟨a317,(g3variation q bad).2.1⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB03 (z:=q) a12 a349 (zLZ q (by simpa only [q,wcc] using prices)) a293 a337 a373 (wzB q band) a13 a65 a127 a130 a134 a140 a143 a144 a159 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a350 a453 a752 a800
theorem VeQ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have a8:=wii q gate.cross15
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a35:=wr6 q fit.volume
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
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a574:=uCJ1 q prices
 have a625:=uAw5 q prices
 have a647:=uCKi q prices
 have a752:=uAxp q prices
 have a800:=uAyE q prices
 have a829:=uAyU q prices
 have a917:=uAy3 q prices
 have a953:=uAzI q prices
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  exact Vlv (z:=q) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (qWO q prices) (zLZ q prices) (wdN q gate.short41b) a294 a331 (ueC q b.p14) a350 a752 (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (FAA q prices) a8 (zrm q band) (zJ0 q band) a10 (wcX q gate.crossFour73) a35 a65 a115 a117 a125 a126 a133 a143 (ugD q bad) a293 a301 a302 a305 a313 a317 a320 a327 a337 a348 a349 a574 a647
 ·by_contra! bad
  exact FrK (z:=q) a8 a65 a115 a118 a127 a130 a143 (ugb q bad) a293 a294 a302 a317 a320 a331 a337 a349 a350 a625 a647 a752 a800
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact VdQ (z:=q) ⟨⟨⟨⟨⟨a574,⟨a65,a917⟩⟩,⟨a953,⟨a829,a647⟩⟩⟩,⟨⟨(uCIi q prices),⟨a752,a307⟩⟩,⟨⟨a331,a127⟩,⟨a130,a115⟩⟩⟩⟩,⟨⟨⟨a118,⟨a350,a337⟩⟩,⟨a320,⟨a294,a302⟩⟩⟩,⟨⟨a349,⟨a293,a143⟩⟩,⟨⟨a317,a800⟩,⟨a625,(qWO q prices)⟩⟩⟩⟩⟩,(utf q ⟨ht,bad⟩)⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a17:=wef q failB
   have a65:=wmZ q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a143:=ume q cut
   have a275:=ury q ri
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a917:=uAy3 q prices
   have a953:=uAzI q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact Vn1 (z:=q) ⟨⟨⟨⟨⟨⟨⟨(wiC q bad3),(wg9 q bad6)⟩,⟨a65,⟨(whI q bad7),a917⟩⟩⟩,⟨⟨a953,(uAyU q prices)⟩,⟨(Fx5 q prices),⟨(FU2 q prices),(zLZ q prices)⟩⟩⟩⟩,⟨⟨⟨(udY q b.p16),a331⟩,⟨a348,⟨a115,(udr q b.p10)⟩⟩⟩,⟨⟨a350,⟨a337,a320⟩⟩,⟨a294,⟨(ueC q b.p14),a293⟩⟩⟩⟩⟩,⟨⟨⟨⟨(ueE q r.r6),(ufd q r.ha)⟩,⟨(ufe q r.sn),⟨a126,a117⟩⟩⟩,⟨⟨a125,a143⟩,⟨a285,⟨(ug9 q b.p12),a312⟩⟩⟩⟩,⟨⟨⟨a306,(by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16])⟩,⟨(by have mn75:=band.mn;norm_num at mn75;change (128+((-1)*q.x15+2*q.x18))<=0;dsimp only [q];linarith only [mn75]),⟨(by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]),(by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [(band.cut64x73 rfl).2])⟩⟩⟩,⟨⟨a295,⟨a317,a296⟩⟩,⟨(wix q failB),⟨(xNP q prices),(wth q bad8)⟩⟩⟩⟩⟩⟩,(wiv q geo.tr.1)⟩,⟨(zka q band),⟨(zUH q band),(wzB q band)⟩⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a8:=wii q gate.cross15
   have a17:=wef q failB
   have a35:=wr6 q fit.volume
   have a43:=wkr q fit.area
   have a65:=wmZ q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a829:=uAyU q prices
   by_contra! bad
   exact FOS (z:=q) a8 a17 a35 a43 a65 a115 a117 a125 a126 a133 a143 (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a312 a313 a317 a320 a327 a348 a350 a829
theorem uDfO {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 :Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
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
 have fine512:=band.fine512 (by decide)
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a272:=uAZo q le
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a350:=udt q b.n3
 have a378:=xRu q (by simpa only [q,wcc] using prices)
 have a406:=FIW q (by simpa only [q,wcc] using prices)
 have a422:=xRp q (by simpa only [q,wcc] using prices)
 have a495:=uCI8 q (by simpa only [q,wcc] using prices) rfl (by norm_num [q])
 have a521:=uCJQ q (by simpa only [q,wcc] using prices) rfl
 have a530:=uCJU q (by simpa only [q,wcc] using prices) rfl
 have a603:=uAwv q (by simpa only [q,wcc] using prices)
 have a840:=uAyZ q (by simpa only [q,wcc] using prices)
 have a900:=uAyu q (by simpa only [q,wcc] using prices)
 have a958:=uAzL q (by simpa only [q,wcc] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a1092:=uCFb q band
 constructor
 ·by_contra! bad
  exact uB04 (z:=q) a840 a8 a10 a30 a127 a130 a134 a140 a189 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a346 a350 a378 a422 a521
 ·by_contra! bad
  exact uB05 (z:=q) a298 a348 (ueh q b.n1) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (zCV q (by simpa only [q,wcc] using prices)) (xP8 q (by simpa only [q,wcc] using prices)) a9 a30 a127 a130 a134 a140 a189 a190 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a346 a406 a422 a521 a530
 ·by_contra! bad
  exact uB06 (z:=q) a13 a348 a840 (zEh q (by simpa only [q,wcc] using prices)) a12 a30 (weX q bad) a127 a130 a134 a139 a140 a189 a190 a294 a300 a302 a327 a333 a341 a350 a422 a603 a900
 ·by_contra! bad
  exact uB07 (z:=q) a30 a378 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (zCV q (by simpa only [q,wcc] using prices)) (qyg q (by simpa only [q,wcc] using prices)) a9 a20 a127 a130 a134 a140 a189 a190 (ugA q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a422 a521 a900
 ·by_contra! bad
  exact uB08 (z:=q) (zDS q (by simpa only [q,wcc] using prices)) a12 a13 a30 a320 a603 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (zCV q (by simpa only [q,wcc] using prices)) (zEh q (by simpa only [q,wcc] using prices)) a9 (wcX q gate.crossFour73) a127 a130 a134 a139 a140 a189 a190 (ugL q bad) a294 a300 a302 a327 a333 a341 a345 a348 a422 a495 a900
 ·by_contra! bad
  exact uB09 (z:=q) (zDS q (by simpa only [q,wcc] using prices)) (ueh q b.n1) (zCV q (by simpa only [q,wcc] using prices)) (zEh q (by simpa only [q,wcc] using prices)) a1092 a12 a13 a30 a127 a130 a134 a139 a140 a189 a190 (ugK77_weak q bad) a294 a300 a302 a327 a333 a341 a348 a350 a603
 ·by_contra! bad
  exact uB1A (z:=q) (ugJ77 q bad) (zDS q (by simpa only [q,wcc] using prices)) a139 a293 a348 (zEh q (by simpa only [q,wcc] using prices)) a12 a30 a127 a130 a134 a140 a189 a190 (ugJ77_weak q bad) a294 a300 a302 a320 a327 a333 a341 a350 a422 a603 a900
 ·by_contra! bad
  exact uB1B (z:=q) a8 (qyg q (by simpa only [q,wcc] using prices)) a9 a19 a30 a127 a130 a134 a140 a189 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a346 a348 a378 a422 a521
 ·by_contra! bad
  exact uB1C (z:=q) a12 a30 a350 (zCV q (by simpa only [q,wcc] using prices)) (zEh q (by simpa only [q,wcc] using prices)) a272 a986 a9 a10 a13 a19 a122 a127 a130 a134 a139 a140 a189 a190 (ugE q bad) a293 a294 a298 a300 a302 a320 a327 a333 a341 a346 a348 a495 a521 a840 a900 a1092 a991
 ·by_contra! bad
  exact uBtI (z:=q) a134 a30 a422 a8 (qyg q (by simpa only [q,wcc] using prices)) a293 a10 (wcX q gate.crossFour73) a12 a13 a19 a122 a127 a130 a139 a140 a189 a190 (ugB q bad) a272 a294 a300 a302 a320 a327 a333 a341 a346 a348 a350 a521 a530 a840 a900 a958 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1D (z:=q) (zew q badx6) (VBt q (by simpa only [q,wcc] using prices)) (wfk q gate.short63) (ud3 q b.p8) (zDS q (by simpa only [q,wcc] using prices)) (FgZ q (by simpa only [q,wcc] using prices)) (Vnl q (by simpa only [q,wcc] using prices)) a406 (Vx4 q (by simpa only [q,wcc] using prices)) a20 a298 a30 (xP8 q (by simpa only [q,wcc] using prices)) (ueh q b.n1) (qyg q (by simpa only [q,wcc] using prices)) a1092 a9 a115 a118 a127 a130 a134 a189 a190 (wet q b.n3 badx6) a294 a300 a302 a320 a327 a341 a346 a348 a422 a521 a530 a900
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1E (z:=q) a13 a350 a12 a30 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a346 a348 a521 a603 a840 a900
theorem uCX8 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=wii q gate.cross15
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a21:=qDX q fit.spread
 have a30:=wic q fine512
 have a35:=wr6 q fit.volume
 have a115:=udf q b.p15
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
 have a274:=u3r q ri
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=xRu q prices
 have a522:=uAwh q prices
 have a603:=uAwv q prices
 have a701:=uCLC q prices
 have a825:=uAyR q prices
 have a840:=uAyZ q prices
 have a900:=uAyu q prices
 have a958:=uAzL q prices
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a982:=uCGC q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  let wG35:=(ex.G35 badSpan)
  exact FWS (z:=q) ⟨⟨⟨⟨⟨⟨(Vvk q prices),⟨a10,(wcX q gate.crossFour73)⟩⟩,⟨⟨(g5ofggate_nqFour76 q gate.nqFour76),a840⟩,⟨(Fp5 q prices),a327⟩⟩⟩,⟨⟨⟨a348,a130⟩,⟨a350,a320⟩⟩,⟨⟨a294,a341⟩,⟨a302,a349⟩⟩⟩⟩,⟨⟨⟨(uej q band.cc),⟨a133,a305⟩⟩,⟨⟨a313,a190⟩,⟨a126,a333⟩⟩⟩,⟨⟨⟨a125,a189⟩,⟨a301,(ugD q bad)⟩⟩,⟨⟨a138,(xBX q r.r1)⟩,⟨(zDS q prices),(zCV q prices)⟩⟩⟩⟩⟩,(wu3 q band)⟩,⟨(g5geog5D122 q geo.degrees.shifted),⟨(g5geog5D123 q geo.tr.1),wG35⟩⟩⟩
 ·by_contra! bad
  exact Vwp (z:=q) (uiy q b.r0) (uiz q b.r3) a30 a349 (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (zCV q prices) a8 a19 a127 a130 a133 a138 a189 a190 (ugb q bad) a274 a294 a301 a302 a304 a320 a327 a333 a341 a350 a522 a900
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact FZO (z:=q) ⟨⟨⟨⟨⟨(wdJ q gate.cross3),⟨a13,a825⟩⟩,⟨(g5ofgfits_width q fit.width),⟨a603,a327⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a350,a320⟩,⟨a294,a341⟩⟩⟩⟩,⟨⟨⟨a302,⟨a349,(g5ofgmove_tn q r.tn)⟩⟩,⟨⟨(uiy q b.r0),(uiz q b.r3)⟩,⟨a190,a333⟩⟩⟩,⟨⟨a189,⟨(xWm q prices),(xne q prices)⟩⟩,⟨⟨(xRp q prices),(by change ((-108500)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap])⟩,⟨(zDS q prices),(zEh q prices)⟩⟩⟩⟩⟩,⟨(uhm q ⟨ht,bad⟩),(zeZ q band)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a12:=wdJ q gate.cross3
   have a13:=wgk q gate.crossEven73
   have a17:=wef q failB
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=xBX q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a189:=um4 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a302:=udy q r.un
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a370:=xVQ q prices
   have a710:=uCLE q prices
   have a825:=uAyR q prices
   have a980:=uwu q fst
   have a983:=uCGD q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   let wG38:=(ex.G38 j l g jn jt jo ln lm gn gm w77)
   exact VAE (z:=q) ⟨⟨⟨⟨(wg9 q bad6),⟨a825,wG38⟩⟩,⟨(packedEven1024 q prices),⟨a327,a348⟩⟩⟩,⟨⟨a130,⟨a350,a320⟩⟩,⟨⟨a294,a341⟩,⟨(uiy q b.r0),a133⟩⟩⟩⟩,⟨⟨⟨(unM q (by have v75:=band.mn;norm_num at v75;exact v75)),⟨a125,a189⟩⟩,⟨a285,⟨a306,a295⟩⟩⟩,⟨⟨a296,⟨a311,(zDS q prices)⟩⟩,⟨⟨(zEh q prices),(uhS q b.p13)⟩,⟨(ueh q b.n1),(uwd q b.r2)⟩⟩⟩⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=wg1 q gate.crossPlus73
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a43:=wkr q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a370:=xVQ q prices
   have a522:=uAwh q prices
   have a690:=uCK5 q prices
   by_contra! bad
   exact FUU (z:=q) (wdJ q gate.cross3) (udh q b.n0) (xRp q prices) (zDS q prices) (Fp5 q prices) (xBX q r.r1) (uej q band.cc) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (xne q prices) (ue8 q r.r3) (uwu q fst) (uwv q shift) (uCGD q band) (uwd q b.r2) (uiY q bound) (wic q fine512) (uAyR q prices) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (zCV q prices) (zEh q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a9 a10 a17 a43 a125 a126 a133 a138 a189 a190 (ugM q bad) a285 a294 a299 a301 a302 a303 a305 a311 a312 a313 a327 a333 a341 a370 a522 a690
theorem uDfP {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.ji7 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:zpT q:=by cases flat with | false =>right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.weJ.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true =>left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.weJ.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have ht:(0:ℚ)=0:=rfl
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
 have fine128:=band.fine (by decide)
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a28:=wmW q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a421:=Vni q (by simpa only [q,wcc] using prices)
 have a448:=uAwQ q (by simpa only [q,wcc] using prices)
 have a721:=uCLK q (by simpa only [q,wcc] using prices)
 have a766:=uAxx q (by simpa only [q,wcc] using prices)
 have a790:=uAx9 q (by simpa only [q,wcc] using prices)
 have a839:=uCLs q (by simpa only [q,wcc] using prices)
 have a937:=uAzD q (by simpa only [q,wcc] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a1080:=jOU q band
 have a1093:=uCFc q band
 constructor
 ·by_contra! bad
  exact uB1F (z:=q) a10 a19 a28 a127 a130 a134 a140 a151 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a421 a790
 ·by_contra! bad
  exact uB1G (z:=q) a348 (xMX q (by simpa only [q,wcc] using prices)) a341 a790 a349 (zeF q band) a9 a20 a28 a127 a130 a134 a140 a151 (uf9 q bad) a293 a294 a300 a302 a307 a320 a327 a333 a421 a448 a721
 ·by_contra! bad
  exact uB1H (z:=q) ⟨⟨⟨⟨⟨a13,⟨a28,(weX q bad)⟩⟩,⟨⟨(zVu q (by simpa only [q,wcc] using prices)),a327⟩,⟨a307,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a320⟩,⟨a294,a341⟩⟩⟩⟩,⟨⟨⟨a302,⟨a349,a293⟩⟩,⟨⟨a134,a151⟩,⟨a140,a333⟩⟩⟩,⟨⟨a122,⟨(g5ofgplain_p13rev q b.p13),a448⟩⟩,⟨⟨(xaK q (by simpa only [q,wcc] using prices)),(xe5 q (by simpa only [q,wcc] using prices))⟩,⟨a274,a790⟩⟩⟩⟩⟩,⟨eb76,(znX q geo.tr.2)⟩⟩
 ·by_contra! bad
  exact uB1I (z:=q) a9 a20 a127 a130 a134 a140 a151 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a348 a421 a721 a790
 ·by_contra! bad
  exact uB1J (z:=q) (wcX q gate.crossFour73) a12 a127 a130 a134 a140 a151 a152 (ugL q bad) a294 a300 a302 a307 a320 a327 a333 a341 a348 a448 a790
 ·by_contra! bad
  exact uB1K (z:=q) ⟨⟨⟨⟨⟨⟨a13,⟨a28,(zVu q (by simpa only [q,wcc] using prices))⟩⟩,⟨⟨a327,a348⟩,⟨a127,a130⟩⟩⟩,⟨⟨a115,⟨a118,a320⟩⟩,⟨⟨a294,a341⟩,⟨a302,a300⟩⟩⟩⟩,⟨⟨⟨a349,⟨a293,a134⟩⟩,⟨⟨a151,a140⟩,⟨a333,a122⟩⟩⟩,⟨⟨a152,⟨(g5ofgplain_p13rev q b.p13),a139⟩⟩,⟨⟨(ugK77_weak q bad),a448⟩,⟨(xe5 q (by simpa only [q,wcc] using prices)),a274⟩⟩⟩⟩⟩,(zem q geo.tr.1)⟩,⟨(znX q geo.tr.2),eb76⟩⟩
 ·by_contra! bad
  exact uB1L (z:=q) a274 a320 a349 (qZR q (by simpa only [q,wcc] using prices)) (xe5 q (by simpa only [q,wcc] using prices)) a122 a307 a341 a421 a448 a937 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) eb76 a12 a13 a28 a127 a130 a134 a139 a140 a151 (ugJ77_weak q bad) a293 a294 a300 a302 a327 a333 a348 a350 a766 a839
 ·by_contra! bad
  exact uB1M (z:=q) a10 a19 a28 a127 a130 a134 a140 a151 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a421 a790
 ·by_contra! bad
  exact uB1N (z:=q) a13 a28 a122 a127 a130 a134 a140 a151 a152 (ugE q bad) a274 a293 a294 a300 a302 a320 a327 a341 a348 a766 a790 a937 a991
 ·by_contra! bad
  exact uBtJ (z:=q) a10 a13 a19 a28 a122 a127 a130 a134 a139 a151 a152 (ugB q bad) a293 a294 a300 a302 a320 a327 a333 a341 a347 a348 a350 a766 a790 a937 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1O (z:=q) ⟨⟨⟨⟨(wfk q gate.short63),a28⟩,⟨a9,(Fgs q (by simpa only [q,wcc] using prices))⟩⟩,⟨⟨(zew q badx6),(ud3 q b.p8)⟩,⟨a348,⟨a127,a130⟩⟩⟩⟩,⟨⟨⟨a115,a118⟩,⟨a320,⟨a294,a302⟩⟩⟩,⟨⟨a349,a151⟩,⟨a152,⟨(xMX q (by simpa only [q,wcc] using prices)),a790⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1P (z:=q) ⟨(xe5 q (by simpa only [q,wcc] using prices)),⟨(g5ofG77_gplaneh25 q gate.g77),(uoP q b.r1)⟩⟩ a12 a127 a134 a151 a152 a790 (zVu q (by simpa only [q,wcc] using prices)) a122 a986 a13 a28 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a348 a350 a448 a766 a839
theorem uCX9 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.ji7 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:zpT q:=by cases flat with | false =>right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.weJ.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true =>left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.weJ.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a8:=wii q gate.cross15
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a21:=qDX q fit.spread
 have a28:=wmW q fine128
 have a35:=wr6 q fit.volume
 have a43:=wkr q fit.area
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a274:=u3r q ri
 have a293:=uej q band.cc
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
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a448:=uAwQ q prices
 have a472:=uAwY q prices
 have a473:=uAfh q prices
 have a590:=uAwt q prices
 have a742:=uAxm q prices
 have a766:=uAxx q prices
 have a937:=uAzD q prices
 have a968:=uAez q band
 have a970:=u0O q band
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a984:=uCGE q band
 have a985:=uCGF q band
 have a986:=u4T q geo.tr.1
 have a987:=jTT q geo.tr.2
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  exact VeE (z:=q) a350 (qZR q prices) (xWi q prices) (FGp q prices) (zeF q band) a152 a349 (FX6 q prices) (xPU q prices) (Vk2 q prices) (xBX q r.r1) (wg1 q gate.crossPlus73) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq]) (zVu q prices) a341 (ue8 q r.r3) a968 a980 a981 a984 (xg1 q band) a10 (wcX q gate.crossFour73) a28 a35 a43 a125 a126 a130 a133 a138 a151 (ugD q bad) a293 a294 a301 a302 a305 a313 a327 a333 a348 a937
 ·by_contra! bad
  exact Ftd (z:=q) (uiy q b.r0) (uiz q b.r3) a151 a28 a293 a294 a302 a307 a349 a766 a8 (xPU q prices) a19 a43 a127 a130 a133 a138 a152 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact VDo (z:=q) a152 (uiz q b.r3) (uiy q b.r0) (by change ((-108500)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (xaK q prices) a8 a10 (wcX q gate.crossFour73) a12 a13 a21 a28 a35 a115 a118 a122 a127 a130 a133 a138 a151 a274 a293 a294 a298 a302 a304 a307 a320 a327 a332 a333 a341 a348 a349 a350 a448 a472 a473 a590 a742 a766 a980 a981 a984 a968 a985 a970 a986 a987 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a11:=wcX q gate.crossFour73
   have a13:=wgk q gate.crossEven73
   have a17:=wef q failB
   have a21:=qDX q fit.spread
   have a28:=wmW q fine128
   have a35:=wr6 q fit.volume
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=xBX q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a472:=uAwY q prices
   have a473:=uAfh q prices
   have a590:=uAwt q prices
   have a742:=uAxm q prices
   have a970:=u0O q band
   have a980:=uwu q fst
   have a988:=uAvk q band
   have a989:=uAvl q band
   have a990:=uCGG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   let wG43:=(ex.G43 j l g jn jt jo ln lm gn gm w77)
   exact Fnu (z:=q) ⟨⟨⟨⟨⟨⟨⟨(Fp6 q prices),(wiC q bad3)⟩,⟨a28,a590⟩⟩,⟨⟨(wg9 q bad6),a742⟩,⟨a473,wG43.1⟩⟩⟩,⟨⟨⟨wG43.2.1,wG43.2.2⟩,⟨(packedEven128 q prices),a327⟩⟩,⟨⟨a348,a127⟩,⟨a130,a350⟩⟩⟩⟩,⟨⟨⟨⟨a320,a294⟩,⟨a341,a293⟩⟩,⟨⟨(uiy q b.r0),a133⟩,⟨a151,(uiz q b.r3)⟩⟩⟩,⟨⟨⟨a333,a125⟩,⟨a285,a306⟩⟩,⟨⟨(by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]),a296⟩,⟨a311,⟨(xe5 q prices),(zVu q prices)⟩⟩⟩⟩⟩⟩,a989⟩,⟨a970,(g5bandg5D196 q band)⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a43:=wkr q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a151:=umS q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a464:=uCIm q prices
   have a473:=uAfh q prices
   have a790:=uAx9 q prices
   by_contra! bad
   exact Fht (z:=q) (ueR q b.p17) (uiz q b.r3) (wmW q fine128) (ueb q band.cap) (udX q b.p9) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (zVu q prices) a10 a17 a43 a125 a126 a133 a138 a151 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a350 a464 a473 a790
theorem uDfQ {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=FuI q (by simpa only [q,wcc] using prices)
 have a392:=xS3 q (by simpa only [q,wcc] using prices)
 have a431:=FY2 q (by simpa only [q,wcc] using prices) rfl
 have a603:=uAww q (by simpa only [q,wcc] using prices)
 have a732:=uCLQ q (by simpa only [q,wcc] using prices)
 have a790:=uAyA q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  exact uB1Q (z:=q) a10 a19 a31 a127 a130 a134 a140 a204 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1R (z:=q) (wfk q gate.short63) a349 (by change (-1)*q.dt<=0;norm_num[q]) (zSn q (by simpa only [q,wcc] using prices)) (wcX q gate.crossFour73) a31 a127 a130 a134 a140 a204 a205 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a431 a603 a790
 ·by_contra! bad
  exact uB1S (z:=q) ⟨⟨(zSn q (by simpa only [q,wcc] using prices)),a348⟩,⟨a349,(xQA q (by simpa only [q,wcc] using prices))⟩⟩ a13 a139 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (qhZ q (by simpa only [q,wcc] using prices)) a12 a31 (weX q bad) a127 a130 a134 a140 a204 a205 a294 a300 a302 a320 a327 a333 a341 a350 a392 a603 a732
 ·by_contra! bad
  exact uB1T (z:=q) ⟨a20,⟨(zSn q (by simpa only [q,wcc] using prices)),a348⟩⟩ a9 a19 a31 a127 a130 a134 a140 a204 a205 (ugA q bad) a294 a300 a302 a320 a327 a333 a341 a378 a732 a790
 ·by_contra! bad
  exact uB1U (z:=q) a12 a13 a350 (by change (-1)*q.dt<=0;norm_num[q]) (qhZ q (by simpa only [q,wcc] using prices)) a9 a31 a127 a130 a134 a140 a204 a205 (ugL q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a431 a603 a790
 ·by_contra! bad
  exact uB1V (z:=q) a12 a13 a31 a127 a130 a134 a139 a140 a204 a205 (ugK77_weak q bad) a294 a300 a302 a327 a333 a341 a348 a350 a603
 ·by_contra! bad
  exact uB1W (z:=q) a139 a293 a348 (xQA q (by simpa only [q,wcc] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (qhZ q (by simpa only [q,wcc] using prices)) a12 a31 a127 a130 a134 a140 a204 a205 (ugJ77_weak q bad) a294 a300 a302 a320 a327 a333 a341 a350 a378 a603 a732
 ·by_contra! bad
  exact uB1X (z:=q) a9 a20 a31 a127 a130 a134 a140 a204 a205 (ugC q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a378 a431
 ·by_contra! bad
  exact uB1Y (z:=q) a12 (ug9 q b.p12) a127 a134 a293 a790 (zSn q (by simpa only [q,wcc] using prices)) (xQA q (by simpa only [q,wcc] using prices)) (wiv q geo.tr.1) a603 (wcX q gate.crossFour73) a31 a130 a140 a204 a205 (ugE q bad) a294 a300 a302 a320 a327 a333 a341 a348 a349 a350 a392 a732
 ·by_contra! bad
  exact uBtK (z:=q) a12 (ug9 q b.p12) a127 a139 a293 a346 a431 a790 (zSn q (by simpa only [q,wcc] using prices)) (wiv q geo.tr.1) a10 a19 a31 a130 a140 a204 a205 (ugB q bad) a294 a300 a302 a327 a333 a341 a347 a348 a349 a350 a732
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1Z (z:=q) (zew q badx6) (wfk q gate.short63) (zSn q (by simpa only [q,wcc] using prices)) a31 (by change (-1)*q.dt<=0;norm_num[q]) (qhZ q (by simpa only [q,wcc] using prices)) (ud3 q b.p8) (zKg q band) a9 a20 a115 a118 a127 a130 a134 a204 a205 (wet q b.n3 badx6) a294 a300 a302 a320 a327 a341 a346 a348 a349 a431
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1a (z:=q) a12 a13 a31 a130 a140 a204 (umf q badR) a293 a294 a300 a302 a320 a327 a333 a341 a348 a350 a392 a603
theorem uCYA {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a27:=zvD q fit.size
 have a31:=woO q fine2048
 have a43:=wkr q fit.area
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a204:=um5 q cut
 have a205:=unN q mn
 have a274:=u3r q ri
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a350:=udt q b.n3
 have a392:=xS3 q prices
 have a603:=uAww q prices
 have a622:=uAfs q prices
 have a736:=uAf4 q prices
 have a878:=uAyo q prices
 have a978:=uAvj q
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  exact FVc (z:=q) (ueh q b.n1) a350 (zSn q prices) a10 (wcX q gate.crossFour73) a31 a43 a125 a126 a130 a133 a138 a204 a205 (ugD q bad) a294 a301 a302 a305 a313 a327 a333 a341 a348 a392
 ·by_contra! bad
  exact Fnz (z:=q) (uiy q b.r0) (uiz q b.r3) a204 a294 a302 a31 a341 (ueh q b.n1) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (zSn q prices) a19 a43 a127 a130 a133 a138 a205 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact Fqr (z:=q) ⟨⟨⟨⟨⟨a11,(wdJ q gate.cross3)⟩,⟨a31,⟨a878,a622⟩⟩⟩,⟨⟨(g5ofggate_nqFour76 q gate.nqFour76),⟨a736,(zSn q prices)⟩⟩,⟨a327,⟨a127,a130⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a341⟩⟩,⟨a302,⟨(ueh q b.n1),(g5ofgmove_tn q r.tn)⟩⟩⟩,⟨⟨(uiy q b.r0),⟨a205,(uiz q b.r3)⟩⟩,⟨a333,⟨a204,(xQA q prices)⟩⟩⟩⟩⟩,(uhm q ⟨ht,bad⟩)⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a11:=wcX q gate.crossFour73
   have a12:=wdJ q gate.cross3
   have a17:=wef q failB
   have a115:=udf q b.p15
   have a116:=Fsq q r.hb
   have a120:=xBX q r.r1
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a304:=ujs q r.ixn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a622:=uAfs q prices
   have a736:=uAf4 q prices
   have a878:=uAyo q prices
   have a980:=uwu q fst
   have a981:=uwv q shift
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact Fou (z:=q) ⟨⟨⟨⟨⟨⟨(FP0 q prices),(wnp q bad5)⟩,⟨a12,(wgk q gate.crossEven73)⟩⟩,⟨⟨(wiC q bad3),a878⟩,⟨(xHS q bad11),a622⟩⟩⟩,⟨⟨⟨(g5ofggate_nqFour76 q gate.nqFour76),a736⟩,⟨a327,a348⟩⟩,⟨⟨(ueR q b.p17),(udt q b.n3)⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨⟨a341,a302⟩,⟨(ueh q b.n1),(by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc])⟩⟩,⟨⟨a133,a305⟩,⟨a313,(g5ofgplain_r3 q b.r3)⟩⟩⟩,⟨⟨⟨a333,(ud8 q r.r0)⟩,⟨a285,a306⟩⟩,⟨⟨a204,a296⟩,⟨(uk5 q r.r7),⟨(wix q failB),(wth q bad8)⟩⟩⟩⟩⟩⟩,(zoc q band)⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=wg1 q gate.crossPlus73
   have a17:=wef q failB
   have a43:=wkr q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a622:=uAfs q prices
   have a686:=uCK3 q prices
   have a736:=uAf4 q prices
   have a790:=uAyA q prices
   by_contra! bad
   exact Fst (z:=q) (wdJ q gate.cross3) (uwd q b.r2) (woO q fine2048) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (qhZ q prices) a9 a17 a43 a125 a126 a133 a138 a204 a205 (ugM q bad) a285 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a622 a686 a736 a790
end ProximityPrize.SubmissionBinaryLower.ucl
