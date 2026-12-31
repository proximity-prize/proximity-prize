import ProximityPrize.SubmissionLower.EntryGate
import ProximityPrize.SubmissionLower.EntryCoupled
import ProximityPrize.SubmissionLower.HingeShift
import ProximityPrize.SubmissionLower.EntryMotion
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.Slateord7_22
import ProximityPrize.SubmissionLower.SurfaceCurve
import ProximityPrize.SubmissionLower.Slateord7_6
import ProximityPrize.SubmissionLower.SurfaceOrbit
import ProximityPrize.SubmissionLower.EntryPulse
import ProximityPrize.SubmissionLower.EntryCurve
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
section
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}

theorem Incidence.coupled_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (hx:M.value=0)(h₁:M.Small (fun _=>1) 291)(h₂:M.Small Fin.val 126)
  (hreg:∀x∈T,M.Regular g.d (y x))
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine CoupledLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 291 126:=hg.speed
 have hs₁:M.Small B.S 291:=by rw[hspeed.first];exact h₁
 have hs₂:M.Small B.T 126:=by rw[hspeed.second];exact h₂
 have hsr:=fun x hx=>hreg x (hS hx)
 have hM:=M.onCurve hsr (by rw[hx];exact hj.init) hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hspeed.pos hs₁ hs₂ hspeed.horizontal hspeed.vertical
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.coupled_reduced hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hx h₁ h₂ hsr hmodel.law hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,fun x hx=>hv x (hS hx)⟩
 · refine(hM.mid_all g.rates (by omega) (by omega) ?_).mono ?_
   · simpa only[Motion.flow,eval_X,hx] using hj.values
   · exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show g.rate.c≤117768 by have:=g.rates.tight;omega)) (by positivity)

theorem Incidence.coupled(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (hx:M.value=0)(h₁:M.Small (fun _=>1) 291)(h₂:M.Small Fin.val 126)
  (hreg:∀x∈T,M.Regular g.d (y x))
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.coupled_aux g hp hd ha hR hm h₀ hi hb hu hx h₁ h₂ hreg
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
def coupledBudget:=763360751926234954250

theorem coupledBudget_lt:(coupledBudget:ℚ)< midLongSum:=by norm_num[coupledBudget,midLongSum,Entry.longSum]

def coupledPay(A a κ d f:ℕ):=(coupledBudget-A-a-2)*d/(κ*f)

theorem coupledPay_ok(hd:0<d)(hf:0<f)(ha:A+a+2≤coupledBudget)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*coupledPay A a κ d f/((d:ℚ)/f)< midLongSum:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:coupledPay A a κ d f*(κ*f)≤(coupledBudget-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(coupledPay A a κ d f:ℚ)*(κ*f)≤((coupledBudget-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*coupledPay A a κ d f/((d:ℚ)/f)≤((coupledBudget-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((coupledBudget-A-a-2:ℕ):ℚ)=(coupledBudget:ℚ):=by
  exact_mod_cast (show A+a+2+(coupledBudget-A-a-2)=coupledBudget by omega)
 linarith only[ha',hx.2,ht',coupledBudget_lt]
def coupledCenteredI(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤coupledBudget∧premiumOK b (premI h z g n) (coupledPay A b κ d f) q d

instance:Decidable (coupledCenteredI A h k c z d f κ n):=by
 unfold coupledCenteredI;dsimp only;infer_instance

theorem coupledCenteredI.sound(hg:coupledCenteredI A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ midLongSum:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (coupledPay_ok hd hf ha hb κ)
theorem coupledMargin{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:117768*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  117768*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:117768*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:117768*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]

private theorem cheapCoupled(l:ℕ)(hi:l*46180<13268297451725276013):l*46180<13268297451725276013:=hi

def coupledLight(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z*l≤7619∧z*u≤3284 then occI 7619 3284 l u r t z
   else occI 7619 3284 l u 0 0 0)*46180<13268297451725276013

instance:Decidable (coupledLight l u r t z):=by unfold coupledLight;infer_instance

theorem coupledLight.sound(h:coupledLight l u r t z)(hl:l≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum:=by
 obtain⟨hb,hu,hh⟩:=h
 replace hh:=cheapCoupled _ hh
 refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
 split at hh
 · rename_i ha
   rw[←occI_eq hb hu ha.1 ha.2,midShortSum,Entry.shortSum,lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
 · rename_i ha
   rw[occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),midShortSum,Entry.shortSum,
     lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh

def coupledSlopes:ℕ→ List SlopeBand
 | 2=>[⟨65,0,152085423163,152085423163⟩,
   ⟨91,101,151482466189,2493738405600⟩,
   ⟨113,72,150972271826,1820699278139⟩,
   ⟨135,58,150462077463,1495519943660⟩,
   ⟨161,48,149859120488,1263010458030⟩,
   ⟨195,40,149070638291,1076696752909⟩,
   ⟨243,33,147957486953,913249031513⟩,
   ⟨320,26,146171806683,749128781185⟩,
   ⟨446,20,143249784422,607062841731⟩,
   ⟨675,14,137939124915,462608265032⟩,
   ⟨1081,9,128523719852,337239595642⟩,
   ⟨1756,5,112870029168,228823293496⟩,
   ⟨2104,3,104799681971,174371640568⟩]
 | 3=>[⟨101,0,153352154334,153352154334⟩,
   ⟨158,65,152016372729,1675276097786⟩,
   ⟨225,41,150446243474,1111271608510⟩,
   ⟨321,29,148196506034,827804691060⟩,
   ⟨481,20,144446943634,613142243652⟩,
   ⟨770,13,137674296549,442326241561⟩,
   ⟨1338,7,124363350028,288406705035⟩,
   ⟨2102,4,106459189568,200198249572⟩,
   ⟨2108,3,106318580978,176622875981⟩]
 | 4=>[⟨136,0,154635602549,154635602549⟩,
   ⟨231,48,152386109221,1288972211764⟩,
   ⟨366,28,149189460808,812198020625⟩,
   ⟨602,17,143601245803,546142157121⟩,
   ⟨1029,10,133490365266,370279136630⟩,
   ⟨1782,5,115660170783,234054556465⟩,
   ⟨2112,3,107846141328,178882772737⟩]
 | 5=>[⟨170,0,155936500143,155936500143⟩,
   ⟨310,38,152587281645,1061660873971⟩,
   ⟨539,20,147108917102,625568702537⟩,
   ⟨960,11,137037338619,400190220608⟩,
   ⟨1639,6,120793628903,264331564534⟩,
   ⟨2115,3,109406286010,181175253826⟩]
 | 6=>[⟨204,0,157231412352,157231412352⟩,
   ⟨395,31,152615495984,901795639606⟩,
   ⟨713,16,144930357736,531603980251⟩,
   ⟨1305,8,130623433703,323960244961⟩,
   ⟨2119,4,110951413158,207619818787⟩]
 | 7=>[⟨70,0,175849461120,175849461120⟩,
   ⟨103,103,175040542643,2699846698938⟩,
   ⟨135,70,174256136847,1890143815883⟩,
   ⟨174,53,173300142283,1472472242125⟩,
   ⟨230,41,171927432140,1176947358433⟩,
   ⟨321,31,169696778157,929589893159⟩,
   ⟨487,22,165627673090,704906657930⟩,
   ⟨819,14,157489462955,500666998763⟩,
   ⟨1533,7,139987408629,311576176533⟩,
   ⟨2208,4,123441348866,221492073383⟩]
 | 8=>[⟨102,0,177284474290,177284474290⟩,
   ⟨166,70,175700862588,1907776161237⟩,
   ⟨249,43,173647116163,1237636228191⟩,
   ⟨390,28,170158221633,862988341093⟩,
   ⟨672,17,163180432572,583827290816⟩,
   ⟨1265,9,148507280400,371202675941⟩,
   ⟨2212,4,125074776002,224050507354⟩]
 | 9=>[⟨133,0,178740276775,178740276775⟩,
   ⟨234,54,176217783136,1524877748653⟩,
   ⟨392,30,172271703977,921527240376⟩,
   ⟨704,17,164479446399,589057583692⟩,
   ⟨1323,9,149019807164,373796468084⟩,
   ⟨2215,4,126741942549,226642680736⟩]
 | 10=>[⟨164,0,180192355894,180192355894⟩,
   ⟨309,43,176537422637,1260414181618⟩,
   ⟨567,22,170034162083,724575759702⟩,
   ⟨1107,11,156422686505,433693485315⟩,
   ⟨2094,5,131543933921,257576115198⟩,
   ⟨2219,3,128393129389,204012438156⟩]
 | 11=>[⟨194,0,181666149334,181666149334⟩,
   ⟨387,36,176756675557,1092513442266⟩,
   ⟨758,17,167319293323,599759988714⟩,
   ⟨1503,8,148368215789,351869719503⟩,
   ⟨2223,4,130053080455,231803832312⟩]
 | 12=>[⟨223,0,183162350852,183162350852⟩,
   ⟨466,31,176924798512,972661928372⟩,
   ⟨945,14,164629376409,523994531830⟩,
   ⟨1888,6,140423566297,294437204335⟩,
   ⟨2227,3,131721795748,208728614767⟩]
 | _=>[]
def Coupledhv(b u s:ℕ):=
 let v:=CoupledvRate u
 (120*b*v+18*u*s-220*u*v)*v^2

def Coupledmv(b u s a w:ℕ):=
 let v:=CoupledvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Coupledhv_eq(hs:33*CoupledvRate u≤ s)(b:ℕ):(Coupledhv b u s:ℚ)=CoupledcostH b u s:=by
 have he:220*u*CoupledvRate u≤120*b*CoupledvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*CoupledvRate u),Nat.zero_le (b*CoupledvRate u)]
 unfold Coupledhv CoupledcostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring

theorem Coupledmv_eq(hs:33*CoupledvRate u≤ s)(b a w:ℕ):
  (Coupledmv b u s a w:ℚ)=CoupledcostM b u s a w:=by
 have he:220*u*w*CoupledvRate u≤20*CoupledvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*CoupledvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*CoupledvRate u)]
 unfold Coupledmv CoupledcostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def coupledValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then coupledCenteredI A h k c z d f κ n
   else scanSlope coupledBudget A h k z d f κ n 0 (coupledSlopes j)=true)
instance:Decidable (coupledValidI A h k c z d f κ n l j):=by unfold coupledValidI;infer_instance
theorem coupledValidI.sound(Coupledhv:coupledValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ midLongSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Coupledhv
  split at h₅
  · exact coupledCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ coupledBudget_lt c l
def coupledGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Coupledmv b u s b u
 let c:=Coupledmv b u s r t
 let y:=Coupledmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*CoupledvRate u≤ s∧5820≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*CoupledvRate u ∧
  117768*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  coupledValidI (occI 144500 63000 b u r t z) (Coupledhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (coupledGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold coupledGateI;dsimp only;infer_instance

theorem coupledGateI.sound(hg:coupledGateI b u r t z n m L₀ s f κ ε p q j):
  CoupledGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Coupledhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Coupledmv_eq hs]
   exact_mod_cast hk
 · rw[←Coupledmv_eq hs]
   exact coupledMargin hg'.2.2.2.1 hq he
 rw[←Coupledhv_eq hs,←Coupledmv_eq hs,←Coupledmv_eq hs,←Coupledmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Coupledhv b u s) (Coupledmv b u s b u) (Coupledmv b u s r t)
   (↑(Coupledmv b u s 144503 63003+ε+z*Coupledmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=coupledValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def coupledWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Coupledmv D.lo u D.left D.lo u) (Coupledmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=CoupledvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  coupledGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  coupledGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (coupledWindowI D u r t z n f):=by
 unfold coupledWindowI;dsimp only;infer_instance

theorem coupledWindowI.sound(h:coupledWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Coupledhv:b≤D.hi):
  CoupledLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact CoupledLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Coupledhv


def coupledAllowance(u:ℕ):=(if 106≤u then 1960 else 2069)*u*1000000000000

def coupledScan:ℕ→ List Window→Bool
 | i,[]=>decide (128< i)
 | i,D::Ds=>decide (D.lo=(i+2)/3∧292≤D.hi∧coupledLight D.lo i 0 0 0 ∧
   coupledWindowI D i 0 0 0 (coupledAllowance i) 6102441394) && coupledScan (i+1) Ds

def CoupledPrice(b u:ℕ):=
 (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
 CoupledLicensed 144500 63000 b u 0 0 0 (coupledAllowance u) 6102441394 midLongSum

theorem coupledScan.sound{L:List Window}(hs:coupledScan i L=true)(hl:i≤u)
  (hu:95≤u)(hu':u≤128)(hb:b≤292)(hx:u≤3*b):CoupledPrice b u:=by
 induction L generalizing i with
 | nil=>rw[coupledScan,decide_eq_true_eq] at hs;omega
 | cons d ds ih=>
  rw[coupledScan,Bool.and_eq_true,decide_eq_true_eq] at hs
  rcases eq_or_lt_of_le hl with rfl|hlt
  · obtain⟨h₁,h₂,h₃,h₄⟩:=hs.1
    exact⟨h₃.sound (by omega),h₄.sound (by omega) (by omega) (by omega)⟩
  exact ih hs.2 hlt

def coupledRows:List Window:=[
 ⟨32,292,5820,5820,254112138100,1,2⟩,
 ⟨32,292,5820,5820,256431841471,1,3⟩,
 ⟨33,292,5820,5820,258753013159,1,4⟩,
 ⟨33,292,5820,5820,261075673796,1,5⟩,
 ⟨33,292,5820,5820,263399843260,1,6⟩,
 ⟨34,292,5820,5820,265725540710,1,1⟩,
 ⟨34,292,5820,5820,268052784611,1,1⟩,
 ⟨34,292,5820,5820,270381592770,1,1⟩,
 ⟨35,292,5820,5820,272711982355,1,1⟩,
 ⟨35,292,5820,5820,275043969928,1,1⟩,
 ⟨35,292,5820,5820,277377571465,1,1⟩,
 ⟨36,292,5820,5820,274985395505,1,7⟩,
 ⟨36,292,5820,5820,277288310420,1,8⟩,
 ⟨36,292,5820,5820,279592934759,1,9⟩,
 ⟨37,292,5820,5820,281899281974,1,10⟩,
 ⟨37,292,5820,5820,284207365050,1,11⟩,
 ⟨37,292,5820,5820,286517196522,1,12⟩,
 ⟨38,292,5820,5820,288828788491,1,1⟩,
 ⟨38,292,5820,5820,291142152646,1,1⟩,
 ⟨38,292,5820,5820,293457300270,1,1⟩,
 ⟨39,292,5820,5820,295774242264,1,1⟩,
 ⟨39,292,5820,5820,298092989158,1,1⟩,
 ⟨39,292,5820,5820,300413551123,1,1⟩,
 ⟨40,292,5820,5820,302735937986,1,1⟩,
 ⟨40,292,5820,5820,305060159244,1,1⟩,
 ⟨40,292,5820,5820,307386224070,1,1⟩,
 ⟨41,292,5820,5820,309714141332,1,1⟩,
 ⟨41,292,5820,5820,312043919600,1,1⟩,
 ⟨41,292,5820,5820,314375567155,1,1⟩,
 ⟨42,292,5820,5820,316709092005,1,1⟩,
 ⟨42,292,5820,5820,319044501886,1,1⟩,
 ⟨42,292,5820,5820,321381804280,1,1⟩,
 ⟨43,292,5820,5820,323721006417,1,1⟩,
 ⟨43,292,5820,5820,326062115289,1,1⟩]

set_option maxHeartbeats 48000000 in
theorem coupledReady:coupledScan 95 coupledRows=true:=by decide+kernel

theorem coupledTable(hu:95≤u)(hu':u≤128)(hb:b≤292)(hx:u≤3*b):
  CoupledPrice b u:=
 coupledScan.sound coupledReady hu hu hu' hb hx

end Aster71.Tests
end

noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}

open Aster71.Tests
theorem Incidence.coupled_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:95≤u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (hx:M.value=0)(h₁:M.Small (fun _=>1) 291)(h₂:M.Small Fin.val 126)
  (hreg:∀x∈T,M.Regular g.d (y x))

  : T.card<coupledAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=coupledTable h₀ hu hb hindex
 have hn:0<coupledAllowance u:=by
  unfold coupledAllowance
  split<;>omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.coupled g prior (by simp) ha hR hm hn hi hb hu hx h₁ h₂ hreg hs he

end Aster71.Layers
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Aster71.Trace


def smallPulse(v:ℕ):ℕ:=if 123≤v then 76890 else if 97≤v then 77250 else 83400
def smallToll(v:ℕ):ℕ:=if 97≤v then (if 123≤v then 63 else 97) else 1510
def smallLimit(v:ℕ):ℕ:=if 123≤v then 14500 else if 97≤v then 11750 else 2800
def smallRaw(v:ℕ):ℕ:=smallPulse v*75334+smallToll v*117768
def smallCharge(v:ℕ):ℕ:=smallRaw v+117768

theorem small_degree(v s:ℕ)(hs:s≤298):
  75334*s≤(smallPulse v-75334)*smallLimit v:=by
 unfold smallPulse smallLimit
 split_ifs<;>omega

theorem small_base(v:ℕ):76890≤ smallPulse v∧smallPulse v≤91578:=by
 unfold smallPulse;split_ifs<;>omega

theorem small_window{a b:ℚ}{m v:ℕ}(hv:33≤v)
  (ha:0<a)(ha':a≤1982000)(hm:a≤150*m)
  (hb:40000≤b)(hx:b≤(smallLimit v:ℚ)*a):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤ smallPulse v∧j≤45000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 by_cases hhi:1100*a≤b
 · by_cases htop:123≤v
   · rw[smallLimit,ite_eq_left htop] at hx;push_cast at hx
     rw[smallPulse,ite_eq_left htop]
     refine⟨4420000,min m 44200,72000,4890,by omega,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 44200 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   rw[smallLimit,ite_eq_right htop] at hx
   rw[smallPulse,ite_eq_right htop]
   split
   · rename_i h
     rw[ite_eq_left h] at hx;push_cast at hx
     refine⟨3580000,min m 35800,73815,3435,by omega,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 35800 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   rename_i h
   rw[ite_eq_right h] at hx;push_cast at hx
   refine⟨1215000,min m 12150,73700,9700,by omega,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 12150 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 let t:=min 130000 ⌊11000*b/a⌋₊
 have ht:t≤130000:=min_le_left _ _
 have hta:(t:ℚ)*a≤11000*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:190≤(t:ℚ):=by
  have hh:(190:ℚ)≤11000*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:190≤130000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 130000 ⌊11000*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=130000:=by rw[show t=130000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (11000*b/a))
  rw[show ⌊11000*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,31890,45000,?_,(small_base _).1,by decide,min_le_left _ _,by omega,?_,?_⟩
 · omega
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]



theorem small_toll{a b c s v:ℕ}(ha:3*a≤65)(hb:3*b≤154)
  (hc:2*(c-1)≤ s)(hv:97≤v)(hs:33*v≤20*s+19):
  a*350+b*c≤(if 123≤v then 63 else 97)*s∧a*154+b*65≤(if 123≤v then 63 else 97)*v:=by
 have:=Nat.mul_le_mul_right c (show b≤51 by omega)
 split<;>omega

end Aster71.Trace
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E}{s v l r:ℕ}{i:Coord}{w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}

theorem tangent_factor_lower [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v) (hz:affineDegree P≤40000)
  (hs:25≤ s) (hv:25≤v) (hf:76890≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z => j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.excess
  have he:1≤(r:ℚ)/l:=by
   rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
   exact_mod_cast hl
  exact load_unit h.dim_eq ((show (T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain ⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he => hne (hj hx hy he)
 have hu : ∀ w:Finset Coord, ∀ g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty =>
   intro g hg hgp
   rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext; simp] at hg
   rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih =>
   rw [coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp [u,hi,hed]
   obtain ⟨g,hg,hwg,hg₀,hdg⟩:=on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
   obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
    pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
   have hd:=h.impose hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u) :=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 Dp)
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}

theorem tangent_small_factor[CharP E 2130706433][Infinite E](h:Trace B P T j l s v (smallPulse v))(hv:33≤v)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤150)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1982000)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤(smallLimit v:ℚ)*affineDegree I)
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤150*p.totalDegree:=by
  apply(sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  small_window hv (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]

variable{U V:MvPolynomial Coord E}

open Trace in
theorem Trace.small_long[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ (Trace.smallPulse v₀))
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75334)
  (hs:v₀≤ s)(hv₀:33≤v₀)(hs₀:s≤298)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤150)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 have hv:25≤v₀:=by omega
 have hq:=Trace.small_base v₀
 have hs':=Trace.small_degree v₀ s hs₀
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 generalize hδ:(18830:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega

 have hlen:((Trace.smallPulse v₀)-75334)*t<2130706433:=by
  have ht₀:t≤37233:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show(Trace.smallPulse v₀)-75334≤17000 by omega) ht₀) Dp
 have hw:r.wt b.d≤75334*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D (((Trace.smallPulse v₀)-75334)*t) H:=
  h.still hfee ht' (by
   have he:75334*t+((Trace.smallPulse v₀)-75334)*t=t*(Trace.smallPulse v₀):=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75334≤(Trace.smallPulse v₀) by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.mid_check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<((Trace.smallPulse v₀)-75334)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_factor_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(smallLimit v₀:ℚ)*affineDegree G
 · exact h.tangent_small_factor hv₀ hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤((Trace.smallPulse v₀)-75334)*t*smallLimit v₀:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75334 s,Nat.mul_right_comm ((Trace.smallPulse v₀)-75334) (smallLimit v₀)] at hbudget
   exact hbudget))
 calc
  _≤((((Trace.smallPulse v₀)-75334)*t*smallLimit v₀:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=((((Trace.smallPulse v₀)-75334)*t:ℕ):ℚ)*((smallLimit v₀:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)


end Aster71
end

noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}

theorem split_small[Infinite E][CharP E 2130706433]
    (hp: P.IsPrime)(hd: dim P= 2)(hm: R∈ P)(hr: pderiv 3 R ∉ P)
    (ht: Tangent ((scalarMotion d R).differential d) P)
    (he: Speeds B l s v)(hs: 25≤ s)(hmax: s≤ 456)(hv: 25≤ v)
    (hq: Prime Q)(ha: 3∈ Q.vars)(hl: Law Q 3 b w)
    (hb: 2*(b-1)≤ s)(hb': b≤ 150)(hw: w≤ 65)(hws: 33*v≤ 20*s+19)(hwv: 2*(w-3)+1≤ v)
    (hF: F ∉ Ideal.span {Q})(hF': F.totalDegree≤ 7652)(hfw: WeightCap Fin.val 3284 F)
    (hcut: 97≤ v→ F.totalDegree≤ 350∧ WeightCap Fin.val 154 F)
    (hqp: Q∈ P)(hfp: F∈ P):
    ∃L ∉ P, Tariff B s v L (Trace.smallToll v) ∧
      (∃g∈ P, active g 2∧ ∀x, eval x L≠ 0→ eval x (pderiv 2 g)≠ 0) ∧
      ∀J: Ideal (MvPolynomial Coord E),
      J.IsPrime→ dim J= 2→ R∈ J→ pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q∈ J→ F∈ J→ L ∉ J→ J≤ P:= by
  have hu: 0 < Q.degreeOf (Fin.last 3):= Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn:= exact_elim hq hu hF
  have pd:= Projection.base_dim hp hd hm hr
  have pp: (Projection.base P).IsPrime:= Ideal.comap_isPrime _ _
  obtain⟨L,hL,hL',hsep⟩:= remove pp pd hn
  have hq': WeightCap Fin.val w Q:= hl.index
  have h₁:= order_cap hq'
  have h₂:= order_cap hfw
  change (roll E 3 Q).natDegree * 3≤ w at h₁
  change (roll E 3 F).natDegree * 3≤ 3284 at h₂
  have hfull: Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) (Trace.smallToll v):= by
    unfold Trace.smallToll
    split
    · rename_i hz
      obtain⟨hF₁,hF₂⟩:= hcut hz
      have hf₃:= order_cap hF₂
      change (roll E 3 F).natDegree * 3≤ 154 at hf₃
      have hlim:= Trace.small_toll (show 3*(roll E 3 Q).natDegree≤ 65 by omega)
        (show 3*(roll E 3 F).natDegree≤ 154 by omega) hb hz hws
      refine⟨?_,?_⟩
      · rw[he.first]
        exact charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF₁) hn (dvd_refl _) hlim.1
      rw[he.second]
      exact charge (hq'.mono hw) hF₂ hn (dvd_refl _) hlim.2

    refine⟨?_,?_⟩
    · rw[he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have:= Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤ 1094 by omega)

      by_cases hs₀: s < 45
      · have: (roll E 3 Q).natDegree≤ 5:= by omega
        omega
      omega
    · rw[he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have:= Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤ 1094 by omega)
      omega
  have hm': (roll E 3 Q).resultant (roll E 3 F)∈ Projection.base P:= eliminate hqp hu hfp
  obtain⟨a,heq⟩:= hL
  rw[heq] at hm' hn
  rw[heq,map_mul] at hfull
  have ha': Projection.lower E a∈ P:= (pp.mem_or_mem hm').resolve_left hL'
  have hne: Projection.lower E a≠ 0:=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne': Projection.lower E L≠ 0:= fun h=>hL' (show Projection.lower E L∈ P by
    rw[h];exact Ideal.zero_mem _)
  have H:= hfull.first
  have K:= hfull.second
  rw[he.first] at H
  rw[he.second] at K
  have hd':= total_of_cap H
  have hw': weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤ (Trace.smallToll v)*v:=
    Finset.sup_le_iff.mpr K
  rw[totalDegree_mul_of_isDomain hne' hne] at hd'
  rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain⟨g,hg,hU,hV,hj,hk⟩:= Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by have hm: Trace.smallToll v≤ 1510:= by unfold Trace.smallToll;split_ifs<;>omega
        have:= Nat.mul_le_mul hm hmax
        omega)
  refine⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw[he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw[he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw[map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj: (Projection.base J).IsPrime:= Ideal.comap_isPrime _ _
  have heq':= hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h=>hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
end
section
section MinorMinorStableProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}

variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}

structure MinorStable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(limit:ℕ:=50000):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) limit
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P

theorem MinorStable.reconstruct{limit:ℕ}(h:MinorStable P T basis ι u d j n r B l s v Q limit)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤49584)(hn₀:49000≤limit):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[Aster71.scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₀:1≤((r.c+1:ℚ)/l)*((limit:ℚ)/l):=by
  rw[div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
  have hc:=hr.bounds.2.2.2.1
  exact_mod_cast (Nat.mul_le_mul ht ht).trans ((by decide:49584*49584≤95000*49000).trans
   (Nat.mul_le_mul (by omega) hn₀))
 have hm:=h.heavy.moving h₀ h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end MinorMinorStableProof

section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]

theorem minor_scale_short(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49000≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring

theorem MinorStable.closed{limit:ℕ}(h:MinorStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
  (ht:49000≤limit)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) hl ht
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply minor_scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]

end Aster71
end

end
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]

theorem Trace.small_closed(h:Trace B₀ D T j₀ l s v₀ (Trace.smallPulse v₀))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T v₀)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:=(Trace.small_base v₀).1
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤(Trace.smallPulse v₀) from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.coupled_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 have hpp:0<Trace.smallPulse v₀:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(76890:ℚ)≤Trace.smallPulse v₀ by exact_mod_cast hpay)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]

end Aster71
end

noncomputable section
namespace Aster71.Trace
theorem small_costs(v:ℕ){r:MidRate}{l:ℕ}(hc:r.c+1≤117768)(hm:r.surface≤75334)
  (hprod:(r.c+1)*r.surface+117768≤7729500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤(smallRaw v)/(l:ℚ)^2 ∧
  ((smallPulse v)/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*((smallToll v:ℚ)/l)≤(smallRaw v)/(l:ℚ)^2 ∧
  (smallRaw v)/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤(smallCharge v)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
 have hv:(r.surface:ℚ)≤75334:=by exact_mod_cast hm
 unfold smallCharge smallRaw smallToll smallPulse
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · split_ifs<;>push_cast<;>linarith only[hh]
 · split_ifs<;>push_cast<;>linarith only[hh,hv]
 · split_ifs<;>push_cast<;>linarith only[hh]

end Aster71.Trace
end
end
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
section
theorem Trace.small_cap[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:33≤v₀)(hs':s≤298)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)
  (ht:Tangent ((scalarMotion d R).differential d) G)
  (h₁:(scalarMotion d R).Small B₀.S s)(h₂:(scalarMotion d R).Small B₀.T v₀)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤150)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.Isolated d G R U V L)
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((Trace.smallPulse v₀)/(l:ℚ)):=by
 have hpos:0<Trace.smallPulse v₀:=lt_of_lt_of_le Dp (Trace.small_base v₀).1
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ (Trace.smallPulse v₀):=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.small_long hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.small_closed hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')

end
section
variable{b₀ w₀ w₁:ℕ}
section
theorem Trace.small_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:33≤v₀)(hs':s≤298)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤150)(hw:w₀≤65)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hcut:97≤v₀→V.totalDegree≤350∧WeightCap Fin.val 154 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.smallRaw v₀)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have h₁:(scalarMotion d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.ordinary hb
 have h₂:(scalarMotion d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.wide_implies_tangent he (p:=2130706433) Dp Dp
  hLaw hb hw' hjet.aligned hreg hR hR' (by omega) hU' hU (by omega) ⟨V,hV,hVd,hVz⟩
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:MinorStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R 49000:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed Dp hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.split_small hh.prime hh.dim_eq hR hR' ht he (by omega) (by omega) (by omega)
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hcut hU' hmem
 have hgd:affineDegree G≤1982000:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:150*7652≤1982000)
 have hpd:=active_partial (hdeg.trans_lt (by decide:150<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 have hyc:=Trace.small_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (small_costs v₀ (l:=l) hc hmax hr.charges.2.2.1.le).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hplus:0<Trace.smallPulse v₀:=lt_of_lt_of_le Dp (Trace.small_base v₀).1
 have hheavy:Heavy B₀ G Y₀ j₀ s v₀ l ((Trace.smallPulse v₀)/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheck (hheavy.mid_singular hr (by omega) hj hreg₁ rfl h₁ h₂)

end
section
theorem JetData.small_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:33≤v₀)(hs':s≤298)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤150)(hw':w₀≤65)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   (97≤v₀→V.totalDegree≤350∧WeightCap Fin.val 154 V) ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 ((Trace.smallCharge v₀)/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hcut,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.small_costs v₀ (l:=l) hc hmax hr.charges.2.2.1.le
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.mid_curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:(Trace.smallRaw v₀)/(l:ℚ)^2≤(Trace.smallCharge v₀)/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by omega
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.small_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw hcut (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.wide_short hd' hU hu' (hu.ordinary.trans (by omega)))
  (hU.wide_short hu' (hu.ordinary.trans (by omega))) hVk

end
end
end Aster71
end
section
section
/-! Every intermediate test follows from the two endpoint tests and the common error tolerance. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}

variable{L₀:ℕ}

structure SmallGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(vRate u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<costH b u s
 cap:costM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*vRate u
 margin:117768*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (costH b u s) (costM b u s b u) (costM b u s r t)
  (costM b u s (a+3) (w+3)+ε+z*costM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace SmallGate

theorem blend(h₁:SmallGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:SmallGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  SmallGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=costH_blend hs hb he u
 have hk:=self_blend hs hb he u
 have hm:=costM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (costM_blend hs hb he ..) (center_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring

variable(h:SmallGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 apply gauge hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]

theorem fit(hg:Gauge B b u l s)(ht:0≤τ)(hε:0<ε):
  CoupledMargin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin

end SmallGate

end Aster71.Layers
end
end

/- AsterLicense71 -/
section
/-! The common-denominator interpolation for points of an integral interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s κ ε τ f σ:ℚ}{l v:ℕ}

def SmallLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧Gauge B b u l s∧SmallGate a w b u r t z n m L₀ s f κ ε τ σ

theorem SmallLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:SmallGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:SmallGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  SmallLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=SmallGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Aster71.Layers
end
end

/- AsterDeny71 -/
section
/-! Application of a licensed numerical interval to the full unaided coupled_layer bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]

theorem SmallGate.deny{L₀:ℕ}(h:SmallGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:Gauge B b u l s)
  (ht:CoupledTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.coupled_account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁

theorem SmallLicensed.deny(h:SmallLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},Band B H b u (sRate b u) (vRate u) l →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117768/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Aster71.Layers
end
end


noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}


def SmallAux(k:Type)[Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  (y:K→ Coord→E)(H:MvPolynomial Coord E)(u:ℕ)(T:Finset K):=
  ∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   (51≤u→V.totalDegree≤350∧WeightCap Fin.val 154 V) ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0

theorem Incidence.small_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤150)(hu:u≤65)(hu':19≤u)
  (haux:SmallAux k y H u T)
  (he:SmallLicensed 144500 63000 b u 0 0 0 n (Trace.smallCharge (vRate u)) midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:150<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hcut,hsf,hv⟩:=haux
 have hpay:0<(Trace.smallCharge (vRate u):ℚ):=by unfold Trace.smallCharge;positivity
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine SmallLicensed.deny he g.supply (Prior.none _ _ _ _ _) h.toTypeCap hi hp' ha
  hpay (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>by simp) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hg e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.room.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.small_reduced hg.speed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hg.speed.vertical.trans hg.room.flat.le)
    (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
    hg.law hg.deg hg.indexSpeed (by unfold sRate vRate;omega) hg.active hb hu hg.prime hR hm
    ⟨V,hV,hdeg,hfw,fun t=>hcut (by unfold vRate at t;omega),hsf,fun x hx=>hv x (hS hx)⟩
 · refine(hj.mid_curve hg.law hi (by omega:b<2130706433)
    hg.speed hg.deg hg.indexSpeed g.rates (by omega) (by omega)).mono ?_
   exact div_le_div_of_nonneg_right
    (by have:=g.rates.tight;exact_mod_cast (show g.rate.c+1≤117768 by omega)) (by positivity)
end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
def smallGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*vRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*vRate u ∧
  117768*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  coupledValidI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (smallGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold smallGateI;dsimp only;infer_instance

theorem smallGateI.sound(hg:smallGateI b u r t z n m L₀ s f κ ε p q j):
  SmallGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←hv_eq hs]
   exact_mod_cast hg'.1
 · rw[←mv_eq hs]
   exact_mod_cast hk
 · rw[←mv_eq hs]
   exact coupledMargin hg'.2.2.2.1 hq he
 rw[←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=coupledValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def smallWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=vRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  smallGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  smallGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (smallWindowI D u r t z n f):=by
 unfold smallWindowI;dsimp only;infer_instance

theorem smallWindowI.sound(h:smallWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  SmallLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact SmallLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv


def smallAllowance(b u:ℕ):ℕ:=
  (2012+12*(b-146))*u*1000000000000

def smallCover(u:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (150< i)
 | i,D::Ds=>decide (D.lo≤ i∧(D.hi≤146∨D.lo=D.hi) ∧
   smallWindowI D u 0 0 0 (smallAllowance D.lo u) (Trace.smallCharge (vRate u))) &&
   smallCover u (D.hi+1) Ds

theorem smallCover.sound{R:List Window}(ht:smallCover u i R=true)(hi:i≤b)
  (hb:b≤150)(hu:19≤u):
  SmallLicensed 144500 63000 b u 0 0 0 (smallAllowance b u) (Trace.smallCharge (vRate u)) midLongSum:=by
 induction R generalizing i with
 | nil=>rw[smallCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[smallCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hh,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · have heq:smallAllowance b u=smallAllowance D.lo u:=by
     unfold smallAllowance
     rw[show b-146=D.lo-146 by omega]
    rw[heq]
    exact hg.sound (by omega) (hl.trans hi) he
  exact ih hn he

def smallGrid:ℕ→ List (List Window)→Bool
 | i,[]=>decide (65< i)
 | i,R::Rs=>smallCover i ((i+2)/3) R && smallGrid (i+1) Rs

theorem smallGrid.sound{R:List (List Window)}(ht:smallGrid i R=true)(hi:i≤u)
  (hb:b≤150)(hu:19≤u)(hu':u≤65)(hin:u≤3*b):
  SmallLicensed 144500 63000 b u 0 0 0 (smallAllowance b u) (Trace.smallCharge (vRate u)) midLongSum:=by
 induction R generalizing i with
 | nil=>rw[smallGrid,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[smallGrid,Bool.and_eq_true] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact smallCover.sound ht.1 (by omega) hb hu
  exact ih ht.2 hlt

def smallRows:List (List Window):=[
 [⟨7,15,1518,1518,11786926372,1,1⟩,⟨16,24,1518,1518,12286208968,1,1⟩,⟨25,41,1518,1600,13423695572,1,1⟩,⟨42,76,1640,3000,18461565389,1,1⟩,⟨77,146,3040,5800,26443451154,1,1⟩,⟨147,147,5840,5840,26614228812,1,1⟩,⟨148,148,5880,5880,26785004124,1,1⟩,⟨149,149,5920,5920,26955777134,1,1⟩,⟨150,150,5960,5960,27126547885,1,1⟩],
 [⟨7,24,1610,1610,13281676427,1,1⟩,⟨25,41,1610,1610,14230751079,1,1⟩,⟨42,76,1640,3000,19560234199,1,1⟩,⟨77,146,3040,5800,28119646461,1,1⟩,⟨147,147,5840,5840,28301470731,1,1⟩,⟨148,148,5880,5880,28483292748,1,1⟩,⟨149,149,5920,5920,28665112556,1,1⟩,⟨150,150,5960,5960,28846930195,1,1⟩],
 [⟨7,41,1702,1702,15303413627,1,1⟩,⟨42,76,1702,3000,20673353150,1,1⟩,⟨77,146,3040,5800,29832409101,1,1⟩,⟨147,147,5840,5840,30025558915,1,1⟩,⟨148,148,5880,5880,30218706592,1,1⟩,⟨149,149,5920,5920,30411852171,1,1⟩,⟨150,150,5960,5960,30604995692,1,1⟩],
 [⟨8,42,1794,1794,16468366473,1,1⟩,⟨43,77,1794,3040,21956940850,1,1⟩,⟨78,146,3080,5800,31582898822,1,1⟩,⟨147,147,5840,5840,31787663408,1,1⟩,⟨148,148,5880,5880,31992425990,1,1⟩,⟨149,149,5920,5920,32197186606,1,1⟩,⟨150,150,5960,5960,32401945293,1,1⟩],
 [⟨8,42,1886,1886,17609024540,1,1⟩,⟨43,77,1886,3040,23109646989,1,1⟩,⟨78,146,3080,5800,33372200397,1,1⟩,⟨147,147,5840,5840,33588878755,1,1⟩,⟨148,148,5880,5880,33805555260,1,1⟩,⟨149,149,5920,5920,34022229946,1,1⟩,⟨150,150,5960,5960,34238902850,1,1⟩],
 [⟨8,42,1978,1978,18783326404,1,1⟩,⟨43,77,1978,3040,24278220870,1,1⟩,⟨78,146,3080,5800,35201325981,1,1⟩,⟨147,147,5840,5840,35430226377,1,1⟩,⟨148,148,5880,5880,35659125085,1,1⟩,⟨149,149,5920,5920,35888022138,1,1⟩,⟨150,150,5960,5960,36116917566,1,1⟩],
 [⟨9,43,2070,2070,20061320740,1,1⟩,⟨44,77,2070,3040,25462988145,1,1⟩,⟨78,146,3080,5800,37071217601,1,1⟩,⟨147,147,5840,5840,37312657078,1,1⟩,⟨148,148,5880,5880,37554095043,1,1⟩,⟨149,149,5920,5920,37795531526,1,1⟩,⟨150,150,5960,5960,38036966556,1,1⟩],
 [⟨9,43,2162,2162,21308676326,1,1⟩,⟨44,77,2162,3040,26664246769,1,1⟩,⟨78,146,3080,5800,38982749745,1,1⟩,⟨147,147,5840,5840,39237053651,1,1⟩,⟨148,148,5880,5880,39491356230,1,1⟩,⟨149,149,5920,5920,39745657507,1,1⟩,⟨150,150,5960,5960,39999957509,1,1⟩],
 [⟨9,43,2254,2254,22592360138,1,1⟩,⟨44,77,2254,3040,27882267587,1,1⟩,⟨78,146,3080,5800,40936732031,1,1⟩,⟨147,147,5840,5840,41204233566,1,1⟩,⟨148,148,5880,5880,41471733963,1,1⟩,⟨149,149,5920,5920,41739233246,1,1⟩,⟨150,150,5960,5960,42006731434,1,1⟩],
 [⟨10,44,2346,2346,23992982757,1,1⟩,⟨45,78,2346,3080,29333937780,1,1⟩,⟨79,146,3120,5800,42933911912,1,1⟩,⟨147,147,5840,5840,43214951698,1,1⟩,⟨148,148,5880,5880,43495990536,1,1⟩,⟨149,149,5920,5920,43777028444,1,1⟩,⟨150,150,5960,5960,44058065441,1,1⟩],
 [⟨10,44,2438,2438,25356115098,1,1⟩,⟨45,78,2438,3080,30597631072,1,1⟩,⟨79,146,3120,5800,44974977404,1,1⟩,⟨147,147,5840,5840,45269903070,1,1⟩,⟨148,148,5880,5880,45564827975,1,1⟩,⟨149,149,5920,5920,45859752132,1,1⟩,⟨150,150,5960,5960,46154675556,1,1⟩],
 [⟨10,44,2530,2530,26758842232,1,1⟩,⟨45,78,2530,3080,31879094609,1,1⟩,⟨79,146,3120,5800,47060559807,1,1⟩,⟨147,147,5840,5840,47369725601,1,1⟩,⟨148,148,5880,5880,47678890809,1,1⟩,⟨149,149,5920,5920,47988055445,1,1⟩,⟨150,150,5960,5960,48297219518,1,1⟩],
 [⟨11,44,2622,2622,28202310033,1,1⟩,⟨45,78,2622,3080,33178503998,1,1⟩,⟨79,146,3120,5800,49191236398,1,1⟩,⟨147,147,5840,5840,49515002812,1,1⟩,⟨148,148,5880,5880,49838768804,1,1⟩,⟨149,149,5920,5920,50162534384,1,1⟩,⟨150,150,5960,5960,50486299559,1,1⟩],
 [⟨11,44,2714,2714,29687711942,1,1⟩,⟨45,78,2714,3080,34496010501,1,1⟩,⟨79,146,3120,5800,51367533084,1,1⟩,⟨147,147,5840,5840,51706266505,1,1⟩,⟨148,148,5880,5880,52044999650,1,1⟩,⟨149,149,5920,5920,52383732524,1,1⟩,⟨150,150,5960,5960,52722465133,1,1⟩],
 [⟨11,44,2806,2806,31216286387,1,1⟩,⟨45,78,2806,3080,35831741681,1,1⟩,⟨79,146,3120,5800,53589926993,1,1⟩,⟨147,147,5840,5840,53943999373,1,1⟩,⟨148,148,5880,5880,54298071598,1,1⟩,⟨149,149,5920,5920,54652143670,1,1⟩,⟨150,150,5960,5960,55006215593,1,1⟩],
 [⟨12,79,5200,5200,46801587542,1,1⟩,⟨80,146,3160,5800,55858848997,1,1⟩,⟨147,147,5840,5840,56228637542,1,1⟩,⟨148,148,5880,5880,56598426021,1,1⟩,⟨149,149,5920,5920,56968214435,1,1⟩,⟨150,150,5960,5960,57338002787,1,1⟩],
 [⟨12,79,5200,5200,48615847086,1,1⟩,⟨80,146,3160,5800,58174686158,1,1⟩,⟨147,147,5840,5840,58560573031,1,1⟩,⟨148,148,5880,5880,58946459892,1,1⟩,⟨149,149,5920,5920,59332346742,1,1⟩,⟨150,150,5960,5960,59718233580,1,1⟩],
 [⟨12,79,5200,5200,50460640949,1,1⟩,⟨80,146,3160,5800,60537784074,1,1⟩,⟨147,147,5840,5840,60940156128,1,1⟩,⟨148,148,5880,5880,61342528180,1,1⟩,⟨149,149,5920,5920,61744900230,1,1⟩,⟨150,150,5960,5960,62147272278,1,1⟩],
 [⟨13,79,5200,5200,52336137476,1,1⟩,⟨80,146,3174,5800,62948449152,1,1⟩,⟨147,147,5840,5840,63367697667,1,1⟩,⟨148,148,5880,5880,63786946141,1,1⟩,⟨149,149,5920,5920,64206194574,1,1⟩,⟨150,150,5960,5960,64625442966,1,1⟩],
 [⟨13,79,3266,3266,43939879731,1,1⟩,⟨80,146,3266,5800,65406950767,1,1⟩,⟨147,147,5840,5840,65843471214,1,1⟩,⟨148,148,5880,5880,66279991523,1,1⟩,⟨149,149,5920,5920,66716511697,1,1⟩,⟨150,150,5960,5960,67153031737,1,1⟩],
 [⟨13,79,3358,3358,45961331506,1,1⟩,⟨80,146,3358,5800,67913523328,1,1⟩,⟨147,147,5840,5840,68367715145,1,1⟩,⟨148,148,5880,5880,68821906663,1,1⟩,⟨149,149,5920,5920,69276097888,1,1⟩,⟨150,150,5960,5960,69730288825,1,1⟩],
 [⟨14,80,3450,3450,48180445929,1,1⟩,⟨81,146,3450,5800,70468368250,1,1⟩,⟨147,147,5840,5840,70940634635,1,1⟩,⟨148,148,5880,5880,71412900487,1,1⟩,⟨149,149,5920,5920,71885165816,1,1⟩,⟨150,150,5960,5960,72357430633,1,1⟩],
 [⟨14,80,3542,3542,50331581039,1,1⟩,⟨81,146,3542,5800,73071655819,1,1⟩,⟨147,147,5840,5840,73562403534,1,1⟩,⟨148,148,5880,5880,74053150401,1,1⟩,⟨149,149,5920,5920,74543896439,1,1⟩,⟨150,150,5960,5960,75034641663,1,1⟩],
 [⟨14,80,3634,3634,52547058463,1,1⟩,⟨81,146,3634,5800,75723526964,1,1⟩,⟨147,147,5840,5840,76233166156,1,1⟩,⟨148,148,5880,5880,76742804098,1,1⟩,⟨149,149,5920,5920,77252440817,1,1⟩,⟨150,150,5960,5960,77762076335,1,1⟩],
 [⟨15,80,3726,3726,54828543466,1,1⟩,⟨81,146,3726,5800,78424094925,1,1⟩,⟨147,147,5840,5840,78953038962,1,1⟩,⟨148,148,5880,5880,79481981251,1,1⟩,⟨149,149,5920,5920,80010921825,1,1⟩,⟨150,150,5960,5960,80539860720,1,1⟩],
 [⟨15,80,3818,3818,57177709532,1,1⟩,⟨81,146,3818,5800,81173446838,1,1⟩,⟨147,147,5840,5840,81722112153,1,1⟩,⟨148,148,5880,5880,82270775115,1,1⟩,⟨149,149,5920,5920,82819435768,1,1⟩,⟨150,150,5960,5960,83368094161,1,1⟩],
 [⟨15,80,3910,3910,59596236889,1,1⟩,⟨81,146,3910,5800,83971645220,1,1⟩,⟨147,147,5840,5840,84540451170,1,1⟩,⟨148,148,5880,5880,85109254044,1,1⟩,⟨149,149,5920,5920,85678053905,1,1⟩,⟨150,150,5960,5960,86246850812,1,1⟩],
 [⟨16,81,4002,4002,62264555211,1,1⟩,⟨82,146,4002,5800,86818729368,1,1⟩,⟨147,147,5840,5840,87408098099,1,1⟩,⟨148,148,5880,5880,87997462910,1,1⟩,⟨149,149,5920,5920,88586823879,1,1⟩,⟨150,150,5960,5960,89176181081,1,1⟩],
 [⟨16,81,4094,4094,64834681939,1,1⟩,⟨82,146,4094,5800,89714716676,1,1⟩,⟨147,147,5840,5840,90325073008,1,1⟩,⟨148,148,5880,5880,90935424439,1,1⟩,⟨149,149,5920,5920,91545771066,1,1⟩,⟨150,150,5960,5960,92156112986,1,1⟩],
 [⟨16,81,4186,4186,67479479156,1,1⟩,⟨82,146,4186,5800,92659603869,1,1⟩,⟨147,147,5840,5840,93291375180,1,1⟩,⟨148,148,5880,5880,93923140463,1,1⟩,⟨149,149,5920,5920,94554899840,1,1⟩,⟨150,150,5960,5960,95186653429,1,1⟩],
 [⟨17,81,4278,4278,70200642583,1,1⟩,⟨82,146,4278,5800,95653368161,1,1⟩,⟨147,147,5840,5840,96306984284,1,1⟩,⟨148,148,5880,5880,96960593099,1,1⟩,⟨149,149,5920,5920,97614194752,1,1⟩,⟨150,150,5960,5960,98267789387,1,1⟩],
 [⟨17,81,4370,4370,72999868641,1,1⟩,⟨82,146,4370,5800,98695968338,1,1⟩,⟨147,147,5840,5840,99371861470,1,1⟩,⟨148,148,5880,5880,100047745847,1,1⟩,⟨149,149,5920,5920,100723621645,1,1⟩,⟨150,150,5960,5960,101399489035,1,1⟩],
 [⟨17,146,5200,5800,109664189620,1,1⟩,⟨147,147,5840,5840,110413811295,1,1⟩,⟨148,148,5880,5880,111163423627,1,1⟩,⟨149,149,5920,5920,111913026805,1,1⟩,⟨150,150,5960,5960,112662621012,1,1⟩],
 [⟨18,146,5200,5800,112994847847,1,1⟩,⟨147,147,5840,5840,113768923985,1,1⟩,⟨148,148,5880,5880,114542989042,1,1⟩,⟨149,149,5920,5920,115317043241,1,1⟩,⟨150,150,5960,5960,116091086799,1,1⟩],
 [⟨18,146,5960,5960,117943958370,1,1⟩,⟨147,147,5840,5840,117175113638,1,1⟩,⟨148,148,5880,5880,117974088745,1,1⟩,⟨149,149,5920,5920,118773051092,1,1⟩,⟨150,150,5960,5960,119572000935,1,1⟩],
 [⟨18,146,5960,5960,121431254036,1,1⟩,⟨147,147,5840,5840,120632294120,1,1⟩,⟨148,148,5880,5880,121456638922,1,1⟩,⟨149,149,5920,5920,122280968852,1,1⟩,⟨150,150,5960,5960,123105284207,1,1⟩],
 [⟨19,146,5960,5960,124970061203,1,1⟩,⟨147,147,5840,5840,124140363734,1,1⟩,⟨148,148,5880,5880,124990540127,1,1⟩,⟨149,149,5920,5920,125840699310,1,1⟩,⟨150,150,5960,5960,126690841630,1,1⟩],
 [⟨19,82,4922,4922,99230770823,1,1⟩,⟨83,146,4922,5800,126822713738,1,1⟩,⟨147,147,5840,5840,127699205995,1,1⟩,⟨148,148,5880,5880,128575678060,1,1⟩,⟨149,149,5920,5920,129452130341,1,1⟩,⟨150,150,5960,5960,130328563239,1,1⟩],
 [⟨19,82,5014,5014,102849506061,1,1⟩,⟨83,146,5014,5800,130405433333,1,1⟩,⟨147,147,5840,5840,131308690359,1,1⟩,⟨148,148,5880,5880,132211924308,1,1⟩,⟨149,149,5920,5920,133115135650,1,1⟩,⟨150,150,5960,5960,134018324841,1,1⟩],
 [⟨20,83,5106,5106,106867321238,1,1⟩,⟨84,146,5106,5800,134038182549,1,1⟩,⟨147,147,5840,5840,134968672905,1,1⟩,⟨148,148,5880,5880,135899137029,1,1⟩,⟨149,149,5920,5920,136829575456,1,1⟩,⟨150,150,5960,5960,137759988707,1,1⟩],
 [⟨20,83,5198,5198,110690734135,1,1⟩,⟨84,146,5198,5800,137705794264,1,1⟩,⟨147,147,5840,5840,138596778747,1,1⟩,⟨148,148,5880,5880,139487763185,1,1⟩,⟨149,149,5920,5920,140378747577,1,1⟩,⟨150,150,5960,5960,141269731926,1,1⟩],
 [⟨20,83,5290,5290,114613791690,1,1⟩,⟨84,146,5290,5800,140564893694,1,1⟩,⟨147,147,5840,5840,141475244619,1,1⟩,⟨148,148,5880,5880,142385595540,1,1⟩,⟨149,149,5920,5920,143295946456,1,1⟩,⟨150,150,5960,5960,144206297367,1,1⟩],
 [⟨21,83,5382,5382,118638254448,1,1⟩,⟨84,146,5382,5800,143444839093,1,1⟩,⟨147,147,5840,5840,144374753161,1,1⟩,⟨148,148,5880,5880,145304667223,1,1⟩,⟨149,149,5920,5920,146234581278,1,1⟩,⟨150,150,5960,5960,147164495326,1,1⟩],
 [⟨21,83,5474,5474,122765878294,1,1⟩,⟨84,146,5474,5800,146345688904,1,1⟩,⟨147,147,5840,5840,147295365074,1,1⟩,⟨148,148,5880,5880,148245041187,1,1⟩,⟨149,149,5920,5920,149194717244,1,1⟩,⟨150,150,5960,5960,150144393245,1,1⟩],
 [⟨21,52,5566,5566,115772258856,1,1⟩,⟨53,83,5566,5566,126998414251,1,1⟩,⟨84,146,5566,5800,149267494381,1,1⟩,⟨147,147,5840,5840,150237133838,1,1⟩,⟨148,148,5880,5880,151206773133,1,1⟩,⟨149,149,5920,5920,152176412271,1,1⟩,⟨150,150,5960,5960,153146051254,1,1⟩],
 [⟨22,53,5658,5658,120577493106,1,1⟩,⟨54,84,5658,5658,132221526389,1,1⟩,⟨85,146,5658,5800,152935229585,1,1⟩,⟨147,147,5840,5840,153929564519,1,1⟩,⟨148,148,5880,5880,154923899145,1,1⟩,⟨149,149,5920,5920,155918233471,1,1⟩,⟨150,150,5960,5960,156912567501,1,1⟩],
 [⟨22,37,5750,5750,118426171024,1,1⟩,⟨38,53,5750,5750,124652985432,1,1⟩,⟨54,84,5750,5750,136695511333,1,1⟩,⟨85,146,5750,5800,155911138272,1,1⟩,⟨147,147,5840,5840,156925920102,1,1⟩,⟨148,148,5880,5880,157940701405,1,1⟩,⟨149,149,5920,5920,158955482192,1,1⟩,⟨150,150,5960,5960,159970262472,1,1⟩]]

set_option maxHeartbeats 48000000 in
theorem small_test:smallGrid 19 smallRows=true:=by decide+kernel

end Aster71.Tests
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
open Aster71.Tests
theorem Incidence.small_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(hi:3∈H.vars)(hb:b≤150)(hu:u≤65)(hu':19≤u)
  (haux:SmallAux k y H u T):
  T.card<smallAllowance b u:=by
 have hp:0<smallAllowance b u:=by
  have h:0<u:=by omega
  unfold smallAllowance;positivity
 exact h.small_aux g ha hR hm hp hi hb hu hu' haux
  (smallGrid.sound small_test hu' hb hu' hu h.index_le)

end Aster71.Layers
end
