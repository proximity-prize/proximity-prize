import ProximityPrize.SubmissionBinaryLower.BinPack07
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.BinPack05
import ProximityPrize.SubmissionBinaryLower.PriceFacts50
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube BetaKernel.Table

structure BareCore69 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6
 op1:uhL x z<291484
 op2:leadingObjective x z<299277
 op3:directObjective x z<296879

structure FitsBare69 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤20400
 den:195350≤z
 area:x 4+x 5+x 6≤23300
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤106850+z
 width:2*x 1+4*(x 4+x 5)<3*z+32500
 range:x 1+3*(x 4+x 5)≤343800
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤169077
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+max 0 (max (x 6) (x 23))
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6

structure MoveBare69 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:BareCore69 x z
 tail:Move48.tail51 x z ee
 roof:RoofRows48 x ix
 dn:0≤ db
 tn:0≤ dt
 un:0≤ du
 sn:0≤ sl
 si:sl ≤ ix
 ht:z+4*dt≤x 8
 ha:x 8+4*ix+sl≤ x 1
 hb:x 9+2*ix+sl+2≤ x 1
 hm:x 10+4*ix+sl+5≤2*x 1
 bn:0≤ back
 floor71:du+9*dt≤back

theorem Fits60.uBPO {x:ℕ→ℚ} {z:ℚ} (h:Fits60 x z) : FitsBare69 x z :=
 ⟨h.low,h.high,h.den,h.area,h.size,h.gap,h.width,h.range,h.spread,
  h.volume.trans (by norm_num),h.variation,h.close67⟩

end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {H t z L X Y V:ℤ} {d f:Spec}

/-- If the alternative cost has zero coefficient, the first cell suffices at the origin. -/
theorem uAHp (hh:0<H) (he:t=0) (x:Zero d H t z L X Y)
 (hd:d.zero=0):t=0 ∧ 0≤L ∧ 0≤X ∧ 0≤Y:=by
 rcases uo5 hh he x with h|⟨a,b,c,_,y⟩
 ·exact h
 rw[hd,zero_mul] at y
 exact ⟨a,b,c,y⟩

theorem uuq (hh:0<H) (he:4*t=H) (x:Zero d H t z L X Y)
 (hd:d.one≤d.zero):4*t=H ∧ d.one*H≤Y:=by
 rcases ukU hh he x with h|⟨a,_,y⟩
 ·exact h
 exact ⟨a,(mul_le_mul_of_nonneg_right hd hh.le).trans y⟩

/-- On the negative side the two costs can be witnessed in the same cell.
When only one gives a bound on X, keep that bound and lower the other price. -/
theorem uD2s (hh:0<H) (he:4*t≤ -H) (x:Zero d H t z L X Y)
 (v:Zero f H t z L X V) (hd:d.minus≤d.zero) (hf:f.minus≤f.zero):
 ((4*t= -H ∧ -H≤X ∧ d.minus*H≤Y) ∧ (4*t= -H ∧ -H≤X ∧ f.minus*H≤V)) ∨
 ((4*t= -H ∧ H≤z ∧ d.zero*H≤Y) ∧ (4*t= -H ∧ H≤z ∧ f.zero*H≤V)) ∨
 ((4*t≤ -2*H ∧ d.low*H+d.penalty*(4*t)≤Y) ∧ (4*t≤ -2*H ∧ f.low*H+f.penalty*(4*t)≤V)):=by
 rcases ums hh he x with a|b|c <;> rcases ums hh he v with u|w|q
 ·exact .inl ⟨a,u⟩
 ·exact .inl ⟨a,w.1,a.2.1,(mul_le_mul_of_nonneg_right hf hh.le).trans w.2.2⟩
 ·have:=a.1; have:=q.1; omega
 ·exact .inl ⟨⟨b.1,u.2.1,(mul_le_mul_of_nonneg_right hd hh.le).trans b.2.2⟩,u⟩
 ·exact .inr (.inl ⟨b,w⟩)
 ·have:=b.1; have:=q.1; omega
 ·have:=c.1; have:=u.1; omega
 ·have:=c.1; have:=w.1; omega
 ·exact .inr (.inr ⟨c,q⟩)
end ProximityPrize.SubmissionBinaryLower.ube.ubf

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
variable {H t y d e L:ℤ}

theorem ust (hc:d*H+e*min 0 (4*t)≤y) (h:4*t≤0):
  4*t≤0 ∧ d*H+e*(4*t)≤y:=by
 rw[min_eq_right h] at hc
 exact ⟨h,hc⟩

theorem uip (hc:d*H+e*min 0 (4*t)≤y) (h:4*t=H) (hp:0<H):
  0≤4*t ∧ 4*t≤H ∧ d*H≤y:=by
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 exact ⟨u,h.le,hc⟩

theorem usu (hc:d*H+e*min 0 (4*t)≤y) (h:2*H≤4*t)
 (hb:4*t≤H ∨ (4*t=2*H ∧ 0≤L) ∨ 3*H≤4*t) (hp:0<H):
 (4*t=2*H ∧ 0≤L ∧ d*H≤y) ∨ (3*H≤4*t ∧ d*H≤y):=by
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 rcases hb with a|a|a
 ·omega
 ·exact .inl ⟨a.1,a.2,hc⟩
 ·exact .inr ⟨a,hc⟩

theorem uoU {c:ℤ} (hc:d*H+e*min 0 (4*t)≤y) (h:c*H≤4*t)
 (hp:0<H) (g:3≤c):3*H≤4*t ∧ d*H≤y:=by
 have hu:3*H≤4*t:=(mul_le_mul_of_nonneg_right g hp.le).trans h
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 exact ⟨hu,hc⟩
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

def uAQx (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 27*db+16*dp-32*dt≤9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9

def uAQq (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 1676*db+985*dp-24*dt≤522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+
  264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32)

def uAYo (x:ℕ→ℚ) : Prop :=
 0≤201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23 ∧
 0≤341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2)

def uAQp (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 404*db+316*dp-632*dt≤157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)

variable {x:ℕ→ℚ} {z:ℚ} {i b v k t e w g a z0 c d h p:ℤ} {db dp dt:ℕ}

theorem uCTu (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:27*(db:ℤ)+16*dp-32*dt≤9*k+7*(2*t+e)-2*e-2*(g-w)-9*g+17*i-22*v+9*d+2*h)
  (hi:(h:ℚ)≤x 9) : uAQx x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  unfold uAQx
  linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,dn,pay]

theorem uCEA (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:1676*(db:ℤ)+985*dp-24*dt≤522*k+463*(2*t+e)-140*e-169*(g-w)-422*g+1219*i-1198*v+322*d+264*p+h)
  (hi:(h:ℚ)≤2229*(8+yDegree x/128+(x 18-x 19)/32))
  (hp:(p:ℚ)≤x 16-(x 17-x 19)/2-1) : uAQq x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  unfold uAQq
  linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,hp,dn,pay]

theorem uCD3 {S L:ℤ} (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0)
  (pa:0≤201*k+86*(2*t+e)-85*e-68*(g-w)-101*g+d+389*i-13*b-573*v+78*p+h+88*S)
  (pb:0≤341*k+661*(2*t+e)-520*e-325*(g-w)-241*g+141*d+948*i-1211*v+141*p+h-129*L)
  (hi:(h:ℚ)≤2229*(8+yDegree x/128+(x 18-x 19)/32))
  (hp:(p:ℚ)≤x 16-(x 17-x 19)/2-1)
  (hs:(S:ℚ)=x 23) (hl:(L:ℚ)=(x 18-x 19)/2) : uAYo x:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have ha:=Int.cast_le (R:=ℚ).mpr pa
  have hb:=Int.cast_le (R:=ℚ).mpr pb
  push_cast at dn ha hb
  constructor
  ·linear_combination ha + 201/2 * ac.ik + 86 * ac.ir - 85 * ac.ie + 68 * ac.iw - 169 * ac.ig + dn + 389 * ac.ii - 13 * ac.ib - 573 * ac.iv + 78 * hp + hi + 88 * hs
  ·linear_combination hb + 341/2 * ac.ik + 661 * ac.ir - 520 * ac.ie + 325 * ac.iw - 566 * ac.ig + 141 * dn + 948 * ac.ii - 1211 * ac.iv + 141 * hp + hi - 129 * hl

theorem uCEH (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:404*(db:ℤ)+316*dp-632*dt≤157*k+159*(2*t+e)-2*e+69*(g-w)-298*g+88*i+157*d) :
  uAQp x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  unfold uAQp
  linarith only[ac.ii,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,dn,pay]

end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsTerminalCharge69
section UnitCapsBilling65
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
section
theorem uB73 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6)
  (extra65:StableGuard63 x z)
  (ri:ufj x) (cor:url x) (le:lossE x)
  (ar:DirectCaps70 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6) (x 8-z)):terminalPrices x z:=by
 by_contra paid
 unfold terminalPrices directObjective leadingObjective uhL at paid
 push Not at paid
 obtain ⟨di,le2,op⟩:=paid
 obtain ⟨guardA,gw72,peak,guardB,c3,c13,c15,c18,cu,four,extra,ev73,evX73,newPlus73⟩:=extra65
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold ufj qDegree uDegree yDegree at ri
 unfold url qDegree uDegree yDegree at cor
 unfold lossE at le
 rcases disj with cc | ⟨c,p,bb⟩
 ·cases ar <;>
   first
   | (rename_i b0 auxrow credit
      unfold u7d at credit
      rcases credit with ⟨high,pay⟩ | ⟨joint,jle,cap,band74,pay⟩
      ·linarith only[high,pay,b0,guardA,short39,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17]
      ·rcases band74 with fee74|fee74 <;> linarith only[jle,cap,fee74,pay,b0,guardA,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17])
   | linarith
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  cases ar <;>
   first
   | (rename_i b0 auxrow credit
      unfold u7d at credit
      rcases credit with ⟨high,pay⟩ | ⟨joint,jle,cap,band74,pay⟩
      ·linarith only[high,pay,b0,guardA,short39,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,c,p,bb]
      ·rcases band74 with fee74|fee74 <;> linarith only[jle,cap,fee74,pay,b0,guardA,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,c,p,bb])
   | linarith
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitCapsBilling65
end ProofsTerminalCharge69

section ProofsCompletePsi73
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial ubQ Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
theorem Trial.uCZU (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (cop: ∀ x:F,(J.rootMultiplicity x:ℤ)=1→(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (f1:f+1≠0) (fd:rationalDerivative f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y)
  (deg:e.natDegree≤J.natDegree):
  ∃ (mode:Branch) (jet:E),jet≠0∧H*spatialDegree jet≤Price mode Z Y ∧
   (∀ x:F,FifthJet.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x jet)∧(1≤(e.rootMultiplicity x:ℤ)→0≤ord x jet)) ∧
   (∀ x:F,mode=.d → (ord x jet+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0) ∧
  ∃ (d:Trial) (w:E),w≠0 ∧
   (d=.psi → ∀ x:F,
    ((J.rootMultiplicity x:ℤ)=0 → (e.rootMultiplicity x:ℤ)=0 → ord x f= -2 → -4≤ord x w) ∧
    (mode=.d → (J.rootMultiplicity x:ℤ)=1 → ord x f=3 → -3≤ord x w)) ∧
   2*H*spatialDegree w≤d.umu Z Y
    (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
   (∀ x:F,Trial.upE d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
    (d=.psi→(J.rootMultiplicity x:ℤ)=0→0<(e.rootMultiplicity x:ℤ)→min 0 (ord x f)≤ord x w)) ∧
  ∃ (r:E),r≠0∧4*H*spatialDegree r≤3*(8*Z+Y) ∧
   (mode ≠ .z→d = .skip → ∀ x:F,Skip41 (J.rootMultiplicity x:ℤ) (ord x f)
    (ord x (f+1)) (ord x r)):=by
 obtain ⟨mode,jet,jetNZ,rich73,jetCap,jetDiv72,jetLocal⟩:=
  uCZx J e hJ he ha cop f fn fd H Z Y hh hz hy cap
 have one:spatialDegree (1:E)=0:=by
  have:=one_zero (infinity F)
  change -spatialDegree (1:E)=0 at this
  omega
 have trivialCap:4*H*spatialDegree (1:E)≤3*(8*Z+Y):=by rw[one,mul_zero,hz];positivity
 obtain ⟨d,N⟩:=us7 F
 have hx: ∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.u8P J e (hx e he) ha
 obtain ⟨s,hs⟩:=u1z (u4r ukv ns) (u/f)
 have hg:g s u≠0:=by rw[← hs];exact div_ne_zero un fn
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have cap' (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have cost:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨q1,q2⟩:=N.uAgz (infinity F) ukv ip s J e
  (hx J hJ) (hx e he) hg P hp deg cap'
 have localcap (x:F):=N.uAeV (finite x) ukv x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
  f fn f1 hs.symm
 have multi42 (x:F):=N.uAeW (finite x) ukv x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
  f fn f1 hs.symm
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have skipInfo:2*H*spatialDegree (1:E)≤Trial.umu .skip Z Y (H*(spatialDegree f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[one,mul_zero];exact le_refl _
   have skipLocal: ∀ x:F,Trial.upE .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))∧(Trial.skip=Trial.psi→(J.rootMultiplicity x:ℤ)=0 →
      0<(e.rootMultiplicity x:ℤ)→min 0 (ord x f)≤ord x (1:E)):=by
    intro x
    rw[← ep x J]
    exact ⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,fun h=> by cases h⟩
   by_cases null:g2 s u=0
   ·have null3:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    have dd:determinant s u=0:=by unfold determinant;rw[null,null3,mul_zero,mul_zero,add_zero]
    refine ⟨.z,1,one_ne_zero,by rw[one,mul_zero];exact le_refl _,?_,(fun _ h=>by cases h),
     .skip,1,one_ne_zero,(fun h=>by cases h),skipInfo,skipLocal,1,one_ne_zero,trivialCap,fun h=> False.elim (h rfl)⟩
    intro x
    have h1:ord x (1:E)=0:=one_zero (finite x)
    refine ⟨⟨h1,?_⟩,fun _=> h1.ge⟩
    intro hm
    have hd:(nativeDerivative F).dx (φ X)=1:=by
     change rationalDerivative (φ X)=1
     rw[ufU,derivative_X,map_one]
    have heq:d.d1 f=rationalDerivative f:=
     N.d1_eq ukv (nativeDerivative F) hd f
    have pair:d.d1 (u*g s u)/(u*g s u)=rationalDerivative f/f:=by
     have hh:u*g s u*f=u^2:=by rw[←hs];field_simp
     have h:=congrArg d.d1 hh
     rw[d.m1,d.sq1,heq] at h
     apply (div_eq_div_iff (mul_ne_zero un hg) fn).mpr
     linear_combination h-CharTwo.two_eq_zero (R:=E)*(u*g s u*rationalDerivative f)
    have hl:=d.rules.normalized_log s u
    change d.d1 (u*g s u)/(u*g s u)=_ at hl
    rw[pair] at hl
    have hd':g s u+u*g1 s u≠0:=by
     intro h
     rw[h,zero_div,mul_zero] at hl
     exact div_ne_zero fd fn hl
    rw[hl]
    have unit:=(N.uye (finite x) ukv x (ep x) s J e
     (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2
    obtain ⟨_,us,ds⟩:=unit (by rw[ep];exact hm) (by rw[ep];exact cop x hm)
    exact zero_local (finite x) s u un du us ds hg dd hd'
   ·have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) null) hg
    refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.skip,1,one_ne_zero,(fun h=>by cases h),skipInfo,skipLocal,
     t2 s u A,tw,?_,?_⟩
    ·have high: -3*P ≤ -spatialDegree (t2 s u A):=
      (N.uAFi (infinity F) ukv ip s J e
       (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
     linarith only[mul_le_mul_of_nonneg_left high hh.le,cost]
    ·intro _ _ x
     rw[←ep x J]
     exact N.uAu1 (finite x) ukv x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
      f fn f1 hs.symm az tw
  ·have wn:auxV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
   have nn:g2 s u≠0:=by
    intro null
    have null3:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[alt_eq,null,null3]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) nn) hg
   refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.aux,auxV s u A*t2 s u A,mul_ne_zero wn tw,(fun h=>by cases h),
    ?_,?_,1,one_ne_zero,trivialCap,fun _ h=> by cases h⟩
   ·have high: -6*P ≤ -spatialDegree (auxV s u A):=q2.resolve_left wn
    have hi: -3*P ≤ -spatialDegree (t2 s u A):=
     (N.uAFi (infinity F) ukv ip s J e
      (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
    change 2*H*spatialDegree (auxV s u A*t2 s u A)≤36*Z+5*Y
    rw[uc8 wn tw]
    linarith only[mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
   ·intro x
    rw[← ep x J]
    refine ⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
     (finite x).mul wn tw,(localcap x).2.1 z wn,?_,?_⟩,fun h=> by cases h⟩
    ·intro hm _
     exact ((multi42 x hm).2.resolve_left wn)
    ·exact N.uAeX (finite x) ukv x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
      f fn f1 hs.symm tw
 ·have wn:psiV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
  have den:=pow_ne_zero 6 (hx e he)
  refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.psi,psiV s u A/(φ e)^6,div_ne_zero wn den,?_,?_,?_,1,one_ne_zero,trivialCap,fun _ h=> by cases h⟩
  ·intro _ x
   have local73:=N.uCTY (finite x) ukv x (ep x)
    s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
    f fn f1 hs.symm
   dsimp only at local73
   rw[ep,ep] at local73
   constructor
   ·intro hj he' h2
    change -4≤(finite x).ord _
    rw[(finite x).div wn den,(finite x).pow (hx e he),ep,he',mul_zero,sub_zero]
    exact (local73.1 hj he' h2).resolve_left wn
   ·intro md hj h3
    change -3≤(finite x).ord _
    rw[(finite x).div wn den,(finite x).pow (hx e he),ep,cop x hj,mul_zero,sub_zero]
    exact (local73.2 (rich73 md) hj h3).resolve_left wn
  ·have high: -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     ≤ -spatialDegree (psiV s u A):=q1.resolve_left wn
   have uf:u/g s u=f:=by rw[←hs];exact div_div_cancel₀ un
   have us:(infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (hx J hJ) (hx e he),ip,ip];omega
   rw[uf,us] at high
   change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    ≤ -spatialDegree (psiV s u A) at high
   have sub: -spatialDegree (psiV s u A/(φ e)^6)= -spatialDegree (psiV s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (psiV s u A/(φ e)^6)= (infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div wn den,(infinity F).pow (hx e he),ip]
    norm_num
    <;> ring
   simp only[Trial.umu]
   rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[←ep x J]
   rw[←ep x e]
   change Trial.upE .psi _ _ _ ((finite x).ord _)∧(_→_→_→_≤(finite x).ord _)
   rw[(finite x).div wn den,(finite x).pow (hx e he)]
   norm_num only [Nat.cast_ofNat]
   refine ⟨⟨((localcap x).1 wn).1,?_⟩,fun _=> ((localcap x).1 wn).2⟩
   intro hm _
   exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)
end ProximityPrize.SubmissionBinaryLower.FifthJet
end ProofsCompletePsi73
end
