import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.G34JetRules77
open ube.ubf ubQ
namespace Site
/- The six prices have zero coefficient on the trial ordinate. Keep the
   e-jet bounds together with the g bounds at the *same* local site. -/
structure Bounds (H k r e w a A b v i p u L : ℤ) : Prop where
 l0 : -H<=L
 e0:0<=e
 e1:e<=1
 i0:0<=i
 v0:0<=v
 iv:i+v<=1
 r0:0<=r
 a0:0<=a
 k0 : -i<=k
 va:v=1->a=1
 er:e<=r
 par:(r-e)%2=0
 b0:0<=b
 bi:b<=i
 so:4*v-3*i+b<=2*k-w
 lim:a<=2*r+i+1
 p0:0<=p
 fl:8*k-4*w+a+e-34-31*i<=p
 u0:0<=u
 u1:u<=1
 ua:3*u<=a
 ur:2*u<=r+i
 uk:u<=k+i
 an:0<=A
 ae:a-a%2+2*u<=A
 au:4*u<=A
 pay:u=0\/5*(8*k-4*w+a+e)+48*i-26<=p
section
variable {k r e w a H G c b v i p T u z L xx S J : ℤ}
/-- Once the correction to the payment is included, the positive-T
    alternative has a uniform bound, sharp at T = 2 and u = 1. -/
private theorem wet (h:uba k r e w a H G c b v i p T u z L xx) (pos:0 < T) :
 5*(8*k-4*w+a+e)+48*i-26<=p+25*max (T-2) 0:=by
 have f:=h.pay.fixed67 pos
 have m:=h.modT
 have hu:=h.pay.pole.2.2.2.1
 clear * - f m hu pos
 omega
private theorem bounds (h:uba k r e w a H G c b v i p T u z L xx) :
 Bounds H k r e w a (a-a%2+2*T-2*u) b v i (p+25*max (T-2) 0) u L:=by
 obtain ⟨er,u0,u1,ut,_,va,uk,ur,_,an,_⟩:=h.basics
 have fl:=h.pay.floor
 have p0:=h.pay.pos
 have v0:=h.q.hv.1
 refine ⟨h.q.hL,h.q.he.1,h.q.he.2,h.q.hi,v0,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,
  fun hv => (h.q.hv1 hv).1,er,h.q.hp,h.b0,h.bi,h.so,h.limit,by omega,by omega,
  u0,u1,by omega,ur,uk,by omega,by omega,?_,?_⟩
 ·clear * - ut u0 va v0
  omega
 ·by_cases hu:u=0
  ·exact .inl hu
  exact .inr (wet h (by omega))
/-- For the dry zero site, project each possible maximum in cap67.
    Clearing the denominators here keeps the individual checks linear. -/
def Cap (a w r e i v D:ℤ):Prop:=
 D<=20*(3*(1-e)+v-2*i)\/
 D<=20*(2*(1-e)+r+1-2*w)\/
 D<=20*(3*r-2*a+2*(1-e)-e+1)\/
 6*D<=20*(-a-12*w+8*r+10*(1-e)-3*e+i+8)\/
 12*D<=20*(-4*a-20*w+16*r+19*(1-e)-7*e+16)
private theorem capCases {D:ℤ} (h:D<=20*uct.cap67 a w r e i v) :
 Cap a w r e i v D:=by
 have splitMax {x y:ℤ} (p:D<=20*max x y):D<=20*x\/D<=20*y:=by
  rcases le_total x y with q|q
  ·exact .inr (by rwa [max_eq_right q] at p)
  ·exact .inl (by rwa [max_eq_left q] at p)
 unfold uct.cap67 at h
 rcases splitMax h with q|q
 ·exact .inl q
 right
 rcases splitMax q with b|b
 ·left
  exact le_trans b (mul_le_mul_of_nonneg_left (min_le_right _ _) (by decide))
 right
 rcases splitMax b with d|d
 ·exact .inl d
 right
 rcases splitMax d with f|f
 ·left;clear * - f;omega
 ·right;clear * - f;omega
def ZeroPay (k r e w a v i p u:ℤ):Prop:=
 5*(8*k-4*w+a+e)+48*i-26<=p\/
 (u=0/\(0 < 8*k-4*w-34-31*i->5*(8*k-4*w-34-31*i)-40*r+66<=3*p)/\
  (0<=8*k-4*w-34-31*i+a+e->
   5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(p+34+31*i))/\
  (k<=a-2*w\/(2*w+r<=2*a/\
   ∃ δ : ℤ,0≤δ/\(a≠1->10≤δ)/\
    Cap a w r e i v (5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*a+δ-2*p))))
private theorem zeroPay (h:uba k r e w a H 0 c b v i p T u z L xx) :
 ZeroPay k r e w a v i (p+25*max (T-2) 0) u:=by
 rcases h.pay.pole.1.eq_or_lt with ht|ht
 ·subst T
  have hu:=h.basics.2.1
  have hu':=h.basics.2.2.2.1
  norm_num
  have eq:u=0:=by omega
  refine .inr ⟨eq,?_,h.pay.zero rfl rfl,?_⟩
  ·simpa only [eq,mul_zero,add_zero] using h.pay.large
  rcases h.pay.litZ67 rfl rfl with short|long
  ·exact .inl short
  rcases h.pay.litZ rfl rfl with short|long'
  ·exact .inl short
  refine .inr ⟨by have:=long'.1;omega,if a ≠ 1 then 10 else 0,
   by split <;> decide,fun neq => by rw [if_pos neq],?_⟩
  apply capCases
  clear * - long
  exact sub_le_iff_le_add.mpr (by linear_combination long)
 ·exact .inl (wet h ht)
def HighPay (k r e w a v i p u:ℤ):Prop:=
 5*(8*k-4*w+a+e)+48*i-26<=p\/(u=0/\uct.SH k r w a e i v p)
private theorem highPay (h:uba k r e w a H G c b v i p T u z L xx)
 (hi:High53 k r e w a H G b v i) :
 HighPay k r e w a v i (p+25*max (T-2) 0) u:=by
 rcases h.pay.pole.1.eq_or_lt with ht|ht
 ·subst T
  have hu:=h.basics.2.1
  have hu':=h.basics.2.2.2.1
  have gp:=lt_of_lt_of_le (lt_of_lt_of_le (by decide:(0:ℤ)<16) h.q.hH) hi.hi
  norm_num
  exact .inr ⟨by omega,h.pay.litH gp hi.hw hi.eq rfl⟩
 ·exact .inl (wet h ht)
def ZeroBand (H t L S J:ℤ):Prop:=
 (t=0/\0<=L/\0<=S/\0<=J)\/
 (H<=4*t/\-4*(4*t)<=S/\-12*H<=S/\-2*(4*t)<=J/\-4*H<=J)\/
 (4*t<=-H/\3*(4*t)<=S/\-4*H<=J)
private theorem zeroBand {t:ℤ} (hp:16<=H)
 (cost:Mode53.g.zero H t z L xx S) (jet:ube.ubf.Zero (urn .e) H t z L xx J) :
 ZeroBand H t L S J:=by
 simp only [urn,eSpec,ube.ubf.Zero] at jet
 have js : -4*H<=J/\(t=0->0<=J)/\(4*t=H->-2*H<=J):=by
  clear * - hp jet
  omega
 rcases cost with m|m|m|m|m
 ·exact .inl ⟨m.1,m.2.1,m.2.2.2,js.2.1 m.1⟩
 ·exact .inr (.inl (by clear * - m hp js;omega))
 ·exact .inr (.inl (by clear * - m hp js;omega))
 ·exact .inr (.inl (by clear * - m hp js;omega))
 ·exact .inr (.inr ⟨m.1,m.2,js.1⟩)
def FarBand (H t L S:ℤ):Prop:=
 (4*t<=0/\-12*H+3*(4*t)<=S)\/
 (4*t=H/\-12*H<=S)\/
 (4*t=2*H/\-9*H<=S/\0<=L)\/
 (3*H<=4*t/\4*t<=4*H/\3*(4*t)-15*H<=S)\/
 (5*H<=4*t/\4*t<=6*H/\-4*H<=S)\/
 (7*H<=4*t/\-12*H<=S)
private theorem farBand {t:ℤ} (hp:16<=H)
 (bin:4*t<=H\/(4*t=2*H/\0<=L)\/3*H<=4*t) (cost:Far45 H t S) :
 FarBand H t L S:=by
 rcases cost with m|m|m|m|m
 ·exact .inl m
 ·exact .inr (.inl m)
 ·right;right;omega
 ·exact .inr (.inr (.inr (.inr (.inl m))))
 ·exact .inr (.inr (.inr (.inr (.inr m))))
def NearBand (H G c M L S J:ℤ):Prop:=
 (G=H/\0<=c/\M<=H/\-5*H<=S/\-4*H<=J)\/
 (G=H/\0<=c/\M<=2*H/\2*H<=L/\2*H<=S/\-2*H<=J)\/
 (G=H/\0<=c/\M<=3*H/\2*H<=L/\9*H<=S/\-2*H<=J)\/
 (G=H/\0<=c/\4*H<=L/\9*H<=S/\4*H<=J)\/
 (2*H<=G/\2*H<=c/\G-H<=c/\M-H<=L/\3*M-3*H<=S/\-2*H<=J)
/-- Use the smaller of the two near witnesses. Both satisfy the same
    disjunction of lower bounds, so that disjunction survives the minimum. -/
private theorem nearBand (h:uba k r e w a H G c b v i p T u z L xx) (gg:H<=G)
 (cost:Near Mode53.g.spec G H a r w i L xx S) (jet:Near (urn .e) G H a r w i L xx J) :
 ∃ M:ℤ,(4*(a+2*G-w-r)≤M\/4*G-2*(r+i)≤M)/\NearBand H G c M L S J:=by
 obtain ⟨M,miss,ml,_,_,m0,m1⟩:=cost
 obtain ⟨N,may,_,_,_,j0,j1⟩:=jet
 have hp:=h.q.hH
 have cn:=h.q.hc
 by_cases g:G=H
 ·refine ⟨min M N,by clear * - miss may;omega,?_⟩
  have m:=m1 g
  have j:=j1 g
  simp only [Mode53.spec,ubL,urn,eSpec] at m j
  clear * - hp cn g m j
  have js : -4*H<=J/\(H < N->-2*H<=J)/\(3*H < N->4*H<=J):=by
   clear * - j hp
   omega
  clear j
  by_cases small:min M N<=H
  ·exact .inl ⟨g,cn,small,by omega,js.1⟩
  have j2:=js.2.1 (by omega)
  by_cases mid:min M N<=2*H
  ·exact .inr (.inl ⟨g,cn,mid,by omega,by omega,j2⟩)
  by_cases large:min M N<=3*H
  ·exact .inr (.inr (.inl ⟨g,cn,large,by omega,by omega,j2⟩))
  exact .inr (.inr (.inr (.inl ⟨g,cn,by omega,by omega,js.2.2 (by omega)⟩)))
 ·have m:=m0 g
  have j:=j0 g
  simp only [Mode53.spec,ubL,urn,eSpec] at m j
  have bucket:=h.bucket gg
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cl,_⟩:=h.basics
  refine ⟨M,miss,.inr (.inr (.inr (.inr ?_)))⟩
  clear * - hp g bucket cl ml m j
  omega
def MainBand (H G c t L S J:ℤ):Prop:=
 (G=H/\0<=c/\
  ((4*t=0/\0<=L/\-12*H<=S/\-4*H<=J)\/
   (4*t=H/\-12*H<=S/\0<=J)\/
   (4*t=2*H/\0<=L/\-9*H<=S/\-2*H<=J)\/
   (4*t=3*H/\-6*H<=S/\-2*H<=J)\/
   (4*t=4*H/\0<=L/\-3*H<=S/\-4*H<=J)\/
   (4*t=5*H/\0<=S/\0<=J)\/
   (4*t=6*H/\0<=L/\-4*H<=S/\-2*H<=J)\/
   (4*t=7*H/\-8*H<=S/\-4*H<=J)\/
   (8*H<=4*t/\-12*H<=S/\-4*H<=J)))\/
 (G=2*H/\2*H<=c/\-3*H<=S/\-2*H<=J/\
  (4*t<=9*H\/(4*t=10*H/\0<=L)\/11*H<=4*t))\/
 (G=3*H/\2*H<=c/\-3*H<=S/\-2*H<=J/\
  (4*t<=15*H\/(4*t=16*H/\0<=L)\/17*H<=4*t))\/
 (4*H<=G/\4*H<=c/\G-H<=c/\-3*H<=S/\-2*H<=J)
private theorem mainBand {t:ℤ} (h:uba k r e w a H G c b v i p T u z L xx)
 (gg:H<=G) (cost:Mode53.g.main H t G L xx S)
 (jr:2*H<=G->(urn .e).rest*H<=J) (jm:G=H->Main (urn .e) H t L xx J) :
 MainBand H G c t L S J:=by
 have hp:=h.q.hH
 obtain ⟨rest,two,three,main,last⟩:=cost
 simp only [Mode53.spec,ubL,urn,eSpec] at rest jr
 rcases h.bucket gg with g | ⟨g,cc⟩ | ⟨g,cc⟩ | ⟨g,cc⟩
 ·refine .inl ⟨g,h.q.hc,?_⟩
  have m:=main g
  have j:=jm g
  simp only [Main,Mode53.spec,ubL,urn,eSpec] at m j
  have tail:7*H<=4*t->(4*t=7*H/\-8*H<=S)\/8*H<=4*t:=last g
  have js : -4*H<=J/\(4*t=H->0<=J)/\(4*t=2*H->-2*H<=J)/\
   (4*t=3*H->-2*H<=J)/\(4*t=5*H->0<=J)/\(4*t=6*H->-2*H<=J):=by
   clear * - hp j
   omega
  clear * - hp m tail js
  rcases m with m|m|m|m|m|m|m|m
  ·exact .inl (by omega)
  ·exact .inr (.inl (by omega))
  ·exact .inr (.inr (.inl (by omega)))
  ·exact .inr (.inr (.inr (.inl (by omega))))
  ·exact .inr (.inr (.inr (.inr (.inl (by omega)))))
  ·exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
  ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))
  ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by omega)))))))
 ·exact .inr (.inl ⟨g,by omega,rest g.ge,jr g.ge,two g⟩)
 ·have big:2*H<=G:=by omega
  have q:=three g
  exact .inr (.inr (.inl ⟨g,by omega,rest big,jr big,by clear * - q;omega⟩))
 ·have big:2*H<=G:=by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cl,_⟩:=h.basics
  exact .inr (.inr (.inr ⟨g,cc,cl,rest big,jr big⟩))
end
/-- The arithmetic checks use the adjusted leading term and the full
    payment as variables. All other arguments are the original site values. -/
theorem certify {H E:ℤ} {d:Line53} (small:H ≠ 2048)
 (zero : ∀ k r e w a A b v i p T u z L xx S J,
  Bounds H k r e w a A b v i p u L->
  Zero53 k r e w v i->e+i+v<=1->e+2*v+2*u<=r->e+2*v<=r-w+i->
  2*v<=k+i->0<=k+w+i->2*w-2*i<=a->
  H ∣ 4*(k-r+w)->ZeroPay k r e w a v i p u->ZeroBand H (k-r+w) L S J->
  0<=d.val k (r-u) e (w-u) A 0 0 b v i p T z L xx S 0+E*J)
 (far : ∀ k r e w a A G c b v i p T u z L xx S J,
  Bounds H k r e w a A b v i p u L->
  H<=G->G-H<=c->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r)->
  (k-r+w<0->a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w)->
  G<=r->H+e<=r->-4*H<=J->FarBand H (k-r+w) L S->
  0<=d.val k (r-u) e (w-u) A G c b v i p T z L xx S e+E*J)
 (near : ∀ k r e w a A G c b v i p T u z L xx S J M,
  Bounds H k r e w a A b v i p u L->
  i+v<=e->k=r-w->0<=L->(4*(a+2*G-w-r)<=M\/4*G-2*(r+i)<=M)->
  NearBand H G c M L S J->
  0<=d.val k (r-u) e (w-u) A G c b v i p T z L xx S e+E*J)
 (main : ∀ k r e w a A G c b v i p T u z L xx S J,
  Bounds H k r e w a A b v i p u L->
  i+v<=e->r<w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2->
  3*(a-i)+e<=2*(3*r-2*G)->e+b<=(2*k-w+3*i-4*v-b)+a+i->
  HighPay k r e w a v i p u->MainBand H G c (k-r+w) L S J->
  0<=d.val k (r-u) e (w-u) A G c b v i p T z L xx S e+E*J) :
 JRulesB72 .e .psi H d 0 E:=by
 have level {n:ℤ} (h:ubJ H n):n=H:=by simpa only [ubJ,if_neg small] using h
 constructor
 ·intro k r e w a n c b v i p T u z L xx S W J h lev divi zs cost _ jet _ _ _
  have hn:=level lev
  subst n
  have cc:c=0:=by simpa using h.hc
  subst c
  obtain ⟨src,r2,w2,ki,kw,tight,_⟩:=h.noG zs
  rw [zero_mul,add_zero]
  exact zero k r e w a _ b v i _ T u z L xx S J (bounds h) zs src r2 w2 ki kw tight divi
   (zeroPay h) (zeroBand h.q.hH cost jet)
 ·intro k r e w a n G c b v i p T u z L xx S W J h lev _ gg ie wr edge bin cost _ jet
  have hn:=level lev
  subst n
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cl,_⟩:=h.basics
  obtain ⟨_,gr,he,_⟩:=h.outside gg wr edge
  rw [zero_mul,add_zero]
  exact far k r e w a _ G c b v i _ T u z L xx S J (bounds h) gg cl ie wr edge cost.2.2
   gr he jet (farBand h.q.hH bin cost.1)
 ·intro k r e w a n G c b v i p T u z L xx S W J h lev gg ie kr _ _ lp _ cost _ jet _
  have hn:=level lev
  subst n
  obtain ⟨M,miss,band⟩:=nearBand h gg cost jet
  rw [zero_mul,add_zero]
  exact near k r e w a _ G c b v i _ T u z L xx S J M (bounds h) ie kr lp miss band
 ·intro k r e w a n G c b v i p T u z L xx S W J h lev _ hi cost _ _ jr jm _ _
  have hn:=level lev
  subst n
  obtain ⟨pk,pb,_⟩:=h.peak hi
  rw [zero_mul,add_zero]
  exact main k r e w a _ G c b v i _ T u z L xx S J (bounds h) hi.src hi.hw hi.eq hi.w2 hi.w5
   pk pb (highPay h hi) (mainBand h hi.hi cost jr jm)
end Site
open Site
def book_g3joint128_0:Line53:=
 ⟨932945,0,0,-67055,1000000,0,-67055,0,39359,0,49757,0,-522449,0,49709,0,35957⟩
theorem rules_g3joint128_0:JRulesB72 .e .psi 128 book_g3joint128_0 0 0:=by
 refine certify (by decide +kernel) ?_ ?_ ?_ ?_
 ·intro k r e w a A b v i p T u z L xx S J h zs src r2 w2 ki kw tight divi paid band
  simp only [book_g3joint128_0,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  obtain ⟨si,wr,gap,neg,vn⟩:=zs
  rcases band with m|m|m
  ·clear * - m e1 i0 v0 iv r0 b0 bi so p0 u1 ua ur uk pay src r2 w2 ki
   omega
  ·rcases paid with wet|⟨uz,big,zp,short|⟨wide,δ,d0,dt,caps⟩⟩
   ·clear * - m wet l0 e0 e1 v0 iv r0 a0 er bi lim p0 fl u1 wr
    omega
   ·clear * - m uz short l0 e0 e1 v0 iv r0 er bi lim fl wr
    omega
   ·rcases caps with q|q|q|q|q
    ·have step:a=1\/10<=δ:=by clear * - dt;omega
     clear * - step d0 m q uz wide l0 fl bi lim v0 e0 wr iv src i0 par
     by_cases rr:(r-e)/2<=10 <;> omega
    ·clear * - m d0 q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
  ·clear * - m l0 i0 v0 iv a0 k0 bi p0 u1 kw neg
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h gg cl ie wr edge neg gr he jl band
  simp only [book_g3joint128_0,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m|m
  ·clear * - m l0 e1 v0 iv a0 bi so p0 fl u0 u1 ua wr neg gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 b0 bi so p0 u1 wr gg cl edge
   have rr:141<=r:=by omega
   by_cases hg:G<=128 <;> omega
  ·clear * - m e1 v0 iv a0 bi so p0 u1 wr gg cl edge
   omega
  ·clear * - m l0 e1 v0 a0 bi p0 u1 wr gg cl ie edge
   omega
  ·clear * - m l0 e1 v0 a0 bi p0 fl u1 wr gg cl ie edge
   omega
  ·clear * - m l0 e1 v0 iv a0 bi p0 fl u1 wr gg cl ie edge
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J M h ie kr lp miss band
  simp only [book_g3joint128_0,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 ur kr lp
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 ie kr lp miss
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h ie rw we w2 w5 pk pb paid band
  simp only [book_g3joint128_0,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with ⟨g,cn,m⟩|⟨g,cn,s,j,m⟩|⟨g,cn,s,j,m⟩|m
  ·rcases m with m|m|m|m|m|m|m|m|m
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 ie we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 ie we pk pb
    omega
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet e0 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e0 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e0 i0 v0 bi so u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·clear * - m g cn s j e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn s j wet l0 e0 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn s j uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     by_cases ev:e=0 <;> by_cases ii:i=0 <;>
      first | omega | (by_cases rr:r<=171 <;> by_cases va:a<=1 <;> omega)
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·clear * - m g cn s j e0 e1 v0 iv a0 bi p0 u1 ua w2 we
    omega
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi fl u0 u1 ua ie we w5
    omega
  ·clear * - m l0 e0 e1 v0 iv a0 bi p0 fl u1 w2 we
   omega
def book_g3joint64_2:Line53:=
 ⟨11232,0,0,5022,37570,-42592,-6210,0,1405,11232,1568,0,-19174,0,1819,0,1322⟩
theorem rules_g3joint64_2:JRulesB72 .e .psi 64 book_g3joint64_2 0 0:=by
 refine certify (by decide +kernel) ?_ ?_ ?_ ?_
 ·intro k r e w a A b v i p T u z L xx S J h zs src r2 w2 ki kw tight divi paid band
  simp only [book_g3joint64_2,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  obtain ⟨si,wr,gap,neg,vn⟩:=zs
  rcases band with m|m|m
  ·clear * - m e1 i0 v0 iv er b0 bi so p0 u1 ua ur uk pay src r2 w2 ki gap
   omega
  ·rcases paid with wet|⟨uz,big,zp,short|⟨wide,δ,d0,dt,caps⟩⟩
   ·clear * - m wet l0 e0 e1 v0 iv r0 a0 er bi lim fl u1 wr
    omega
   ·clear * - m uz short l0 e0 e1 v0 iv r0 er bi lim fl wr
    omega
   ·rcases caps with q|q|q|q|q
    ·clear * - m d0 dt q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 dt q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 dt q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m q uz d0 wide l0 bi lim v0 iv e0 e1 wr er src i0 dt fl
     by_cases ha:a=1
     ·omega
     have hd:=dt ha
     clear dt
     omega
  ·clear * - m l0 e1 i0 v0 iv a0 k0 bi p0 u1 kw neg
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h gg cl ie wr edge neg gr he jl band
  simp only [book_g3joint64_2,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m|m
  ·clear * - m l0 e1 v0 iv a0 bi so p0 fl u1 wr neg gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 bi so p0 u1 ua wr gg cl edge
   omega
  ·clear * - m e1 v0 iv a0 bi p0 u1 wr gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 bi p0 u1 wr gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 bi p0 u1 wr gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 bi p0 fl u1 wr gg cl edge
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J M h ie kr lp miss band
  simp only [book_g3joint64_2,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u0 u1 ua kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u0 u1 ua kr lp miss
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 er par b0 bi so p0 u1 ua ur uk pay ie kr lp
   by_cases il:i<=0 <;> by_cases wl:w<=1 <;> omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 kr lp miss
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h ie rw we w2 w5 pk pb paid band
  simp only [book_g3joint64_2,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with ⟨g,cn,m⟩|⟨g,cn,s,j,m⟩|⟨g,cn,s,j,m⟩|m
  ·rcases m with m|m|m|m|m|m|m|m|m
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 ie we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 bi so p0 fl u0 u1 ua w2 we pk pb
    omega
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 par b0 bi so p0 u1 ua w2 ie we
    rcases (show r<=44\/r=45\/46<=r by omega) with rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases ii:i=0 <;> omega)
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet e0 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry e0 e1 i0 v0 iv a0 bi w2 ie we w5
     by_cases ev:e=0 <;> by_cases ii:i=0 <;>
      first | omega | (by_cases rr:r<=43 <;> by_cases va:a<=1 <;> omega)
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e0 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e0 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·clear * - m g cn s j e0 e1 v0 iv a0 bi so p0 u0 u1 ua we
    omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn s j wet l0 e0 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn s j uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·clear * - m g cn s j e0 e1 v0 iv a0 bi so p0 u0 u1 ua we
    omega
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi p0 u1 ua w2 we
    omega
  ·clear * - m l0 e0 e1 v0 iv a0 bi so p0 u1 w2 we
   omega
end ProximityPrize.SubmissionBinaryLower.G34JetRules77
end
