import ProximityPrize.SubmissionBinaryLower.Bill77Core
import ProximityPrize.SubmissionBinaryLower.Bill77Q1
import ProximityPrize.SubmissionBinaryLower.Bill77Q2
import ProximityPrize.SubmissionBinaryLower.Bill77Q3
import ProximityPrize.SubmissionBinaryLower.Bill77Q4
import ProximityPrize.SubmissionBinaryLower.TOneMove73
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
open Polynomial ubQ ufC T60
set_option autoImplicit false
set_option maxHeartbeats 1800000
/-- The extra pole rows are properties of the shift chosen before taking
orders. The implication for a positive pole never needs an order for zero. -/
structure Pole77 (s : Site) : Prop where
 plane:s.m+4*s.H<=2*(s.j+2*s.g)
 det:2*((s.m+1)/2)-2*s.i+4*s.H<=2*s.K
 diff:s.m > 0->(s.a+(s.e-s.i)>=s.m\/(s.a+(s.e-s.i)-s.m)%2=0)/\
  (s.h+s.i>=s.m\/(s.h+s.i-s.m)%2=0)
 middle:s.m > 0->min (3*(s.e-s.i))
  (min (s.a+4*(s.e-s.i-s.m)) (s.a+3*s.e+s.f-4*(s.G-s.R)))<=s.h+s.e+2*(s.e-s.i-s.m)
theorem pole77 {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
 (x:F) (s:Site) (A B V C₀ F₀ : FractionRing F[X])
 (plane:s.m+4*s.H<=2*(s.j+2*s.g))
 (det:2*((s.m+1)/2)-2*s.i+4*s.H<=2*s.K)
 (va:Jet60.At x A s.a) (vb:Jet60.At x B (s.h+s.e))
 (vv:s.m > 0->Jet60.At x V (s.e-s.i-s.m))
 (da:Jet60.Ge x (rationalDerivative (A*V)) 0)
 (db:Jet60.Ge x (rationalDerivative (B*V)) (2*(s.e-s.i)))
 (vc:Jet60.Ge x C₀ (3*(s.e-s.i))) (vf:Jet60.Ge x F₀ (s.a+3*s.e+s.f-4*(s.G-s.R)))
 (eq:F₀=A*V^4+B*V^2+C₀):Pole77 s:=
 ⟨plane,det,fun h => Jet60.derivative77 va vb (vv h) da db,
  fun h => Jet60.reverseQuartic77 va vb (vv h) vc vf eq⟩
structure Vanishing77 (g b u n D : ℤ) : Prop where
 residue:g=8/\b=0/\u%4=0->2<=D
 contact:g=8/\b=0/\u=0/\n>=4->6<=D
structure Nonzero77 (g b u n D y : ℤ) : Prop where
 pass:HPass g u n y
 correction:g=0/\u%4=3->-1<=y
 third:Third77 g b u D y
theorem auxiliary77 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
 (x:F) (J e:F[X]) (jn:J ≠ 0) (en:e ≠ 0) (je:IsCoprime J e)
 (f:FractionRing F[X]) (fn:f ≠ 0) (df:rationalDerivative f ≠ 0)
 (g b:ℤ) (gm:g=8*(J.rootMultiplicity x:ℤ))
 (bm:b=8*(e.rootMultiplicity x:ℤ)) :
 let m:=hasseR J e (ratModel f).num (ratModel f).denom
 let D:=ord x (rationalDerivative f/f)
 (m=0->Vanishing77 g b (ord x f) (ord x (f+1)) D)/\
 (m ≠ 0->Nonzero77 g b (ord x f) (ord x (f+1)) D (ord x m-|ord x f|)):=by
 intro m D
 have hp:=hpass x J e jn en f fn df g b gm bm
 obtain ⟨pn,qn,pq,ofr,lr,_⟩:=utr f fn
 obtain ⟨wn,wo⟩:=lr df
 constructor
 ·intro mz
  constructor
  ·rintro ⟨hg,hb,r⟩
   unfold D
   rw [wo,ofr]
   rw [ofr] at r
   exact uCEE x jn en pn qn pq wn mz (by omega) (by omega) (Int.dvd_iff_emod_eq_zero.mpr r)
  ·rintro ⟨hg,hb,z,n⟩
   have w:=(hp.2 mz z (by omega) hb hg).2 n
   unfold D
   omega
 ·intro nz
  refine ⟨hp.1 nz,?_,third77 x J e jn en je f fn df g b gm bm nz⟩
  rintro ⟨z,h⟩
  rw [ofr] at h ⊢
  exact uCNX x jn pn qn pq nz (by omega) h
structure Tax77 (J : ℕ) (s : Site) : Prop where
 exp:6<=J
 height:s.ht=2^J
 num:0<=s.G
 den:0<=s.bb
 data:Height77 s.ht s.ht4 s.G s.bb (s.f+s.u+s.y0) s.zc
private theorem chargeBounds77 {s:Site} (hp:0 < s.ht) (gn:0<=s.G)
 (gd:s.ht ∣ s.G) (c:s.zc=s.G-s.G%(2*s.ht)) :
 (s.G<=s.ht\/s.G>=3*s.ht\/s.G<=s.zc)/\
 0<=s.zc/\s.G-s.ht<=s.zc:=by
 have h:0 < 2*s.ht:=by omega
 have lo:=Int.emod_nonneg s.G h.ne'
 have hi:=Int.emod_lt_of_pos s.G h
 have dm:s.ht ∣ s.G%(2*s.ht):=by
  rw [Int.emod_def]
  exact dvd_sub gd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
 have gap:=interval77 (by omega) dm 1
 have gap0:=interval77 (by omega) gd 0
 have gap1:=interval77 (by omega) gd 1
 have gap2:=interval77 (by omega) gd 2
 have sm:s.G=0->s.zc=0:=by intro e;rw [c,e];simp
 have eq:s.G=2*s.ht->s.zc=s.G:=by intro e;rw [c,e];simp
 omega
theorem Tax77.rounding {J:ℕ} {s:Site} (t:Tax77 J s) :
 (s.G<=s.ht\/s.G>=3*s.ht\/s.G<=s.zc)/\
 0<=s.zc/\s.G-s.ht<=s.zc:=
 chargeBounds77 (by have:=t.data.lower;omega) t.num t.data.num t.data.charge
/-- The rise is a consequence of differentiating M and the divisibility of
its derivative order. This works at level five and at every higher level. -/
structure Rise77 (J : ℕ) (s : Site) : Prop where
 level:5<=J
 height:s.ht=2^J
 num:0<=s.G
 gd:s.ht ∣ s.G
 bd:s.ht ∣ s.bb
 charge:s.zc=s.G-s.G%(2*s.ht)
 rounded : -((s.f+s.u)%2)<=s.y0
 rise:s.G=s.ht->s.ht+2<=s.f+s.u->3*s.ht<=2*(s.y0+s.f+s.u)
theorem riseOfOrders77 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
 (x:F) (M:FractionRing F[X]) (mn:M ≠ 0) (dn:rationalDerivative M ≠ 0)
 (J:ℕ) (s:Site) (level:5<=J) (height:s.ht=2^J) (num:0<=s.G)
 (gd:s.ht ∣ s.G) (bd:s.ht ∣ s.bb) (charge:s.zc=s.G-s.G%(2*s.ht))
 (mo:ord x M=s.f+s.u) (y:s.y0=ord x (rationalDerivative M)-ord x M)
 (power:(2:ℤ)^(J-1) ∣ ord x (rationalDerivative M)):Rise77 J s:=by
 have l:=ugV x mn dn
 rw [mo] at l y
 refine ⟨level,height,num,gd,bd,charge,by omega,?_⟩
 intro _ large
 have e:s.ht=(2:ℤ)^(J-1)*2:=by rw [height,<- pow_succ,Nat.sub_add_cancel (by omega)]
 have d:(2:ℤ)^(J-1) ∣ s.ht:=⟨2,e⟩
 have gt:=Int.le_of_dvd (show 0 < ord x (rationalDerivative M)-s.ht by omega)
  (dvd_sub power d)
 omega
theorem Rise77.size {J:ℕ} {s:Site} (t:Rise77 J s):32<=s.ht/\32 ∣ s.ht:=by
 rw [t.height]
 change (2:ℤ)^5<=2^J/\(2:ℤ)^5 ∣ 2^J
 exact ⟨pow_le_pow_right₀ (by decide) t.level,pow_dvd_pow _ t.level⟩
theorem Rise77.first {J:ℕ} {s:Site} (t:Rise77 J s):s.G=0\/s.ht<=s.G:=by
 have b:=t.num
 have h:=t.size.1
 have:=interval77 (by omega) t.gd 0
 omega
theorem Rise77.rounding {J:ℕ} {s:Site} (t:Rise77 J s) :
 (s.G<=s.ht\/s.G>=3*s.ht\/s.G<=s.zc)/\
 0<=s.zc/\s.G-s.ht<=s.zc:=
 chargeBounds77 (by have:=t.size.1;omega) t.num t.gd t.charge
theorem Tax77.dvd64 {J:ℕ} {s:Site} (t:Tax77 J s):64 ∣ s.ht:=by
 rw [t.height]
 exact pow_dvd_pow (2:ℤ) (show 6<=J from t.exp)
theorem Tax77.first {J:ℕ} {s:Site} (t:Tax77 J s) :
 (s.G=0\/s.G>=s.ht)/\(s.bb=0\/s.bb>=s.ht):=by
 have l:=t.data.lower
 have g:=t.num
 have b:=t.den
 obtain ⟨p,q,_⟩:=t.data.intervals 0
 omega
theorem Tax77.quarter {J:ℕ} {s:Site} (t:Tax77 J s) :
 s.ht4=16\/s.ht4=32\/s.ht4>=64:=by
 have l:=t.data.scale
 have h:=t.height
 have c:=heightCases77 t.exp
 omega
theorem Tax77.big {J:ℕ} {s:Site} (t:Tax77 J s) (h:512<=(2:ℤ)^J) :
 512 ∣ s.G/\512 ∣ s.bb/\256 ∣ s.f+s.u+s.y0:=by
 apply t.data.high
 rw [t.height]
 rcases heightCases77 t.exp with e|e|e|e
 ·omega
 ·omega
 ·omega
 ·exact e.2
theorem Nonzero77.residues {s:Site} (t:Nonzero77 s.G s.bb s.u s.n s.D s.ht) :
 (s.ht>=(min ((((s.G+s.bb)/8)-(((s.G+s.bb)/8)%2))+(if (((if (s.u>=0) then s.u else (-s.u):ℤ)%4)>=2) then (-2) else (if (((if (s.u>=0) then s.u else (-s.u):ℤ)%4)=1) then (-1) else 0:ℤ):ℤ)) (min (((((s.G+s.bb)/8)-(((s.G+s.bb)/8)%2))+s.D)-(((s.G/8)+(max s.u 0))%2)) ((if ((((s.G+s.bb)/8)-(if ((((s.G+s.bb)/8)%4)>=2) then 2 else (if ((((s.G+s.bb)/8)%4)=1) then 1 else 1:ℤ):ℤ))<=0) then 0 else (((s.G+s.bb)/8)-(if ((((s.G+s.bb)/8)%4)>=2) then 2 else (if ((((s.G+s.bb)/8)%4)=1) then 1 else 1:ℤ):ℤ)):ℤ)+s.D)))):=by
 have b:=t.third.2
 have ua:(if s.u>=0 then s.u else -s.u)=|s.u|:=by
  split
  ·next h => exact (abs_of_nonneg h).symm
  ·next h => exact (abs_of_neg (by omega)).symm
 have loss (w:ℤ) :
  (if w%4>=2 then (-2) else (if w%4=1 then (-1) else 0:ℤ))=-(min 2 (w%4)):=by
  split_ifs <;> omega
 have aux (a:ℤ):(if a<=0 then 0 else a)=max 0 a:=by
  split <;> omega
 rw [ua,loss]
 simp only [ite_self,aux]
 simpa only [sub_eq_add_neg] using b
structure RiseFrame (s : Site) : Prop where
 h0:(s.i>=0)
 h1:(s.b>=0)
 h2:(s.H>=0)
 h3:(s.E>=0)
 h4:(((s.i+s.H)+s.E)<=s.e)
 h5:(s.e<=1)
 h6:(s.a>=0)
 h7:(s.h>=(-s.i))
 h8:(s.g>=0)
 h10:(s.aa>=0)
 h11:(s.bb>=0)
 h12:(s.yVal>=0)
 h13:(s.yVal<=1)
 h14:(s.f>=0)
 h15:(s.f<=1)
 h16:((s.a+s.h)=(2*s.j+s.yVal))
 h17:(s.j=(2*s.d+s.f))
 h18:(s.m>=0)
 h19:(s.m<=(2*(s.j+2*s.g)))
 h20:(((2*((s.m+1)/2))-(2*s.i))<=2*s.K)
 h21:(s.L<=((if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)+2*s.i))
 h22:((((s.j+2*s.g)-s.m) < ((s.m+1)/2))->(((((s.j+2*s.g)-s.m)-s.i)-s.a)=2*s.R))
 h23:(((min ((s.m+1)/2) ((s.j+2*s.g)-s.m))-s.i)<=(s.a+2*s.R))
 h24:((s.G=0)\/(s.bb=0))
 h25:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))
 h26:((s.H=1)->((s.a=1)/\(s.h>=2)))
 h27:(((s.e=1)/\(s.i=0)/\(s.H=0)/\(s.E=0))->(s.a=0))
 h28:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))
 h29:(s.C>=0)
 h30:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))
 h31:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))
 h32:((((s.g-s.i)-s.R)-(((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2))<=(s.d+2*s.C))
 h33:(s.j>=(-s.i))
 h34:((s.d+2*s.C)>=0)
 h35:(s.L=((2*(s.G-s.R))-(s.j+2*s.C)))
 h36:(((s.K=(s.a+2*s.R))/\(s.K<=(((s.j+s.g)+s.C)-(s.G-s.R))))\/(((s.a+2*s.R)=(((s.j+s.g)+s.C)-(s.G-s.R)))/\((s.a+2*s.R)<=s.K))\/((s.K=(((s.j+s.g)+s.C)-(s.G-s.R)))/\(s.K<=(s.a+2*s.R))))
 h37:((-(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))<=(s.f-(4*(s.G-s.R))))
 h38:((s.m > 0)->((min (3*(s.e-s.i)) (min (((s.h+s.e)+(2*(s.e-s.i)))-(2*s.m)) (((s.a+3*s.e)+s.f)-(4*(s.G-s.R)))))<=((s.a+(4*(s.e-s.i)))-(4*s.m))))
 h39:((s.H=1)->((s.m+4)<=(2*(s.j+2*s.g))))
 h40:(((4*s.H-(3*s.i))+s.b)<=(2*s.K-(s.G-s.R)))
 h41:((s.j+2*s.C)>=0)
 h44:(1*s.u=(((s.bb+s.K)-(s.j+2*s.C))+(s.G-s.R)))
 h45:(s.D>=(-(s.u%2)))
 h46:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=1*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=1*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(1*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=1*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=2*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))
 h47:((((s.a+2*s.G)-(2*(s.G-s.R)))<=s.K)\/(((s.j+2*s.C)-(2*(s.G-s.R)))<=2*s.K))
 h48:(¬ ((s.G=0)/\((s.j+2*s.C)=1)/\((s.G-s.R)=1)))
 h49:(if ((s.u%2)=1) then (s.D=(-1)) else ((s.D%2)=0))
 h50:(((s.n > 0)/\(s.u=0))->(s.D>=(s.n-(s.n%2))))
 h51:(((s.f+s.u)%4)<=1)
 h52:((s.G=0)->(((s.G-s.R)<=0)\/(s.i>=1)\/(s.a>=2)))
 h61:((s.g=0)\/(s.aa=0))
 h62:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))
 h63:(((s.u=s.n)/\(s.u<=0))\/((s.n=0)/\(s.n<=s.u))\/((s.u=0)/\(s.u<=s.n)))
 h64:((s.e=1)->((((11*s.i+s.a)+s.f)+(4*(2*s.K-(s.G-s.R))))>=(s.b+18*s.H)))
 h65:(((s.G=0)/\(s.f=1))->((s.i+s.H)=0))
theorem RiseFrame.q04 {s:Site} {J:ℕ} (r:RiseFrame s) (t:Rise77 J s):Q04.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h24,
  r.h25,
  r.h26,
  r.h27,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.size.2 t.gd),
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.size.2 t.bd),
  r.h44,
  r.h45,
  r.h46,
  r.h47,
  r.h48,
  r.h49,
  r.h50,
  r.h51,
  r.h52,
  t.size.1,
  t.first,
  by have:=interval77 (show 0<=s.ht by have:=t.size.1;omega) t.gd 3;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.rounded,
  fun h => t.rise h.1 h.2⟩
theorem RiseFrame.q41 {s:Site} {J:ℕ} (r:RiseFrame s) (t:Rise77 J s):Q41.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  t.num,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.size.2 t.bd),
  r.h44,
  r.h63,
  r.h45,
  r.h46,
  r.h47,
  r.h48,
  r.h49,
  r.h50,
  t.size.1,
  Int.dvd_iff_emod_eq_zero.mp t.size.2,
  t.first,
  by have:=interval77 (show 0<=s.ht by have:=t.size.1;omega) t.gd 1;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.rounded,
  fun h => t.rise h.1 h.2⟩
theorem RiseFrame.q42 {s:Site} {J:ℕ} (r:RiseFrame s) (t:Rise77 J s):Q42.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h24,
  r.h25,
  r.h28,
  r.h29,
  r.h30,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h40,
  r.h41,
  r.h44,
  r.h45,
  r.h46,
  r.h49,
  r.h50,
  r.h64,
  r.h65,
  t.size.1,
  t.first⟩
theorem RiseFrame.q43 {s:Site} {J:ℕ} (r:RiseFrame s) (t:Rise77 J s):Q43.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.size.2 t.gd),
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.size.2 t.bd),
  r.h44,
  r.h45,
  r.h46,
  r.h49,
  r.h50,
  r.h51,
  r.h64,
  r.h65,
  t.size.1,
  Int.dvd_iff_emod_eq_zero.mp t.size.2,
  t.first,
  by have:=interval77 (show 0<=s.ht by have:=t.size.1;omega) t.gd 1;omega,
  by have:=interval77 (show 0<=s.ht by have:=t.size.1;omega) t.gd 3;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.rounded,
  fun h => t.rise h.1 h.2⟩
structure AQKFrame (s : Site) : Prop where
 h0:(s.i>=0)
 h1:(s.b>=0)
 h2:(s.H>=0)
 h3:(s.E>=0)
 h4:(((s.i+s.H)+s.E)<=s.e)
 h5:(s.e<=1)
 h6:(s.a>=0)
 h7:(s.h>=(-s.i))
 h8:(s.g>=0)
 h10:(s.aa>=0)
 h12:(s.yVal>=0)
 h13:(s.yVal<=1)
 h14:(s.f>=0)
 h15:(s.f<=1)
 h16:((s.a+s.h)=(2*s.j+s.yVal))
 h17:(s.j=(2*s.d+s.f))
 h18:(s.m>=0)
 h19:(s.m<=(2*(s.j+2*s.g)))
 h20:(((2*((s.m+1)/2))-(2*s.i))<=2*s.K)
 h21:(s.L<=((if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)+2*s.i))
 h22:((((s.j+2*s.g)-s.m) < ((s.m+1)/2))->(((((s.j+2*s.g)-s.m)-s.i)-s.a)=2*s.R))
 h23:(((min ((s.m+1)/2) ((s.j+2*s.g)-s.m))-s.i)<=(s.a+2*s.R))
 h24:((s.G=0)\/(s.bb=0))
 h25:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))
 h26:((s.H=1)->((s.a=1)/\(s.h>=2)))
 h27:(((s.e=1)/\(s.i=0)/\(s.H=0)/\(s.E=0))->(s.a=0))
 h28:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))
 h29:(s.C>=0)
 h30:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))
 h31:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))
 h32:((((s.g-s.i)-s.R)-(((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2))<=(s.d+2*s.C))
 h33:(s.j>=(-s.i))
 h34:((s.d+2*s.C)>=0)
 h35:(s.L=((2*(s.G-s.R))-(s.j+2*s.C)))
 h36:(((s.K=(s.a+2*s.R))/\(s.K<=(((s.j+s.g)+s.C)-(s.G-s.R))))\/(((s.a+2*s.R)=(((s.j+s.g)+s.C)-(s.G-s.R)))/\((s.a+2*s.R)<=s.K))\/((s.K=(((s.j+s.g)+s.C)-(s.G-s.R)))/\(s.K<=(s.a+2*s.R))))
 h37:((-(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))<=(s.f-(4*(s.G-s.R))))
 h38:((s.m > 0)->((min (3*(s.e-s.i)) (min (((s.h+s.e)+(2*(s.e-s.i)))-(2*s.m)) (((s.a+3*s.e)+s.f)-(4*(s.G-s.R)))))<=((s.a+(4*(s.e-s.i)))-(4*s.m))))
 h39:((s.H=1)->((s.m+4)<=(2*(s.j+2*s.g))))
 h40:(((4*s.H-(3*s.i))+s.b)<=(2*s.K-(s.G-s.R)))
 h41:((s.j+2*s.C)>=0)
 h44:(1*s.u=(((s.bb+s.K)-(s.j+2*s.C))+(s.G-s.R)))
 h45:(s.D>=(-(s.u%2)))
 h46:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=1*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=1*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(1*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=1*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=2*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))
 h49:(if ((s.u%2)=1) then (s.D=(-1)) else ((s.D%2)=0))
 h50:(((s.n > 0)/\(s.u=0))->(s.D>=(s.n-(s.n%2))))
 h51:(((s.f+s.u)%4)<=1)
 h52:((s.G=0)->(((s.G-s.R)<=0)\/(s.i>=1)\/(s.a>=2)))
 h61:((s.g=0)\/(s.aa=0))
 h62:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))
 h63:(((s.u=s.n)/\(s.u<=0))\/((s.n=0)/\(s.n<=s.u))\/((s.u=0)/\(s.u<=s.n)))
 h64:((s.e=1)->((((11*s.i+s.a)+s.f)+(4*(2*s.K-(s.G-s.R))))>=(s.b+18*s.H)))
 h65:(((s.G=0)/\(s.f=1))->((s.i+s.H)=0))
 h71:((s.G=0)->(((((s.f+s.u)-s.bb)>=0)->((-((s.f+s.u)-s.bb))<=s.y0))/\((((s.f+s.u)-s.bb) < 0)->((((s.f+s.u)-s.bb)-2)<=s.y0))))
 h72:(s.y0>=((-s.ht4)-((s.f+s.u)%2)))
 h73:(((s.u=0)/\(s.n > 0))->(s.y0>=((s.n-s.ht4)-((s.n+s.f)%2))))
 h78:(s.K>=(-s.i))
 h89:(s.b<=s.i)
 h90:((s.E=1)->(s.a>=1))
 h91:(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/(((2*(s.G-s.R))+s.f)<=(((s.j+2*s.C)+2*s.G)+2*s.i))\/(((10*(s.G-s.R))+4*s.f)<=((((8*(s.j+2*s.C))+8*s.G)+10*s.i)+4)))
 h96:(((2*(s.G-s.R))<=((s.j+2*s.C)+2*s.i))\/(((s.G-s.R)+s.f)<=(((s.j+2*s.C)+s.G)+s.i)))
theorem AQKFrame.q05 {s:Site} {J:ℕ} (r:AQKFrame s) (t:Tax77 J s):Q05.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  t.den,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h27,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h39,
  r.h40,
  r.h41,
  r.h44,
  r.h63,
  r.h45,
  r.h46,
  r.h51,
  r.h64,
  r.h52,
  r.h65,
  t.data.lower,
  t.first.1,
  by have:=(t.data.intervals 1).1;omega,
  by have:=(t.data.intervals 2).1;omega,
  by have:=(t.data.intervals 3).1;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.data.scale,
  t.quarter,
  r.h71,
  r.h72,
  r.h73,
  by have:=(t.data.intervals (-1)).2.2.2;omega,
  by have:=(t.data.intervals (0)).2.2.2;omega,
  by have:=(t.data.intervals (1)).2.2.2;omega,
  by have:=(t.data.intervals (2)).2.2.2;omega⟩
theorem AQKFrame.q06 {s:Site} {J:ℕ} (r:AQKFrame s) (t:Tax77 J s):Q06.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  t.den,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h78,
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.dvd64 t.data.num),
  r.h44,
  r.h63,
  r.h45,
  r.h46,
  r.h49,
  r.h50,
  r.h51,
  r.h64,
  r.h65,
  t.data.lower,
  Int.dvd_iff_emod_eq_zero.mp t.dvd64,
  t.first.1,
  by have:=(t.data.intervals 1).1;omega,
  by have:=(t.data.intervals 2).1;omega,
  by have:=(t.data.intervals 3).1;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.data.scale,
  t.quarter,
  r.h71,
  r.h72,
  r.h73,
  by have:=(t.data.intervals (-1)).2.2.2;omega,
  by have:=(t.data.intervals (0)).2.2.2;omega,
  by have:=(t.data.intervals (1)).2.2.2;omega,
  by have:=(t.data.intervals (2)).2.2.2;omega⟩
theorem AQKFrame.q07 {s:Site} {J:ℕ} (r:AQKFrame s) (t:Tax77 J s) (p:Pole77 s) (e:(2:ℤ)^J=64):Q07.Facts s:=by
 have h:=t.height
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  t.den,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h62,
  r.h28,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.dvd64 t.data.num),
  r.h44,
  r.h63,
  r.h45,
  r.h46,
  r.h50,
  r.h51,
  r.h65,
  t.data.lower,
  t.first.1,
  by have:=(t.data.intervals 1).1;omega,
  by have:=(t.data.intervals 2).1;omega,
  by have:=(t.data.intervals 3).1;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.data.scale,
  r.h71,
  r.h72,
  r.h73,
  by have:=(t.data.intervals (-1)).2.2.2;omega,
  by have:=(t.data.intervals (0)).2.2.2;omega,
  by have:=(t.data.intervals (1)).2.2.2;omega,
  by have:=(t.data.intervals (2)).2.2.2;omega,
  p.plane,
  p.det,
  p.diff,
  t.first.2,
  by have:=(t.data.intervals (-1)).2.2.1;omega,
  by have:=(t.data.intervals 2).2.2.1;omega,
  h.trans e,
  by rw [t.data.charge,h,e];norm_num⟩
theorem AQKFrame.q08 {s:Site} {J:ℕ} (r:AQKFrame s) (t:Tax77 J s) (p:Pole77 s) (e:(2:ℤ)^J=128):Q08.Facts s:=by
 have h:=t.height
 exact ⟨r.h0,
  r.h1,
  r.h89,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  t.den,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h90,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.dvd64 t.data.num),
  r.h44,
  r.h45,
  r.h46,
  r.h91,
  r.h49,
  r.h50,
  r.h51,
  r.h64,
  r.h52,
  r.h65,
  t.data.lower,
  t.first.1,
  by have:=(t.data.intervals 1).1;omega,
  by have:=(t.data.intervals 2).1;omega,
  by have:=(t.data.intervals 3).1;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.data.scale,
  r.h72,
  r.h73,
  by have:=(t.data.intervals (-1)).2.2.2;omega,
  by have:=(t.data.intervals (0)).2.2.2;omega,
  by have:=(t.data.intervals (1)).2.2.2;omega,
  by have:=(t.data.intervals (2)).2.2.2;omega,
  p.plane,
  p.det,
  p.diff,
  Int.dvd_iff_emod_eq_zero.mp t.data.radix,
  t.first.2,
  by have:=(t.data.intervals (-1)).2.2.1;omega,
  h.trans e,
  by rw [t.data.charge,h,e];norm_num,
  by have:=t.data.scale;have w:=t.data.tax;rw [show 2*s.ht4=64 by omega] at w;exact Int.dvd_iff_emod_eq_zero.mp w⟩
theorem AQKFrame.q09 {s:Site} {J:ℕ} (r:AQKFrame s) (t:Tax77 J s) (e:(2:ℤ)^J=256):Q09.Facts s:=by
 have h:=t.height
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  t.den,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h28,
  r.h29,
  r.h30,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h78,
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.dvd64 t.data.num),
  r.h44,
  r.h45,
  r.h46,
  r.h49,
  r.h50,
  r.h51,
  r.h64,
  r.h65,
  r.h96,
  t.data.lower,
  t.first.1,
  by have:=(t.data.intervals 1).1;omega,
  by have:=(t.data.intervals 2).1;omega,
  by have:=(t.data.intervals 3).1;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.data.scale,
  r.h71,
  r.h72,
  r.h73,
  by have:=(t.data.intervals (-1)).2.2.2;omega,
  by have:=(t.data.intervals (0)).2.2.2;omega,
  by have:=(t.data.intervals (1)).2.2.2;omega,
  by have:=(t.data.intervals (2)).2.2.2;omega,
  t.first.2,
  by have:=(t.data.intervals 0).2.2.1;omega,
  by have:=(t.data.intervals (-1)).2.2.1;omega,
  h.trans e,
  by have w:=t.data.num;rw [h,e] at w;exact Int.dvd_iff_emod_eq_zero.mp w,
  by rw [t.data.charge,h,e];norm_num⟩
theorem AQKFrame.q10 {s:Site} {J:ℕ} (r:AQKFrame s) (t:Tax77 J s) (p:Pole77 s) (e:(2:ℤ)^J=256):Q10.Facts s:=by
 have h:=t.height
 exact ⟨r.h0,
  r.h1,
  r.h89,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  t.den,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h61,
  r.h24,
  r.h26,
  r.h27,
  r.h62,
  r.h28,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h39,
  r.h40,
  r.h41,
  Int.dvd_iff_emod_eq_zero.mp (dvd_trans t.dvd64 t.data.num),
  r.h44,
  r.h63,
  r.h45,
  r.h46,
  r.h49,
  r.h50,
  r.h51,
  r.h52,
  r.h65,
  t.data.lower,
  t.first.1,
  by have:=(t.data.intervals 1).1;omega,
  by have:=(t.data.intervals 2).1;omega,
  by have:=(t.data.intervals 3).1;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.data.scale,
  r.h71,
  r.h72,
  r.h73,
  by have:=(t.data.intervals (-1)).2.2.2;omega,
  by have:=(t.data.intervals (0)).2.2.2;omega,
  by have:=(t.data.intervals (1)).2.2.2;omega,
  by have:=(t.data.intervals (2)).2.2.2;omega,
  p.plane,
  p.det,
  p.middle,
  Int.dvd_iff_emod_eq_zero.mp t.data.radix,
  t.first.2,
  by have:=(t.data.intervals 1).2.1;omega,
  by have:=(t.data.intervals (-1)).2.2.1;omega,
  by have:=(t.data.intervals 1).2.2.1;omega,
  h.trans e,
  by rw [t.data.charge,h,e];norm_num⟩
theorem AQKFrame.q11 {s:Site} {J:ℕ} (r:AQKFrame s) (t:Tax77 J s) (p:Pole77 s) (e:512<=(2:ℤ)^J):Q11.Facts s:=by
 have h:=t.height
 exact ⟨r.h0,
  r.h1,
  r.h89,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  t.den,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h44,
  r.h63,
  r.h45,
  r.h46,
  r.h49,
  r.h50,
  r.h64,
  r.h52,
  t.data.lower,
  t.first.1,
  by have:=(t.data.intervals 2).1;omega,
  t.rounding.1,
  t.rounding.2.1,
  t.rounding.2.2,
  t.data.scale,
  r.h71,
  r.h72,
  r.h73,
  by have:=(t.data.intervals (-1)).2.2.2;omega,
  by have:=(t.data.intervals (0)).2.2.2;omega,
  by have:=(t.data.intervals (1)).2.2.2;omega,
  p.plane,
  p.det,
  t.first.2,
  by have:=(t.data.intervals (-1)).2.2.1;omega,
  by have:=(t.data.intervals 1).2.2.1;omega,
  by omega,
  Int.dvd_iff_emod_eq_zero.mp (t.big e).1⟩
structure AQKSecond (s : Site) : Prop where
 h0:(s.i>=0)
 h1:(s.b>=0)
 h2:(s.H>=0)
 h3:(s.E>=0)
 h4:(((s.i+s.H)+s.E)<=s.e)
 h5:(s.e<=1)
 h6:(s.a>=0)
 h7:(s.h>=(-s.i))
 h8:(s.g>=0)
 h10:(s.aa>=0)
 h12:(s.yVal>=0)
 h13:(s.yVal<=1)
 h14:(s.f>=0)
 h15:(s.f<=1)
 h16:((s.a+s.h)=(2*s.j+s.yVal))
 h17:(s.j=(2*s.d+s.f))
 h18:(s.m>=0)
 h19:(s.m<=(2*(s.j+2*s.g)))
 h20:(((2*((s.m+1)/2))-(2*s.i))<=2*s.K)
 h21:(s.L<=((if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)+2*s.i))
 h24:((s.G=0)\/(s.bb=0))
 h25:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))
 h26:((s.H=1)->((s.a=1)/\(s.h>=2)))
 h28:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))
 h29:(s.C>=0)
 h30:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))
 h33:(s.j>=(-s.i))
 h34:((s.d+2*s.C)>=0)
 h35:(s.L=((2*(s.G-s.R))-(s.j+2*s.C)))
 h36:(((s.K=(s.a+2*s.R))/\(s.K<=(((s.j+s.g)+s.C)-(s.G-s.R))))\/(((s.a+2*s.R)=(((s.j+s.g)+s.C)-(s.G-s.R)))/\((s.a+2*s.R)<=s.K))\/((s.K=(((s.j+s.g)+s.C)-(s.G-s.R)))/\(s.K<=(s.a+2*s.R))))
 h40:(((4*s.H-(3*s.i))+s.b)<=(2*s.K-(s.G-s.R)))
 h41:((s.j+2*s.C)>=0)
 h44:(1*s.u=(((s.bb+s.K)-(s.j+2*s.C))+(s.G-s.R)))
 h45:(s.D>=(-(s.u%2)))
 h46:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=1*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=1*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(1*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=1*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=2*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))
 h47:((((s.a+2*s.G)-(2*(s.G-s.R)))<=s.K)\/(((s.j+2*s.C)-(2*(s.G-s.R)))<=2*s.K))
 h48:(¬ ((s.G=0)/\((s.j+2*s.C)=1)/\((s.G-s.R)=1)))
 h49:(if ((s.u%2)=1) then (s.D=(-1)) else ((s.D%2)=0))
 h50:(((s.n > 0)/\(s.u=0))->(s.D>=(s.n-(s.n%2))))
 h52:((s.G=0)->(((s.G-s.R)<=0)\/(s.i>=1)\/(s.a>=2)))
 h61:((s.g=0)\/(s.aa=0))
 h63:(((s.u=s.n)/\(s.u<=0))\/((s.n=0)/\(s.n<=s.u))\/((s.u=0)/\(s.u<=s.n)))
 h64:((s.e=1)->((((11*s.i+s.a)+s.f)+(4*(2*s.K-(s.G-s.R))))>=(s.b+18*s.H)))
 h65:(((s.G=0)/\(s.f=1))->((s.i+s.H)=0))
 h71:((s.G=0)->(((((s.f+s.u)-s.bb)>=0)->((-((s.f+s.u)-s.bb))<=s.y0))/\((((s.f+s.u)-s.bb) < 0)->((((s.f+s.u)-s.bb)-2)<=s.y0))))
 h72:(s.y0>=((-s.ht4)-((s.f+s.u)%2)))
 h73:(((s.u=0)/\(s.n > 0))->(s.y0>=((s.n-s.ht4)-((s.n+s.f)%2))))
theorem AQKSecond.q44 {s:Site} {J:ℕ} (r:AQKSecond s) (t:Tax77 J s):Q44.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  t.num,
  r.h10,
  t.den,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h28,
  r.h29,
  r.h30,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h40,
  r.h41,
  r.h44,
  r.h63,
  r.h45,
  r.h46,
  r.h47,
  r.h48,
  r.h49,
  r.h50,
  r.h64,
  r.h52,
  r.h65,
  t.data.lower,
  t.first.1,
  t.data.scale,
  r.h71,
  r.h72,
  r.h73,
  by have:=(t.data.intervals (-1)).2.2.2;omega,
  by have:=(t.data.intervals (0)).2.2.2;omega⟩
structure MiddleFrame (s : Site) : Prop where
 h0:(s.i>=0)
 h1:(s.b>=0)
 h2:(s.H>=0)
 h3:(s.E>=0)
 h4:(((s.i+s.H)+s.E)<=s.e)
 h5:(s.e<=1)
 h6:(s.a>=0)
 h7:(s.h>=(-s.i))
 h8:(s.g>=0)
 h9:(s.G>=0)
 h10:(s.aa>=0)
 h11:(s.bb>=0)
 h12:(s.yVal>=0)
 h13:(s.yVal<=1)
 h14:(s.f>=0)
 h15:(s.f<=1)
 h16:((s.a+s.h)=(2*s.j+s.yVal))
 h17:(s.j=(2*s.d+s.f))
 h18:(s.m>=0)
 h19:(s.m<=(2*(s.j+2*s.g)))
 h20:(((2*((s.m+1)/2))-(2*s.i))<=2*s.K)
 h21:(s.L<=((if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)+2*s.i))
 h22:((((s.j+2*s.g)-s.m) < ((s.m+1)/2))->(((((s.j+2*s.g)-s.m)-s.i)-s.a)=2*s.R))
 h23:(((min ((s.m+1)/2) ((s.j+2*s.g)-s.m))-s.i)<=(s.a+2*s.R))
 h24:((s.G=0)\/(s.bb=0))
 h25:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))
 h26:((s.H=1)->((s.a=1)/\(s.h>=2)))
 h28:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))
 h29:(s.C>=0)
 h30:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))
 h31:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))
 h33:(s.j>=(-s.i))
 h34:((s.d+2*s.C)>=0)
 h35:(s.L=((2*(s.G-s.R))-(s.j+2*s.C)))
 h36:(((s.K=(s.a+2*s.R))/\(s.K<=(((s.j+s.g)+s.C)-(s.G-s.R))))\/(((s.a+2*s.R)=(((s.j+s.g)+s.C)-(s.G-s.R)))/\((s.a+2*s.R)<=s.K))\/((s.K=(((s.j+s.g)+s.C)-(s.G-s.R)))/\(s.K<=(s.a+2*s.R))))
 h37:((-(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))<=(s.f-(4*(s.G-s.R))))
 h38:((s.m > 0)->((min (3*(s.e-s.i)) (min (((s.h+s.e)+(2*(s.e-s.i)))-(2*s.m)) (((s.a+3*s.e)+s.f)-(4*(s.G-s.R)))))<=((s.a+(4*(s.e-s.i)))-(4*s.m))))
 h39:((s.H=1)->((s.m+4)<=(2*(s.j+2*s.g))))
 h40:(((4*s.H-(3*s.i))+s.b)<=(2*s.K-(s.G-s.R)))
 h44:(1*s.u=(((s.bb+s.K)-(s.j+2*s.C))+(s.G-s.R)))
 h45:(s.D>=(-(s.u%2)))
 h46:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=1*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=1*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(1*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=1*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=2*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))
 h49:(if ((s.u%2)=1) then (s.D=(-1)) else ((s.D%2)=0))
 h50:(((s.n > 0)/\(s.u=0))->(s.D>=(s.n-(s.n%2))))
 h52:((s.G=0)->(((s.G-s.R)<=0)\/(s.i>=1)\/(s.a>=2)))
 h61:((s.g=0)\/(s.aa=0))
 h62:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))
 h63:(((s.u=s.n)/\(s.u<=0))\/((s.n=0)/\(s.n<=s.u))\/((s.u=0)/\(s.u<=s.n)))
 h64:((s.e=1)->((((11*s.i+s.a)+s.f)+(4*(2*s.K-(s.G-s.R))))>=(s.b+18*s.H)))
 h65:(((s.G=0)/\(s.f=1))->((s.i+s.H)=0))
 h96:(((2*(s.G-s.R))<=((s.j+2*s.C)+2*s.i))\/(((s.G-s.R)+s.f)<=(((s.j+2*s.C)+s.G)+s.i)))
 h106:((s.G%16)=0)
 h107:(((s.h-(s.G-s.R))%2)=0)
 h108:((s.chi%2)=0)
 h109:(s.chi>=((-s.C)-1))
 h110:(((s.C > 0)/\(s.C < s.G)/\((s.C%2)=1))->(s.chi=((-s.C)-1)))
 h111:((((s.D+s.u)=(s.chi+s.G))/\((s.D+s.u)<=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal)))\/(((s.chi+s.G)=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal))/\((s.chi+s.G)<=(s.D+s.u)))\/(((s.D+s.u)=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal))/\((s.D+s.u)<=(s.chi+s.G))))
 h112:((-((s.f+s.u)%4))<=s.tw)
 h113:((s.u=0)->((4*((s.f+s.n)/4))<=(s.f+s.tw)))
 h114:((((((((((300*s.i-(375*s.H))+160*s.K)+(123*(s.j+2*s.C)))-(58*s.f))-(13*(s.G-s.R)))-(154*s.G))+51*s.D)-(7*s.h))+109*s.tw)>=0)
theorem MiddleFrame.q12 {s:Site} (r:MiddleFrame s) (p:Pole77 s):Q12.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h106,
  r.h44,
  r.h63,
  r.h45,
  r.h46,
  r.h49,
  r.h50,
  r.h107,
  r.h108,
  r.h109,
  r.h110,
  r.h111,
  r.h112,
  r.h113,
  r.h114,
  r.h64,
  r.h52,
  r.h65,
  r.h96,
  p.diff⟩
structure FlatFrame (s : Site) : Prop where
 h0:(s.i>=0)
 h1:(s.b>=0)
 h2:(s.H>=0)
 h3:(s.E>=0)
 h4:(((s.i+s.H)+s.E)<=s.e)
 h5:(s.e<=1)
 h6:(s.a>=0)
 h7:(s.h>=(-s.i))
 h8:(s.g>=0)
 h9:(s.G>=0)
 h10:(s.aa>=0)
 h11:(s.bb>=0)
 h12:(s.yVal>=0)
 h13:(s.yVal<=1)
 h14:(s.f>=0)
 h15:(s.f<=1)
 h16:((s.a+s.h)=(2*s.j+s.yVal))
 h17:(s.j=(2*s.d+s.f))
 h18:(s.m>=0)
 h19:(s.m<=(2*(s.j+2*s.g)))
 h20:(((2*((s.m+1)/2))-(2*s.i))<=2*s.K)
 h21:(s.L<=((if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)+2*s.i))
 h22:((((s.j+2*s.g)-s.m) < ((s.m+1)/2))->(((((s.j+2*s.g)-s.m)-s.i)-s.a)=2*s.R))
 h23:(((min ((s.m+1)/2) ((s.j+2*s.g)-s.m))-s.i)<=(s.a+2*s.R))
 h24:((s.G=0)\/(s.bb=0))
 h25:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))
 h26:((s.H=1)->((s.a=1)/\(s.h>=2)))
 h27:(((s.e=1)/\(s.i=0)/\(s.H=0)/\(s.E=0))->(s.a=0))
 h28:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))
 h29:(s.C>=0)
 h30:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))
 h31:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))
 h32:((((s.g-s.i)-s.R)-(((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2))<=(s.d+2*s.C))
 h33:(s.j>=(-s.i))
 h34:((s.d+2*s.C)>=0)
 h35:(s.L=((2*(s.G-s.R))-(s.j+2*s.C)))
 h36:(((s.K=(s.a+2*s.R))/\(s.K<=(((s.j+s.g)+s.C)-(s.G-s.R))))\/(((s.a+2*s.R)=(((s.j+s.g)+s.C)-(s.G-s.R)))/\((s.a+2*s.R)<=s.K))\/((s.K=(((s.j+s.g)+s.C)-(s.G-s.R)))/\(s.K<=(s.a+2*s.R))))
 h37:((-(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))<=(s.f-(4*(s.G-s.R))))
 h38:((s.m > 0)->((min (3*(s.e-s.i)) (min (((s.h+s.e)+(2*(s.e-s.i)))-(2*s.m)) (((s.a+3*s.e)+s.f)-(4*(s.G-s.R)))))<=((s.a+(4*(s.e-s.i)))-(4*s.m))))
 h39:((s.H=1)->((s.m+4)<=(2*(s.j+2*s.g))))
 h40:(((4*s.H-(3*s.i))+s.b)<=(2*s.K-(s.G-s.R)))
 h41:((s.j+2*s.C)>=0)
 h45:(s.D>=(-(s.u%2)))
 h47:((((s.a+2*s.G)-(2*(s.G-s.R)))<=s.K)\/(((s.j+2*s.C)-(2*(s.G-s.R)))<=2*s.K))
 h48:(¬ ((s.G=0)/\((s.j+2*s.C)=1)/\((s.G-s.R)=1)))
 h49:(if ((s.u%2)=1) then (s.D=(-1)) else ((s.D%2)=0))
 h50:(((s.n > 0)/\(s.u=0))->(s.D>=(s.n-(s.n%2))))
 h52:((s.G=0)->(((s.G-s.R)<=0)\/(s.i>=1)\/(s.a>=2)))
 h61:((s.g=0)\/(s.aa=0))
 h62:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))
 h63:(((s.u=s.n)/\(s.u<=0))\/((s.n=0)/\(s.n<=s.u))\/((s.u=0)/\(s.u<=s.n)))
 h64:((s.e=1)->((((11*s.i+s.a)+s.f)+(4*(2*s.K-(s.G-s.R))))>=(s.b+18*s.H)))
 h65:(((s.G=0)/\(s.f=1))->((s.i+s.H)=0))
 h89:(s.b<=s.i)
 h90:((s.E=1)->(s.a>=1))
 h115:((s.G%8)=0)
 h116:((s.bb%8)=0)
 h117:(2*s.u=(((s.bb+s.K)-(s.j+2*s.C))+(s.G-s.R)))
 h118:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=2*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=2*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(2*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=2*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=4*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))
 h121:(((s.G > 0)/\(s.f=1)/\(s.a > 0)/\(s.i=0)/\(s.H=0))->(s.E=1))
theorem FlatFrame.q13 {s:Site} (r:FlatFrame s) (a:Vanishing77 s.G s.bb s.u s.n s.D) (p:Pole77 s):Q13.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h90,
  r.h27,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h115,
  r.h116,
  r.h117,
  r.h63,
  r.h45,
  r.h118,
  r.h47,
  r.h49,
  r.h50,
  a.residue,
  a.contact,
  r.h64,
  r.h52,
  r.h65,
  r.h121,
  p.diff⟩
theorem FlatFrame.q14 {s:Site} (r:FlatFrame s) (a:Vanishing77 s.G s.bb s.u s.n s.D) (p:Pole77 s):Q14.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h89,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h90,
  r.h27,
  r.h62,
  r.h28,
  r.h30,
  r.h31,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h40,
  r.h41,
  r.h115,
  r.h117,
  r.h118,
  r.h52,
  p.diff⟩
theorem FlatFrame.q15 {s:Site} (r:FlatFrame s) (a:Vanishing77 s.G s.bb s.u s.n s.D) (p:Pole77 s):Q15.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h89,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h90,
  r.h27,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h115,
  r.h117,
  r.h63,
  r.h45,
  r.h118,
  r.h48,
  r.h50,
  a.residue,
  a.contact,
  r.h52,
  r.h121,
  p.diff,
  p.middle⟩
structure ThirdFrame (s : Site) : Prop where
 h0:(s.i>=0)
 h1:(s.b>=0)
 h2:(s.H>=0)
 h3:(s.E>=0)
 h4:(((s.i+s.H)+s.E)<=s.e)
 h5:(s.e<=1)
 h6:(s.a>=0)
 h7:(s.h>=(-s.i))
 h8:(s.g>=0)
 h9:(s.G>=0)
 h10:(s.aa>=0)
 h11:(s.bb>=0)
 h12:(s.yVal>=0)
 h13:(s.yVal<=1)
 h14:(s.f>=0)
 h15:(s.f<=1)
 h16:((s.a+s.h)=(2*s.j+s.yVal))
 h17:(s.j=(2*s.d+s.f))
 h18:(s.m>=0)
 h19:(s.m<=(2*(s.j+2*s.g)))
 h20:(((2*((s.m+1)/2))-(2*s.i))<=2*s.K)
 h21:(s.L<=((if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)+2*s.i))
 h22:((((s.j+2*s.g)-s.m) < ((s.m+1)/2))->(((((s.j+2*s.g)-s.m)-s.i)-s.a)=2*s.R))
 h23:(((min ((s.m+1)/2) ((s.j+2*s.g)-s.m))-s.i)<=(s.a+2*s.R))
 h24:((s.G=0)\/(s.bb=0))
 h25:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))
 h26:((s.H=1)->((s.a=1)/\(s.h>=2)))
 h27:(((s.e=1)/\(s.i=0)/\(s.H=0)/\(s.E=0))->(s.a=0))
 h28:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))
 h29:(s.C>=0)
 h30:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))
 h31:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))
 h32:((((s.g-s.i)-s.R)-(((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2))<=(s.d+2*s.C))
 h33:(s.j>=(-s.i))
 h34:((s.d+2*s.C)>=0)
 h35:(s.L=((2*(s.G-s.R))-(s.j+2*s.C)))
 h36:(((s.K=(s.a+2*s.R))/\(s.K<=(((s.j+s.g)+s.C)-(s.G-s.R))))\/(((s.a+2*s.R)=(((s.j+s.g)+s.C)-(s.G-s.R)))/\((s.a+2*s.R)<=s.K))\/((s.K=(((s.j+s.g)+s.C)-(s.G-s.R)))/\(s.K<=(s.a+2*s.R))))
 h37:((-(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))<=(s.f-(4*(s.G-s.R))))
 h38:((s.m > 0)->((min (3*(s.e-s.i)) (min (((s.h+s.e)+(2*(s.e-s.i)))-(2*s.m)) (((s.a+3*s.e)+s.f)-(4*(s.G-s.R)))))<=((s.a+(4*(s.e-s.i)))-(4*s.m))))
 h39:((s.H=1)->((s.m+4)<=(2*(s.j+2*s.g))))
 h40:(((4*s.H-(3*s.i))+s.b)<=(2*s.K-(s.G-s.R)))
 h41:((s.j+2*s.C)>=0)
 h45:(s.D>=(-(s.u%2)))
 h47:((((s.a+2*s.G)-(2*(s.G-s.R)))<=s.K)\/(((s.j+2*s.C)-(2*(s.G-s.R)))<=2*s.K))
 h48:(¬ ((s.G=0)/\((s.j+2*s.C)=1)/\((s.G-s.R)=1)))
 h49:(if ((s.u%2)=1) then (s.D=(-1)) else ((s.D%2)=0))
 h50:(((s.n > 0)/\(s.u=0))->(s.D>=(s.n-(s.n%2))))
 h52:((s.G=0)->(((s.G-s.R)<=0)\/(s.i>=1)\/(s.a>=2)))
 h61:((s.g=0)\/(s.aa=0))
 h62:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))
 h63:(((s.u=s.n)/\(s.u<=0))\/((s.n=0)/\(s.n<=s.u))\/((s.u=0)/\(s.u<=s.n)))
 h64:((s.e=1)->((((11*s.i+s.a)+s.f)+(4*(2*s.K-(s.G-s.R))))>=(s.b+18*s.H)))
 h65:(((s.G=0)/\(s.f=1))->((s.i+s.H)=0))
 h78:(s.K>=(-s.i))
 h89:(s.b<=s.i)
 h90:((s.E=1)->(s.a>=1))
 h91:(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/(((2*(s.G-s.R))+s.f)<=(((s.j+2*s.C)+2*s.G)+2*s.i))\/(((10*(s.G-s.R))+4*s.f)<=((((8*(s.j+2*s.C))+8*s.G)+10*s.i)+4)))
 h96:(((2*(s.G-s.R))<=((s.j+2*s.C)+2*s.i))\/(((s.G-s.R)+s.f)<=(((s.j+2*s.C)+s.G)+s.i)))
 h115:((s.G%8)=0)
 h116:((s.bb%8)=0)
 h117:(2*s.u=(((s.bb+s.K)-(s.j+2*s.C))+(s.G-s.R)))
 h118:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=2*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=2*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(2*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=2*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=4*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))
theorem ThirdFrame.q16 {s:Site} (r:ThirdFrame s) (a:Nonzero77 s.G s.bb s.u s.n s.D s.ht):Q16.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h90,
  r.h27,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h115,
  r.h116,
  r.h117,
  r.h63,
  r.h118,
  r.h47,
  r.h49,
  r.h52,
  r.h65,
  r.h96,
  a.pass.hl,
  fun h => a.pass.h0 h.1 h.2,
  a.pass.h1,
  fun h => a.pass.hs h.1 h.2.1 h.2.2,
  fun h => a.pass.hn h.1 h.2⟩
theorem ThirdFrame.q17 {s:Site} (r:ThirdFrame s) (a:Nonzero77 s.G s.bb s.u s.n s.D s.ht):Q17.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h115,
  r.h116,
  r.h117,
  r.h63,
  r.h45,
  r.h118,
  r.h47,
  r.h48,
  r.h49,
  r.h50,
  r.h64,
  r.h52,
  r.h65,
  a.pass.hl,
  fun h => a.pass.h0 h.1 h.2,
  a.pass.h1,
  fun h => a.pass.hs h.1 h.2.1 h.2.2,
  fun h => a.pass.hn h.1 h.2,
  a.correction⟩
theorem ThirdFrame.q18 {s:Site} (r:ThirdFrame s) (a:Nonzero77 s.G s.bb s.u s.n s.D s.ht):Q18.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h89,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h90,
  r.h27,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h78,
  r.h115,
  r.h116,
  r.h117,
  r.h63,
  r.h45,
  r.h118,
  r.h47,
  r.h48,
  r.h91,
  r.h49,
  r.h50,
  r.h64,
  r.h52,
  r.h65,
  r.h96,
  a.pass.hl,
  fun h => a.pass.h0 h.1 h.2,
  a.pass.h1,
  fun h => a.pass.hs h.1 h.2.1 h.2.2,
  fun h => a.pass.hn h.1 h.2,
  a.correction⟩
theorem ThirdFrame.q19 {s:Site} (r:ThirdFrame s) (a:Nonzero77 s.G s.bb s.u s.n s.D s.ht):Q19.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h89,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h61,
  r.h24,
  r.h25,
  r.h26,
  r.h90,
  r.h27,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h38,
  r.h39,
  r.h40,
  r.h41,
  r.h78,
  r.h115,
  r.h116,
  r.h117,
  r.h63,
  r.h45,
  r.h118,
  r.h48,
  r.h91,
  r.h49,
  r.h50,
  r.h52,
  r.h65,
  r.h96,
  a.pass.hl,
  fun h => a.pass.h0 h.1 h.2,
  a.pass.h1,
  fun h => a.pass.hs h.1 h.2.1 h.2.2,
  fun h => a.pass.hn h.1 h.2,
  a.correction⟩
theorem ThirdFrame.q20 {s:Site} (r:ThirdFrame s) (a:Nonzero77 s.G s.bb s.u s.n s.D s.ht):Q20.Facts s:=by
 exact ⟨r.h0,
  r.h1,
  r.h89,
  r.h2,
  r.h3,
  r.h4,
  r.h5,
  r.h6,
  r.h7,
  r.h8,
  r.h9,
  r.h10,
  r.h11,
  r.h12,
  r.h13,
  r.h14,
  r.h15,
  r.h16,
  r.h17,
  r.h18,
  r.h19,
  r.h20,
  r.h21,
  r.h22,
  r.h23,
  r.h24,
  r.h25,
  r.h26,
  r.h62,
  r.h28,
  r.h29,
  r.h30,
  r.h31,
  r.h32,
  r.h33,
  r.h34,
  r.h35,
  r.h36,
  r.h37,
  r.h39,
  r.h40,
  r.h41,
  r.h115,
  r.h116,
  r.h117,
  r.h63,
  r.h45,
  r.h118,
  r.h47,
  r.h48,
  r.h49,
  r.h50,
  r.h64,
  r.h52,
  r.h65,
  a.pass.hl,
  fun h => a.pass.h0 h.1 h.2,
  a.pass.h1,
  fun h => a.pass.hs h.1 h.2.1 h.2.2,
  fun h => a.pass.hn h.1 h.2,
  a.correction,
  a.third.1,
  a.residues⟩
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
