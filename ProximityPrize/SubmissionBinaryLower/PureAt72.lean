import ProximityPrize.SubmissionBinaryLower.ShiftM172
import ProximityPrize.SubmissionBinaryLower.Round71
set_option Elab.async false
set_option linter.all false
section ProofsPureAt72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
noncomputable section
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open NQ in
private lemma jRI(D:kA)(x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x /\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (Hv.ulj D 1).symm
 have b:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (Hv.ulj D 2).symm
 rw[coeff_map,coeff_map,a,b]
 exact⟨rfl,rfl⟩
private lemma lb8(v:K[X])(x:K)(n:v≠0)(h:2<=v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact(rootMultiplicity_pos z).mp (by omega)
noncomputable def cLX (D:kA):Finset L:=
 (uo7 D).map
  ⟨fun i=>(algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h=>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def a9A (D:kA)(x:L):ℤ:=
 if x∈cLX D then 1 else 0
lemma hWj(S:Finset L):
  ((∑ x∈S,a9A D x:ℤ):ℚ)<=pU A B r 24:=by
 unfold a9A
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have a:S.filter (·∈cLX D)⊆cLX D:=
  fun _ h=>(Finset.mem_filter.mp h).2
 have b:=Finset.card_le_card a
 have c:(cLX D).card=(uo7 D).card:=by
  rw[cLX,Finset.card_map]
 rw[c] at b
 change _<=((uo7 D).card:ℚ)
 exact_mod_cast b
private lemma lvV{m q d g h f t c:EL}
 (e:m*d^4=c^4*t+g^4)(a:q=f^2*t*h^2)
 (j:q≠0)(k:d≠0):
 m/q=(c^2/(d^2*f*h))^2+g^4/(d^4*q):=by
 have b:=j
 rw[a] at b
 have n:h≠0:=fun z=>b (by rw[z,zero_pow (by decide),mul_zero])
 have l:f≠0:=fun z=>b (by rw[z,zero_pow (by decide),zero_mul,zero_mul])
 field_simp
 linear_combination f^2*h^2*e-c^4*a
private lemma mHk(x:L){F c h:EL}
 (r:F+c^2+h=0\/2<=ord x (F+c^2+h))(j:h≠0)(g:2<=ord x h):
 rationalDerivative F=0\/2<=ord x (rationalDerivative F):=by
 have u:F+c^2=0\/2<=ord x (F+c^2):=by
  by_cases e:F+c^2=0
  ·exact .inl e
  right
  have b:F+c^2+h+h=F+c^2:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have z:=uhn x (b.symm ▸ e:F+c^2+h+h≠0) r (.inr g)
  rwa[b,min_self] at z
 have f:rationalDerivative (F+c^2)=rationalDerivative F:=by
  rw[ufR,uhJ,add_zero]
 rw[<-f]
 by_cases a:rationalDerivative (F+c^2)=0
 ·exact .inl a
 have d:F+c^2≠0:=fun z=>a (by rw[z,umm])
 exact .inr (usS x d a 2 (u.resolve_left d))
private lemma m08(data:A.OR B r)(b:aeF A r)
 (i:BinaryIRSProfile.Index)(O:D.k i=2)(x:L)(j:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (w:ord x (ext (ji (D.gj 2)))=3)
 (hb:1<=ord x (ext (ji (D.gj 1))))
 (z:ord x (ext (ji q))=7)
 (hk:ord x (ext A.adO)=7)
 (W:ord x (ext (ji (A.tA B)))=8)
 (U:ord x (ext (ji B.den))=0)
 (u:ord x (ext R)= -4):
 let a:=ext (ji (D.gj 2))
 let V:=ext (Ec s+ji (C (D.y i)))
 rationalDerivative (a*V)=0\/2<=ord x (rationalDerivative (a*V)):=by
 intro a V
 let M:=ext (ji jF)
 let d:=ext (ji B.den)
 let Q:=ext (ji q)
 let g:=ext (ji (A.tA B))
 let h:=ext (ji A.G)
 let f:=ext B.next
 let t:=ext (ji (Kr (C A.eta) B.num B.den))
 let c:=ext (ji (C A.gamma))
 let m:=ext R
 have o (v:K[X])(vn:v≠0):ext (ji v)≠0:=by
  apply(_root_.map_ne_zero _).mpr
  exact fun e=>vn ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
 have qn:Q≠0:=o _ b.qn
 have p:d≠0:=o _ B.abU
 have T:g≠0:=o _ data.secondG_ne
 have P:a≠0:=o _ D.GV
 have S:c≠0:=o _ (C_ne_zero.mpr A.gamma_ne)
 have rn:m≠0:=by intro he;change ord x m= -4 at u;rw[he,uli] at u;omega
 have n:Q=f^2*t*h^2:=by
  have wf:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  rw[B.factor] at wf
  simpa only[Q,f,t,h,map_mul,map_pow] using congrArg ext wf
 have H:M*d^4=c^4*t+g^4:=by
  have lo:jF*B.den^4=(C A.gamma)^4*Kr (C A.eta) B.num B.den+(A.tA B)^4:=B.amW
  simpa only[M,d,c,t,g,map_mul,map_pow,map_add] using congrArg (fun v:K[X]=>ext (ji v)) lo
 have l:=mmL data b i O x j w hb z hk
 change a*V+M/Q*(c*a*m)^2=0\/2<=ord x (a*V+M/Q*(c*a*m)^2) at l
 rw[lvV H n qn p,add_mul,<-mul_pow,<-add_assoc] at l
 have I:=pow_ne_zero 4 T
 have J:=mul_ne_zero (pow_ne_zero 4 p) qn
 have F:=mul_ne_zero S P
 have N:=mul_ne_zero F rn
 have co:ord x c=0:=uiZ x _
 apply mHk x l (mul_ne_zero (div_ne_zero I J) (pow_ne_zero 2 N))
 rw[sC x (div_ne_zero I J) (pow_ne_zero 2 N),Xq x I J,tI x T,
  sC x (pow_ne_zero 4 p) qn,tI x p,tI x N,sC x F rn,sC x S P,co]
 change ord x a=3 at w
 change ord x d=0 at U
 change ord x Q=7 at z
 change ord x g=8 at W
 change ord x m= -4 at u
 rw[w,U,z,W,u]
 norm_num
open NQ ubi Hv ujA
local notation (priority:=high) "X" => Polynomial.X
private lemma u1D{F:Type*} [Field F](f:BiPoly F)(x y:F)(j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(tU x y f).coeff j:=by
 let b:=compRingHom (C x+X)
 have a:(X+C (C y):BiPoly F).map b=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map b=tU x y f:=by
  rw[taylor_apply,Polynomial.map_comp,a]
  rfl
 have h:=congrArg (fun p:BiPoly F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private lemma u5W(D:kA)(y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y /\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have a (j:ℕ):(taylor (C y) D.f0).coeff j=(tU 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only[map_zero,zero_add,comp_X] using e
 rw[a 2,a 4,D.uwD,Fin.sum_univ_three]
 constructor<;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]<;>
  norm_num[ulj,kA.ahV,kA.Bsh,add_comp,mul_comp,C_comp]<;>ring
private lemma mMu(s:pX D)(x:L)(i:BinaryIRSProfile.Index)
 (a:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (d:rationalDerivative (ext (ji (D.gj 2))*ext (Ec s+ji (C (D.y i))))=0 \/
  2<=ord x (rationalDerivative (ext (ji (D.gj 2))*ext (Ec s+ji (C (D.y i)))))):
 (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0:=by
 let u:=(taylor (C (D.y i)) D.f0).coeff 4
 have f:rationalDerivative (ext (ji (D.gj 2))*ext (Ec s+ji (C (D.y i))))=ext (ji u):=by
  rw[<-map_mul,uh8,mul_add,ufR,us8,
   <-map_mul,ufU,derivative_mul,derivative_C,mul_zero,add_zero,<-map_add]
  unfold u;rw[(u5W D (D.y i)).2]
 rw[f] at d
 have b:(taylor (C (D.y i)) D.f0).map (evalRingHom (BinaryIRSProfile.domain i))=
   taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))):=by rw[map_taylor];simp
 rw[<-b,coeff_map]
 change u.eval (BinaryIRSProfile.domain i)=0
 by_cases c:u=0
 ·rw[c,eval_zero]
 have h:ext (ji u)≠0:=by
  apply(_root_.map_ne_zero _).mpr
  exact fun e=>c ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
 have g:=d.resolve_left h
 rw[a,LD,<-eq_rootMultiplicity_map (algebraMap K L).injective] at g
 exact(rootMultiplicity_pos c).mp (by omega)
private lemma p72{n:TerminalPointNumbers}(p:aaH .exception n)
 (k:2*n.terminalDenominator+n.finalSource=7)(h:n.finalSource=1)
 (j:n.secondNumerator=8):n.secondDenominator=0/\n.wronskianOrder=7/\0<=n.middle:=by
 have g:=p.coprime_second
 have c:0<=n.firstCoefficient:=by simpa [oY.qW] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 have m:0<=n.middle:=by simpa [oY.qW] using p.middle_lower
 omega
lemma cMV(data:A.OR B r)(a:aeF A r)(x:L)
  (o:ord x (ext A.adO)=7)
  (p:2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))=7)
  (j:ord x (ext (A.Rq B))=1)
  (q:ord x (ext (ji (A.tA B)))-ord x (ext R)=12)
  (k:ord x (ext (ji (A.tA B)))=8)
  (h:ord x (ext (ji (D.gj 2)))=3)
  (f:Fb D x=0)(l:PA D x=0):1<=a9A D x:=by
 obtain⟨kind,Sp⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x Sp
 obtain⟨me,ai,av⟩:=Sp.aiF
 rw[ai] at f
 rw[av] at l
 cases Sp with
 | exterior away=>
  have n:ord x (ext (A.Rq B))=0:=pr.exteriorY1 rfl (by change 0<ord x (ext (ji (A.tA B)));omega)
  exact False.elim (zero_ne_one (n.symm.trans j))
 | high i aGj two reg=>
  have n:ord x (ext (ji (D.gj 2)))=0:=pr.high_leading rfl
  omega
 | exception i aGj ex=>
  obtain⟨hd,hq,hb⟩:=p72 pr p j k
  change ord x (ext (ji jF))=1 at me
  change 0<=ord x (ext (ji (D.gj 1)))-ord x (ext (ji jF)) at hb
  have b:i∈ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[urY] at b
  obtain⟨two,jR⟩:=(Finset.mem_filter.mp b).2
  have d:=m08 data a i two x aGj h (by omega) hq o k hd (by omega)
  have z:=mMu s x i aGj d
  have e:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   rw[aGj,LD,<-eq_rootMultiplicity_map (algebraMap K L).injective] at h
   omega
  have c:i∈uo7 D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,jR,
    Or.inr ((jRI D _).2.trans (lb8 _ _ D.GV e).2),z⟩
  have g:x∈cLX D:=Finset.mem_map.mpr ⟨i,c,aGj.symm⟩
  simp only[a9A,if_pos g,le_refl]
 | one i aGj one=>exact False.elim (one_ne_zero (show (1:ℤ)=0 from f))
 | zero i aGj zero=>exact False.elim (one_ne_zero (show (1:ℤ)=0 from f))
 | three i aGj three=>exact False.elim (one_ne_zero (show (1:ℤ)=0 from l))
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsPureAt72
section ProofsLightExact72
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D y:ℤ}
private theorem s81b (x y:ℤ):x<=y-1\/y<=x:=by omega
lemma uCST81(T:Frame 5 0 i b v k r e w g a z u n D)
 (M:(e+u)%4<=1)(O:(e+u)%2=0\/(e+u-1)%8=0)
 (N: -((e+u)%8)<=y)
 (ny:u=0->0<n->0<g->n-n%2<=D/\D+e-4<=y/\(g-e<=y\/2*D-g+3*e<=y))
 (no:0<g->i<=e)
 (wa:ads i v k r e w g a):
 0<=11*k+9*r-6*e-2*w-10*g+27*i-23*v+3*D+8*y+7*b:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,s⟩:=T
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord s gd zd
 have p:-4<=y:=by clear*-M O N;omega
 have B:-1<=D:=by clear*-lo;omega
 have f:4*v-3*i<=2*k-w:=by clear*-so bn;omega
 have o:-(k-r+w+e-8*((k-r+w+e)/8))<=y:=by clear*-M O N ord zd en eu lo;omega
 have l:((k-r+w+e-8*((k-r+w+e)/8))=0/\-e<=D)\/((k-r+w+e-8*((k-r+w+e)/8))=1/\e-1<=D)\/((k-r+w+e-8*((k-r+w+e)/8))=4/\-e<=D):=by clear*-M O N ord zd en eu lo;omega
 have re:e<=r:=by clear*-er rn en eu;omega
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 obtain⟨pg,pge⟩:=gd
 let pq:=(k-r+w+e)/8
 have Tj:=l
 have low:=B
 have yl:=p
 have yo:=o
 by_contra! hh
 have jR:11*k+9*r-6*e-2*w-10*g+27*i-23*v+3*D+8*y+7*b+1<=0:=by clear*-hh;omega
 obtain⟨sh,mth,msm,large⟩:=wa
 rcases s with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have three:v<=0\/k=1-2*w\/2+r-2*w<=2*k:=by
   by_cases hv:v=1
   ·exact .inr (mth g0 hv)
   ·exact .inl (by clear*-ii iv hv;omega)
  have sm:r<=0\/2<=r\/w<=0\/2<=w:=by
   have h:=msm g0
   clear*-h
   by_contra! neg
   apply h
   ·omega
   omega
  obtain zz0|zz0:=s81b pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1:=s81b e (1:ℤ)
   ·obtain zz2|zz2:=s81b w (-28:ℤ)
    ·linarith only[ii,bn,iv,pee,rn,ki,low,yl,jR,g0,zz0,zz2]
    ·obtain zz3|zz3:=s81b k (6:ℤ)
     ·obtain zz4|zz4|zz4:=Tj
      ·obtain zz5|zz5:=y4
       ·linarith only[ii,bn,rn,ki,so,yo,jR,g0,zz1,zz4.1,zz4.2,zz5]
       ·linarith only[ii,bn,iv,ki,so,yo,jR,g0,zz1,zz4.1,zz4.2,zz5.1]
      ·obtain zz5|zz5:=zl
       ·obtain zz6|zz6:=s81b pq (0:ℤ)
        ·linarith only[ii,bn,iv,rn,ki,yo,jR,g0,zz1,zz4.1,zz5,zz6]
        ·obtain zz7|zz7:=y4
         ·linarith only[ii,bn,rn,yo,jR,g0,wi,zz1,zz5,zz6,zz7]
         ·linarith only[ii,bn,iv,yo,jR,g0,zz1,zz5,zz6,zz7.1,zz7.2]
       ·obtain zz6|zz6:=s81b y (0:ℤ)
        ·obtain zz7|zz7:=s81b pq (0:ℤ)
         ·obtain zz8|zz8:=sh
          ·linarith only[ii,bn,en,ki,so,an,low,yo,jR,g0,zz4.1,zz7,zz8]
          ·linarith only[ii,bn,iv,en,so,low,yo,jR,g0,zz4.1,zz7,zz8]
         ·obtain zz8|zz8:=y4
          ·linarith only[ii,bn,pee,yo,jR,g0,wi,zz0,zz1,zz4.1,zz5,zz7,zz8]
          ·linarith only[ii,bn,iv,so,yo,jR,g0,zz1,zz4.1,zz5,zz7,zz8.1]
        ·obtain zz7|zz7|zz7:=three
         ·obtain zz8|zz8:=sh
          ·linarith only[ii,bn,rn,so,an,jR,g0,zz1,zz5,zz6,zz7,zz8]
          ·linarith only[ii,bn,rn,so,jR,g0,zz1,zz5,zz6,zz7,zz8]
         ·linarith only[ii,bn,iv,pee,so,jR,g0,zz0,zz5,zz6,zz7]
         ·linarith only[ii,bn,iv,pee,rn,so,jR,g0,zz0,zz5,zz6,zz7]
      ·obtain zz5|zz5:=s81b y (0:ℤ)
       ·obtain zz6|zz6:=s81b D (3:ℤ)
        ·obtain zz7|zz7:=s81b i (1:ℤ)
         ·obtain zz8|zz8:=s81b k (1:ℤ)
          ·obtain zz9|zz9:=s81b pq (0:ℤ)
           ·obtain zz10|zz10:=sh
            ·linarith only[ii,bn,ki,so,an,yl,jR,g0,zz4.1,zz4.2,zz9,zz10]
            ·linarith only[bn,vn,en,so,yl,jR,g0,zz4.1,zz4.2,zz8,zz9,zz10]
           ·linarith only[wi,zz1,zz4.1,zz7,zz8,zz9]
          ·obtain zz9|zz9:=y4
           ·obtain zz10|zz10:=s81b pq (0:ℤ)
            ·obtain zz11|zz11:=sh
             ·linarith only[ii,bn,an,yl,jR,g0,zz4.1,zz4.2,zz8,zz9,zz10,zz11]
             ·linarith only[ii,bn,en,yl,jR,g0,zz4.1,zz4.2,zz8,zz9,zz10,zz11]
            ·linarith only[ii,bn,rn,yl,jR,g0,wi,zz1,zz4.1,zz4.2,zz9,zz10]
           ·obtain zz10|zz10:=s81b pq (0:ℤ)
            ·obtain zz11|zz11:=sh
             ·linarith only[ii,bn,so,an,yl,jR,g0,zz4.1,zz4.2,zz8,zz10,zz11]
             ·linarith only[ii,bn,iv,en,so,yl,jR,g0,zz4.1,zz4.2,zz10,zz11]
            ·linarith only[ii,bn,iv,yl,jR,g0,zz1,zz4.1,zz4.2,zz9.1,zz9.2,zz10]
         ·obtain zz8|zz8:=s81b pq (0:ℤ)
          ·obtain zz9|zz9:=sh
           ·linarith only[bn,iv,ki,an,yl,jR,g0,zz4.1,zz4.2,zz7,zz8,zz9]
           ·linarith only[bn,iv,en,so,yl,jR,g0,zz4.1,zz4.2,zz7,zz8,zz9]
          ·linarith only[bn,iv,pee,yl,jR,g0,wi,zz0,zz1,zz4.1,zz4.2,zz7,zz8]
        ·obtain zz7|zz7:=s81b y (-1:ℤ)
         ·obtain zz8|zz8:=s81b pq (0:ℤ)
          ·obtain zz9|zz9:=sh
           ·linarith only[ii,bn,en,ki,so,an,yl,jR,g0,zz4.1,zz6,zz8,zz9]
           ·linarith only[ii,bn,iv,en,so,yl,jR,g0,zz4.1,zz6,zz8,zz9]
          ·obtain zz9|zz9:=y4
           ·linarith only[ii,bn,pee,yl,jR,g0,wi,zz0,zz1,zz4.1,zz6,zz8,zz9]
           ·linarith only[ii,bn,iv,yl,jR,g0,zz1,zz4.1,zz6,zz8,zz9.1,zz9.2]
         ·obtain zz8|zz8:=y4
          ·linarith only[ii,bn,rn,ki,so,jR,g0,zz1,zz6,zz7,zz8]
          ·linarith only[ii,bn,iv,ki,so,jR,g0,zz1,zz6,zz7,zz8.1]
       ·obtain zz6|zz6:=y4
        ·linarith only[ii,bn,rn,ki,so,jR,g0,zz1,zz4.2,zz5,zz6]
        ·linarith only[ii,bn,iv,ki,so,jR,g0,zz1,zz4.2,zz5,zz6.1]
     ·linarith only[ii,bn,iv,pee,rn,low,yl,jR,g0,wi,zz0,zz3]
   ·obtain zz2|zz2:=sh
    ·obtain zz3|zz3|zz3:=Tj
     ·obtain zz4|zz4:=y4
      ·linarith only[ii,bn,pee,so,an,yo,jR,g0,zz0,zz2,zz3.1,zz3.2,zz4]
      ·linarith only[ii,bn,iv,eu,so,an,low,yo,jR,g0,zz2,zz3.1,zz4.1]
     ·obtain zz4|zz4:=s81b pq (0:ℤ)
      ·linarith only[ii,bn,ki,so,an,yo,jR,g0,zz1,zz2,zz3.1,zz3.2,zz4]
      ·obtain zz5|zz5|zz5|zz5:=sm
       ·linarith only[pee,zz0,zz1,zz5]
       ·linarith only[ii,bn,iv,eu,so,yo,jR,g0,zz3.1,zz3.2,zz4,zz5]
       ·obtain zz6|zz6:=y4
        ·linarith only[ii,bn,pee,yo,jR,g0,zz0,zz1,zz3.1,zz3.2,zz4,zz5,zz6]
        ·linarith only[ii,bn,iv,eu,so,yo,jR,g0,zz3.1,zz3.2,zz4,zz6.1]
       ·linarith only[ii,bn,iv,eu,so,yo,jR,g0,wi,zz3.1,zz3.2,zz5]
     ·obtain zz4|zz4:=s81b pq (0:ℤ)
      ·linarith only[ii,bn,ki,so,an,yl,jR,g0,zz2,zz3.1,zz3.2,zz4]
      ·obtain zz5|zz5:=y4
       ·obtain zz6|zz6|zz6|zz6:=sm
        ·linarith only[pee,zz0,zz1,zz6]
        ·linarith only[ii,bn,eu,low,yl,jR,g0,wi,zz3.1,zz4,zz5,zz6]
        ·linarith only[ii,bn,pee,yl,jR,g0,zz0,zz3.1,zz3.2,zz4,zz5,zz6]
        ·linarith only[ii,bn,eu,low,yl,jR,g0,wi,zz3.1,zz4,zz5,zz6]
       ·linarith only[ii,bn,iv,eu,low,yl,jR,g0,zz3.1,zz4,zz5.1,zz5.2]
    ·obtain zz3|zz3|zz3:=Tj
     ·obtain zz4|zz4:=y4
      ·linarith only[ii,bn,pee,so,yo,jR,g0,zz0,zz1,zz2,zz3.1,zz3.2,zz4]
      ·linarith only[ii,bn,iv,eu,so,low,yo,jR,g0,zz2,zz3.1,zz4.1]
     ·obtain zz4|zz4|zz4|zz4:=sm
      ·linarith only[pee,zz0,zz1,zz4]
      ·linarith only[ii,bn,iv,eu,so,yo,jR,g0,zz2,zz3.1,zz3.2,zz4]
      ·obtain zz5|zz5:=y4
       ·linarith only[ii,bn,pee,yo,jR,g0,zz0,zz1,zz2,zz3.1,zz3.2,zz4,zz5]
       ·linarith only[ii,bn,iv,eu,so,yo,jR,g0,zz2,zz3.1,zz3.2,zz5.1]
      ·linarith only[ii,bn,iv,eu,so,yo,jR,g0,wi,zz3.1,zz3.2,zz4]
     ·obtain zz4|zz4:=s81b pq (0:ℤ)
      ·linarith only[ii,bn,iv,so,yl,jR,g0,zz1,zz2,zz3.1,zz3.2,zz4]
      ·obtain zz5|zz5:=y4
       ·obtain zz6|zz6|zz6|zz6:=sm
        ·linarith only[pee,zz0,zz1,zz6]
        ·linarith only[ii,bn,eu,low,yl,jR,g0,wi,zz3.1,zz4,zz5,zz6]
        ·linarith only[ii,bn,pee,yl,jR,g0,zz0,zz3.1,zz3.2,zz4,zz5,zz6]
        ·linarith only[ii,bn,eu,low,yl,jR,g0,wi,zz3.1,zz4,zz5,zz6]
       ·linarith only[ii,bn,iv,eu,low,yl,jR,g0,zz3.1,zz4,zz5.1,zz5.2]
 have upp:32<=g:=by clear*-ge pge;omega
 have gp:0<g:=by clear*-upp;omega
 have node:=no gp
 have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,nn,nm⟩|⟨wm,wv,wp,va⟩
 ·obtain zz0|zz0:=HZ
  ·linarith only[ii,bn,eu,so,low,yl,jR,upp,w3,gr,zz0]
  ·linarith only[ii,bn,eu,ki,so,low,yl,jR,upp,w3,zz0]
 ·obtain⟨fresh81_nd0,dy,fresh81_ny1⟩:=ny un nn gp
  have nd:n-1<=D:=by clear*-fresh81_nd0;omega
  obtain zz0|zz0:=s81b pg (2:ℤ)
  ·obtain zz1|zz1:=nm
   ·linarith only[ii,bn,vn,so,an,yl,jR,upp,kn,nn,nd,dy,zz1]
   ·obtain zz2|zz2:=fresh81_ny1
    ·linarith only[ii,bn,iv,eu,rn,so,jR,upp,kn,lg,zz2]
    ·linarith only[ii,bn,en,so,jR,upp,w3,kn,lg,nd,zz1,zz2]
  ·linarith only[ii,bn,iv,rn,so,pge,jR,w3,kn,lg,dy,zz0]
 have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
 obtain zz0|zz0|zz0:=Tj
 ·linarith only[ii,bn,eu,so,an,low,yo,jR,upp,wm,wv,wp,zz0.1]
 ·linarith only[ii,bn,eu,so,an,yo,jR,upp,wm,wv,wp,zz0.1,zz0.2]
 ·obtain zz1|zz1:=s81b pg (2:ℤ)
  ·obtain zz2|zz2:=s81b y (-1:ℤ)
   ·obtain zz3|zz3:=s81b k (22:ℤ)
    ·obtain zz4|zz4:=s81b r (22:ℤ)
     ·obtain zz5|zz5:=s81b pq (5:ℤ)
      ·linarith only[bn,vn,iv,so,an,upp,node,wm,zz0.1,zz4,zz5]
      ·linarith only[bn,vn,eu,an,low,yl,jR,upp,wm,wv,zz0.1,zz4,zz5]
     ·obtain zz5|zz5:=s81b pq (4:ℤ)
      ·linarith only[ii,bn,vn,eu,so,an,low,yl,jR,upp,wm,zz0.1,zz5]
      ·obtain zz6|zz6:=s81b pe (11:ℤ)
       ·linarith only[eu,pee,zz4,zz6]
       ·obtain zz7|zz7:=s81b pq (5:ℤ)
        ·obtain zz8|zz8:=s81b r (25:ℤ)
         ·linarith only[bn,vn,so,an,low,yl,jR,upp,wm,zz0.1,zz0.2,zz7,zz8]
         ·linarith only[ii,bn,eu,so,an,pge,low,yl,jR,wm,zz0.1,zz1,zz7,zz8]
        ·linarith only[bn,vn,pee,so,pge,yl,jR,zz0.1,zz0.2,zz1,zz3,zz6,zz7]
    ·obtain zz4|zz4:=s81b pq (6:ℤ)
     ·obtain zz5|zz5:=s81b pe (11:ℤ)
      ·linarith only[eu,pee,an,upp,wm,zz0.1,zz3,zz4,zz5]
      ·obtain zz6|zz6:=z8
       ·linarith only[ii,bn,pee,so,pge,yl,jR,zz0.2,zz1,zz3,zz5,zz6]
       ·obtain zz7|zz7:=s81b pq (5:ℤ)
        ·linarith only[ii,bn,eu,so,low,yl,jR,w3,wm,zz0.1,zz3,zz6,zz7]
        ·linarith only[ii,bn,eu,pee,pge,low,yl,jR,wm,wv,zz0.1,zz1,zz5,zz6,zz7]
     ·linarith only[ii,bn,eu,an,pge,low,yl,jR,wm,wv,wp,zz0.1,zz1,zz4]
   ·linarith only[ii,bn,eu,so,an,low,jR,upp,wm,wv,wp,zz2]
  ·linarith only[ii,bn,eu,so,an,pge,low,yl,jR,wm,wv,wp,zz1]
lemma l0d(T:Frame 5 0 i b v k r e w g a z u n D)
 (M:(e+u)%4<=1)(O:(e+u)%2=0\/(e+u-1)%8=0)
 (N: -((e+u)%8)<=y)
 (ny:u=0->0<n->0<g->n-n%2<=D/\D+e-4<=y/\(g-e<=y\/2*D-g+3*e<=y))
 (no:0<g->i<=e)
 (wa:ads i v k r e w g a):
 0<=11*k+7*r-3*e-w-10*g+20*i-23*v+4*D+7*y:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,s⟩:=T
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord s gd zd
 have p:-4<=y:=by clear*-M O N;omega
 have B:-1<=D:=by clear*-lo;omega
 have f:4*v-3*i<=2*k-w:=by clear*-so bn;omega
 have o:-(k-r+w+e-8*((k-r+w+e)/8))<=y:=by clear*-M O N ord zd en eu lo;omega
 have l:((k-r+w+e-8*((k-r+w+e)/8))=0/\-e<=D)\/((k-r+w+e-8*((k-r+w+e)/8))=1/\e-1<=D)\/((k-r+w+e-8*((k-r+w+e)/8))=4/\-e<=D):=by clear*-M O N ord zd en eu lo;omega
 have re:e<=r:=by clear*-er rn en eu;omega
 rcases s with ⟨U,wi,zero,z3,zl⟩|⟨C,zz,ve,s⟩
 ·have q:v=0\/(2<=r/\w<=0/\(w<0->1-w<=k)):=by clear*-vn iv ii z3;omega
  clear*-ii vn iv en eu re rn ki f U wi zero q o l
  have c:(k-r+w+e)/8<=-1\/0<=(k-r+w+e)/8:=by clear*-k r w e;omega
  rcases l with ⟨h,d⟩|⟨h,d⟩|⟨h,d⟩<;>rcases q with t|⟨t,t',wb⟩<;>rcases c with G|G<;>omega
 ·have V:32<=g:=by clear*-C gd;omega
  rcases s with ⟨rg,A,wl,_,_⟩|⟨kw,gr,vr,un,nn,m⟩|⟨Q,A,wl,av⟩
  ·clear*-V rg A ki f ii iv vn eu B p
   omega
  ·obtain⟨nd,dy,dy'⟩:=ny un nn (by omega)
   have J:n<=D+1:=by clear*-nd;omega
   have j:g=32\/64<=g:=by clear*-C gd;omega
   clear*-j kw m J dy dy' an f ii iv vn en eu rn ve er B
   have c:n<=31\/32<=n:=by clear*-n;omega
   rcases m with m|m<;>rcases j with h|h<;>rcases c with H|H<;>rcases dy' with W|W<;>omega
  ·have j:g=32\/64<=g:=by clear*-C gd;omega
   rcases j with h|h
   ·clear*-h Q A an f ii iv vn en eu er o l
    have H:(k-r+w+e)/8<=2\/(k-r+w+e)/8=3\/(k-r+w+e)/8=4\/(k-r+w+e)/8=5\/6<=(k-r+w+e)/8:=by clear*-k r w e;omega
    have it:i=0\/i=1:=by clear*-ii iv vn;omega
    have S:e=0\/e=1:=by clear*-en eu;omega
    have I:v=0\/v=1:=by clear*-vn ii iv;omega
    have R:(r-e)/2<=11\/12<=(r-e)/2:=by clear*-r e;omega
    rcases l with ⟨P,d⟩|⟨P,d⟩|⟨P,d⟩
    ·omega
    ·have c:(k-r+w+e)/8<=2\/3<=(k-r+w+e)/8:=by clear*-k r w e;omega
     rcases c with G|G<;>omega
    ·rcases H with x|x|x|x|x<;>rcases S with F|F<;>rcases it with hi|hi<;>rcases I with I|I<;>rcases R with hh|hh<;>omega
   ·clear*-h Q A an f ii iv vn eu B p
    omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLightExact72
section ProofsTLocalLong64
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
lemma lQY(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(lj:l+3<=j)(h:l=1):
  0<=7*k+8*r-4*e-2*w-7*g+20*i-1*b-19*v+7*((2:ℤ)^l*D):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have wr:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;subst l;norm_num at ord cs ⊢;clear hj hl lj gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have C:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have M:0<=b:=by omega
 have h4:0<=1-i-v:=by omega
 have I:0<=1-e:=by omega
 have h7:0<=r:=by omega
 have h8:0<=k+i:=by omega
 have G:0<=2*k-w-4*v+3*i-b:=by omega
 have A:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
 have S:0<=D+1:=by omega
 have y:0<=g/\0<=-(g):=by omega
 have o:0<=r+i-w:=by omega
 have p:0<=w\/0<=w+k:=by omega
 have N:0<=-v\/0<=r-2/\0<=-w:=by omega
 have x:0<=-v\/0<=w\/0<=k+w-1:=by omega
 have d:0<=2*D+k-r+w\/0<=2*D-k+r-w:=by omega
 have f:0<=k-r+w-1\/0<=-1-k+r-w\/0<=D:=by omega
 have m:0<=k-r+w-2\/0<=-2-k+r-w\/0<=D:=by omega
 by_contra! wa
 have c:0<=-1-((7)*k+(8)*r+-4*e+-2*w+-7*g+(20)*i+-1*b+-19*v+(7)*(2*D)):=by omega
 obtain s|s:=lt_or_ge ((r-e)/2) 0;clear*-A I h7 s;lia;obtain d|d:=d;obtain N|N:=N;clear*-c C h1 A y o N d h7 s;lia;clear*-c C h1 y N d h4 I;lia;obtain O|O:=lt_or_ge i 1;obtain p|p:=p;obtain B|B:=lt_or_ge e 1;clear*-c C y o M p d h8 G B;lia;obtain f|f|f:=f;clear*-c C A y M p d f G s B;lia;obtain W|W:=lt_or_ge r 3;obtain m|m|m:=m;clear*-f m;lia;obtain P|P:=lt_or_ge ((r-e)/2) 1;clear*-A p m I h8 P O;lia;clear*-A P B W;lia;clear*-c C A y M p f m h8 G s;lia;clear*-c C S y M p d I G W;lia;clear*-c C A y M p d f G s B;lia;obtain m|m|m:=m;clear*-c C A y M d m h4 h7 G s;lia;obtain J|J:=lt_or_ge ((r-e)/2) 1;clear*-A p m I J;lia;obtain x|x|x:=x;clear*-c C A S y M p x d G J;lia;clear*-c C A S y M p x d G J;lia;clear*-c C y M x d m h4 I G;lia;obtain N|N:=N;clear*-c C A y M p N d m G s;lia;clear*-c C y M p N m h4 I G;lia;clear*-c h1 A S y d h4 h7 h8 s O;lia
 rcases ht with ⟨gr,ws,fd,wf,wc⟩|⟨kn,lg,vr,un,np,wt⟩|⟨wm,wv,wp,va⟩
 have C:0<=i:=by omega
 have M:0<=b:=by omega
 have h4:0<=1-i-v:=by omega
 have I:0<=1-e:=by omega
 have h8:0<=k+i:=by omega
 have G:0<=2*k-w-4*v+3*i-b:=by omega
 have o:0<=D+1:=by omega
 have p:0<=g-16:=by omega
 have d:0<=r-g:=by omega
 have f:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! wa
 have c:0<=-1-((7)*k+(8)*r+-4*e+-2*w+-7*g+(20)*i+-1*b+-19*v+(7)*(2*D)):=by omega
 obtain f|f:=f;clear*-c C o M p d f h4 I G;lia;clear*-c C o M p f h4 I h8 G;lia
 have C:0<=i:=by omega
 have M:0<=b:=by omega
 have h4:0<=1-i-v:=by omega
 have I:0<=1-e:=by omega
 have h7:0<=r:=by omega
 have G:0<=2*k-w-4*v+3*i-b:=by omega
 have t:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
 have x:0<=-v\/0<=e-1:=by omega
 have q:0<=-v\/0<=r-2:=by omega
 have wq:0<=r+i-g+2*D:=by omega
 have wb:0<=i-e\/0<=r+i-g+2*D-1:=by omega
 have wl:0<=3*k-r+3*i-b-4*v:=by omega
 by_contra! wa
 have c:0<=-1-((7)*k+(8)*r+-4*e+-2*w+-7*g+(20)*i+-1*b+-19*v+(7)*(2*D)):=by omega
 obtain R|R:=lt_or_ge ((r-e)/2) 0;clear*-t I h7 R;lia;obtain wb|wb:=wb;obtain x|x:=x;clear*-c M x wq wb wl h7 G;lia;clear*-c t M x wq wb wl h4 G R;lia;obtain q|q:=q;clear*-c C t M q wb wl I G R;lia;clear*-c C M q wb wl h4 I G;lia
 have C:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have M:0<=b:=by omega
 have h3:0<=v:=by omega
 have h4:0<=1-i-v:=by omega
 have h5:0<=e:=by omega
 have I:0<=1-e:=by omega
 have G:0<=2*k-w-4*v+3*i-b:=by omega
 have H:0<=a:=by omega
 have A:0<=z:=by omega
 have t:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
 have Q:0<=g-16*(g/16)/\0<=-(g-16*(g/16)):=by omega
 have wo:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have U:0<=2*u-z-k+r-w/\0<=-(2*u-z-k+r-w):=by omega
 have S:0<=D+u-2*(u/2):=by omega
 have y:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=by omega
 have o:0<=D+1:=by omega
 have p:0<=g-16:=by omega
 have N:0<=z/\0<=-(z):=by omega
 have x:0<=-v\/0<=e-1:=by omega
 have d:0<=w-2*g-a+r/\0<=-(w-2*g-a+r):=by omega
 have f:0<=2*r+i-4*v-w:=by omega
 have m:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have q:0<=-v\/0<=a-1/\0<=1-a:=by omega
 by_contra! wa
 have c:0<=-1-((7)*k+(8)*r+-4*e+-2*w+-7*g+(20)*i+-1*b+-19*v+(7)*(2*D)):=by omega
 obtain R|R:=lt_or_ge r 11;clear*-H p d f h3 h4 R;lia;obtain s|s:=lt_or_ge ((r-e)/2) 6;obtain T|T:=lt_or_ge (u/2) 5;clear*-c H A t U y o M p d h3 I G s T;lia;obtain O|O:=lt_or_ge (g/16) 2;obtain F|F:=lt_or_ge (a/2) 1;obtain V|V:=lt_or_ge k 12;obtain B|B:=lt_or_ge D 0;obtain J|J:=lt_or_ge i 1;clear*-t Q U S N m R s T O V B J;lia;clear*-c Q wo U S o N d h4 I G R T O F J;lia;clear*-c C H M d f m I G R B;lia;obtain q|q:=q;obtain J|J:=lt_or_ge w 22;clear*-c C h1 H o d q I R V J;lia;clear*-c h1 t Q o m q I s O V J;lia;clear*-c h1 t o p d f m q I s V;lia;clear*-c t wo U S o p N d f m I G s T F;lia;clear*-H t Q d m h3 h4 I s O;lia;obtain T|T:=lt_or_ge k 11;clear*-c C H t o M d h3 h5 G s T;lia;obtain O|O:=lt_or_ge w 22;obtain x|x:=x;clear*-c C h1 H t o x d h5 s T O;lia;obtain q|q:=q;clear*-c C h1 H t o x d q s T O;lia;obtain B|B:=lt_or_ge (u/2) 5;clear*-c C A t U y o M p d q I G s B;lia
 clear*-c C h1 t U S N x d q h4 s O B;lia;obtain F|F:=lt_or_ge (g/16) 2;clear*-c C t Q o M f h5 G s O F;lia;obtain V|V:=lt_or_ge k 21;clear*-c H Q o M d f h3 I G F V;lia;obtain B|B:=lt_or_ge i 1;obtain J|J:=lt_or_ge r 22;clear*-H Q d f h3 F B J;lia;obtain W|W:=lt_or_ge ((r-e)/2) 11;clear*-t I J W;lia;obtain wn|wn:=lt_or_ge k 22;clear*-c C H t o M d h3 G J W wn;lia;obtain P|P:=lt_or_ge (u/2) 11;obtain q|q:=q;clear*-c C H A U y o d q I G P wn;lia;clear*-c C A t U y o M d f q I G P W;lia;obtain wd|wd:=lt_or_ge w 46;clear*-c C h1 H t U S N d f I P wd W;lia;obtain we|we:=lt_or_ge g 35;clear*-c C o M f m I G wd we;lia;obtain wg|wg:=lt_or_ge (g/16) 3;clear*-Q we wg;lia;obtain wh|wh:=lt_or_ge ((r-e)/2) 16;clear*-H t Q d m I wg wh B;lia;obtain wj|wj:=lt_or_ge w 66;clear*-c C H t o M d f I G wh wj;lia;obtain wk|wk:=lt_or_ge (g/16) 4;clear*-c C Q o M f m I G wj wk;lia;clear*-c C H Q o M d f m I G wk;lia
 clear*-c H o M d f h3 I G V B;lia
