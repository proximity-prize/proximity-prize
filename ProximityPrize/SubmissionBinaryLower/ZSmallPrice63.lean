import ProximityPrize.SubmissionBinaryLower.ZGlobal60
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
set_option Elab.async false
set_option linter.all false
section ProofsZSmallPrice63
set_option maxHeartbeats 1550000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial Fq DE
open scoped Classical BigOperators
variable {F:Type} [Field F] [CharP F 2]
private lemma nRy(u:ℕ)(n:512<u)(m:u<3200)
 (l:256∣u)(p:u≠1024)(o:u≠2048):
 Function.Injective (fun z:Fin (1+1)×Fin (128+1)×Fin (0+1)×Fin (255+1) =>
   z.1.val*8192+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have a (i j i' j' x x':ℕ)(li:i<=1)(lxx:x<=255)(lx:x'<=255)
     (h:i*8192+j*u+x=i'*8192+j'*u+x')(li':i'<=1):j<=j':=by
   by_contra! e
   obtain⟨v,hv⟩ := Nat.exists_eq_add_of_le e.le
   rw[hv,add_mul] at h
   have q:v<=11:=by
     by_contra! b
     have c:12*768<=v*u:=Nat.mul_le_mul b (by omega)
     omega
   have f:1<=v:=by omega
   interval_cases v<;>omega
 rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only[Nat.mul_zero,add_zero] at eq
 have g:=a _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have d:=a _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw[le_antisymm g d] at eq
 ext<;>dsimp only<;>omega
private def nVy:uk4.aSI 7 1 FY:=
 ⟨[iU 2562227299748795566],
  [iU 7162794615518869917],by decide,by decide,by decide+kernel,by decide+kernel⟩
lemma hV8[IsAlgClosed F](j:ec2 F):ec4 F:=by
 intro S η p f R a
 have d:=f.top
 by_cases s:8192<S.U.natDegree
 ·have b:=j f a s
  omega
 by_cases m:3200<=S.U.natDegree
 ·by_cases t:R.card<=1056
  ·omega
  have g:=ML.fqH η f 1024 32 132 256 ((9216+132*S.U.natDegree)/256)
    (by omega) (by decide) (by decide) (by omega) (by decide)
    (ML.eCp η f a m (by omega) 1024 (by omega) (by omega))
  have c:=aju g a
  omega
 by_cases q:0<S.e.natDegree
 ·have r:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
  have g:Pb S ((8319+140*S.U.natDegree)/256):=
   Frame.uv6 η nVy f r q 1 127 12 140 256 _
    (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
  have c:=aju g a
  omega
 have l:S.e.natDegree=0:=by omega
 by_cases n:S.U.natDegree<=512
 ·have c:=aju (f.direct _ le_rfl) a
  omega
 by_cases k:S.U.natDegree=2048
 ·have c:=aju (hCP.MS η f l k) a
  omega
 by_cases h:S.U.natDegree=1024
 ·have c:=aju (hCQ.MS η f l h) a
  omega
 have o:0+max 0 p.natDegree<=12:=by omega
 obtain⟨u,v⟩:=f.ae1 l (T:=S.U.natDegree) (by omega) o
 have g:Pb S ((8447+128*S.U.natDegree)/246):=by
   apply FU u v (flat S) 1 128 0 255 246 _ (by decide) (by rw[f.len];decide)
   ·exact nRy _ (by omega) (by omega) (by omega) h k
   ·omega
   ·decide
 have c:=aju g a
 omega
end ProximityPrize.SubmissionBinaryLower.ujy
end ProofsZSmallPrice63
section ProofsZInterior65
section UnitZNative65
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ (uj9 ujo)
open Ef (HV)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
variable {F:Type*} [Field F] [CharP F 2]
private lemma che(M p:F[X])(c:∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)
    (i:ℕ):
    ∃ R:F[X],R.natDegree<=p.natDegree /\
      hasseDeriv i (M*p)=M*hasseDeriv i p+R:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
 simp only[hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero]
 rw[add_comm]
 refine⟨_,?_,rfl⟩
 apply natDegree_sum_le_of_forall_le
 intro k _
 exact natDegree_mul_le.trans (by
  have a:=u2G M c (k+1) (by omega)
  have b:=natDegree_hasseDeriv_le (i-(k+1)) p
  omega)
private lemma nWB(M p:F[X])(a:∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)
    (e:M.natDegree=2097152):
    ∃ R:F[X],R.natDegree<=4194304+p.natDegree/\
      hasseDeriv 4 (M^3*p)=M^3*hasseDeriv 4 p+R:=by
 obtain⟨R,r,eq⟩:=che M p a 4
 obtain⟨S,s,eq2⟩:=che M (M*p) a 4
 obtain⟨T,t,eq3⟩:=che M (M*(M*p)) a 4
 refine⟨M*(M*R+S)+T,?_,?_⟩
 ·have c:(M*p).natDegree<=2097152+p.natDegree:=natDegree_mul_le.trans (by omega)
  have d:(M*(M*p)).natDegree<=4194304+p.natDegree:=natDegree_mul_le.trans (by omega)
  have b:(M*R+S).natDegree<=2097152+p.natDegree:=
   (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
  exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 ·rw[show M^3*p=M*(M*(M*p)) by ring,eq3,eq2,eq]
  ring
lemma lli(M p U a c:F[X])(μ:F)(m:μ≠0)
    (j:∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)(l:M.natDegree=2097152)
    (s:3*a.natDegree+c.natDegree<6291456)
    (t:p.natDegree<2097152)(u:4*U.derivative.natDegree<6291456)
    (o:C μ*U^4=C μ*(a^3*c)+M^3*p):
    4*U.derivative.natDegree<=max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
 obtain⟨R,r,hm⟩:=nWB M p j l
 have h:=congrArg (hasseDeriv 4) o
 have b (f:F[X]):hasseDeriv 4 (C μ*f)=C μ*hasseDeriv 4 f:=by
  rw[<- smul_eq_C_mul,map_smul,smul_eq_C_mul]
 have e:hasseDeriv 4 (U^4)=U.derivative^4:=by
  simpa only[hasseDeriv_one,show (2:ℕ)^2=4 by decide,one_mul] using uyv 2 1 U
 rw[b,e,map_add,b,hm,add_left_comm] at h
 have q:(C μ*hasseDeriv 4 (a^3*c)+R).natDegree<=
      max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
  apply(natDegree_add_le _ _).trans
  refine max_le_max ?_ r
  rw[natDegree_C_mul m]
  exact(ufC.natDegree_hasseDeriv_le _ _).trans (natDegree_mul_le.trans (by rw[natDegree_pow]))
 have d:=congrArg natDegree h
 rw[natDegree_C_mul m,natDegree_pow] at d
 by_cases zero:hasseDeriv 4 p=0
 ·rw[zero,mul_zero,zero_add] at d
  omega
 have k:M≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 have g:=natDegree_mul (pow_ne_zero 3 k) zero
 rw[natDegree_pow] at g
 rw[natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
 omega
private lemma nTF(a c w p u r v t x y b:ℕ)
  (cap:t<=434716)(d:a<=t)(m:w<=a+c)
  (l:c<=4194300+t)
  (e:2*a+20971520+b=5*w+12*x+8*y)
  (f:2*a+w=4194304+p)
  (deg:4*r=6291456+p)
  (j:w+r=a+v)
  (source:v<=max (a+5242874+t) (c+u))
  (k:4*u<=max (3*a+c) (4194304+p)):
  2097172<=3*a+5*t+12*x+8*y:=by
 rcases le_max_iff.mp source with g|g<;>rcases le_max_iff.mp k with h|h<;>lia
lemma lPD(a c W M p U V u l:F[X])(μ:F)(t x y b:ℕ)
    (w:μ≠0)(s:a≠0)(o:W≠0)
    (v:∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)(m:M.natDegree=2097152)
    (cap:t<=434716)(f:a.natDegree<=t)(wt:W.natDegree<=a.natDegree+c.natDegree)
    (Q:c.natDegree<=4194300+t)
    (ud:u.natDegree<=1048575+t)(ld:l.natDegree<=5242874+t)
    (j:2*a.natDegree+20971520+b=5*W.natDegree+12*x+8*y)
    (d:a^2*W=M^2*p)
    (h:C μ*U^4=a^2*(C μ*(a*c)+W*M))
    (A:a*V+W*U=0)(vp:V=a*l+c*u)(g:u+U.derivative=0):
    2097172<=3*a.natDegree+5*t+12*x+8*y:=by
 have N:M≠0:=by intro z;rw[z,natDegree_zero] at m;omega
 have P:p≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 2 s) o
  rw[d,e,mul_zero]
 have T:=congrArg natDegree d
 rw[natDegree_mul (pow_ne_zero 2 s) o,natDegree_mul (pow_ne_zero 2 N) P,
   natDegree_pow,natDegree_pow,m] at T
 have J:C μ*U^4=C μ*(a^3*c)+M^3*p:=by
  rw[h]
  linear_combination M*d
 have H:U.derivative=u:=by
  rw[add_comm] at g
  exact(eq_neg_of_add_eq_zero_left g).trans (by simp[CharTwo.neg_eq])
 have i:3*a.natDegree+c.natDegree<6291456:=by omega
 have D:4*u.natDegree<=max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
  rw[<-H]
  exact lli M p U a c μ w v m i (by omega) (by rw[H];omega) J
 have S:(C μ*(a^3*c)).natDegree<6291456:=by
  rw[natDegree_C_mul w]
  exact natDegree_mul_le.trans_lt (by rw[natDegree_pow];omega)
 have R:=natDegree_mul (pow_ne_zero 3 N) P
 rw[natDegree_pow,m] at R
 have G:=congrArg natDegree J
 rw[natDegree_C_mul w,natDegree_pow,natDegree_add_eq_right_of_natDegree_lt (by omega)] at G
 have O:U≠0:=by intro e;rw[e,natDegree_zero] at G;omega
 have k:a*V=W*U:=(eq_neg_of_add_eq_zero_left A).trans (by simp[CharTwo.neg_eq])
 have vn:V≠0:=by intro z;apply mul_ne_zero o O;rw[<-k,z,mul_zero]
 have q:=congrArg natDegree k
 rw[natDegree_mul s vn,natDegree_mul o O] at q
 have B:V.natDegree<=max (a.natDegree+5242874+t) (c.natDegree+u.natDegree):=by
  rw[vp]
  exact(natDegree_add_le _ _).trans
    (max_le_max (natDegree_mul_le.trans (by omega)) natDegree_mul_le)
 exact nTF _ _ _ _ _ _ _ t x y b cap f wt Q j (by omega) (by omega) q.symm B D
end
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ (uj9 ujo)
open Ef (HV)
open scoped Classical BigOperators
set_option maxHeartbeats 480000
set_option maxRecDepth 1520
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma mk9{D:kA}(S:pX D)
  (g:D.gj 1=0)(R T:E)
  (d:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(t:uog D=uof D*H)(x:L):
  ((D.gj 2).map ι).rootMultiplicity x<=
    (aJC D H).rootMultiplicity x+(uhp (ufV D 0)).rootMultiplicity x /\
  2*(jF.map ι).rootMultiplicity x<=2*((D.gj 2).map ι).rootMultiplicity x+
     (bgO D).rootMultiplicity x:=by
 have c:=(uzj S g t).2 x
 by_cases s:∃ i:I,ufu i=x
 ·obtain⟨i,rfl⟩:=s
  have f:∀ p:K[X],p≠0->p.map ι≠0:=
   fun p w=>(Polynomial.map_ne_zero_iff ι.injective).mpr w
  have n:=u1L S g R T d (D.y i) (ufu i)
  dsimp only at n
  have r:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
  have m:ufu i=ι (BinaryIRSProfile.domain i):=rfl
  have j:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
   have l:=u2U D g i
   have u:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
    rw[<- map_pow];ring
   rw[u] at l
   have v:=_root_.map_dvd (Polynomial.mapRingHom ι) l
   rw[m]
   simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using v
  have q:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
   f _ (uoi S g (D.y i)).2.2.2.1
  have o:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
   (Polynomial.le_rootMultiplicity_iff q).mpr j
  rw[r] at n
  obtain⟨par,lo,_⟩:=n
  simp only[utL,r,bgO,uqa] at c ⊢
  clear*-par lo c o
  by_cases a:D.k i=0
  ·simp only[a,↓reduceIte,Nat.zero_ne_one] at c ⊢
   omega
  by_cases b:D.k i=1
  ·simp only[b,↓reduceIte,Nat.one_ne_zero] at c ⊢
   omega
  simp only[a,b,↓reduceIte] at c ⊢
  omega
 push Not at s
 have r:=u5P x s
 have z (k:ℕ):x∉ufV D k:=by
  intro h
  obtain⟨i,_,he⟩:=Finset.mem_map.mp h
  exact s i he
 have n:=u1L S g R T d 0 x
 dsimp only at n
 obtain⟨par,lo,_⟩:=n
 simp only[z,↓reduceIte,r,bgO,uqa] at c ⊢
 rw[r] at par
 clear*-par lo c
 by_cases A:((D.gj 2).map ι).rootMultiplicity x<=2
 ·interval_cases e:((D.gj 2).map ι).rootMultiplicity x<;>omega
 omega
lemma luX{D:kA}(S:pX D)
  (e:D.gj 1=0)(R T:E)
  (a:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(c:uog D=uof D*H)(j:bgO D≠0):
  ((D.gj 2).map ι).natDegree<=(aJC D H).natDegree+D.n0 /\
  (jF.map ι)^2∣((D.gj 2).map ι)^2*bgO D:=by
 have d:=mk9 S e R T a c
 have h:=(uzj S e c).1
 have g:=mul_ne_zero h (ulM (ufV D 0))
 have f:((D.gj 2).map ι)∣aJC D H*uhp (ufV D 0):=by
  apply ehN (biA D) g
  intro x
  rw[rootMultiplicity_mul g]
  exact(d x).1
 have b:=natDegree_le_of_dvd f g
 rw[natDegree_mul h (ulM _),urI,u3S] at b
 refine⟨b,?_⟩
 have n:=mul_ne_zero (pow_ne_zero 2 (biA D)) j
 apply ehN (pow_ne_zero 2 aPg) n
 intro x
 rw[rootMultiplicity_mul n,uiK _ aPg,uiK _ (biA D)]
 exact(d x).2
lemma hE7(D:kA):
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let u:=((D.ahV 0 2).comp (X^2)).map ι
 let l:=((D.ahV 0 0).comp (X^2)).map ι
 c.natDegree<=4194300+(D.W_F-5242874) /\
 u.natDegree<=1048575+(D.W_F-5242874) /\
 l.natDegree<=5242874+(D.W_F-5242874):=by
 intro c u l
 constructor
 ·have h:=D.uh3 0
  change (D.gj 0).natDegree<=D.W_F+1-1048575 at h
  simp only[c,zero_pow (by decide:4≠0),map_zero,mul_zero,add_zero,natDegree_map_eq_of_injective ι.injective]
  clear*-h
  omega
 ·constructor
  ·have h:=D.ulA 2
   change 2*(D.Pj 2).natDegree<=D.W_F-4194300 at h
   have b:D.ahV 0 2=D.Pj 2:=by
    change D.Pj 2+C 0*D.Bsh 0 2=D.Pj 2
    simp
   rw[show u=((D.ahV 0 2).comp (X^2)).map ι from rfl,natDegree_map_eq_of_injective ι.injective,b,ujX]
   clear*-h
   omega
  ·have h:=D.ulA 0
   change 2*(D.Pj 0).natDegree<=D.W_F-0 at h
   have a:D.ahV 0 0=D.Pj 0:=by
    change D.Pj 0+C ((0:K)^2)*D.Pj 1+C ((0:K)^4)*D.Pj 2+C 0*D.Bsh 0 0=D.Pj 0
    simp
   rw[show l=((D.ahV 0 0).comp (X^2)).map ι from rfl,natDegree_map_eq_of_injective ι.injective,a,ujX]
   clear*-h
   omega
lemma lPG{D:kA}(S:pX D)
  (g:D.gj 1=0)(R T:E)
  (f:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(hn:H≠0)(r:uog D=uof D*H)
  (cap:D.W_F-5242874<=434716)
  (h:(H*uhp (ufV D 1)).derivative=0):
  ((D.gj 2).map ι).natDegree<=D.n0+(H*uhp (ufV D 1)).natDegree /\
  2097172<=3*((D.gj 2).map ι).natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1:=by
 have b:∀ p:K[X],p≠0->p.map ι≠0:=
   fun p i=>(Polynomial.map_ne_zero_iff ι.injective).mpr i
 obtain⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S g R T f
 obtain⟨d,v,dn,form⟩:=nform 0
 obtain⟨_,aRY,wn,_,_,res⟩:=uoi S g 0
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.ahV 0 2).comp (X^2)).map ι
 let l:=((D.ahV 0 0).comp (X^2)).map ι
 let M:=jF.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have s:n≠0:=ulM _
 have y:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have q:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have P:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have J:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have k:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,aRY]
 have O:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have N:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have j:W≠0:=b _ wn
 obtain⟨U,mu,up⟩:=ehP a c M W (d.map ι) (v.map ι) (ι μ) q j (b _ dn) k P
 obtain⟨A,rel,ae⟩:=ehR a c M W (D.ResY.map ι) (a*l+c*u) n m H U (ι μ)
   q aPg mu J k r up
 have z:A=0:=by
  rw[h,mul_zero] at ae
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ae).resolve_left (C_ne_zero.mpr q))
 have G:=ehQ a c M W (a*l+c*u) n m U A u l rel k rfl O N
 rw[z,mul_zero,derivative_zero,mul_zero] at G
 have o:u+U.derivative=0:=(mul_eq_zero.mp G.symm).resolve_left
   (mul_ne_zero (mul_ne_zero (pow_ne_zero _ s) (pow_ne_zero _ y)) j)
 rw[z,mul_zero] at rel
 have B:a*(a*l+c*u)+W*U=0:=(mul_eq_zero.mp rel.symm).resolve_left
   (mul_ne_zero (pow_ne_zero _ s) (pow_ne_zero _ y))
 obtain⟨ad,p,fac⟩:=luX S g R T f r j
 have V:(aJC D H).natDegree=(H*uhp (ufV D 1)).natDegree:=by
  unfold aJC
  rw[derivative_mul,h,mul_zero,add_zero,show (jF.map ι).derivative=C (ι μ) from mu,natDegree_C_mul q]
 rw[V,Nat.add_comm] at ad
 refine⟨ad,?_⟩
 have aRY:=u9K a c M W (D.ResY.map ι) (a*l+c*u) n m H J k r
 change a^2*M^10*aJC D H=W^5*n^12*m^8 at aRY
 have e:=congrArg natDegree aRY
 have w:a≠0:=biA D
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ w) (pow_ne_zero _ aPg)) (uzj S g r).1,
    natDegree_mul (pow_ne_zero _ w) (pow_ne_zero _ aPg),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ j) (pow_ne_zero _ s)) (pow_ne_zero _ y),
    natDegree_mul (pow_ne_zero _ j) (pow_ne_zero _ s),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    boz,urI,urI,u3S,utz] at e
 have Q:2*a.natDegree+20971520+(aJC D H).natDegree=5*W.natDegree+12*D.n0+8*D.n1:=by
  unfold a W;clear*-e;omega
 obtain⟨cd,ud,ld⟩:=hE7 D
 change a^2*W=M^2*p at fac
 have F:W.natDegree<=a.natDegree+c.natDegree:=by
  rw[<-k]
  exact(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 exact lPD a c W (jF.map ι) p U (a*l+c*u) u l (ι μ) (D.W_F-5242874) D.n0 D.n1 (aJC D H).natDegree
   q w j hUH boz cap (dOc D) F cd ud ld Q fac up B rfl o
lemma mHM{D:kA}(S:pX D)
  (g:D.gj 1=0)(R T:E)
  (f:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(P:H≠0)(q:uog D=uof D*H)
  (k:(H*uhp (ufV D 1)).natDegree<2097152)
  (h:(H*uhp (ufV D 1)).derivative≠0):
  2097172<=3*((D.gj 2).map ι).natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1:=by
 have b:∀ p:K[X],p≠0->p.map ι≠0:=
   fun p z=>(Polynomial.map_ne_zero_iff ι.injective).mpr z
 obtain⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S g R T f
 obtain⟨d,v,dn,form⟩:=nform 0
 obtain⟨_,aRY,wn,_,_,res⟩:=uoi S g 0
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.ahV 0 2).comp (X^2)).map ι
 let l:=((D.ahV 0 0).comp (X^2)).map ι
 let M:=jF.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have s:n≠0:=ulM _
 have B:m≠0:=ulM _
 have U:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have Q:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have O:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have G:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have r:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,aRY]
 have w:W≠0:=b _ wn
 have A:2097152<=(aJC D H).natDegree:=by
  obtain⟨md0,nn0,_⟩:=Hv.ue4
  have J:((jF.map ι).derivative*(H*uhp (ufV D 1))).natDegree<2097152:=by
   rw[derivative_map,md0,Polynomial.map_C]
   exact natDegree_mul_le.trans_lt (by rw[natDegree_C];omega)
  have j:2097152<=(jF.map ι*(H*uhp (ufV D 1)).derivative).natDegree:=by
   rw[natDegree_mul aPg h,boz];omega
  unfold aJC
  rw[derivative_mul,natDegree_add_eq_right_of_natDegree_lt (lt_of_lt_of_le J j)]
  exact j
 have aRY:=u9K a c M W (D.ResY.map ι) (a*l+c*u) n m H G r q
 change a^2*M^10*aJC D H=W^5*n^12*m^8 at aRY
 have e:=congrArg natDegree aRY
 have o:a≠0:=biA D
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ o) (pow_ne_zero _ aPg)) (uzj S g q).1,
    natDegree_mul (pow_ne_zero _ o) (pow_ne_zero _ aPg),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ w) (pow_ne_zero _ s)) (pow_ne_zero _ B),
    natDegree_mul (pow_ne_zero _ w) (pow_ne_zero _ s),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    boz,urI,urI,u3S,utz] at e
 have y:2*a.natDegree+20971520+(aJC D H).natDegree=5*W.natDegree+12*D.n0+8*D.n1:=by
  unfold a W;clear*-e;omega
 obtain⟨cd,ud,ld⟩:=hE7 D
 have N:W.natDegree<=a.natDegree+c.natDegree:=by
  rw[<-r]
  exact(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 change c.natDegree<=4194300+(D.W_F-5242874) at cd
 change 2097172<=3*a.natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1
 clear*-y A N cd
 omega
end ProximityPrize.SubmissionBinaryLower.umy
end
end UnitZNative65
section UnitZInterior65
section EarlierProof
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
def fs4(M n m q l:ℕ):Prop:=
 (M=0/\n=0/\m=0/\q=0/\l=0)\/
 (M=1/\n=1/\m=0/\q=0/\l=0)\/
 (M=1/\n=0/\m=1/\q=1/\l=2)\/
 (M=1/\n=0/\m=0/\q=3/\l=4)
private lemma nTo(a c M n m w f b j A r s q l:ℕ)
    (d:fs4 M n m q l)
    (t:q<=c)(x:a+c-1<=w)(g:a+c=1->w=0)
    (o:w%4=(2*a+2*M)%4)
    (y:f+12*n+8*m=a+11*M+b)
    (v:2*a+10*M+j=5*w+12*n+8*m)
    (p:a+n<=A)
    (k:2*M+A+j=b+(4*n+2*m+w+s))
    (z:2*a+min (a+c) (w+M)<=4*r)
    (u:min (a+4*min (a+l) (c+min s (r-1))) (c+4*w)<=f):
    a<=n+b:=by
 by_contra! h
 rcases d with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
 ·by_cases e:a+c=1
  ·have:=g e;lia
  lia
 ·lia
 ·lia
 ·lia
private lemma iaG{x:F}{p q:F[X]}{i j:ℕ}(e:(X-C x)^i∣p)(f:(X-C x)^j∣q):
  (X-C x)^min i j∣p+q:=
 dvd_add ((pow_dvd_pow _ (min_le_left i j)).trans e) ((pow_dvd_pow _ (min_le_right i j)).trans f)
private lemma u8G{x:F}{p q:F[X]}{i j:ℕ}(e:(X-C x)^i∣p)(f:(X-C x)^j∣q):
 (X-C x)^(i+j)∣p*q:=by rw[pow_add];exact mul_dvd_mul e f
private lemma k3W{x:F}{p:F[X]}{i:ℕ}(e:(X-C x)^i∣p)(k:ℕ):
 (X-C x)^(k*i)∣p^k:=by rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd e k
private lemma nxw(a c W M U:F[X])(x:F)(μ:F)(f:μ≠0)
    (d:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
    ∃ r:ℕ,2*a.rootMultiplicity x+min (a.rootMultiplicity x+c.rootMultiplicity x)
        (W.rootMultiplicity x+M.rootMultiplicity x)<=4*r/\(X-C x)^(r-1)∣U.derivative:=by
 by_cases e:U=0
 ·refine⟨2*a.rootMultiplicity x+min (a.rootMultiplicity x+c.rootMultiplicity x)
        (W.rootMultiplicity x+M.rootMultiplicity x),by omega,?_⟩
  rw[e,derivative_zero];exact dvd_zero _
 have b:=u8G (k3W (pow_rootMultiplicity_dvd a x) 2)
   (iaG (dvd_mul_of_dvd_right (u8G (pow_rootMultiplicity_dvd a x) (pow_rootMultiplicity_dvd c x)) (C μ))
    (u8G (pow_rootMultiplicity_dvd W x) (pow_rootMultiplicity_dvd M x)))
 rw[<-d,<-le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr f) (pow_ne_zero 4 e)),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr f) (pow_ne_zero 4 e)),
   u08 _ f,zero_add,uiK _ e] at b
 refine⟨U.rootMultiplicity x,b,?_⟩
 by_cases g:U.derivative=0
 ·rw[g];exact dvd_zero _
 exact(le_rootMultiplicity_iff g).mp (u6n U x g)
lemma l7Z[IsAlgClosed F](a c W M P V u l n m H d v:F[X])(μ:F)(x:F)
  (D:μ≠0)(dn:d≠0)(o:a≠0)(G:W≠0)(pn:P≠0)
  (j:M≠0)(g:n≠0)(s:m≠0)(hn:H≠0)(w:∀ y,m.rootMultiplicity y<=1)
  (t:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (S:P=a*V^4+c*W^4)(f:(a*c).derivative=W)
  (b:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u)(ud:u.derivative=0)(ld:l.derivative=0)
  (tr:Finset F)(T:∀ y∈tr,16<=(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (z:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (bd:(H*m).derivative≠0)
  (q N:ℕ)(Q:fs4 (M.rootMultiplicity x) (n.rootMultiplicity x) (m.rootMultiplicity x) q N)
  (cq:q<=c.rootMultiplicity x)(lp:(X-C x)^N∣l)
  (lo:a.rootMultiplicity x+c.rootMultiplicity x-1<=W.rootMultiplicity x)
  (wa:a.rootMultiplicity x+c.rootMultiplicity x=1->W.rootMultiplicity x=0)
  (wb:W.rootMultiplicity x%4=(2*a.rootMultiplicity x+2*M.rootMultiplicity x)%4):
  a.rootMultiplicity x<=n.rootMultiplicity x+(H*m).rootMultiplicity x:=by
 obtain⟨U,md,form⟩:=ehP a c M W d v μ D G dn f t
 obtain⟨A,rel,ae⟩:=ehR a c M W P V n m H U μ D j md S f b form
 have dl:=ehQ a c M W V n m U A u l rel f vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn s
 have k:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero o g)) bd
  rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have i:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H S f b
 have O:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 G) (pow_ne_zero 12 g)) (pow_ne_zero 8 s)
 have R:J≠0:=fun e=>O (by rw[<-i,e,mul_zero])
 have ev:=fvT M B A a n m J W (u+U.derivative) μ D md rfl R G j o g s w ae dl i tr T sz z
 have rn:u+U.derivative≠0:=by
  intro h
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 j) k) R
  rw[ev,h,mul_zero,mul_zero]
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 g) (pow_ne_zero 2 s)) G
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 j) k) R),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 j) k),uiK _ j,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 g) (pow_ne_zero 2 s)),
  uiK _ g,uiK _ s] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr D) (pow_ne_zero 4 k)),
  u08 _ D,uiK _ k,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero o g)) bd),
  uiK _ (mul_ne_zero o g),rootMultiplicity_mul (mul_ne_zero o g)] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) i
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 o) (pow_ne_zero 10 j)) R),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 o) (pow_ne_zero 10 j)),
  rootMultiplicity_mul O,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 G) (pow_ne_zero 12 g)),
  uiK _ o,uiK _ j,uiK _ G,
  uiK _ g,uiK _ s] at jo
 have pr:=congrArg (fun p:F[X]=>p.rootMultiplicity x) b
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero pn (pow_ne_zero 12 g)) (pow_ne_zero 7 s)),
   rootMultiplicity_mul (mul_ne_zero pn (pow_ne_zero 12 g)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero o (pow_ne_zero 11 j)) hn),
   rootMultiplicity_mul (mul_ne_zero o (pow_ne_zero 11 j)),
   uiK _ g,uiK _ s,uiK _ j] at pr
 have pb:P.rootMultiplicity x+12*n.rootMultiplicity x+8*m.rootMultiplicity x=
    a.rootMultiplicity x+11*M.rootMultiplicity x+B.rootMultiplicity x:=by
  rw[show B=H*m from rfl,rootMultiplicity_mul b0]
  clear*-pr;omega
 obtain⟨r,ro,rd⟩:=nxw a c W M U x μ D form
 have pu:(X-C x)^min ((u+U.derivative).rootMultiplicity x) (r-1)∣u:=by
  have h:=iaG (pow_rootMultiplicity_dvd (u+U.derivative) x) rd
  rwa[add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
 have pv:=iaG (u8G (pow_rootMultiplicity_dvd a x) lp) (u8G (pow_rootMultiplicity_dvd c x) pu)
 rw[<-vp] at pv
 have pf:=iaG (u8G (pow_rootMultiplicity_dvd a x) (k3W pv 4))
   (u8G (pow_rootMultiplicity_dvd c x) (k3W (pow_rootMultiplicity_dvd W x) 4))
 rw[<-S,<-le_rootMultiplicity_iff pn] at pf
 exact nTo _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q cq lo wa wb pb jo (by clear*-ao;omega) eq ro pf
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ (uj9 ujo)
open Ef (HV)
open scoped Classical BigOperators
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma hV3{D:kA}(S:pX D)
  (j:D.gj 1=0)
  (R T:E)
  (e:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(o:H≠0)(A:uog D=uof D*H)
  (h:ℕ)(N:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (J:D.n1+h<=424000)(P:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (f:(ufV D 3).card=D.n3)(G:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (bd:(H*uhp (ufV D 1)).derivative≠0)
  (x:L)(y:K)(q g:ℕ)
  (s:fs4 ((jF.map ι).rootMultiplicity x) ((uhp (ufV D 0)).rootMultiplicity x)
      ((uhp (ufV D 1)).rootMultiplicity x) q g)
  (Q:q<=((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x)
  (lp:(X-C x)^g∣((D.ahV y 0).comp (X^2)).map ι):
  ((D.gj 2).map ι).rootMultiplicity x<=(uhp (ufV D 0)).rootMultiplicity x+
   (H*uhp (ufV D 1)).rootMultiplicity x:=by
 have b:∀ p:K[X],p≠0->p.map ι≠0:=
  fun p F=>(Polynomial.map_ne_zero_iff ι.injective).mpr F
 have O:=u1L S j R T e y x
 dsimp only at O
 obtain⟨par,lo,one,_⟩:=O
 obtain⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S j R T e
 obtain⟨d,v,dn,form⟩:=nform y
 obtain⟨_,aRY,wn,_,_,res⟩:=uoi S j y
 let c:=(D.gj 0+D.gj 2*C (y^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.ahV y 2).comp (X^2)).map ι
 let l:=((D.ahV y 0).comp (X^2)).map ι
 let M:=jF.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have w:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have B:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have i:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,aRY]
 have V:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have U:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have z:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul o w,urI,utz,boz]
  have B:=u5z D o A
  omega
 have r (x:L)(hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero o w)]
  exact(G x hx).trans (Nat.le_add_right _ _)
 have k:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[f]
  unfold n m M a
  rw[natDegree_mul o w,urI,urI,u3S,utz,boz]
  have aa:=dOc D
  have B:=u5z D o A
  omega
 exact l7Z a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (b d dn) (biA D) (b _ wn) (cfh D) aPg nn w o
  md B rr i A rfl V U _ r z k bd q g s Q lp lo one par
lemma mHL{D:kA}(S:pX D)
  (l:D.gj 1=0)
  (R T:E)
  (f:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(M:H≠0)(Q:uog D=uof D*H)
  (h:ℕ)(o:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (m:D.n1+h<=424000)(r:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (c:(ufV D 3).card=D.n3)(w:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (bd:(H*uhp (ufV D 1)).derivative≠0):
  ((D.gj 2).map ι).natDegree<=D.n0+(H*uhp (ufV D 1)).natDegree:=by
 have e:=hV3 S l R T f M Q h o m r c w bd
 let n:=uhp (ufV D 0)
 let B:=H*uhp (ufV D 1)
 have u:n≠0:=ulM _
 have s:B≠0:=mul_ne_zero M (ulM _)
 have P:(D.gj 2).map ι∣n*B:=by
  apply ehN (biA D) (mul_ne_zero u s)
  intro x
  rw[rootMultiplicity_mul (mul_ne_zero u s)]
  by_cases t:∃ i:I,ufu i=x
  ·obtain⟨i,rfl⟩:=t
   have a:∀ p:K[X],p≠0->p.map ι≠0:=
    fun p V=>(Polynomial.map_ne_zero_iff ι.injective).mpr V
   have b:ufu i=ι (BinaryIRSProfile.domain i):=rfl
   have j:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
   have G:(X-C (ufu i))^(2*D.k i)∣((D.ahV (D.y i) 0).comp (X^2)).map ι:=by
    rw[b]
    simpa only[Fin.val_zero,Nat.sub_zero] using
     u8D (D.upQ i 0).1
   have d:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
    have g:=u2U D l i
    have v:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
     rw[<- map_pow];ring
    rw[v] at g
    have U:=_root_.map_dvd (Polynomial.mapRingHom ι) g
    rw[b]
    simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
     Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using U
   have q:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
    a _ (uoi S l (D.y i)).2.2.2.1
   have A:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
    (Polynomial.le_rootMultiplicity_iff q).mpr d
   by_cases J:D.k i=0
   ·refine e (ufu i) (D.y i) 0 0 ?_ ?_ ?_
    ·rw[j,uxS,uxS,J]
     exact Or.inr (Or.inl (by decide))
    ·omega
    ·rw[pow_zero];exact one_dvd _
   by_cases N:D.k i=1
   ·refine e (ufu i) (D.y i) 1 2 ?_ ?_ ?_
    ·rw[j,uxS,uxS,N]
     exact Or.inr (Or.inr (Or.inl (by decide)))
    ·omega
    ·exact(pow_dvd_pow _ (by omega)).trans G
   refine e (ufu i) (D.y i) 3 4 ?_ ?_ ?_
   ·rw[j,uxS,uxS,ite_eq_right J,ite_eq_right N]
    exact Or.inr (Or.inr (Or.inr (by decide)))
   ·omega
   ·exact(pow_dvd_pow _ (by omega)).trans G
  push Not at t
  have O (k:ℕ):x∉ufV D k:=by
   intro h
   obtain⟨i,_,he⟩:=Finset.mem_map.mp h
   exact t i he
  refine e x 0 0 0 ?_ ?_ ?_
  ·rw[u5P x t,uqa,uqa,ite_eq_right (O 0),ite_eq_right (O 1)]
   exact Or.inl (by decide)
  ·omega
  ·rw[pow_zero];exact one_dvd _
 have z:=natDegree_le_of_dvd P (mul_ne_zero u s)
 rw[natDegree_mul u s,show n=uhp (ufV D 0) from rfl,urI,u3S] at z
 exact z
lemma lYu{D:kA}(S:pX D)
  (e:D.gj 1=0)(cap: ∀ i,D.k i<=3)
  (R T:E)
  (a:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (bound:D.W_F-5242874<=434716)
  (h:ℕ)(b:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (f:D.n1+h<=424000)
  (j:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3):
  ((D.gj 2).map ι).natDegree<=D.n0+D.n1+h /\
  3*(D.W_F-5242874)<=3*D.n0+4*(D.n1+h)+4:=by
 obtain⟨H,hn,eq⟩:=hUE S e cap R T a
 have n:H.natDegree<=h:=by
  have d:=u5z D hn eq
  omega
 have g:(ufV D 3).card=D.n3:=by
  rw[ufV,Finset.card_map]
  unfold kA.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have s:Disjoint (ufV D 1) (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h m
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp m
  have:=(utL D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have r (x:L)(m:x∈ufV D 3):16<=H.rootMultiplicity x:=by
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp m
  have o:=(Finset.mem_filter.mp hi).2
  have q:=(cMF S e cap R T a i).1
  have p:=cME D hn eq i
  simp[u1M,o] at q p
  omega
 have l:(H*uhp (ufV D 1)).natDegree<=D.n1+h:=by
  rw[natDegree_mul hn (ulM _),urI,utz];omega
 by_cases c:(H*uhp (ufV D 1)).derivative=0
 ·obtain⟨ad,low⟩:=lPG S e R T a hn eq bound c
  clear*-l ad low b;omega
 have low:=mHM S e R T a hn eq (by clear*-l f;omega) c
 have ad:=mHL S e R T a hn eq h b f j g r c
 clear*-l ad low b;omega
end ProximityPrize.SubmissionBinaryLower.umy
end
end UnitZInterior65
end ProofsZInterior65
section ProofsZ45OuterSecond72
section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.flu
section
open LG BE
open KW (qJ)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:= ![14945249,70597621396,1350406104,74026885854015584,427260354665379105896,11957074327995570078,11403167500216,1356146086456]
private lemma ecw:
  oN 1048575 2008 7440 2009 = ![2019045,2702828240,0,2834116770343880,4268888385330469250,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ecx:
  oN 1048575 2008 7440 7441 = ![12929217,54247937212,0,56883018459572956,287752906922730383498,0,0,0]:=by
 apply Iq 1048575 2008 7440 2009 2716 0 2008 0 2009 0 0 (by decide) _ _ ecw
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
lemma cpR:
  oN 1048575 2008 7440 9449=umw:=by
 apply Iq 1048575 2008 7440 7441 1004 1 2007 2 2007 2 (-2) (by decide) _ _ ecx
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
def umg:Fin 8->ℕ:= ![14929778,70487215814,1348390072,73911117343863840,426365532996965599422,11932861021350780522,11380075865672,1353447290280]
private lemma ecj:
  oN 1048575 2007 7436 2008 = ![2017036,2698794168,0,2829886745313516,4260394495069498338,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma eck:
  oN 1048575 2007 7436 7436 = ![12913746,54147611790,0,56777819751177180,287029471076396815140,0,0,0]:=by
 apply Iq 1048575 2007 7436 2008 2714 0 2007 0 2008 0 0 (by decide) _ _ ecj
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma ecl:
  oN 1048575 2007 7436 7437 = ![12915753,54162535842,0,56793468736990059,287145836934901383384,0,0,0]:=by
 rw[show (7437:ℕ)=7436+1 by decide,Xp,eck]
 decide+kernel
private lemma ecm:
  oN 1048575 2007 7436 9443 = ![14929777,70487206371,1348388065,73911107442172122,426365439495290706348,11932841148655502496,11380056913571,1353443262231]:=by
 apply Iq 1048575 2007 7436 7437 1003 1 2007 2 2005 2 (-2) (by decide) _ _ ecl
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
lemma cpJ:
  oN 1048575 2007 7436 9444=umg:=by
 rw[show (9444:ℕ)=9443+1 by decide,Xp,ecm]
 decide+kernel
lemma cpL(t n₀ n₁ v E z r B F:ℤ)(l:0<=F)(g:F<=n₁)
  (e:0<=n₀)(f:0<=n₁)(n:0<=v)(j:0<=E)(m:0<=r)(k:0<=B)
  (b:t<=434716)(h:z<=t)(a:z<=r+n₀+v+E+F+B)
  (c:(8388608+160*v<=12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))))
  (d:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -1686044766675328493388+6036336696833954*t+12659569461310204*n₀+6328167756189996*n₁-6553155694793666*v+590331605817642*E-815105629930568*z+813946626185768*r+11159805861666*F /\
  0 < -1686365221103160565318+6036336144432168*t+12659696421691772*n₀+6328295295973212*n₁-6552684925789762*v+589793527196510*E-815155520363232*z+812897420599832*r+11113099939452*F /\
  0 < -1686539419554130423962+6036286253999504*t+12659824423595516*n₀+6328423297876956*n₁-6552684925789762*v+589855588725598*E-815055664904720*z+812747637486360*r+11105789807420*F /\
  0 < -3372089529180726168562+12072673378738130*t+25319138891309430*n₀+12656335496728518*n₁-13106311373379324*v+1180663210174916*E-1630211257845104*z+1627893250357512*r+22319611695696*F /\
  0 < -3372730438036390312422+12072672273934558*t+25319392812072566*n₀+12656590576294950*n₁-13105369835371516*v+1179587052932652*E-1630311038710432*z+1625794839185640*r+22226199851268*F /\
  0 < -3373078834938330029710+12072572493069230*t+25319648815880054*n₀+12656846580102438*n₁-13105369835371516*v+1179711175990828*E-1630111327793408*z+1625495272958696*r+22211579587204*F:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw ucq ucZ Sf
open uck ucz ucK ujb LA Sc
open udD (G_val)
open lY lY.kA lY.pX
open ucb ubQ ujV uoj
open LG MX BE sY
open KW (qJ)
open udj (regular three)
open ucg (count ueQ)
open Fl (ji Ec)
open ubx (linePow udz)
open Og (aax)
open uzs
open ueX (GJ)
open BetaKernel.Table.bOl (tax exceptional avd u0L)
open Fa Fe.Gl
section
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
abbrev Fx:Do:=⟨3310,2008,858,7440,0,404319960,0,49,442,0⟩
def u7Y(q:ℕ):aax:=
 ⟨true,1426,10988734088,98,89,427757,14659449036,(if q=1 then 25646085972 else 43963528096),0,0⟩
lemma cpQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 2452 15472 16826660791 463916079 q (404404296*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
def uiF(q:ℕ)(c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG(q:ℕ)(c:Fin 3):ℕ:= ![0,0,37*q] c
private lemma niy:
  rankKerD 2451 2007=8473326318/\tH 2451 2007=20386117976198:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niz:
  rankKerD 2452 2007=8481156070/\tH 2452 2007=20410249547006:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niA:
  rankKerD 2452 2008=8484262238/\tH 2452 2008=20421429963982:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niB:
  rankKerD 2500 2007=8861705806/\tH 2500 2007=21591867813070:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niC:
  rankKerD 2501 2008=8872982815/\tH 2501 2008=21628755189662:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niG:
  rankKerD 2892 2007=12315782250/\tH 2892 2007=33052425811526:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niH:
  rankKerD 2894 2008=12339569005/\tH 2894 2008=33137148330320:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niI:
  rankKerD 3307 2007=16644843130/\tH 3307 2007=49084432661846:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niJ:
  rankKerD 3308 2007=16656109722/\tH 3308 2007=49128356994214:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma niK:
  rankKerD 3310 2008=16684982909/\tH 3310 2008=49241815843696:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def ukW(c:Fin 6):ℤ×ℤ×ℤ:=
 ![(3106168,8481156070,-11180416976),
  (10935920,8473326318,-35311987784),
  (11277009,8861705806,-36887376592),
  (28873187,16656109722,-113458849482),
  (23786755,12315782250,-84722518794),
  (40139779,16644843130,-157383181850)] c
def ukY:Fin 6->ℤ:= ![0,0,0,3162588,0,0]
def ukw:Fin 6->ℤ:= ![0,0,403172,0,1082900,0]
def ukx:Fin 6->ℤ:= ![0,0,974340745,0,11751349246,0]
def umj:ℕ:=14525872
lemma bWt:
  (∑ i:Fin 1004,(Fx.J+3*Fx.s+2*i.val+1))=umj:=by
 have c (a:ℕ):(∑ i:Fin 1004,(a+2*i.val+1))=1004*(a+1)+2*(1004*1003/2):=by
  have d (i:Fin 1004):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[d,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have b:(∑ i∈Finset.range 1004,if h:i<1004 then (⟨i,h⟩:Fin 1004).val else 0) =
    ∑ i∈Finset.range 1004,i:=by
   apply Finset.sum_congr rfl
   intro i e
   simp[Finset.mem_range.mp e]
  rw[b,Finset.sum_range_id]
  omega
 rw[c]
 decide
private lemma uxM(n:ℕ)(a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private lemma u81(s J T H a d:ℕ):
  usa s J T H a d =
   (∑ i∈Finset.range a,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range a,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private lemma fwm:
  (∑ i∈Finset.range 442,(((((2008:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=1082900:=by
 have h:=uxM 442 2009 2 0
 have a:(∑ i∈Finset.range 442,(((((2008:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 442,((2009:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[a]
 generalize (∑ i∈Finset.range 442,((2009:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private lemma fwo:
  (∑ i∈Finset.range 442,
   (((((2008:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7440+2008:ℕ):ℤ)+5*i+1)))) =
   11751349246:=by
 have h:=uxM 442 18983041 30952 12
 have a:(∑ i∈Finset.range 442,
   (((((2008:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7440+2008:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 442,((18983041:ℤ)+(30952:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[a]
 generalize (∑ i∈Finset.range 442,((18983041:ℤ)+(30952:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private lemma fwn:
  (∑ i∈Finset.range 49,(((((2008:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=403172:=by
 have h:=uxM 49 8036 8 0
 have a:(∑ i∈Finset.range 49,(((((2008:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 49,((8036:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[a]
 generalize (∑ i∈Finset.range 49,((8036:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private lemma fwp:
  (∑ i∈Finset.range 49,
   (((((2008:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((7440+2008:ℕ):ℤ)+5*i+1)))) =
   974340745:=by
 have h:=uxM 49 18983041 36979 18
 have a:(∑ i∈Finset.range 49,
   (((((2008:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((7440+2008:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 49,((18983041:ℤ)+(36979:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[a]
 generalize (∑ i∈Finset.range 49,((18983041:ℤ)+(36979:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def al4:Fin 6->ℤ:= ![0,0,0,42999221837,0,0]
def uie(q H:ℕ)(n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*Fx.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(Fx.s:ℤ)*H+1)-al4 c*q +
  ukw c*(T+1)+ukx c*H)
lemma bWs(q H:ℕ)(n:Fin 6->ℕ):
  uxv Fx q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have d:bcA Fx q H c =
   (ukW c).1*(q*Fx.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c<;>
   norm_num[bcA,ukW,Fx,Do.base,bOm,bhg,aAS,
    niy.1,niy.2,
    niz.1,niz.2,
    niA.1,niA.2,
    niB.1,niB.2,
    niC.1,niC.2,
    niG.1,niG.2,
    niH.1,niH.2,
    niI.1,niI.2,
    niJ.1,niJ.2,
    niK.1,niK.2]<;>
   ring
 have e:ay7 Fx q H c =
   ukY c*(q*Fx.seed+(Fx.s:ℤ)*H+1)-al4 c*q:=by
  fin_cases c
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice]
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice,Do.base,bhg,aAS]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice]
  ·change (Fintype.card (DG.aap 3310 2008 858 7440 q
    (q*404319960+2008*H)):ℤ)=3162588*((q:ℤ)*404319960+2008*H+1)-42999221837*q
   have b:=DG.uvV 3310 2008 858 7440 q (q*404319960+2008*H) (by decide) (by decide) (by omega)
   rw[show DG.usd 3310 2008 858 7440=257995331022 by decide] at b
   generalize Fintype.card (DG.aap 3310 2008 858 7440 q (q*404319960+2008*H))=nn at b ⊢
   clear*-b
   zify at b
   norm_num at b ⊢
   linarith only[b]
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice]
  ·simp[ay7,al4,ukY,DG.aap,DG.Slice]
 have f:unv Fx q H c =
   ukw c*(q*Fx.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 2008 (7440+2008) (q*404319960) H 49 4 =
    403172*((q:ℤ)*404319960+1)+974340745*H
   rw[u81,fwn,fwp]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 2008 (7440+2008) (q*404319960) H 442 1 =
    1082900*((q:ℤ)*404319960+1)+11751349246*H
   rw[u81,fwm,fwo]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[d,e,f]
 ring
def unW(n:Fin 6->ℤ):ℤ:=
 2*((Fx.base:ℤ)*GJ+(∑ c,n c*aAS Fx c) +
  ((Fx.b:ℤ)+Fx.lI)*n 5)-1
def ukX(q H h:ℕ)(a:Profile):ℤ:=
 let W:=unW a.afE
 let T:ℤ:=q*Fx.seed
 agk umw W T q h a.tau 1 -
  agk umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.afE
def ukQ(q H h:ℕ):ℤ:=
 let T:ℤ:=q*Fx.seed
 2008*(umU umw T q h -
     umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(Fx.s:ℤ)*H+1)
def uf6(q H h:ℕ)(a:Profile)(r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV(a:Profile)(r:ℤ):Prop:=
 let W:=unW a.afE+2008*r
 1048575*((Fx.J:ℤ)+Fx.s)+a.tau*Fx.s<=W /\
 1048575*((Fx.J:ℤ)+Fx.s-5)+a.tau*(Fx.s-1)<=W-a.wf /\
 ∀ q:ℕ,q=1\/q=2 -> ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
lemma bWr(a:Profile)(r B:ℤ)(w:0<=B)(p:a.wf<=5677590)
  (A:0<=a.wf-5242874)(l:0<=a.n0)(m:0<=a.n1)(z:0<=a.n3)
  (s:0<=a.e2)(_hf:0<=a.e1)(y:0<=r)(g:a.e1<=a.n1)
  (v:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (o:a.tau<=a.wf-5242874)
  (n:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
  (j:(a.wf-5242874)+2*(a.n0+a.n1)<=537680)
  (h:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<337685001+1053*a.n3)
  (f:(8388608+160*a.n3<=12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))))
  (u:a.e2+3*a.n3<=299640):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have e:a.wf=t+5242874:=by dsimp[t];omega
 have b:unW a.afE =
   10839081415-1716*(a.n0+a.n1)-832*a.e2+98*a.e1:=by
  unfold unW Profile.afE Fx Do.base aAS GJ
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[b]
  change 1048575*((7440:ℤ)+2008)+a.tau*2008<=_
  lia
 ·
  dsimp only
  rw[b,e]
  change 1048575*((7440:ℤ)+2008-5)+a.tau*(2008-1)<=_
  lia
 ·have k:=cpL t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf g l m z s y w
   (by omega) o (by omega) f v
  obtain⟨c0,c1,c2,c3,c4,c5⟩:=k
  intro q x c
  rcases x with rfl | rfl<;>fin_cases c
  ·have d:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -1686044766675328493388+6036336696833954*t+12659569461310204*a.n0+6328167756189996*a.n1-6553155694793666*a.n3+590331605817642*a.e2-815105629930568*a.tau+813946626185768*r+11159805861666*a.e1:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[d];exact c0
  ·have d:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -1686365221103160565318+6036336144432168*t+12659696421691772*a.n0+6328295295973212*a.n1-6552684925789762*a.n3+589793527196510*a.e2-815155520363232*a.tau+812897420599832*r+11113099939452*a.e1:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[d];exact c1
  ·have d:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -1686539419554130423962+6036286253999504*t+12659824423595516*a.n0+6328423297876956*a.n1-6552684925789762*a.n3+589855588725598*a.e2-815055664904720*a.tau+812747637486360*r+11105789807420*a.e1:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[d];exact c2
  ·have d:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -3372089529180726168562+12072673378738130*t+25319138891309430*a.n0+12656335496728518*a.n1-13106311373379324*a.n3+1180663210174916*a.e2-1630211257845104*a.tau+1627893250357512*r+22319611695696*a.e1:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[d];exact c3
  ·have d:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -3372730438036390312422+12072672273934558*t+25319392812072566*a.n0+12656590576294950*a.n1-13105369835371516*a.n3+1179587052932652*a.e2-1630311038710432*a.tau+1625794839185640*r+22226199851268*a.e1:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[d];exact c4
  ·have d:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -3373078834938330029710+12072572493069230*t+25319648815880054*a.n0+12656846580102438*a.n1-13105369835371516*a.n3+1179711175990828*a.e2-1630111327793408*a.tau+1625495272958696*r+22211579587204*a.e1:=by
    unfold uf6 ukX ukQ umU
     agk uie uiF uiG
    rw[b,e,Fin.sum_univ_six]
    simp only[Profile.afE,al4,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[d];exact c5
end
section
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] rankKerD tH
section
noncomputable def ulZ {a c:I->K}{q:ℕ}(f:Model a c q):ℕ:=
 2*(Fx.base*GJ+(∑ i,abw Fx f i) +
  (Fx.b+Fx.lI)*(three f).card)-1
def u3c{b c:I->K}{q:ℕ}(f:Model b c q)
  (d:K[X][X])(a:K[X]):Prop:=
 let S:=Fx.s
 let J:=Fx.J
 let T:=q*Fx.seed
 let H:=mixed q f.F
 let W:=ulZ f+2008*a.natDegree
 let R:= ↥(bhi f)
 let E:= ↥(bcq f)
 (∑ i,Fintype.card (FC (primary Fx f i) S q T)) +
  (∑ i:R,Fintype.card (DG.aap (bcB Fx f i.val) S (abw Fx f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>abw Fx f e.val)) +
  Fintype.card (uwS 1004 J S (T+S*H) a.natDegree) +
  Fintype.card (SU wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (TS d)) <
 Fintype.card (SU wY W S q T J d.natDegree (TS d)) +
  (∑ i,Fintype.card (FC (primary Fx f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>abw Fx f e.val) (fun e=>aOW f e.val))
def u3b{b c:I->K}{q:ℕ}(f:Model b c q)
  (d:K[X][X])(a:K[X]):Prop:=
 ∀ u:afD K wY (ulZ f+2*1004*a.natDegree) Fx.s q (q*Fx.seed),
  (alI (ajt d) (source q (q*Fx.seed) u)).natDegree<=Fx.J ->
  u0J f.F a 1004 Fx.J (q*Fx.seed+Fx.s*mixed q f.F) u=0 ->
  umZ (a^(2*1004))∣resultant f.F (source q (q*Fx.seed) u) 1 Fx.s
private lemma eci(q H h:ℕ)(x:q=1\/q=2)(w:H<=42*q)
  (t:h+5*q<=H)(a:Profile)(r:ℤ)
  (b: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have f:0<uf6 q (5*q) 0 a r:=b 0
 have g:0<uf6 q (42*q) 0 a r:=b 1
 have j:0<uf6 q (42*q) (37*q) a r:=b 2
 have d:37*(q:ℤ)*uie q H a.afE =
   (42*(q:ℤ)-H)*uie q (5*q) a.afE +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.afE +
   h*uie q (42*q) a.afE:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have u:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have o:=bNd umw q H h (unW a.afE)
   (q*Fx.seed) a.tau 1 0
  have p:=bNd umg q H h (unW a.afE-a.wf)
   (q*Fx.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at o p
  linear_combination o-p-2*d
 have n:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have v:37*(q:ℤ)*uf6 q H h a r =
   (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
   h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination u+r*n
 have y:0<q:=by omega
 have k:0<=42*(q:ℤ)-H:=by omega
 have l:0<=(H:ℤ)-5*q-h:=by omega
 have m:0<=(h:ℤ):=by omega
 by_contra! s
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) s
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e f;have:=mul_nonneg l g.le;have:=mul_nonneg m j.le;omega
 ·have:=mul_nonneg k f.le;have:=mul_pos e g;have:=mul_nonneg m j.le;omega
 ·have:=mul_nonneg k f.le;have:=mul_nonneg l g.le;have:=mul_pos e j;omega
private lemma ecE{a b:I->K}{q:ℕ}(f:Model a b q)
  (cap: ∀ i,f.k i<=3):
  (ulZ f:ℤ)=unW (fun c=>aEQ f c):=by
 exact ejx Fx (by decide) (abw Fx f) (aza f) (aEQ f) (three f)
  (fun i=>(b9L Fx f i (cap i)).2.1) (cum f (aAS Fx))
  (cM1 f cap).2.2.2.2.2.symm
lemma bWw{M N:I->K}{q:ℕ}(G:q=1\/q=2)
  (f:Model M N q)(height:mixed q f.F<=42*q)
  {z:K}{P:K[X]}{Az:Finset I}(c:Hz f z P Az)
  (cap: ∀ i,f.k i<=3)(d:K[X][X])(V:IsReduced ((f.F.coeff 1).coeff 4) d)
  (o:K[X])(n:uxV (agi c d.natDegree) o.natDegree):
  u3c f d o:=by
 let p:=Fx
 let H:=mixed q f.F
 let h:=TS d
 let tau:=d.natDegree
 let r:=o.natDegree
 let W:=ulZ f+2008*r
 let T:=q*p.seed
 let a:=agi c tau
 have C:(W:ℤ)=unW a.afE+2008*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- bNc c cap tau,ecE f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,agi,c.weight]
 have R:a.tau=(tau:ℤ):=rfl
 have u:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W /\
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have Q:=n.1
  have O:=n.2.1
  rw[<- C,R] at Q
  rw[<- C,aW,R] at O
  dsimp only[p,Fx] at Q O ⊢
  omega
 obtain⟨wle,Q,O⟩:=u
 have v:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d V).2.2
 have e:H<=T/\q*(p.J+p.s)+h*p.s<=T+1 /\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,Fx,H,h] at *
  rcases G with rfl | rfl<;>omega
 obtain⟨hT,ss,cs⟩:=e
 have U:=eci q H h G height v a r (n.2.2 q G)
 have B:=(ufl 1048575 W p.s q T p.J tau h (by decide) Q ss).1
 have x:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) O cs).2
 have w:ag4 1048575 W p.s q T p.J tau h 1 =
   agk umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change ag4 1048575 W 2008 q (q*404319960) 7440 tau h 1 =
   agk umw W ((q:ℤ)*404319960) q h tau 1
  have S:((q*404319960:ℕ):ℤ)=(q:ℤ)*404319960:=by push_cast;rfl
  rw[<- S]
  exact(ufm 1048575 W 2008 q (q*404319960) 7440 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>agk m W (q*404319960:ℕ) q h tau 1) cpR)
 have t:ag4 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   agk umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change ag4 1048575 (W-f.WF) 2007 q (q*404319960-H) 7436 tau h 2 =
   agk umg ((W:ℤ)-f.WF) ((q:ℤ)*404319960-H) q h tau 2
  have S:((q*404319960-H:ℕ):ℤ)=(q:ℤ)*404319960-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- S]
  exact(ufm 1048575 (W-f.WF) 2007 q (q*404319960-H) 7436 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>agk m (W-f.WF:ℕ) (q*404319960-H:ℕ) q h tau 2) cpJ)
 rw[w] at B
 rw[t] at x
 have l: ∀ i:I,primary p f i<=5500:=by
  intro i;have wa:=cap i;unfold uoj.primary abw;dsimp only[p,Fx,Do.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have D:=dsw p f cap H hT (by decide)
  (fun i=>by have:=l i;dsimp only[p,Fx] at *;rcases G with rfl | rfl<;>omega)
  (fun i=>by have:=l i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,Fx] at *;rcases G with rfl | rfl<;>omega)
 have de:uxv p q H (aEQ f)<=uie q H a.afE:=
  le_of_eq ((bWs q H (aEQ f)).trans
   (congrArg (uie q H) (bNc c cap tau)))
 have g:=le_trans D de
 let b:=Fintype.card (uwS 1004 p.J p.s (T+p.s*H) r)
 have y:(b:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[b,T,p]
  rw[dsf,bWt]
  push_cast;rfl
 have A:agk umw W ((q:ℤ)*p.seed) q h tau 1 -
   agk umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.afE-2*(b:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU agk
  rw[C,<- aW,<- R,y]
  ring
 have j:0 < agk umw W ((q:ℤ)*p.seed) q h tau 1 -
   agk umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.afE-2*(b:ℤ):=A.symm ▸ U
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2008*o.natDegree-f.WF) (Fx.s-1) q
   (q*Fx.seed-mixed q f.F) (Fx.J-4) d.natDegree (TS d) (by decide:1<wY),
  uf2 wY (ulZ f+2008*o.natDegree) Fx.s q
   (q*Fx.seed) Fx.J d.natDegree (TS d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,b,Fx] at B x g j ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[B,x,g,j]
end
section
def u3a(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=15472 /\
  E.card<=2097152*(42*q)+10000000000000000*q /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=404404296*q) /\
  tG Q wY<=16826660791 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(2452:ℤ)*((Az z).card-(GJ:ℤ))<=463916079)
private lemma fub{c e:I->K}{q:ℕ}{f:Model c e q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(a:GJ<=Az.card):
  ulZ f < ∑ i,if i∈Az then 2*primary Fx f i else 2*abw Fx f i:=by
 exact ea9 f.k (abw Fx f) Az Fx.base (Fx.b+Fx.lI) GJ
  (uld.upI d) (by decide) a
private lemma fq7(w k g f e wf c a b h:ℤ)
  (l:w+1716*k <=
    2*(2452*(GJ:ℤ)+858*k+49*e+442*f +
     858*g)-1+2008*(wf-1048574))
  (j:(2*2452)*c+2*858*g+2008*b<=a)
  (d:h=wf-1048574-b)
  (n:h<=86000)(m:f<=299640)(o:e<=268840):
  w-a+2*2452*(c-(GJ:ℤ))<=463916079:=by
 linarith only[l,j,d,n,m,o]
private lemma ecp(a r u e:ℕ)
  (z:a=Fx.b*r+Fx.u*u+Fx.v*e):a=858*r+49*u+442*e:=by
 dsimp only[Fx] at z
 simpa only[Nat.zero_mul,Nat.add_zero] using z
private lemma ftp(w d a c b wf:ℕ)(m:wf<=5677590)
  (f:c+3*a<=299640)(k:a<=99880)(j:b<=268840)
  (h:w+2*858*d <=
   2*(2452*1476421+(858*d+49*b+442*c)+(858+0)*a)-1 +
   2008*(wf-1048574)):w<=16826660791:=by
 have g:wf-1048574<=4629016:=by omega
 have n:1<=2*(2452*1476421+(858*d+49*b+442*c)+(858+0)*a):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have l:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ g))
 have e:=Nat.add_le_add_right l 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel n] at e
 norm_num at e
 linarith only[e,f,k,j,Nat.zero_le a]
private lemma ftq(w a d c b wf:ℕ)(e:1048574<=wf)
  (h:w+2*858*a <=
   2*(2452*1476421+(858*a+49*b+442*c)+(858+0)*d)-1 +
   2008*(wf-1048574)):
  (w:ℤ)+1716*(a:ℤ) <=
   2*(2452*(1476421:ℤ)+858*(a:ℤ)+49*(b:ℤ)+442*(c:ℤ)+858*(d:ℤ))-1 +
   2008*((wf:ℤ)-1048574):=by
 have f:1<=2*(2452*1476421+(858*a+49*b+442*c)+(858+0)*d):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [e,f] at h
 linarith only[h]
lemma bWu{m n:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model m n q)(H:5242874<=f.WF)(wB:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(l: ∀ i,f.k i<=3)
  (G:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=537680)
  (wa:ujF.aJI f)
  (y:Ef.tM f+3*(three f).card<=299640)
  (wA:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (v: ∀ t∈S,Nonempty (Hz f t (P t) (Az t)))
  (o: ∀ t∈S,GJ<=(Az t).card)
  (wE: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(hz:z∈S)(d:Hz f z (P z) (Az z))
  (s:pX d.D)(wK:d.D.gj 1=0)(wj:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (O:(d.D.f1.map ji).eval (Ec s)/ji (d.D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (wm:(8388608+160*(d.D.n3:ℤ)<=12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
  (p:K[X][X])(wx:IsReduced ((f.F.coeff 1).coeff 4) p)(w:tax d.D=p.natDegree)
  (e:K[X])(pn:e≠0)(wl: ∀ i:I,e.eval (BinaryIRSProfile.domain i)≠0)
  (U:u9X d.D e.natDegree)
  (M:Finset K)(x:M.card<=10000000000000000*q)
  (wk: ∀ t∈S,t ∉ M->IsCoprime e (((ubu f.F t).coeff 1).eval (P t)))
  (r:u3b f p e):
  u3a m n q S P Az:=by
 have wn: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ l i
 obtain⟨c0,c1,_,c3⟩:=ueQ d l
 have wc:Ef.tM f=exceptional d.D:=Ef.uss d
 have wo:(three f).card=count f.k 3:=rfl
 have A:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=537680:=by
  rw[d.weight,c0,c1];exact G
 have V:exceptional d.D+3*d.D.n3<=299640:=by
  rw[<- wc,c3,<- wo];exact y
 obtain⟨B,_,countB,common⟩:=U
 have hZ:=uqc.cNd s wK wn R T O B common
 have wM:5242874<=d.D.W_F:=by rw[d.weight];exact H
 have wz:tax d.D<=e.natDegree+d.D.n0+avd d.D+exceptional d.D+d.D.n3+B.card:=countB
 have N:(d.D.gj 2).natDegree<=d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have wH:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[wH] at h
  have wu:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact wu ▸ h
 have wJ:tax d.D<=d.D.W_F-5242874:=by
  have wq:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain⟨g,gn,_,fact⟩:=VE.u6m (d.D.gj 2) d.D.GV
   have wF:denominator (d.D.gj 2)≠0:=fun h=>d.D.GV (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn wF] at hd
   omega
  exact wq.trans N
 have wh:uxV (agi d p.natDegree) e.natDegree:=by
  apply bWr (agi d p.natDegree) e.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[agi,d.weight];omega
  ·simp only[agi];rw[d.weight];omega
  ·simp only[agi];exact Int.natCast_nonneg _
  ·simp only[agi];exact Int.natCast_nonneg _
  ·simp only[agi];exact Int.natCast_nonneg _
  ·simp only[agi];exact Int.natCast_nonneg _
  ·simp only[agi];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[agi];exact_mod_cast u0L d.D
  ·simp only[agi];omega
  ·simp only[agi,<- w];rw[d.weight] at wJ ⊢;omega
  ·simp only[agi,<- w];unfold exceptional avd at wz;omega
  ·simp only[agi]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact H
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=537680:=by
    exact_mod_cast A
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.aJI at wa
   simp only[agi,d.weight,c0,c1]
   omega
  ·exact wm
  ·simp only[agi];unfold exceptional at V;exact_mod_cast V
 have wi:=bWw hq f height d l p wx e wh
 have hH:mixed q f.F<=q*Fx.seed:=
  height.trans (by simpa only[Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=Fx.seed))
 have wI:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans H
 obtain⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  dss Fx rfl (by decide) (by decide) (ulZ f) 1004
   f wj p wx hH wI e pn wl r
   (by rw[show 2*1004=2008 by decide];exact wi)
 have wL:Q.natDegree<=15472:=qd.trans (by decide:Fx.J+4*Fx.s<=15472)
 let E:=Eold∪M
 have wd:E.card<=2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold M).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) x)
 have wf: ∀ j a,((Q.coeff j).coeff a).natDegree<=404404296*q:=by
  intro j a
  have h2:q*Fx.seed+Fx.s*mixed q f.F<=404404296*q:=by
   change q*404319960+2008*mixed q f.F<=404404296*q;omega
  exact(seed j a).trans h2
 have u:(ex2 f).card=Ef.tM f:=by
  have wy:ujU d.D=ex2 f:=(cM9 d).2
  rw[<- wy,urY]
  exact(Ef.uss d).symm
 have hU:(ex1 f).card<=268840:=by
  have wC:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  clear*-wC G
  omega
 have ws:(∑ i,abw Fx f i)=858*(regular f).card+49*(ex1 f).card+442*(ex2 f).card:=by
  exact ecp _ _ _ _ (dsr Fx rfl f l)
 have c:Fx.base=2452:=by decide
 have wv:wY-1=1048574:=by decide
 have wg:tG Q wY<=16826660791:=by
  unfold ulZ at wt
  rw[ws,c,wv] at wt
  dsimp only[Fx,GJ] at wt
  have wr:(ex2 f).card+3*(three f).card<=299640:=by rw[u];exact y
  exact ftp _ _ _ _ _ _ wB wr wA hU wt
 have we: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain⟨b⟩:=v t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.aed]
   unfold lY.kA.F
   exact b.D.hFvan
  have wD (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow m n q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq wD
   (wk t ht (fun h=>he (Finset.mem_union_right _ h))) (fub b (o t ht))
 have wp: ∀ t∈S,(tG Q wY:ℤ) -
   (∑ i∈Az t,(Da Q (BinaryIRSProfile.domain i) (linePow m n q i):ℤ)) +
   2*(2452:ℤ)*((Az t).card-(GJ:ℤ))<=463916079:=by
  intro t ht
  obtain⟨b⟩:=v t ht
  have hg:G_val f.WF f.k (Az t)<=86000:=by have:=wE t ht;omega
  have C:=uld.uz9 b l
  have W:=dsA Fx rfl rfl b l
   (fun i=>Da Q (BinaryIRSProfile.domain i) (linePow m n q i)) ord
  unfold ulZ at wt
  rw[ws,c,wv] at wt
  dsimp only[Fx,GJ] at wt
  have wG:1048574<=f.WF:=by omega
  have ww:(tG Q wY:ℤ)+1716*((regular f).card:ℤ) <=
    2*(2452*(GJ:ℤ)+858*((regular f).card:ℤ)+49*((ex1 f).card:ℤ)+442*((ex2 f).card:ℤ) +
     858*((three f).card:ℤ))-1+2008*((f.WF:ℤ)-1048574):=
   ftq _ _ _ _ _ _ wG wt
  have wb:((ex2 f).card:ℤ)<=299640:=by rw[u];omega
  change (2*(2452:ℤ))*((Az t).card:ℤ)+2*(858:ℤ)*((three f).card:ℤ) +
   (2008:ℤ)*_<=_ at W
  exact fq7 _ _ _ _ _ _ _ _ _ _ ww W C hg wb (by exact_mod_cast hU)
 exact⟨Q,E,qn,wL,wd,wf,wg,we,wp⟩
lemma bWv{p r:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model p r q)(wf:5242874<=f.WF)(we:f.WF<=5677590)
  (height:mixed q f.F<=42*q)
  (A:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=537680)
  (v:ujF.aJI f)
  (w:Ef.tM f+3*(three f).card<=299640)
  (wd:(three f).card<=99880)
  (O:ujF.aUK f)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (e: ∀ t∈S,Nonempty (Hz f t (P t) (Az t)))
  (b: ∀ t∈S,GJ<=(Az t).card)
  (wh: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(Q:z∈S)(d:Hz f z (P z) (Az z))(W:ami d)
  (s:pX d.D)(y:d.D.gj 1=0)(h:bl6 f z)
  (R T:FractionRing K[X])
  (m:(d.D.f1.map ji).eval (Ec s)/ji (d.D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (M:(8388608+160*(d.D.n3:ℤ)<=12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
  (g:K[X][X])(B:IsReduced ((f.F.coeff 1).coeff 4) g)(n:tax d.D=g.natDegree)
  (wi:1000000<S.card):
  u3a p r q S P Az:=by
 let use(t:K)(ht:t∈S):Hz f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (e t ht).some
 have a:use z Q=d:=by simp[use]
 have wa:ami (use z Q):=a.symm ▸ W
 have wc:(use z Q).D.gj 1=0:=a.symm ▸ y
 obtain⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have wg:2*(f.WF-5242874)<S.card:=by omega
 have wb:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain⟨rho,mon,degree,simple,countSup,points⟩:=
  dsy hq S P Az use Q h₁ sep.symm wa O h wc wg wb g B
 rw[a] at degree countSup points
 have c:=d.caQ h y
 obtain⟨jR,MS,units⟩:=dsz S P Az use z d c rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have o:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at o
 rw[d.weight] at o
 have dr:rho.natDegree<=434716:=by omega
 have cm:rho.natDegree*mixed q f.F<=434716*(42*q):=Nat.mul_le_mul dr height
 have j:434716*(42*q)<=10000000000000000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have H: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i G
  have l:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,G,map_zero]
  exact(points _ l).1 i rfl
 have U:u3b f g rho:=by
  intro u N C
  exact dsx f g B c
   (ulZ f+2*1004*rho.natDegree) Fx.s (q*Fx.seed) Fx.J 1004
   rho mon simple (fun x hx=>(points x hx).2.2) u N C
 have V: ∀ i,f.k i<=3:=fun i=>d.orders ▸ W.orderCap i
 exact bWu hq f wf we height V A v w wd S P Az
  e b wh Q d s y c R T m M g B n rho mon.ne_zero H
  countSup jR (MS.trans (cm.trans j)) units U
