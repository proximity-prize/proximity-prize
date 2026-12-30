import ProximityPrize.SubmissionBinaryLower.ZGlobal60
import ProximityPrize.SubmissionBinaryLower.LevelFlat71
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
set_option Elab.async false
set_option linter.all false
section ProofsZSmallPrice63
set_option maxHeartbeats 1550000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG
open scoped Classical BigOperators
variable {F:Type} [Field F] [CharP F 2]
private theorem JnG (u:ℕ) (lo:512<u) (hi:u<3200)
 (dv:256∣u) (nh:u≠1024) (ne:u≠2048):
 Function.Injective (fun z:Fin (1+1) × Fin (128+1) × Fin (0+1) × Fin (255+1)=>
   z.1.val*8192+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x':ℕ) (li:i<=1) (lxx:x<=255) (lx:x'<=255)
     (h:i*8192+j*u+x=i'*8192+j'*u+x') (li':i'<=1):j<=j':=by
   by_contra! neq
   obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le neq.le
   rw [hv,add_mul] at h
   have sm:v<=11:=by
     by_contra! KG
     have bound:12*768<=v*u:=Nat.mul_le_mul KG (by omega)
     omega
   have Qm:1<=v:=by omega
   interval_cases v<;>omega
 rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only [Nat.mul_zero,add_zero] at eq
 have jj:=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj':=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw [le_antisymm jj jj'] at eq
 ext<;>dsimp only<;>omega
private def Lx:uk4.CiG 7 1 AAZ:=
 ⟨[HE 2562227299748795566],
  [HE 7162794615518869917],by decide,by decide,by decide+kernel,by decide+kernel⟩
theorem M8I [IsAlgClosed F] (high:H9k F):H9m F:=by
 intro S η p f R joint
 have d:=f.top
 by_cases hi:8192<S.U.natDegree
 .have b:=high f joint hi
  omega
 by_cases med:3200<=S.U.natDegree
 .by_cases sm:R.card<=1056
  .omega
  have MG:=umz.Jme η f 1024 32 132 256 ((9216+132*S.U.natDegree)/256)
    (by omega) (by decide) (by decide) (by omega) (by decide)
    (umz.ImN η f joint med (by omega) 1024 (by omega) (by omega))
  have c:=BMD MG joint
  omega
 by_cases ep:0<S.e.natDegree
 .have hd:(linear η AAZ).natDegree=8192:=udv η AAZ 13 unA.1 unA.2
  have MG:Cut S ((8319+140*S.U.natDegree)/256):=
   Frame.uv6 η Lx f hd ep 1 127 12 140 256 _
    (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
  have c:=BMD MG joint
  omega
 have ed:S.e.natDegree=0:=by omega
 by_cases AYf:S.U.natDegree<=512
 .have c:=BMD (f.direct _ le_rfl) joint
  omega
 by_cases UZ:S.U.natDegree=2048
 .have c:=BMD (uAYm.X7 η f ed UZ) joint
  omega
 by_cases FRn:S.U.natDegree=1024
 .have c:=BMD (uAYn.X7 η f ed FRn) joint
  omega
 have cc:0+max 0 p.natDegree<=12:=by omega
 obtain ⟨u,v⟩:=f.Ag5 ed (T:=S.U.natDegree) (by omega) cc
 have MG:Cut S ((8447+128*S.U.natDegree)/246):=by
   apply oD u v (flat S) 1 128 0 255 246 _ (by decide) (by rw [f.len];decide)
   . exact JnG _ (by omega) (by omega) (by omega) FRn UZ
   . omega
   . decide
 have c:=BMD MG joint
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
open ubl (wY N LY)
open ubi ubw ucn
open ubY ubY.Mt ubY.Ra
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (sK)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
variable {F:Type*} [Field F] [CharP F 2]
private theorem Et7 (M p:F[X]) (lin:∀ n:ℕ,M.coeff n≠0 ->∃ r:ℕ,n=2^r)
    (i:ℕ):
    ∃ R:F[X],R.natDegree<=p.natDegree/\
      hasseDeriv i (M*p)=M*hasseDeriv i p+R:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
 simp only[hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero]
 rw[add_comm]
 refine ⟨_,?_,rfl⟩
 apply natDegree_sum_le_of_forall_le
 intro k _
 exact natDegree_mul_le.trans (by
  have a:=u2G M lin (k+1) (by omega)
  have b:=natDegree_hasseDeriv_le (i-(k+1)) p
  omega)
private theorem M5 (M p:F[X]) (lin:∀ n:ℕ,M.coeff n≠0 ->∃ r:ℕ,n=2^r)
    (md:M.natDegree=2097152):
    ∃ R:F[X],R.natDegree<=4194304+p.natDegree/\
      hasseDeriv 4 (M^3*p)=M^3*hasseDeriv 4 p+R:=by
 obtain ⟨R,r,eq⟩:=Et7 M p lin 4
 obtain ⟨S,s,eq2⟩:=Et7 M (M*p) lin 4
 obtain ⟨T,t,eq3⟩:=Et7 M (M*(M*p)) lin 4
 refine ⟨M*(M*R+S)+T,?_,?_⟩
 .have c1:(M*p).natDegree<=2097152+p.natDegree:=natDegree_mul_le.trans (by omega)
  have c2:(M*(M*p)).natDegree<=4194304+p.natDegree:=natDegree_mul_le.trans (by omega)
  have b:(M*R+S).natDegree<=2097152+p.natDegree:=
   (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 .rw[show M^3*p=M*(M*(M*p)) by ring,eq3,eq2,eq]
  ring
theorem Rlj (M p U a c:F[X]) (μ:F) (mn:μ≠0)
    (lin:∀ n:ℕ,M.coeff n≠0 ->∃ r:ℕ,n=2^r) (md:M.natDegree=2097152)
    (hd:3*a.natDegree+c.natDegree<6291456)
    (pd:p.natDegree<2097152) (ud:4*U.derivative.natDegree<6291456)
    (eq:C μ*U^4=C μ*(a^3*c)+M^3*p):
    4*U.derivative.natDegree<=max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
 obtain ⟨R,r,hm⟩:=M5 M p lin md
 have h:=congrArg (hasseDeriv 4) eq
 have scale (f:F[X]):hasseDeriv 4 (C μ*f)=C μ*hasseDeriv 4 f:=by
  rw[<-smul_eq_C_mul,map_smul,smul_eq_C_mul]
 have mX:hasseDeriv 4 (U^4)=U.derivative^4:=by
  simpa only[hasseDeriv_one,show (2:ℕ)^2=4 by decide,one_mul] using uyv 2 1 U
 rw[scale,mX,map_add,scale,hm,add_left_comm] at h
 have low:(C μ*hasseDeriv 4 (a^3*c)+R).natDegree<=
      max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
  apply (natDegree_add_le _ _).trans
  refine max_le_max ?_ r
  rw[natDegree_C_mul mn]
  exact (ufC.natDegree_hasseDeriv_le _ _).trans (natDegree_mul_le.trans (by rw[natDegree_pow]))
 have d:=congrArg natDegree h
 rw[natDegree_C_mul mn,natDegree_pow] at d
 by_cases zero:hasseDeriv 4 p=0
 .rw[zero,mul_zero,zero_add] at d
  omega
 have non:M≠0:=by intro z;rw[z,natDegree_zero] at md;omega
 have high:=natDegree_mul (pow_ne_zero 3 non) zero
 rw[natDegree_pow] at high
 rw[natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
 omega
private theorem Lw (a c w p u r v t x y b:ℕ)
    (Kw:t<=428676) (HoY:a<=t) (wt:w<=a+c)
    (cd:c<=4194300+t)
    (A2Y:2*a+20971520+b=5*w+12*x+8*y)
    (fac:2*a+w=4194304+p)
    (deg:4*r=6291456+p)
    (row:w+r=a+v)
    (source:v<=max (a+5242874+t) (c+u))
    (ub:4*u<=max (3*a+c) (4194304+p)):
    2097172<=3*a+5*t+12*x+8*y:=by
 rcases le_max_iff.mp source with g|g<;>rcases le_max_iff.mp ub with h|h<;>lia
theorem SED (a c W M p U V u l:F[X]) (μ:F) (t x y b:ℕ)
    (mn:μ≠0) (an:a≠0) (wn:W≠0)
    (lin:∀ n:ℕ,M.coeff n≠0 ->∃ r:ℕ,n=2^r) (md:M.natDegree=2097152)
    (Kw:t<=428676) (HoY:a.natDegree<=t) (wt:W.natDegree<=a.natDegree+c.natDegree)
    (cd:c.natDegree<=4194300+t)
    (ud:u.natDegree<=1048575+t) (ld:l.natDegree<=5242874+t)
    (A2Y:2*a.natDegree+20971520+b=5*W.natDegree+12*x+8*y)
    (fac:a^2*W=M^2*p)
    (form:C μ*U^4=a^2*(C μ*(a*c)+W*M))
    (row:a*V+W*U=0) (vp:V=a*l+c*u) (der:u+U.derivative=0):
    2097172<=3*a.natDegree+5*t+12*x+8*y:=by
 have mo:M≠0:=by intro z;rw[z,natDegree_zero] at md;omega
 have pn:p≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 2 an) wn
  rw[fac,e,mul_zero]
 have dp:=congrArg natDegree fac
 rw[natDegree_mul (pow_ne_zero 2 an) wn,natDegree_mul (pow_ne_zero 2 mo) pn,
   natDegree_pow,natDegree_pow,md] at dp
 have eq:C μ*U^4=C μ*(a^3*c)+M^3*p:=by
  rw[form]
  linear_combination M*fac
 have du:U.derivative=u:=by
  rw[add_comm] at der
  exact (eq_neg_of_add_eq_zero_left der).trans (by simp[CharTwo.neg_eq])
 have hi:3*a.natDegree+c.natDegree<6291456:=by omega
 have top:4*u.natDegree<=max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
  rw[<-du]
  exact Rlj M p U a c μ mn lin md hi (by omega) (by rw[du];omega) eq
 have dlo:(C μ*(a^3*c)).natDegree<6291456:=by
  rw[natDegree_C_mul mn]
  exact natDegree_mul_le.trans_lt (by rw[natDegree_pow];omega)
 have dh:=natDegree_mul (pow_ne_zero 3 mo) pn
 rw[natDegree_pow,md] at dh
 have dk:=congrArg natDegree eq
 rw[natDegree_C_mul mn,natDegree_pow,natDegree_add_eq_right_of_natDegree_lt (by omega)] at dk
 have nn:U≠0:=by intro e;rw[e,natDegree_zero] at dk;omega
 have KX:a*V=W*U:=(eq_neg_of_add_eq_zero_left row).trans (by simp[CharTwo.neg_eq])
 have vn:V≠0:=by intro z;apply mul_ne_zero wn nn;rw[<-KX,z,mul_zero]
 have q:=congrArg natDegree KX
 rw[natDegree_mul an vn,natDegree_mul wn nn] at q
 have src:V.natDegree<=max (a.natDegree+5242874+t) (c.natDegree+u.natDegree):=by
  rw[vp]
  exact (natDegree_add_le _ _).trans
    (max_le_max (natDegree_mul_le.trans (by omega)) natDegree_mul_le)
 exact Lw _ _ _ _ _ _ _ t x y b Kw HoY wt cd A2Y (by omega) (by omega) q.symm src top
end
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucn
open ubY ubY.Mt ubY.Ra
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (sK)
open scoped Classical BigOperators
set_option maxHeartbeats 480000
set_option maxRecDepth 1520
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem Sjw {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  {H:L[X]} (fac:uog D=uof D*H) (x:L):
  ((D.gj 2).map ι).rootMultiplicity x<=
    (B3G D H).rootMultiplicity x+(uhp (ufV D 0)).rootMultiplicity x/\
  2*(LY.map ι).rootMultiplicity x<=2*((D.gj 2).map ι).rootMultiplicity x+
     (DKn D).rootMultiplicity x:=by
 have rel:=(uzj S mid fac).2 x
 by_cases hx:∃ i:I,ufu i=x
 .obtain ⟨i,rfl⟩:=hx
  have A2P:∀ p:K[X],p≠0 ->p.map ι≠0:=
   fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
  have hu:=u1L S mid R T normal (D.y i) (ufu i)
  dsimp only at hu
  have hM:(LY.map ι).rootMultiplicity (ufu i)=1:=uup i
  have BdI:ufu i=ι (BinaryIRSProfile.domain i):=rfl
  have DE2:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
   have hrec:=u2U D mid i
   have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
    rw[<-map_pow];ring
   rw[heq] at hrec
   have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
   rw[BdI]
   simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have Csx:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0:=
   A2P _ (uoi S mid (D.y i)).2.2.2.1
  have Csw:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i):=
   (Polynomial.le_rootMultiplicity_iff Csx).mpr DE2
  rw[hM] at hu
  obtain ⟨par,lo,_⟩:=hu
  simp only[utL,hM,DKn,uqa] at rel ⊢
  clear * - par lo rel Csw
  by_cases a:D.k i=0
  .simp only [a,↓reduceIte,Nat.zero_ne_one] at rel ⊢
   omega
  by_cases b:D.k i=1
  .simp only [b,↓reduceIte,Nat.one_ne_zero] at rel ⊢
   omega
  simp only [a,b,↓reduceIte] at rel ⊢
  omega
 push Not at hx
 have hM:=u5P x hx
 have nz (k:ℕ):x∉ufV D k:=by
  intro h
  obtain ⟨i,_,he⟩:=Finset.mem_map.mp h
  exact hx i he
 have hu:=u1L S mid R T normal 0 x
 dsimp only at hu
 obtain ⟨par,lo,_⟩:=hu
 simp only[nz,↓reduceIte,hM,DKn,uqa] at rel ⊢
 rw[hM] at par
 clear * - par lo rel
 by_cases ha:((D.gj 2).map ι).rootMultiplicity x<=2
 .interval_cases e:((D.gj 2).map ι).rootMultiplicity x<;>omega
 omega
theorem RtJ {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  {H:L[X]} (fac:uog D=uof D*H) (wn:DKn D≠0):
  ((D.gj 2).map ι).natDegree<=(B3G D H).natDegree+D.n0/\
  (LY.map ι)^2∣((D.gj 2).map ι)^2*DKn D:=by
 have loc:=Sjw S mid R T normal fac
 have jn:=(uzj S mid fac).1
 have nn:=mul_ne_zero jn (ulM (ufV D 0))
 have div:((D.gj 2).map ι)∣B3G D H*uhp (ufV D 0):=by
  apply IDh (DP8 D) nn
  intro x
  rw[rootMultiplicity_mul nn]
  exact (loc x).1
 have deg:=natDegree_le_of_dvd div nn
 rw[natDegree_mul jn (ulM _),urI,u3S] at deg
 refine ⟨deg,?_⟩
 have n:=mul_ne_zero (pow_ne_zero 2 (DP8 D)) wn
 apply IDh (pow_ne_zero 2 CHK) n
 intro x
 rw[rootMultiplicity_mul n,uiK _ CHK,uiK _ (DP8 D)]
 exact (loc x).2
theorem Mtr (D:Mt):
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let u:=((D.AlS 0 2).comp (X^2)).map ι
 let l:=((D.AlS 0 0).comp (X^2)).map ι
 c.natDegree<=4194300+(D.Mg-5242874)/\
 u.natDegree<=1048575+(D.Mg-5242874)/\
 l.natDegree<=5242874+(D.Mg-5242874):=by
 intro c u l
 constructor
 .have h:=D.uh3 0
  change (D.gj 0).natDegree<=D.Mg+1-1048575 at h
  simp only[c,zero_pow (by decide:4≠0),map_zero,mul_zero,add_zero,natDegree_map_eq_of_injective ι.injective]
  clear * - h
  omega
 .constructor
  .have h:=D.ulA 2
   change 2*(D.Pj 2).natDegree<=D.Mg-4194300 at h
   have e2:D.AlS 0 2=D.Pj 2:=by
    change D.Pj 2+C 0*D.Bsh 0 2=D.Pj 2
    simp
   rw[show u=((D.AlS 0 2).comp (X^2)).map ι from rfl,natDegree_map_eq_of_injective ι.injective,e2,ujX]
   clear * - h
   omega
  .have h:=D.ulA 0
   change 2*(D.Pj 0).natDegree<=D.Mg-0 at h
   have e0:D.AlS 0 0=D.Pj 0:=by
    change D.Pj 0+C ((0:K)^2)*D.Pj 1+C ((0:K)^4)*D.Pj 2+C 0*D.Bsh 0 0=D.Pj 0
    simp
   rw[show l=((D.AlS 0 0).comp (X^2)).map ι from rfl,natDegree_map_eq_of_injective ι.injective,e0,ujX]
   clear * - h
   omega
theorem SEF {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (Kw:D.Mg-5242874<=428676)
  (flat:(H*uhp (ufV D 1)).derivative=0):
  ((D.gj 2).map ι).natDegree<=D.n0+(H*uhp (ufV D 1)).natDegree/\
  2097172<=3*((D.gj 2).map ι).natDegree+5*(D.Mg-5242874)+12*D.n0+8*D.n1:=by
 have A2P:∀ p:K[X],p≠0 ->p.map ι≠0:=
   fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform 0
 obtain ⟨_,A2Y,wn,_,_,res⟩:=uoi S mid 0
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.AlS 0 2).comp (X^2)).map ι
 let l:=((D.AlS 0 0).comp (X^2)).map ι
 let M:=LY.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.APd.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,A2Y]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have w0:W≠0:=A2P _ wn
 obtain ⟨U,mu,up⟩:=IDj a c M W (d.map ι) (v.map ι) (ι μ) m0 w0 (A2P _ dn) gg ff
 obtain ⟨A,rel,ae⟩:=IDl a c M W (D.APd.map ι) (a*l+c*u) n m H U (ι μ)
   m0 CHK mu rr gg eq up
 have z:A=0:=by
  rw[flat,mul_zero] at ae
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ae).resolve_left (C_ne_zero.mpr m0))
 have dz:=IDk a c M W (a*l+c*u) n m U A u l rel gg rfl du dl
 rw[z,mul_zero,derivative_zero,mul_zero] at dz
 have kill:u+U.derivative=0:=(mul_eq_zero.mp dz.symm).resolve_left
   (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nn) (pow_ne_zero _ mm)) w0)
 rw[z,mul_zero] at rel
 have KX:a*(a*l+c*u)+W*U=0:=(mul_eq_zero.mp rel.symm).resolve_left
   (mul_ne_zero (pow_ne_zero _ nn) (pow_ne_zero _ mm))
 obtain ⟨ad,p,fac⟩:=RtJ S mid R T normal eq w0
 have hb:(B3G D H).natDegree=(H*uhp (ufV D 1)).natDegree:=by
  unfold B3G
  rw[derivative_mul,flat,mul_zero,add_zero,show (LY.map ι).derivative=C (ι μ) from mu,natDegree_C_mul m0]
 rw[hb,Nat.add_comm] at ad
 refine ⟨ad,?_⟩
 have A2Y:=u9K a c M W (D.APd.map ι) (a*l+c*u) n m H rr gg eq
 change a^2*M^10*B3G D H=W^5*n^12*m^8 at A2Y
 have e:=congrArg natDegree A2Y
 have an:a≠0:=DP8 D
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ CHK)) (uzj S mid eq).1,
    natDegree_mul (pow_ne_zero _ an) (pow_ne_zero _ CHK),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ w0) (pow_ne_zero _ nn)) (pow_ne_zero _ mm),
    natDegree_mul (pow_ne_zero _ w0) (pow_ne_zero _ nn),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    DcP,urI,urI,u3S,utz] at e
 have ge:2*a.natDegree+20971520+(B3G D H).natDegree=5*W.natDegree+12*D.n0+8*D.n1:=by
  unfold a W;clear * - e;omega
 obtain ⟨cd,ud,ld⟩:=Mtr D
 change a^2*W=M^2*p at fac
 have wt:W.natDegree<=a.natDegree+c.natDegree:=by
  rw[<-gg]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 exact SED a c W (LY.map ι) p U (a*l+c*u) u l (ι μ) (D.Mg-5242874) D.n0 D.n1 (B3G D H).natDegree
   m0 an w0 M7D DcP Kw (HhE D) wt cd ud ld ge fac up KX rfl kill
theorem Syw {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (small:(H*uhp (ufV D 1)).natDegree<2097152)
  (LC:(H*uhp (ufV D 1)).derivative≠0):
  2097172<=3*((D.gj 2).map ι).natDegree+5*(D.Mg-5242874)+12*D.n0+8*D.n1:=by
 have A2P:∀ p:K[X],p≠0 ->p.map ι≠0:=
   fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform 0
 obtain ⟨_,A2Y,wn,_,_,res⟩:=uoi S mid 0
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.AlS 0 2).comp (X^2)).map ι
 let l:=((D.AlS 0 0).comp (X^2)).map ι
 let M:=LY.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.APd.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,A2Y]
 have w0:W≠0:=A2P _ wn
 have jl:2097152<=(B3G D H).natDegree:=by
  obtain ⟨md0,nn0,_⟩:=ucP.ue4
  have sm:((LY.map ι).derivative*(H*uhp (ufV D 1))).natDegree<2097152:=by
   rw[derivative_map,md0,Polynomial.map_C]
   exact natDegree_mul_le.trans_lt (by rw[natDegree_C];omega)
  have Qm:2097152<=(LY.map ι*(H*uhp (ufV D 1)).derivative).natDegree:=by
   rw[natDegree_mul CHK LC,DcP];omega
  unfold B3G
  rw[derivative_mul,natDegree_add_eq_right_of_natDegree_lt (lt_of_lt_of_le sm Qm)]
  exact Qm
 have A2Y:=u9K a c M W (D.APd.map ι) (a*l+c*u) n m H rr gg eq
 change a^2*M^10*B3G D H=W^5*n^12*m^8 at A2Y
 have e:=congrArg natDegree A2Y
 have an:a≠0:=DP8 D
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ CHK)) (uzj S mid eq).1,
    natDegree_mul (pow_ne_zero _ an) (pow_ne_zero _ CHK),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ w0) (pow_ne_zero _ nn)) (pow_ne_zero _ mm),
    natDegree_mul (pow_ne_zero _ w0) (pow_ne_zero _ nn),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    DcP,urI,urI,u3S,utz] at e
 have ge:2*a.natDegree+20971520+(B3G D H).natDegree=5*W.natDegree+12*D.n0+8*D.n1:=by
  unfold a W;clear * - e;omega
 obtain ⟨cd,ud,ld⟩:=Mtr D
 have wt:W.natDegree<=a.natDegree+c.natDegree:=by
  rw[<-gg]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 change c.natDegree<=4194300+(D.Mg-5242874) at cd
 change 2097172<=3*a.natDegree+5*(D.Mg-5242874)+12*D.n0+8*D.n1
 clear * - ge jl wt cd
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
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
def Joj (M n m q l:ℕ):Prop:=
 (M=0/\n=0/\m=0/\q=0/\l=0)\/
 (M=1/\n=1/\m=0/\q=0/\l=0)\/
 (M=1/\n=0/\m=1/\q=1/\l=2)\/
 (M=1/\n=0/\m=0/\q=3/\l=4)
private theorem Ls (a c M n m w f b j A r s q l:ℕ)
    (site:Joj M n m q l)
    (cq:q<=c) (lo:a+c-1<=w) (one:a+c=1->w=0)
    (par:w%4=(2*a+2*M)%4)
    (pr:f+12*n+8*m=a+11*M+b)
    (gr:2*a+10*M+j=5*w+12*n+8*m)
    (ao:a+n<=A)
    (units:2*M+A+j=b+(4*n+2*m+w+s))
    (ro:2*a+min (a+c) (w+M)<=4*r)
    (fr:min (a+4*min (a+l) (c+min s (r-1))) (c+4*w)<=f):
    a<=n+b:=by
 by_contra! h
 rcases site with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
 .by_cases e:a+c=1
  .have:=one e;lia
  lia
 .lia
 .lia
 .lia
private theorem K3 {x:F} {p q:F[X]} {i j:ℕ} (e:(X-C x)^i∣p) (f:(X-C x)^j∣q):
    (X-C x)^min i j∣p+q:=
 dvd_add ((pow_dvd_pow _ (min_le_left i j)).trans e) ((pow_dvd_pow _ (min_le_right i j)).trans f)
private theorem K2 {x:F} {p q:F[X]} {i j:ℕ} (e:(X-C x)^i∣p) (f:(X-C x)^j∣q):
    (X-C x)^(i+j)∣p*q:=by rw[pow_add];exact mul_dvd_mul e f
private theorem K4 {x:F} {p:F[X]} {i:ℕ} (e:(X-C x)^i∣p) (k:ℕ):
    (X-C x)^(k*i)∣p^k:=by rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd e k
private theorem L9 (a c W M U:F[X]) (x:F) (μ:F) (mn:μ≠0)
    (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
    ∃ r:ℕ,2*a.rootMultiplicity x+min (a.rootMultiplicity x+c.rootMultiplicity x)
        (W.rootMultiplicity x+M.rootMultiplicity x)<=4*r/\ (X-C x)^(r-1)∣U.derivative:=by
 by_cases uz:U=0
 .refine ⟨2*a.rootMultiplicity x+min (a.rootMultiplicity x+c.rootMultiplicity x)
        (W.rootMultiplicity x+M.rootMultiplicity x),by omega,?_⟩
  rw[uz,derivative_zero];exact dvd_zero _
 have dvd:=K2 (K4 (pow_rootMultiplicity_dvd a x) 2)
   (K3 (dvd_mul_of_dvd_right (K2 (pow_rootMultiplicity_dvd a x) (pow_rootMultiplicity_dvd c x)) (C μ))
    (K2 (pow_rootMultiplicity_dvd W x) (pow_rootMultiplicity_dvd M x)))
 rw[<-form,<-le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
   u08 _ mn,zero_add,uiK _ uz] at dvd
 refine ⟨U.rootMultiplicity x,dvd,?_⟩
 by_cases zd:U.derivative=0
 .rw[zd];exact dvd_zero _
 exact (le_rootMultiplicity_iff zd).mp (u6n U x zd)
theorem SUU [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y<=1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (A2Y:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (UZ:∀ y∈tr,16<=(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (bd:(H*m).derivative≠0)
  (q ell:ℕ) (site:Joj (M.rootMultiplicity x) (n.rootMultiplicity x) (m.rootMultiplicity x) q ell)
  (cq:q<=c.rootMultiplicity x) (lp:(X-C x)^ell∣l)
  (lo:a.rootMultiplicity x+c.rootMultiplicity x-1<=W.rootMultiplicity x)
  (one:a.rootMultiplicity x+c.rootMultiplicity x=1->W.rootMultiplicity x=0)
  (par:W.rootMultiplicity x%4=(2*a.rootMultiplicity x+2*M.rootMultiplicity x)%4):
  a.rootMultiplicity x<=n.rootMultiplicity x+(H*m).rootMultiplicity x:=by
 obtain ⟨U,md,form⟩:=IDj a c M W d v μ mn wn dn A2Y normal
 obtain ⟨A,rel,ae⟩:=IDl a c M W P V n m H U μ mn M0 md fr A2Y factor form
 have dl:=IDk a c M W V n m U A u l rel A2Y vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H fr A2Y factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[<-jg,e,mul_zero])
 have ev:=Jrq M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr UZ sz space
 have rn:u+U.derivative≠0:=by
  intro h
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn
  rw[ev,h,mul_zero,mul_zero]
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)) wn
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) an0),uiK _ M0,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
  uiK _ nn,uiK _ mm] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 an0)),
  u08 _ mn,uiK _ an0,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd),
  uiK _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  uiK _ an,uiK _ M0,uiK _ wn,
  uiK _ nn,uiK _ mm] at jo
 have pr:=congrArg (fun p:F[X]=>p.rootMultiplicity x) factor
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero pn (pow_ne_zero 12 nn)) (pow_ne_zero 7 mm)),
   rootMultiplicity_mul (mul_ne_zero pn (pow_ne_zero 12 nn)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an (pow_ne_zero 11 M0)) hn),
   rootMultiplicity_mul (mul_ne_zero an (pow_ne_zero 11 M0)),
   uiK _ nn,uiK _ mm,uiK _ M0] at pr
 have pb:P.rootMultiplicity x+12*n.rootMultiplicity x+8*m.rootMultiplicity x=
    a.rootMultiplicity x+11*M.rootMultiplicity x+B.rootMultiplicity x:=by
  rw[show B=H*m from rfl,rootMultiplicity_mul b0]
  clear * - pr;omega
 obtain ⟨r,ro,rd⟩:=L9 a c W M U x μ mn form
 have pu:(X-C x)^min ((u+U.derivative).rootMultiplicity x) (r-1)∣u:=by
  have h:=K3 (pow_rootMultiplicity_dvd (u+U.derivative) x) rd
  rwa[add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
 have pv:=K3 (K2 (pow_rootMultiplicity_dvd a x) lp) (K2 (pow_rootMultiplicity_dvd c x) pu)
 rw[<-vp] at pv
 have pf:=K3 (K2 (pow_rootMultiplicity_dvd a x) (K4 pv 4))
   (K2 (pow_rootMultiplicity_dvd c x) (K4 (pow_rootMultiplicity_dvd W x) 4))
 rw[<-fr,<-le_rootMultiplicity_iff pn] at pf
 exact Ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cq lo one par pb jo (by clear * - ao;omega) eq ro pf
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucn
open ubY ubY.Mt ubY.Ra
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (sK)
open scoped Classical BigOperators
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem M8F {D:Mt} (S:Ra D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.Mg-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (small:D.n1+h<=424000) (vK:12*(D.Mg-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (UZ:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (bd:(H*uhp (ufV D 1)).derivative≠0)
  (x:L) (y:K) (q ell:ℕ)
  (site:Joj ((LY.map ι).rootMultiplicity x) ((uhp (ufV D 0)).rootMultiplicity x)
      ((uhp (ufV D 1)).rootMultiplicity x) q ell)
  (cq:q<=((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x)
  (lp:(X-C x)^ell∣((D.AlS y 0).comp (X^2)).map ι):
  ((D.gj 2).map ι).rootMultiplicity x<=(uhp (ufV D 0)).rootMultiplicity x+
   (H*uhp (ufV D 1)).rootMultiplicity x:=by
 have A2P:∀ p:K[X],p≠0 ->p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal y x
 dsimp only at hu
 obtain ⟨par,lo,one,_⟩:=hu
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform y
 obtain ⟨_,A2Y,wn,_,_,res⟩:=uoi S mid y
 let c:=(D.gj 0+D.gj 2*C (y^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.AlS y 2).comp (X^2)).map ι
 let l:=((D.AlS y 0).comp (X^2)).map ι
 let M:=LY.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.APd.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,A2Y]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,urI,utz,DcP]
  have ff:=u5z D hn eq
  omega
 have AwU (x:L) (hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (UZ x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,urI,urI,u3S,utz,DcP]
  have aa:=HhE D
  have ff:=u5z D hn eq
  omega
 exact SUU a c W M (D.APd.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (A2P d dn) (DP8 D) (A2P _ wn) (FIj D) CHK nn mm hn
  md ff rr gg eq rfl du dl _ AwU bz0 space bd q ell site cq lp lo one par
theorem Syv {D:Mt} (S:Ra D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.Mg-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (small:D.n1+h<=424000) (vK:12*(D.Mg-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (UZ:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (bd:(H*uhp (ufV D 1)).derivative≠0):
  ((D.gj 2).map ι).natDegree<=D.n0+(H*uhp (ufV D 1)).natDegree:=by
 have loc:=M8F S mid R T normal hn eq h upper small vK triples UZ bd
 let n:=uhp (ufV D 0)
 let B:=H*uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have bn:B≠0:=mul_ne_zero hn (ulM _)
 have dv:(D.gj 2).map ι∣n*B:=by
  apply IDh (DP8 D) (mul_ne_zero nn bn)
  intro x
  rw[rootMultiplicity_mul (mul_ne_zero nn bn)]
  by_cases hx:∃ i:I,ufu i=x
  .obtain ⟨i,rfl⟩:=hx
   have A2P:∀ p:K[X],p≠0 ->p.map ι≠0:=
    fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
   have BdI:ufu i=ι (BinaryIRSProfile.domain i):=rfl
   have hm0:(LY.map ι).rootMultiplicity (ufu i)=1:=uup i
   have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.AlS (D.y i) 0).comp (X ^ 2)).map ι:=by
    rw[BdI]
    simpa only [Fin.val_zero,Nat.sub_zero] using
     u8D (D.upQ i 0).1
   have DE2:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
    have hrec:=u2U D mid i
    have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
     rw[<-map_pow];ring
    rw[heq] at hrec
    have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
    rw[BdI]
    simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
     Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
   have Csx:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0:=
    A2P _ (uoi S mid (D.y i)).2.2.2.1
   have Csw:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i):=
    (Polynomial.le_rootMultiplicity_iff Csx).mpr DE2
   by_cases hh:D.k i=0
   .refine loc (ufu i) (D.y i) 0 0 ?_ ?_ ?_
    .rw[hm0,uxS,uxS,hh]
     exact Or.inr (Or.inl (by decide))
    .omega
    .rw[pow_zero];exact one_dvd _
   by_cases ht:D.k i=1
   .refine loc (ufu i) (D.y i) 1 2 ?_ ?_ ?_
    .rw[hm0,uxS,uxS,ht]
     exact Or.inr (Or.inr (Or.inl (by decide)))
    .omega
    .exact (pow_dvd_pow _ (by omega)).trans hL
   refine loc (ufu i) (D.y i) 3 4 ?_ ?_ ?_
   .rw[hm0,uxS,uxS,ite_eq_right hh,ite_eq_right ht]
    exact Or.inr (Or.inr (Or.inr (by decide)))
   .omega
   .exact (pow_dvd_pow _ (by omega)).trans hL
  push Not at hx
  have nz (k:ℕ):x∉ufV D k:=by
   intro h
   obtain ⟨i,_,he⟩:=Finset.mem_map.mp h
   exact hx i he
  refine loc x 0 0 0 ?_ ?_ ?_
  .rw[u5P x hx,uqa,uqa,ite_eq_right (nz 0),ite_eq_right (nz 1)]
   exact Or.inl (by decide)
  .omega
  .rw[pow_zero];exact one_dvd _
 have de:=natDegree_le_of_dvd dv (mul_ne_zero nn bn)
 rw[natDegree_mul nn bn,show n=uhp (ufV D 0) from rfl,urI,u3S] at de
 exact de
theorem SMc {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (Kw:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (bound:D.Mg-5242874<=428676)
  (h:ℕ) (upper:8*(D.Mg-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (small:D.n1+h<=424000)
  (space:12*(D.Mg-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3):
  ((D.gj 2).map ι).natDegree<=D.n0+D.n1+h/\
  3*(D.Mg-5242874)<=3*D.n0+4*(D.n1+h)+4:=by
 obtain ⟨H,hn,eq⟩:=M7A S mid Kw R T normal
 have deg:H.natDegree<=h:=by
  have d:=u5z D hn eq
  omega
 have triples:(ufV D 3).card=D.n3:=by
  rw[ufV,Finset.card_map]
  unfold Mt.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=Kw i
  omega
 have sep:Disjoint (ufV D 1) (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(utL D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have ht (x:L) (hx:x∈ufV D 3):16<=H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(GBA S mid Kw R T normal i).1
  have hh:=GA9 D hn eq i
  simp[u1M,h3] at hl hh
  omega
 have bb:(H*uhp (ufV D 1)).natDegree<=D.n1+h:=by
  rw[natDegree_mul hn (ulM _),urI,utz];omega
 by_cases flat:(H*uhp (ufV D 1)).derivative=0
 .obtain ⟨ad,low⟩:=SEF S mid R T normal hn eq bound flat
  clear * - bb ad low upper;omega
 have low:=Syw S mid R T normal hn eq (by clear * - bb small;omega) flat
 have ad:=Syv S mid R T normal hn eq h upper small space triples ht flat
 clear * - bb ad low upper;omega
end ProximityPrize.SubmissionBinaryLower.umy
end
end UnitZInterior65
end ProofsZInterior65
section ProofsZ45OuterSecond72
section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.uAQd
section
open udR ucF
open udH (AOD)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:=![14996320,70988831235,1354444195,74437098644686170,430569542517949296115,12019813803424119170,11463000591355,1361555785045]
private theorem EgT:
  PU 1048575 2010 7458 2011=![2023066,2710908440,0,2842589462018780,4285914261358815545,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgU:
  PU 1048575 2010 7458 7459=![12976270,54568854140,0,57219523869163880,290141056038679938125,0,0,0]:=AGB EgT (by decide+kernel)
theorem FXK:
  PU 1048575 2010 7458 9469=umw:=AI6 EgU (by decide+kernel)
def umg:Fin 8->ℕ:=![14980823,70878020253,1352424145,74320905042296543,429669540293364854973,11995505639261804150,11439818493535,1358848916705]
private theorem EgJ:
  PU 1048575 2009 7454 2010=![2021055,2706866330,0,2838351008546585,4277394969879703595,0,0,0]:=
 AGC (by decide+kernel)
private theorem EgK:
  PU 1048575 2009 7454 7454=![12960773,54468143408,0,57113921134397953,289413176604626960963,0,0,0]:=AGB EgJ (by decide+kernel)
private theorem EgL:
  PU 1048575 2009 7454 7455=![12962782,54483118494,0,57129623633183367,289530223030573436919,0,0,0]:=AG9 EgK (by decide+kernel)
private theorem EgM:
  PU 1048575 2009 7454 9463=![14980822,70878010790,1352422136,74320895119633327,429669446395202841965,11995485704631403206,11439799482368,1358844880624]:=AI6 EgL (by decide+kernel)
theorem FXD:
  PU 1048575 2009 7454 9464=umg:=AG9 EgM (by decide+kernel)
theorem FXE (t n₀ LG v E z r B F:ℤ) (hf:0<=F) (hle:F<=LG)
  (h₀:0<=n₀) (ACX:0<=LG) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=428676) (hzt:z<=t) (B9P:z<=r+n₀+v+E+F+B)
  (LN:(8388608+160*v<=12*t+20*n₀+21*(LG+(8*t+12*n₀+7*LG-2097176))))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*LG):
  0< -1650566382095303401937+5934744845167527*t+12438749009313160*n₀+6217789207446810*LG-6518987670917482*v+469870660691978*E-800248335366155*z+799103533355430*r+10367317887214*F/\
  0< -1650914478048890703687+5934744290877076*t+12438889086308762*n₀+6217929865462218*LG-6518479646798504*v+469611094593088*E-800298375059520*z+798051189897840*r+10299220150672*F/\
  0< -1651115491421000983192+5934694251183711*t+12439030198921562*n₀+6218070978075018*LG-6518479646798504*v+469706315709988*E-800198220930940*z+797900958779340*r+10288905775372*F/\
  0< -3301132760024355819782+11869489675354231*t+24877497987227882*n₀+12435578399198420*LG-13037975325379386*v+939741320197708*E-1600496668712260*z+1598207064692820*r+20734635748208*F/\
  0< -3301828951931530423282+11869488566773329*t+24877778141219086*n₀+12435859715229236*LG-13036959277141430*v+939222187999928*E-1600596748098990*z+1596102377777640*r+20598440275124*F/\
  0< -3302230978675750982292+11869388487386599*t+24878060366444686*n₀+12436141940454836*LG-13036959277141430*v+939412630233728*E-1600396439841830*z+1595801915540640*r+20577811524524*F:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (VJ)
open ubY ubY.Mt ubY.Ra
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (AOD)
open udj (regular three)
open ucg (count ueQ)
open ucB (KT iV)
open ubx (Tg udz)
open udo (AQc)
open uzs
open ueX (ACO)
open BetaKernel.Table.DzU (tax yY BW8 u0L)
open ucV ucT.Weighted
section
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
abbrev uc0:Yf:=⟨3400,2010,944,7458,0,396160864,0,69,307,0⟩
def u7Y (q:ℕ):AQc:=
 ⟨true,1370,11176072534,96,92,427993,14961267264,(if q=1 then 26135242646 else 44790932211),0,0⟩
theorem FXJ (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 2456 15498 16764339665 381184259 q (396245284*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
def uiF (q:ℕ) (c:Fin 3):ℕ:=![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:=![0,0,37*q] c
private theorem K5:
  Qc 2455 2009=8510898705/\Sv 2455 2009=20505197528345:=
 ubt.O3 (by decide+kernel)
private theorem K6:
  Qc 2456 2009=8518750324/\Sv 2456 2009=20529432027510:=
 ubt.O3 (by decide+kernel)
private theorem K7:
  Qc 2456 2010=8521867201/\Sv 2456 2010=20540664666430:=
 ubt.O3 (by decide+kernel)
private theorem K8:
  Qc 2524 2009=9062088990/\Sv 2524 2009=22224112269190:=
 ubt.O3 (by decide+kernel)
private theorem K9:
  Qc 2525 2010=9073539865/\Sv 2525 2010=22261816566905:=
 ubt.O3 (by decide+kernel)
private theorem Kj:
  Qc 2761 2009=11101040754/\Sv 2761 2009=28880192795315:=
 ubt.O3 (by decide+kernel)
private theorem L5:
  Qc 2763 2010=11123309986/\Sv 2763 2010=28956934979083:=
 ubt.O3 (by decide+kernel)
private theorem L6:
  Qc 3397 2009=17688388812/\Sv 3397 2009=53199928871623:=
 ubt.O3 (by decide+kernel)
private theorem L7:
  Qc 3398 2009=17700026329/\Sv 3398 2009=53246322231782:=
 ubt.O3 (by decide+kernel)
private theorem L8:
  Qc 3400 2010=17730061865/\Sv 3400 2010=53366751812030:=
 ubt.O3 (by decide+kernel)
def ukW (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(3116877,8518750324,-11232638920),
  (10968496,8510898705,-35467138085),
  (11450875,9062088990,-37704297715),
  (30035536,17700026329,-120429580248),
  (22269232,11101040754,-76742183768),
  (41673053,17688388812,-166822940407)] c
def ukY:Fin 6->ℤ:=![0,0,0,3409728,0,0]
def ukw:Fin 6->ℤ:=![0,0,573804,0,711319,0]
def ukx:Fin 6->ℤ:=![0,0,1402726185,0,7417404589,0]
def umj:ℕ:=14565465
theorem G2S:
  (∑ i:Fin 1005,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 1005,(a+2*i.val+1))=1005*(a+1)+2*(1005*1004/2):=by
  have eq (i:Fin 1005):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have Gbn:(∑ i∈Finset.range 1005,if h:i<1005 then (⟨i,h⟩:Fin 1005).val else 0)=
    ∑ i∈Finset.range 1005,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[Gbn,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ)))=
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b+
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
  usa s J T H depth d=
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1)+
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem Lg:
  (∑ i∈Finset.range 307,(((((2010:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=711319:=by
 have h:=uxM 307 2011 2 0
 have eq:(∑ i∈Finset.range 307,(((((2010:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=
   ∑ i∈Finset.range 307,((2011:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 307,((2011:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem Lo:
  (∑ i∈Finset.range 307,
   (((((2010:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7458+2010:ℕ):ℤ)+5*i+1))))=
   7417404589:=by
 have h:=uxM 307 19042159 31004 12
 have eq:(∑ i∈Finset.range 307,
   (((((2010:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7458+2010:ℕ):ℤ)+5*i+1))))=
   ∑ i∈Finset.range 307,((19042159:ℤ)+(31004:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 307,((19042159:ℤ)+(31004:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem Ln:
  (∑ i∈Finset.range 69,(((((2010:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=573804:=by
 have h:=uxM 69 8044 8 0
 have eq:(∑ i∈Finset.range 69,(((((2010:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=
   ∑ i∈Finset.range 69,((8044:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 69,((8044:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem Lq:
  (∑ i∈Finset.range 69,
   (((((2010:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((7458+2010:ℕ):ℤ)+5*i+1))))=
   1402726185:=by
 have h:=uxM 69 19042159 37037 18
 have eq:(∑ i∈Finset.range 69,
   (((((2010:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((7458+2010:ℕ):ℤ)+5*i+1))))=
   ∑ i∈Finset.range 69,((19042159:ℤ)+(37037:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 69,((19042159:ℤ)+(37037:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def BfP:Fin 6->ℤ:=![0,0,0,46547495400,0,0]
def uie (q H:ℕ) (n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.AAq
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q+
  ukY c*(T+(uc0.s:ℤ)*H+1)-BfP c*q+
  ukw c*(T+1)+ukx c*H)
theorem G1y (q H:ℕ) (n:Fin 6->ℕ):
  uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:C53 uc0 q H c=
   (ukW c).1*(q*uc0.AAq+1)+
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c<;>
   norm_num[C53,ukW,uc0,Yf.base,DmY,DDw,Bud,
    K5.1,K5.2,
    K6.1,K6.2,
    K7.1,K7.2,
    K8.1,K8.2,
    K9.1,K9.2,
    Kj.1,Kj.2,
    L5.1,L5.2,
    L6.1,L6.2,
    L7.1,L7.2,
    L8.1,L8.2]<;>
   ring
 have hr:CCh uc0 q H c=
   ukY c*(q*uc0.AAq+(uc0.s:ℤ)*H+1)-BfP c*q:=by
  fin_cases c
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice]
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice,Yf.base,DDw,Bud]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice]
  .change (Fintype.card (ubo.ARz 3400 2010 944 7458 q
    (q*396160864+2010*H)):ℤ)=3409728*((q:ℤ)*396160864+2010*H+1)-46547495400*q
   have ct:=ubo.uvV 3400 2010 944 7458 q (q*396160864+2010*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 3400 2010 944 7458=279284972400 by decide] at ct
   generalize Fintype.card (ubo.ARz 3400 2010 944 7458 q (q*396160864+2010*H))=nn at ct ⊢
   clear * - ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice]
  .simp[CCh,BfP,ukY,ubo.ARz,ubo.Slice]
 have ht:unv uc0 q H c=
   ukw c*(q*uc0.AAq+1)+ukx c*H:=by
  fin_cases c
  .simp[unv,ukw,ukx]
  .simp[unv,ukw,ukx]
  .change usa 2010 (7458+2010) (q*396160864) H 69 4=
    573804*((q:ℤ)*396160864+1)+1402726185*H
   rw[u81,Ln,Lq]
   push_cast;ring
  .simp[unv,ukw,ukx]
  .change usa 2010 (7458+2010) (q*396160864) H 307 1=
    711319*((q:ℤ)*396160864+1)+7417404589*H
   rw[u81,Lg,Lo]
   push_cast;ring
  .simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (n:Fin 6->ℤ):ℤ:=
 2*((uc0.base:ℤ)*ACO+(∑ c,n c*Bud uc0 c)+
  ((uc0.b:ℤ)+uc0.Ov)*n 5)-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.AET
 let T:ℤ:=q*uc0.AAq
 BBm umw W T q h a.MW 1 -
  BBm umg (W-a.wf) (T-H) q h a.MW 2 -
  2*uie q H a.AET
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.AAq
 2010*(umU umw T q h -
     umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.AET+2010*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.MW*uc0.s<=W/\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.MW*(uc0.s-1)<=W-a.wf/\
 ∀ q:ℕ,q=1\/q=2 ->∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem Jhw (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5671550)
  (ht:0<=a.wf-5242874) (Sf:0<=a.n0) (TI:0<=a.n1) (hv:0<=a.n3)
  (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (DId:a.e1<=a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.MW<=a.wf-5242874)
  (Gck:a.MW<=r+a.n0+a.n3+a.e2+a.e1+B)
  (EHz:(a.wf-5242874)+2*(a.n0+a.n1)<=531402)
  (BIj:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<334947001+1053*a.n3)
  (LN:(8388608+160*a.n3<=12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))))
  (hEv:a.e2+3*a.n3<=289413):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have B1V:unW a.AET=
   11212776895-1888*(a.n0+a.n1)-1274*a.e2+138*a.e1:=by
  unfold unW Profile.AET uc0 Yf.base Bud ACO
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[B1V]
  change 1048575*((7458:ℤ)+2010)+a.MW*2010<=_
  lia
 ·
  dsimp only
  rw[B1V,hwf]
  change 1048575*((7458:ℤ)+2010-5)+a.MW*(2010-1)<=_
  lia
 .have all:=FXE t a.n0 a.n1 a.n3 a.e2 a.MW r B a.e1 _hf DId Sf TI hv hE hr hb
   (by omega) hzt (by omega) LN hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  .have AeF:uf6 1 (uiF 1 0) (uiG 1 0) a r=
     -1650566382095303401937+5934744845167527*t+12438749009313160*a.n0+6217789207446810*a.n1-6518987670917482*a.n3+469870660691978*a.e2-800248335366155*a.MW+799103533355430*r+10367317887214*a.e1:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[AeF];exact c0
  .have AeF:uf6 1 (uiF 1 1) (uiG 1 1) a r=
     -1650914478048890703687+5934744290877076*t+12438889086308762*a.n0+6217929865462218*a.n1-6518479646798504*a.n3+469611094593088*a.e2-800298375059520*a.MW+798051189897840*r+10299220150672*a.e1:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[AeF];exact c1
  .have AeF:uf6 1 (uiF 1 2) (uiG 1 2) a r=
     -1651115491421000983192+5934694251183711*t+12439030198921562*a.n0+6218070978075018*a.n1-6518479646798504*a.n3+469706315709988*a.e2-800198220930940*a.MW+797900958779340*r+10288905775372*a.e1:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[AeF];exact c2
  .have AeF:uf6 2 (uiF 2 0) (uiG 2 0) a r=
     -3301132760024355819782+11869489675354231*t+24877497987227882*a.n0+12435578399198420*a.n1-13037975325379386*a.n3+939741320197708*a.e2-1600496668712260*a.MW+1598207064692820*r+20734635748208*a.e1:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[AeF];exact c3
  .have AeF:uf6 2 (uiF 2 1) (uiG 2 1) a r=
     -3301828951931530423282+11869488566773329*t+24877778141219086*a.n0+12435859715229236*a.n1-13036959277141430*a.n3+939222187999928*a.e2-1600596748098990*a.MW+1596102377777640*r+20598440275124*a.e1:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[AeF];exact c4
  .have AeF:uf6 2 (uiF 2 2) (uiG 2 2) a r=
     -3302230978675750982292+11869388487386599*t+24878060366444686*a.n0+12436141940454836*a.n1-13036959277141430*a.n3+939412630233728*a.e2-1600396439841830*a.MW+1595801915540640*r+20577811524524*a.e1:=by
    unfold uf6 ukX ukQ umU
     BBm uie uiF uiG
    rw[B1V,hwf,Fin.sum_univ_six]
    simp only[Profile.AET,BfP,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[AeF];exact c5
end
section
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Qc Sv
section
noncomputable def ulZ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(uc0.base*ACO+(∑ i,ATl uc0 f i)+
  (uc0.b+uc0.Ov)*(three f).card)-1
def u3c {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.AAq
 let H:=UT q f.F
 let W:=ulZ f+2010*rho.natDegree
 let R:=↥(AZg f)
 let E:=↥(DY6 f)
 (∑ i,Fintype.card (sS (ABd uc0 f i) S q T))+
  (∑ i:R,Fintype.card (ubo.ARz (DZQ uc0 f i.val) S (ATl uc0 f i.val) J q (T+S*H)))+
  Fintype.card (ud2 E S (J+S) T H (fun e=>ATl uc0 f e.val))+
  Fintype.card (uwS 1005 J S (T+S*H) rho.natDegree)+
  Fintype.card (AJh wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (AND d))<
 Fintype.card (AJh wY W S q T J d.natDegree (AND d))+
  (∑ i,Fintype.card (sS (ABd uc0 f i-f.k i) (S-1) q (T-H)))+
  Fintype.card (ud7 E S (J+S) T H (fun e=>ATl uc0 f e.val) (fun e=>CLs f e.val))
def u3b {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Ajn K wY (ulZ f+2*1005*rho.natDegree) uc0.s q (q*uc0.AAq),
  (BAr (A3Q d) (source q (q*uc0.AAq) u)).natDegree<=uc0.J ->
  u0J f.F rho 1005 uc0.J (q*uc0.AAq+uc0.s*UT q f.F) u=0 ->
  umZ (rho^(2*1005))∣resultant f.F (source q (q*uc0.AAq) u) 1 uc0.s
private theorem G1k (q H h:ℕ) (hq:q=1\/q=2) (hi:H<=42*q)
  (vK:h+5*q<=H) (a:Profile) (r:ℤ)
  (positive:∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have AlY:0<uf6 q (42*q) 0 a r:=positive 1
 have A9Z:0<uf6 q (42*q) (37*q) a r:=positive 2
 have GUT:37*(q:ℤ)*uie q H a.AET=
   (42*(q:ℤ)-H)*uie q (5*q) a.AET+
   ((H:ℤ)-5*q-h)*uie q (42*q) a.AET+
   h*uie q (42*q) a.AET:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a=
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a+
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a+
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=GAC umw q H h (unW a.AET)
   (q*uc0.AAq) a.MW 1 0
  have rhs:=GAC umg q H h (unW a.AET-a.wf)
   (q*uc0.AAq) a.MW 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*GUT
 have delta:37*(q:ℤ)*ukQ q H h=
   (42*(q:ℤ)-H)*ukQ q (5*q) 0+
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0+
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r=
   (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r+
   ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r+
   h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have AF7:0<=42*(q:ℤ)-H:=by omega
 have AeX:0<=(H:ℤ)-5*q-h:=by omega
 have Am4:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have:=mul_pos e p₀;have:=mul_nonneg AeX AlY.le;have:=mul_nonneg Am4 A9Z.le;omega
 .have:=mul_nonneg AF7 p₀.le;have:=mul_pos e AlY;have:=mul_nonneg Am4 A9Z.le;omega
 .have:=mul_nonneg AF7 p₀.le;have:=mul_nonneg AeX AlY.le;have:=mul_pos e A9Z;omega
private theorem Jh2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Kw:∀ i,f.k i<=3):
  (ulZ f:ℤ)=unW (fun c=>CLp f c):=by
 exact M63 uc0 (by decide) (ATl uc0 f) (BhR f) (CLp f) (three f)
  (fun i=>(F9R uc0 f i (Kw i)).2.1) (HTw f (Bud uc0))
  (IA1 f Kw).2.2.2.2.2.symm
theorem HCh {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (height:UT q f.F<=42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:yK f z P Az)
  (Kw:∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (pass:uxV (A88 native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=UT q f.F
 let h:=AND d
 let MW:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+2010*r
 let T:=q*p.AAq
 let a:=A88 native MW
 have wEq:(W:ℤ)=unW a.AET+2010*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<-F9X native Kw MW,Jh2 f Kw]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,A88,native.weight]
 have aT:a.MW=(MW:ℤ):=rfl
 have GYi:f.WF<=W/\1048575*(p.J+p.s)+MW*p.s<=W/\
   1048575*(p.J-4+(p.s-1))+MW*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<-wEq,aT] at sr
  rw[<-wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=GYi
 have FHz:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have GS3:H<=T/\q*(p.J+p.s)+h*p.s<=T+1/\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at*
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=GS3
 have pos:=G1k q H h hq height FHz a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J MW h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) MW h (by decide) cr cs).2
 have GYk:AhM 1048575 W p.s q T p.J MW h 1=
   BBm umw W ((q:ℤ)*p.AAq) q h MW 1:=by
  change AhM 1048575 W 2010 q (q*396160864) 7458 MW h 1=
   BBm umw W ((q:ℤ)*396160864) q h MW 1
  have ht:((q*396160864:ℕ):ℤ)=(q:ℤ)*396160864:=by push_cast;rfl
  rw[<-ht]
  exact (ufm 1048575 W 2010 q (q*396160864) 7458 MW h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>BBm m W (q*396160864:ℕ) q h MW 1) FXK)
 have GYQ:AhM 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) MW h 2=
   BBm umg ((W:ℤ)-f.WF) ((q:ℤ)*p.AAq-H) q h MW 2:=by
  change AhM 1048575 (W-f.WF) 2009 q (q*396160864-H) 7454 MW h 2=
   BBm umg ((W:ℤ)-f.WF) ((q:ℤ)*396160864-H) q h MW 2
  have ht:((q*396160864-H:ℕ):ℤ)=(q:ℤ)*396160864-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<-Nat.cast_sub wle,<-ht]
  exact (ufm 1048575 (W-f.WF) 2009 q (q*396160864-H) 7454 MW h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>BBm m (W-f.WF:ℕ) (q*396160864-H:ℕ) q h MW 2) FXD)
 rw[GYk] at src
 rw[GYQ] at cof
 have CMj:∀ i:I,ABd p f i<=5500:=by
  intro i;have hi0:=Kw i;unfold uoj.ABd ATl;dsimp only[p,uc0,Yf.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have Ag7:=Jpg p f Kw H hT (by decide)
  (fun i=>by have:=CMj i;dsimp only[p,uc0] at*;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=CMj i;have:=Nat.sub_le (ABd p f i) (f.k i);dsimp only[p,uc0] at*;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (CLp f)<=uie q H a.AET:=
  le_of_eq ((G1y q H (CLp f)).trans
   (congrArg (uie q H) (F9X native Kw MW)))
 have EZf:=le_trans Ag7 de
 let CxP:=Fintype.card (uwS 1005 p.J p.s (T+p.s*H) r)
 have Gbq:(CxP:ℤ)=(umj:ℤ)*((q:ℤ)*p.AAq+(p.s:ℤ)*H+1)*r:=by
  dsimp only[CxP,T,p]
  rw[Jmw,G2S]
  push_cast;rfl
 have Gci:BBm umw W ((q:ℤ)*p.AAq) q h MW 1 -
   BBm umg ((W:ℤ)-f.WF) ((q:ℤ)*p.AAq-H) q h MW 2 -
   2*uie q H a.AET-2*(CxP:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU BBm
  rw[wEq,<-aW,<-aT,Gbq]
  ring
 have Et3:0<BBm umw W ((q:ℤ)*p.AAq) q h MW 1 -
   BBm umg ((W:ℤ)-f.WF) ((q:ℤ)*p.AAq-H) q h MW 2 -
   2*uie q H a.AET-2*(CxP:ℤ):=Gci.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2010*rho.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.AAq-UT q f.F) (uc0.J-4) d.natDegree (AND d) (by decide:1<wY),
  uf2 wY (ulZ f+2010*rho.natDegree) uc0.s q
   (q*uc0.AAq) uc0.J d.natDegree (AND d) (by decide:1<wY)]
 dsimp only[p,T,H,h,MW,r,W,CxP,uc0] at src cof EZf Et3 ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,EZf,Et3]
end
section
def u3a (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=15498/\
  E.card<=2097152*(42*q)+10000000000000000*q/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=396245284*q)/\
  Vi Q wY<=16764339665/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(2456:ℤ)*((Az z).card-(ACO:ℤ))<=381184259)
private theorem LR {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (BAu:ACO<=Az.card):
  ulZ f<∑ i,if i∈Az then 2*ABd uc0 f i else 2*ATl uc0 f i:=by
 exact MqB f.k (ATl uc0 f) Az uc0.base (uc0.b+uc0.Ov) ACO
  (uld.upI d) (by decide) BAu
private theorem LI (w reg ex3 ex2 ex1 wf c lineSum ordSum O1:ℤ)
  (hwt:w+1888*reg<=
    2*(2456*(ACO:ℤ)+944*reg+69*ex1+307*ex2+
     944*ex3)-1+2010*(wf-1048574))
  (AdN:(2*2456)*c+2*944*ex3+2010*ordSum<=lineSum)
  (charge:O1=wf-1048574-ordSum)
  (hg:O1<=82994) (he:ex2<=289413) (hu:ex1<=265701):
  w-lineSum+2*2456*(c-(ACO:ℤ))<=381184259:=by
 linarith only[hwt,AdN,charge,hg,he,hu]
private theorem Jhy (a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=944*r+69*u+307*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem LL (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf<=5671550)
  (hev:ex2+3*ex3<=289413) (hv:ex3<=96471) (hu:ex1<=265701)
  (h:w+2*944*reg<=
   2*(2456*1476660+(944*reg+69*ex1+307*ex2)+(944+0)*ex3)-1+
   2010*(wf-1048574)):w<=16764339665:=by
 have h1:wf-1048574<=4622976:=by omega
 have hx:1<=2*(2456*1476660+(944*reg+69*ex1+307*ex2)+(944+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu,Nat.zero_le ex3]
private theorem LP (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574<=wf)
  (h:w+2*944*reg<=
   2*(2456*1476660+(944*reg+69*ex1+307*ex2)+(944+0)*ex3)-1+
   2010*(wf-1048574)):
  (w:ℤ)+1888*(reg:ℤ)<=
   2*(2456*(1476660:ℤ)+944*(reg:ℤ)+69*(ex1:ℤ)+307*(ex2:ℤ)+944*(ex3:ℤ))-1+
   2010*((wf:ℤ)-1048574):=by
 have hx:1<=2*(2456*1476660+(944*reg+69*ex1+307*ex2)+(944+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
theorem Jhx {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (Sk:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=531402)
  (deriv:ujF.CLg f)
  (BdH:ucu.VF f+3*(three f).card<=289413)
  (A9d:(three f).card<=96471)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ t∈S,Nonempty (yK f t (P t) (Az t)))
  (BAu:∀ t∈S,ACO<=(Az t).card)
  (O1:∀ t∈S,VJ f.WF f.k (Az t)<82995)
  {z:K} (hz:z∈S) (d:yK f z (P z) (Az z))
  (s:Ra d.D) (mid:d.D.gj 1=0) (CXL:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map KT).eval (iV s)/KT (d.D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (LN:(8388608+160*(d.D.n3:ℤ)<=12*((d.D.Mg:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (ASX:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away:∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (B9P:u9X d.D rho.natDegree)
  (KG:Finset K) (GWD:KG.card<=10000000000000000*q)
  (units:∀ t∈S,t ∉ KG->IsCoprime rho (((ZG f.F t).coeff 1).eval (P t)))
  (FEm:u3b f den rho):
  u3a Kc Kl q S P Az:=by
 have C8x:∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ US i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d US
 have FJ8:ucu.VF f=yY d.D:=ucu.uss d
 have BGV:(three f).card=count f.k 3:=rfl
 have FnE:(d.D.Mg-5242874)+2*(d.D.n0+d.D.n1)<=531402:=by
  rw[d.weight,c0,c1];exact Sk
 have EzS:yY d.D+3*d.D.n3<=289413:=by
  rw[<-FJ8,c3,<-BGV];exact BdH
 obtain ⟨B,_,countB,common⟩:=B9P
 have hZ:=uqc.IEM s mid C8x R T normal B common
 have hwD:5242874<=d.D.Mg:=by rw[d.weight];exact ACs
 have F8y:tax d.D<=rho.natDegree+d.D.n0+BW8 d.D+yY d.D+d.D.n3+B.card:=countB
 have GYL:(d.D.gj 2).natDegree<=d.D.Mg-5242874:=by
  have h:=d.D.uh3 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have AQ2:d.D.Mg+1-5242875=d.D.Mg-5242874:=Nat.succ_sub_succ d.D.Mg 5242874
  exact AQ2 ▸ h
 have hzt:tax d.D<=d.D.Mg-5242874:=by
  have BSg:(Px (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:Px (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact BSg.trans GYL
 have A4y:uxV (A88 d den.natDegree) rho.natDegree:=by
  apply Jhw (A88 d den.natDegree) rho.natDegree B.card
  .exact Int.natCast_nonneg _
  .simp only[A88,d.weight];omega
  .simp only[A88];rw[d.weight];omega
  .simp only[A88];exact Int.natCast_nonneg _
  .simp only[A88];exact Int.natCast_nonneg _
  .simp only[A88];exact Int.natCast_nonneg _
  .simp only[A88];exact Int.natCast_nonneg _
  .simp only[A88];exact Int.natCast_nonneg _
  .exact Int.natCast_nonneg _
  .simp only[A88];exact_mod_cast u0L d.D
  .simp only[A88];omega
  .simp only[A88,<-ASX];rw[d.weight] at hzt ⊢;omega
  .simp only[A88,<-ASX];unfold yY BW8 at F8y;omega
  .simp only[A88]
   have hw:5242874<=d.D.Mg:=by rw[d.weight];exact ACs
   have h1:((d.D.Mg-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=531402:=by
    exact_mod_cast FnE
   rwa [Nat.cast_sub hw] at h1
  .unfold ujF.CLg at deriv
   simp only[A88,d.weight,c0,c1]
   omega
  .exact LN
  .simp only[A88];unfold yY at EzS;exact_mod_cast EzS
 have A5i:=HCh hq f height d US den red rho A4y
 have hH:UT q f.F<=q*uc0.AAq:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.AAq))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans ACs
 obtain ⟨Q,Eold,qn,qd,lossOld,AAq,wt,ord,Bx1⟩:=
  JpX uc0 rfl (by decide) (by decide) (ulZ f) 1005
   f CXL den red hH hwf rho pn away FEm
   (by rw[show 2*1005=2010 by decide];exact A5i)
 have qd':Q.natDegree<=15498:=qd.trans (by decide:uc0.J+4*uc0.s<=15498)
 let E:=Eold ∪ KG
 have Gb7:E.card<=2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold KG).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) GWD)
 have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=396245284*q:=by
  intro j a
  have h2:q*uc0.AAq+uc0.s*UT q f.F<=396245284*q:=by
   change q*396160864+2010*UT q f.F<=396245284*q;omega
  exact (AAq j a).trans h2
 have Ern:(ex2 f).card=ucu.VF f:=by
  have oY:ujU d.D=ex2 f:=(ICr d).2
  rw[<-oY,urY]
  exact (ucu.uss d).symm
 have hU:(ex1 f).card<=265701:=by
  have cnt:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  clear * - cnt Sk
  omega
 have hms:(∑ i,ATl uc0 f i)=944*(regular f).card+69*(ex1 f).card+307*(ex2 f).card:=by
  exact Jhy _ _ _ _ (JpU uc0 rfl f US)
 have IdG:uc0.base=2456:=by decide
 have hw1:wY-1=1048574:=by decide
 have Bhi:Vi Q wY<=16764339665:=by
  unfold ulZ at wt
  rw[hms,IdG,hw1] at wt
  dsimp only[uc0,ACO] at wt
  have I8H:(ex2 f).card+3*(three f).card<=289413:=by rw[Ern];exact BdH
  exact LL _ _ _ _ _ _ ALl I8H A9d hU wt
 have Bhg:∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.Azg
  have eq:ABm (ZG f.F t) (P t)=0:=by
   rw[<-b.message,<-b.AV0]
   unfold ubY.Mt.F
   exact b.D.A1m
  have SP (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval t:=by
   rw[udz,<-b.ARs,b.BR9,b.message,b.Atw]
  exact Bx1 t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq SP
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (LR b (BAu t ht))
 have BiU:∀ t∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az t,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(2456:ℤ)*((Az t).card-(ACO:ℤ))<=381184259:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:VJ f.WF f.k (Az t)<=82994:=by have:=O1 t ht;omega
  have Bc0:=uld.uz9 b US
  have AdN:=Jp7 uc0 rfl rfl b US
   (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) ord
  unfold ulZ at wt
  rw[hms,IdG,hw1] at wt
  dsimp only[uc0,ACO] at wt
  have hfl:1048574<=f.WF:=by omega
  have FRz:(Vi Q wY:ℤ)+1888*((regular f).card:ℤ)<=
    2*(2456*(ACO:ℤ)+944*((regular f).card:ℤ)+69*((ex1 f).card:ℤ)+307*((ex2 f).card:ℤ)+
     944*((three f).card:ℤ))-1+2010*((f.WF:ℤ)-1048574):=
   LP _ _ _ _ _ _ hfl wt
  have Gb4:((ex2 f).card:ℤ)<=289413:=by rw[Ern];omega
  change (2*(2456:ℤ))*((Az t).card:ℤ)+2*(944:ℤ)*((three f).card:ℤ)+
   (2010:ℤ)*_<=_ at AdN
  exact LI _ _ _ _ _ _ _ _ _ _ FRz AdN Bc0 hg Gb4 (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',Gb7,Bhh,Bhi,Bhg,BiU⟩
theorem Dgp {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q)
  (Sk:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=531402)
  (deriv:ujF.CLg f)
  (BdH:ucu.VF f+3*(three f).card<=289413)
  (A9d:(three f).card<=96471)
  (Axq:ujF.Geometry f)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ t∈S,Nonempty (yK f t (P t) (Az t)))
  (BAu:∀ t∈S,ACO<=(Az t).card)
  (O1:∀ t∈S,VJ f.WF f.k (Az t)<82995)
  {z:K} (hz:z∈S) (d:yK f z (P z) (Az z)) (low:A0F d)
  (s:Ra d.D) (mid:d.D.gj 1=0) (clean:DO9 f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map KT).eval (iV s)/KT (d.D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (LN:(8388608+160*(d.D.n3:ℤ)<=12*((d.D.Mg:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.Mg:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (ASX:tax d.D=den.natDegree)
  (ZU:1000000<S.card):
  u3a Kc Kl q S P Az:=by
 let use (t:K) (ht:t∈S):yK f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have DgM:A0F (use z hz):=anchor.symm ▸ low
 have FV3:(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨AeX,ACX,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have Qm:2*(f.WF-5242874)<S.card:=by omega
 have many:UT q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  Jpi hq S P Az use hz ACX sep.symm DgM Axq clean FV3 Qm many den red
 rw[anchor] at degree countSup points
 have CXL:=d.generic_middle_zero clean mid
 obtain ⟨KG,X7,units⟩:=Jpj S P Az use z d CXL rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have Drn:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.Mg+1-5242875 at Drn
 rw[d.weight] at Drn
 have dr:rho.natDegree<=428676:=by omega
 have cm:rho.natDegree*UT q f.F<=428676*(42*q):=Nat.mul_le_mul dr height
 have B1G:428676*(42*q)<=10000000000000000*q:=by
  rw[<-Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away:∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i DQn
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,DQn,map_zero]
  exact (points _ mapped).1 i rfl
 have Gzf:u3b f den rho:=by
  intro u Ex6 Acf
  exact Jph f den red CXL
   (ulZ f+2*1005*rho.natDegree) uc0.s (q*uc0.AAq) uc0.J 1005
   rho mon simple (fun x hx=>(points x hx).2.2) u Ex6 Acf
 have US:∀ i,f.k i<=3:=fun i=>d.orders ▸ low.Ajd i
 exact Jhx hq f ACs ALl height US Sk deriv BdH A9d S P Az
  native BAu O1 hz d s mid CXL R T normal LN den red ASX rho mon.ne_zero away
  countSup KG (X7.trans (cm.trans B1G)) units Gzf
end
end
end
end ProximityPrize.SubmissionBinaryLower.uAQd
end UnitZ45OuterExteriorJetCap1_6430
end ProofsZ45OuterSecond72
