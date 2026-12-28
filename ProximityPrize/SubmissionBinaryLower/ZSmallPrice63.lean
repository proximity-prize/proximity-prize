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

private theorem uAee (u:ℕ) (lo:512<u) (hi:u<3200)
 (dv:256∣u) (nh:u≠1024) (ne:u≠2048):
 Function.Injective (fun z:Fin (1+1) × Fin (128+1) × Fin (0+1) × Fin (255+1) =>
   z.1.val*8192+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 255) (lx : x' ≤ 255)
     (h : i * 8192 + j * u + x = i' * 8192 + j' * u + x') (li' : i' ≤ 1) : j ≤ j' := by
   by_contra! neq
   obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le neq.le
   rw [hv, add_mul] at h
   have sm : v ≤ 11 := by
     by_contra! bad
     have bound : 12 * 768 ≤ v * u := Nat.mul_le_mul bad (by omega)
     omega
   have big : 1 ≤ v := by omega
   interval_cases v <;> omega
 rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
 simp only [Nat.mul_zero, add_zero] at eq
 have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw [le_antisymm jj jj'] at eq
 ext <;> dsimp only <;> omega

private def uDbG:uk4.Certificate 7 1 high6:=
 ⟨[elt 2562227299748795566],
  [elt 7162794615518869917],by decide,by decide,by decide +kernel,by decide +kernel⟩

theorem uCWz [IsAlgClosed F] (high:uAQv F):uAQy F:=by
 intro S η p f R joint
 have d:=f.top
 by_cases hi:8192<S.U.natDegree
 ·have b:=high f joint hi
  omega
 by_cases med:3200≤S.U.natDegree
 ·by_cases sm:R.card≤1056
  ·omega
  have cut:=umz.uAds η f 1024 32 132 256 ((9216+132*S.U.natDegree)/256)
    (by omega) (by decide) (by decide) (by omega) (by decide)
    (umz.pass62 η f joint med (by omega) 1024 (by omega) (by omega))
  have c:=cut_card cut joint
  omega
 by_cases ep:0<S.e.natDegree
 ·have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
  have cut:Cut S ((8319+140*S.U.natDegree)/256):=
   Frame.uv6 η uDbG f hd ep 1 127 12 140 256 _
    (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
  have c:=cut_card cut joint
  omega
 have ed:S.e.natDegree=0:=by omega
 by_cases tiny:S.U.natDegree≤512
 ·have c:=cut_card (f.direct _ le_rfl) joint
  omega
 by_cases hit:S.U.natDegree=2048
 ·have c:=cut_card (uAYm.price η f ed hit) joint
  omega
 by_cases hit2:S.U.natDegree=1024
 ·have c:=cut_card (uAYn.price η f ed hit2) joint
  omega
 have cc:0+max 0 p.natDegree≤12:=by omega
 obtain ⟨u,v⟩:=f.axes ed (T:=S.U.natDegree) (by omega) cc
 have cut : Cut S ((8447 + 128 * S.U.natDegree) / 246) := by
   apply grid u v (flat S) 1 128 0 255 246 _ (by decide) (by rw [f.len]; decide)
   · exact uAee _ (by omega) (by omega) (by omega) hit2 hit
   · omega
   · decide
 have c:=cut_card cut joint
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
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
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
/-- In a positive Hasse derivative of a product, every summand which
differentiates a linearized factor loses its entire degree. -/
private theorem low65 (M p:F[X]) (lin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
    (i:ℕ):
    ∃ R:F[X],R.natDegree≤p.natDegree ∧
      hasseDeriv i (M*p) = M*hasseDeriv i p+R:=by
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
private theorem uDjR (M p:F[X]) (lin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
    (md:M.natDegree=2097152):
    ∃ R:F[X],R.natDegree≤4194304+p.natDegree∧
      hasseDeriv 4 (M^3*p)=M^3*hasseDeriv 4 p+R:=by
 obtain ⟨R,r,eq⟩:=low65 M p lin 4
 obtain ⟨S,s,eq2⟩:=low65 M (M*p) lin 4
 obtain ⟨T,t,eq3⟩:=low65 M (M*(M*p)) lin 4
 refine ⟨M*(M*R+S)+T,?_,?_⟩
 ·have c1:(M*p).natDegree≤2097152+p.natDegree:=natDegree_mul_le.trans (by omega)
  have c2:(M*(M*p)).natDegree≤4194304+p.natDegree:=natDegree_mul_le.trans (by omega)
  have b:(M*R+S).natDegree≤2097152+p.natDegree:=
   (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 ·rw[show M^3*p=M*(M*(M*p) ) by ring,eq3,eq2,eq]
  ring
theorem uBYH (M p U a c:F[X]) (μ:F) (mn:μ≠0)
    (lin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r) (md:M.natDegree=2097152)
    (hd:3*a.natDegree+c.natDegree<6291456)
    (pd:p.natDegree<2097152) (ud:4*U.derivative.natDegree<6291456)
    (eq:C μ*U^4=C μ*(a^3*c)+M^3*p):
    4*U.derivative.natDegree≤max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
 obtain ⟨R,r,hm⟩:=uDjR M p lin md
 have h:=congrArg (hasseDeriv 4) eq
 have scale (f:F[X]):hasseDeriv 4 (C μ*f)=C μ*hasseDeriv 4 f:=by
  rw[← smul_eq_C_mul,map_smul,smul_eq_C_mul]
 have fourth:hasseDeriv 4 (U^4)=U.derivative^4:=by
  simpa only[hasseDeriv_one,show (2:ℕ)^2=4 by decide,one_mul] using uyv 2 1 U
 rw[scale,fourth,map_add,scale,hm,add_left_comm] at h
 have low:(C μ*hasseDeriv 4 (a^3*c)+R).natDegree≤
      max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
  apply (natDegree_add_le _ _).trans
  refine max_le_max ?_ r
  rw[natDegree_C_mul mn]
  exact (ufC.natDegree_hasseDeriv_le _ _).trans (natDegree_mul_le.trans (by rw[natDegree_pow]))
 have d:=congrArg natDegree h
 rw[natDegree_C_mul mn,natDegree_pow] at d
 by_cases zero:hasseDeriv 4 p=0
 ·rw[zero,mul_zero,zero_add] at d
  omega
 have non:M≠0:=by intro z;rw[z,natDegree_zero] at md;omega
 have high:=natDegree_mul (pow_ne_zero 3 non) zero
 rw[natDegree_pow] at high
 rw[natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
 omega
private theorem uCEB (a c w p u r v t x y b:ℕ)
    (cap:t≤424556) (atop:a≤t) (wt:w≤a+c)
    (cd:c≤4194300+t)
    (grad:2*a+20971520+b=5*w+12*x+8*y)
    (fac:2*a+w=4194304+p)
    (deg:4*r=6291456+p)
    (row:w+r=a+v)
    (source:v≤max (a+5242874+t) (c+u))
    (ub:4*u≤max (3*a+c) (4194304+p)):
    2097172≤3*a+5*t+12*x+8*y:=by
 rcases le_max_iff.mp source with g|g<;>rcases le_max_iff.mp ub with h|h<;>omega
theorem uCEC (a c W M p U V u l:F[X]) (μ:F) (t x y b:ℕ)
    (mn:μ≠0) (an:a≠0) (wn:W≠0)
    (lin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r) (md:M.natDegree=2097152)
    (cap:t≤424556) (atop:a.natDegree≤t) (wt:W.natDegree≤a.natDegree+c.natDegree)
    (cd:c.natDegree≤4194300+t)
    (ud:u.natDegree≤1048575+t) (ld:l.natDegree≤5242874+t)
    (grad:2*a.natDegree+20971520+b=5*W.natDegree+12*x+8*y)
    (fac:a^2*W=M^2*p)
    (form:C μ*U^4=a^2*(C μ*(a*c)+W*M))
    (row:a*V+W*U=0) (vp:V=a*l+c*u) (der:u+U.derivative=0):
    2097172≤3*a.natDegree+5*t+12*x+8*y:=by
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
 have top:4*u.natDegree≤max (3*a.natDegree+c.natDegree) (4194304+p.natDegree):=by
  rw[←du]
  exact uBYH M p U a c μ mn lin md hi (by omega) (by rw[du];omega) eq
 have dlo:(C μ*(a^3*c)).natDegree<6291456:=by
  rw[natDegree_C_mul mn]
  exact natDegree_mul_le.trans_lt (by rw[natDegree_pow];omega)
 have dh:=natDegree_mul (pow_ne_zero 3 mo) pn
 rw[natDegree_pow,md] at dh
 have dk:=congrArg natDegree eq
 rw[natDegree_C_mul mn,natDegree_pow,natDegree_add_eq_right_of_natDegree_lt (by omega)] at dk
 have nn:U≠0:=by intro e;rw[e,natDegree_zero] at dk;omega
 have pay:a*V=W*U:=(eq_neg_of_add_eq_zero_left row).trans (by simp[CharTwo.neg_eq])
 have vn:V≠0:=by intro z;apply mul_ne_zero wn nn;rw[←pay,z,mul_zero]
 have q:=congrArg natDegree pay
 rw[natDegree_mul an vn,natDegree_mul wn nn] at q
 have src:V.natDegree≤max (a.natDegree+5242874+t) (c.natDegree+u.natDegree):=by
  rw[vp]
  exact (natDegree_add_le _ _).trans
    (max_le_max (natDegree_mul_le.trans (by omega)) natDegree_mul_le)
 exact uCEB _ _ _ _ _ _ _ t x y b cap atop wt cd grad (by omega) (by omega) q.symm src top

end
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 480000
set_option maxRecDepth 1520
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

theorem uDII {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (fac:uog D=uof D*H) (x:L):
  ((D.gj 2).map ι).rootMultiplicity x≤
    (z43J D H).rootMultiplicity x+(uhp (ufV D 0)).rootMultiplicity x ∧
  2*(Ndom.map ι).rootMultiplicity x ≤ 2*((D.gj 2).map ι).rootMultiplicity x+
     (z43W D).rootMultiplicity x:=by
 have rel:=(uzj S mid fac).2 x
 by_cases hx:∃ i:I,ufu i=x
 ·obtain ⟨i,rfl⟩:=hx
  have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
   fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
  have hu:=u1L S mid R T normal (D.y i) (ufu i)
  dsimp only at hu
  have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
  have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
  have hC_dvd:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
   have hrec:=u2U D mid i
   have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
    rw[← map_pow]; ring
   rw[heq] at hrec
   have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
   rw[hnode]
   simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
   hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
  have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i) :=
   (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
  rw[hM] at hu
  obtain ⟨par,lo,_⟩:=hu
  simp only[utL,hM,z43W,uqa] at rel ⊢
  clear * - par lo rel hCge
  by_cases a:D.k i=0
  ·simp only [a,↓reduceIte,Nat.zero_ne_one] at rel ⊢
   omega
  by_cases b:D.k i=1
  ·simp only [b,↓reduceIte,Nat.one_ne_zero] at rel ⊢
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
 simp only[nz,↓reduceIte,hM,z43W,uqa] at rel ⊢
 rw[hM] at par
 clear * - par lo rel
 by_cases ha:((D.gj 2).map ι).rootMultiplicity x≤2
 ·interval_cases e:((D.gj 2).map ι).rootMultiplicity x<;> omega
 omega
theorem uBkt {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (fac:uog D=uof D*H) (wn:z43W D≠0):
  ((D.gj 2).map ι).natDegree ≤ (z43J D H).natDegree+D.n0 ∧
  (Ndom.map ι)^2 ∣ ((D.gj 2).map ι)^2*z43W D:=by
 have loc:=uDII S mid R T normal fac
 have jn:=(uzj S mid fac).1
 have nn:=mul_ne_zero jn (ulM (ufV D 0))
 have div:((D.gj 2).map ι)∣z43J D H*uhp (ufV D 0):=by
  apply uAX8 (z43_an D) nn
  intro x
  rw[rootMultiplicity_mul nn]
  exact (loc x).1
 have deg:=natDegree_le_of_dvd div nn
 rw[natDegree_mul jn (ulM _),urI,u3S] at deg
 refine ⟨deg,?_⟩
 have n:=mul_ne_zero (pow_ne_zero 2 (z43_an D)) wn
 apply uAX8 (pow_ne_zero 2 z43_mn) n
 intro x
 rw[rootMultiplicity_mul n,uiK _ z43_mn,uiK _ (z43_an D)]
 exact (loc x).2

theorem uApg (D:ubN):
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let u:=((D.A0sh 0 2).comp (X^2)).map ι
 let l:=((D.A0sh 0 0).comp (X^2)).map ι
 c.natDegree≤4194300+(D.W_F-5242874) ∧
 u.natDegree≤1048575+(D.W_F-5242874) ∧
 l.natDegree≤5242874+(D.W_F-5242874):=by
 intro c u l
 constructor
 ·have h:=D.uh3 0
  change (D.gj 0).natDegree≤D.W_F+1-1048575 at h
  simp only[c,zero_pow (by decide:4≠0),map_zero,mul_zero,add_zero,natDegree_map_eq_of_injective ι.injective]
  clear * - h
  omega
 ·constructor
  ·have h:=D.ulA 2
   change 2*(D.Pj 2).natDegree≤D.W_F-4194300 at h
   have e2:D.A0sh 0 2=D.Pj 2:=by
    change D.Pj 2+C 0*D.Bsh 0 2=D.Pj 2
    simp
   rw[show u=((D.A0sh 0 2).comp (X^2)).map ι from rfl,natDegree_map_eq_of_injective ι.injective,e2,ujX]
   clear * - h
   omega
  ·have h:=D.ulA 0
   change 2*(D.Pj 0).natDegree≤D.W_F-0 at h
   have e0:D.A0sh 0 0=D.Pj 0:=by
    change D.Pj 0+C ((0:K)^2)*D.Pj 1+C ((0:K)^4)*D.Pj 2+C 0*D.Bsh 0 0=D.Pj 0
    simp
   rw[show l=((D.A0sh 0 0).comp (X^2)).map ι from rfl,natDegree_map_eq_of_injective ι.injective,e0,ujX]
   clear * - h
   omega
theorem uCEG {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (cap:D.W_F-5242874≤424556)
  (flat:(H*uhp (ufV D 1)).derivative=0):
  ((D.gj 2).map ι).natDegree≤D.n0+(H*uhp (ufV D 1)).natDegree ∧
  2097172≤3*((D.gj 2).map ι).natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1:=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
   fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform 0
 obtain ⟨_,grad,wn,_,_,res⟩:=uoi S mid 0
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh 0 2).comp (X^2)).map ι
 let l:=((D.A0sh 0 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]

 have w0:W≠0:=hmap_ne _ wn
 obtain ⟨U,mu,up⟩:=uAXB a c M W (d.map ι) (v.map ι) (ι μ) m0 w0 (hmap_ne _ dn) gg ff
 obtain ⟨A,rel,ae⟩:=uAXD a c M W (D.ResY.map ι) (a*l+c*u) n m H U (ι μ)
   m0 z43_mn mu rr gg eq up
 have z:A=0:=by
  rw[flat,mul_zero] at ae
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ae).resolve_left (C_ne_zero.mpr m0))
 have dz:=uAXC a c M W (a*l+c*u) n m U A u l rel gg rfl du dl
 rw[z,mul_zero,derivative_zero,mul_zero] at dz
 have kill:u+U.derivative=0:=(mul_eq_zero.mp dz.symm).resolve_left
   (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nn) (pow_ne_zero _ mm)) w0)
 rw[z,mul_zero] at rel
 have pay:a*(a*l+c*u)+W*U=0:=(mul_eq_zero.mp rel.symm).resolve_left
   (mul_ne_zero (pow_ne_zero _ nn) (pow_ne_zero _ mm))
 obtain ⟨ad,p,fac⟩:=uBkt S mid R T normal eq w0
 have hb:(z43J D H).natDegree=(H*uhp (ufV D 1)).natDegree:=by
  unfold z43J
  rw[derivative_mul,flat,mul_zero,add_zero,show (Ndom.map ι).derivative=C (ι μ) from mu,natDegree_C_mul m0]
 rw[hb,Nat.add_comm] at ad
 refine ⟨ad,?_⟩
 have grad:=u9K a c M W (D.ResY.map ι) (a*l+c*u) n m H rr gg eq
 change a^2*M^10*z43J D H=W^5*n^12*m^8 at grad
 have e:=congrArg natDegree grad
 have an:a≠0:=z43_an D
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ z43_mn)) (uzj S mid eq).1,
    natDegree_mul (pow_ne_zero _ an) (pow_ne_zero _ z43_mn),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ w0) (pow_ne_zero _ nn)) (pow_ne_zero _ mm),
    natDegree_mul (pow_ne_zero _ w0) (pow_ne_zero _ nn),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    z43_M,urI,urI,u3S,utz] at e
 have ge:2*a.natDegree+20971520+(z43J D H).natDegree=5*W.natDegree+12*D.n0+8*D.n1:=by
  unfold a W;clear * - e;omega
 obtain ⟨cd,ud,ld⟩:=uApg D
 change a^2*W=M^2*p at fac
 have wt:W.natDegree≤a.natDegree+c.natDegree:=by
  rw[←gg]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 exact uCEC a c W (Ndom.map ι) p U (a*l+c*u) u l (ι μ) (D.W_F-5242874) D.n0 D.n1 (z43J D H).natDegree
   m0 an w0 uBQW z43_M cap (z43_t D) wt cd ud ld ge fac up pay rfl kill
theorem uDeI {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (small:(H*uhp (ufV D 1)).natDegree<2097152)
  (nflat:(H*uhp (ufV D 1)).derivative≠0):
  2097172≤3*((D.gj 2).map ι).natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1:=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
   fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform 0
 obtain ⟨_,grad,wn,_,_,res⟩:=uoi S mid 0
 let c:=(D.gj 0+D.gj 2*C ((0:K)^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh 0 2).comp (X^2)).map ι
 let l:=((D.A0sh 0 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have w0:W≠0:=hmap_ne _ wn
 have jl:2097152≤(z43J D H).natDegree:=by
  obtain ⟨md0,nn0,_⟩:=ucP.ue4
  have sm:((Ndom.map ι).derivative*(H*uhp (ufV D 1))).natDegree<2097152:=by
   rw[derivative_map,md0,Polynomial.map_C]
   exact natDegree_mul_le.trans_lt (by rw[natDegree_C];omega)
  have big:2097152≤(Ndom.map ι*(H*uhp (ufV D 1)).derivative).natDegree:=by
   rw[natDegree_mul z43_mn nflat,z43_M];omega
  unfold z43J
  rw[derivative_mul,natDegree_add_eq_right_of_natDegree_lt (lt_of_lt_of_le sm big)]
  exact big
 have grad:=u9K a c M W (D.ResY.map ι) (a*l+c*u) n m H rr gg eq
 change a^2*M^10*z43J D H=W^5*n^12*m^8 at grad
 have e:=congrArg natDegree grad
 have an:a≠0:=z43_an D
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ z43_mn)) (uzj S mid eq).1,
    natDegree_mul (pow_ne_zero _ an) (pow_ne_zero _ z43_mn),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ w0) (pow_ne_zero _ nn)) (pow_ne_zero _ mm),
    natDegree_mul (pow_ne_zero _ w0) (pow_ne_zero _ nn),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    z43_M,urI,urI,u3S,utz] at e
 have ge:2*a.natDegree+20971520+(z43J D H).natDegree=5*W.natDegree+12*D.n0+8*D.n1:=by
  unfold a W;clear * - e;omega
 obtain ⟨cd,ud,ld⟩:=uApg D
 have wt:W.natDegree≤a.natDegree+c.natDegree:=by
  rw[←gg]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 change c.natDegree≤4194300+(D.W_F-5242874) at cd
 change 2097172≤3*a.natDegree+5*(D.W_F-5242874)+12*D.n0+8*D.n1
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

def uAh4 (M n m q l:ℕ):Prop:=
 (M=0∧n=0∧m=0∧q=0∧l=0)∨
 (M=1∧n=1∧m=0∧q=0∧l=0)∨
 (M=1∧n=0∧m=1∧q=1∧l=2)∨
 (M=1∧n=0∧m=0∧q=3∧l=4)

private theorem uBiC (a c M n m w f b j A r s q l:ℕ)
    (site:uAh4 M n m q l)
    (cq:q≤c) (lo:a+c-1≤w) (one:a+c=1→w=0)
    (par:w%4=(2*a+2*M)%4)
    (pr:f+12*n+8*m=a+11*M+b)
    (gr:2*a+10*M+j=5*w+12*n+8*m)
    (ao:a+n≤A)
    (units:2*M+A+j=b+(4*n+2*m+w+s))
    (ro:2*a+min (a+c) (w+M)≤4*r)
    (fr:min (a+4*min (a+l) (c+min s (r-1))) (c+4*w)≤f):
    a≤n+b:=by
 by_contra! h
 rcases site with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
 ·by_cases e:a+c=1
  ·have:=one e;omega
  omega
 ·omega
 ·omega
 ·omega

private theorem uAXa {x:F} {p q:F[X]} {i j:ℕ} (e:(X-C x)^i∣p) (f:(X-C x)^j∣q):
    (X-C x)^min i j∣p+q:=
 dvd_add ((pow_dvd_pow _ (min_le_left i j)).trans e) ((pow_dvd_pow _ (min_le_right i j)).trans f)
private theorem u8G {x:F} {p q:F[X]} {i j:ℕ} (e:(X-C x)^i∣p) (f:(X-C x)^j∣q):
    (X-C x)^(i+j)∣p*q:=by rw[pow_add];exact mul_dvd_mul e f
private theorem uAkZ {x:F} {p:F[X]} {i:ℕ} (e:(X-C x)^i∣p) (k:ℕ):
    (X-C x)^(k*i)∣p^k:=by rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd e k

private theorem uint65 (a c W M U:F[X]) (x:F) (μ:F) (mn:μ≠0)
    (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
    ∃ r:ℕ,2*a.rootMultiplicity x+min (a.rootMultiplicity x+c.rootMultiplicity x)
        (W.rootMultiplicity x+M.rootMultiplicity x)≤4*r ∧ (X-C x)^(r-1)∣U.derivative:=by
 by_cases uz:U=0
 ·refine ⟨2*a.rootMultiplicity x+min (a.rootMultiplicity x+c.rootMultiplicity x)
        (W.rootMultiplicity x+M.rootMultiplicity x),by omega,?_⟩
  rw[uz,derivative_zero];exact dvd_zero _
 have dvd:=u8G (uAkZ (pow_rootMultiplicity_dvd a x) 2)
   (uAXa (dvd_mul_of_dvd_right (u8G (pow_rootMultiplicity_dvd a x) (pow_rootMultiplicity_dvd c x)) (C μ))
    (u8G (pow_rootMultiplicity_dvd W x) (pow_rootMultiplicity_dvd M x)))
 rw[←form,←le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
   u08 _ mn,zero_add,uiK _ uz] at dvd
 refine ⟨U.rootMultiplicity x,dvd,?_⟩
 by_cases zd:U.derivative=0
 ·rw[zd];exact dvd_zero _
 exact (le_rootMultiplicity_iff zd).mp (u6n U x zd)

theorem uCcz [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (bd:(H*m).derivative≠0)
  (q ell:ℕ) (site:uAh4 (M.rootMultiplicity x) (n.rootMultiplicity x) (m.rootMultiplicity x) q ell)
  (cq:q≤c.rootMultiplicity x) (lp:(X-C x)^ell∣l)
  (lo:a.rootMultiplicity x+c.rootMultiplicity x-1≤W.rootMultiplicity x)
  (one:a.rootMultiplicity x+c.rootMultiplicity x=1→W.rootMultiplicity x=0)
  (par:W.rootMultiplicity x%4=(2*a.rootMultiplicity x+2*M.rootMultiplicity x)%4):
  a.rootMultiplicity x≤n.rootMultiplicity x+(H*m).rootMultiplicity x:=by
 obtain ⟨U,md,form⟩:=uAXB a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=uAXD a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=uAXC a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=uAlz M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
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
 obtain ⟨r,ro,rd⟩:=uint65 a c W M U x μ mn form
 have pu:(X-C x)^min ((u+U.derivative).rootMultiplicity x) (r-1)∣u:=by
  have h:=uAXa (pow_rootMultiplicity_dvd (u+U.derivative) x) rd
  rwa[add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
 have pv:=uAXa (u8G (pow_rootMultiplicity_dvd a x) lp) (u8G (pow_rootMultiplicity_dvd c x) pu)
 rw[←vp] at pv
 have pf:=uAXa (u8G (pow_rootMultiplicity_dvd a x) (uAkZ pv 4))
   (u8G (pow_rootMultiplicity_dvd c x) (uAkZ (pow_rootMultiplicity_dvd W x) 4))
 rw[←fr,←le_rootMultiplicity_iff pn] at pf
 exact uBiC _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cq lo one par pb jo (by clear * - ao;omega) eq ro pf
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem uCTo {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤424000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (hit:∀ x∈ufV D 3,16≤H.rootMultiplicity x)
  (bd:(H*uhp (ufV D 1)).derivative≠0)
  (x:L) (y:K) (q ell:ℕ)
  (site:uAh4 ((Ndom.map ι).rootMultiplicity x) ((uhp (ufV D 0)).rootMultiplicity x)
      ((uhp (ufV D 1)).rootMultiplicity x) q ell)
  (cq:q≤((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x)
  (lp:(X-C x)^ell∣((D.A0sh y 0).comp (X^2)).map ι):
  ((D.gj 2).map ι).rootMultiplicity x≤(uhp (ufV D 0)).rootMultiplicity x+
   (H*uhp (ufV D 1)).rootMultiplicity x:=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal y x
 dsimp only at hu
 obtain ⟨par,lo,one,_⟩:=hu
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform y
 obtain ⟨_,grad,wn,_,_,res⟩:=uoi S mid y
 let c:=(D.gj 0+D.gj 2*C (y^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh y 2).comp (X^2)).map ι
 let l:=((D.A0sh y 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,urI,utz,z43_M]
  have ff:=u5z D hn eq
  omega
 have hits (x:L) (hx:x∈ufV D 3):16≤(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (hit x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,urI,urI,u3S,utz,z43_M]
  have aa:=z43_t D
  have ff:=u5z D hn eq
  omega
 exact uCcz a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (hmap_ne d dn) (z43_an D) (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space bd q ell site cq lp lo one par

theorem uDeH {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤424000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (hit:∀ x∈ufV D 3,16≤H.rootMultiplicity x)
  (bd:(H*uhp (ufV D 1)).derivative≠0):
  ((D.gj 2).map ι).natDegree≤D.n0+(H*uhp (ufV D 1)).natDegree:=by
 have loc:=uCTo S mid R T normal hn eq h upper small room triples hit bd
 let n:=uhp (ufV D 0)
 let B:=H*uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have bn:B≠0:=mul_ne_zero hn (ulM _)
 have dv:(D.gj 2).map ι∣n*B:=by
  apply uAX8 (z43_an D) (mul_ne_zero nn bn)
  intro x
  rw[rootMultiplicity_mul (mul_ne_zero nn bn)]
  by_cases hx:∃ i:I,ufu i=x
  ·obtain ⟨i,rfl⟩:=hx
   have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
    fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
   have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
   have hm0:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
   have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
    rw[hnode]
    simpa only [Fin.val_zero,Nat.sub_zero] using
     u8D (D.upQ i 0).1
   have hC_dvd:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
    have hrec:=u2U D mid i
    have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
     rw[← map_pow]; ring
    rw[heq] at hrec
    have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
    rw[hnode]
    simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
     Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
   have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
    hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
   have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i) :=
    (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
   by_cases hh:D.k i=0
   ·refine loc (ufu i) (D.y i) 0 0 ?_ ?_ ?_
    ·rw[hm0,uxS,uxS,hh]
     exact Or.inr (Or.inl (by decide))
    ·omega
    ·rw[pow_zero];exact one_dvd _
   by_cases ht:D.k i=1
   ·refine loc (ufu i) (D.y i) 1 2 ?_ ?_ ?_
    ·rw[hm0,uxS,uxS,ht]
     exact Or.inr (Or.inr (Or.inl (by decide)))
    ·omega
    ·exact (pow_dvd_pow _ (by omega)).trans hL
   refine loc (ufu i) (D.y i) 3 4 ?_ ?_ ?_
   ·rw[hm0,uxS,uxS,ite_eq_right hh,ite_eq_right ht]
    exact Or.inr (Or.inr (Or.inr (by decide)))
   ·omega
   ·exact (pow_dvd_pow _ (by omega)).trans hL
  push Not at hx
  have nz (k:ℕ):x∉ufV D k:=by
   intro h
   obtain ⟨i,_,he⟩:=Finset.mem_map.mp h
   exact hx i he
  refine loc x 0 0 0 ?_ ?_ ?_
  ·rw[u5P x hx,uqa,uqa,ite_eq_right (nz 0),ite_eq_right (nz 1)]
   exact Or.inl (by decide)
  ·omega
  ·rw[pow_zero];exact one_dvd _
 have de:=natDegree_le_of_dvd dv (mul_ne_zero nn bn)
 rw[natDegree_mul nn bn,show n=uhp (ufV D 0) from rfl,urI,u3S] at de
 exact de

theorem uCPH {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (bound:D.W_F-5242874≤424556)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤424000)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3):
  ((D.gj 2).map ι).natDegree≤D.n0+D.n1+h ∧
  3*(D.W_F-5242874)≤3*D.n0+4*(D.n1+h)+4:=by
 obtain ⟨H,hn,eq⟩:=uBQT S mid cap R T normal
 have deg:H.natDegree≤ h:=by
  have d:=u5z D hn eq
  omega
 have triples:(ufV D 3).card=D.n3:=by
  rw[ufV,Finset.card_map]
  unfold ubN.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have sep:Disjoint (ufV D 1) (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(utL D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have ht (x:L) (hx:x∈ufV D 3):16≤ H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(uACm S mid cap R T normal i).1
  have hh:=uACl D hn eq i
  simp[u1M,h3] at hl hh
  omega
 have bb:(H*uhp (ufV D 1)).natDegree≤D.n1+h:=by
  rw[natDegree_mul hn (ulM _),urI,utz];omega
 by_cases flat:(H*uhp (ufV D 1)).derivative=0
 ·obtain ⟨ad,low⟩:=uCEG S mid R T normal hn eq bound flat
  clear * - bb ad low upper;omega
 have low:=uDeI S mid R T normal hn eq (by clear * - bb small;omega) flat
 have ad:=uDeH S mid R T normal hn eq h upper small space triples ht flat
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
open udH (diagonalTop)
set_option maxHeartbeats 1500000
def umw:Fin 8→ℕ:= ![14996320,70988831235,1354444195,74437098644686170,430569542517949296115,12019813803424119170,11463000591355,1361555785045]
private theorem uAPq:
  affineMoments 1048575 2010 7458 2011 = ![2023066,2710908440,0,2842589462018780,4285914261358815545,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPr:
  affineMoments 1048575 2010 7458 7459 = ![12976270,54568854140,0,57219523869163880,290141056038679938125,0,0,0]:=by
 apply udB 1048575 2010 7458 2011 2724 0 2010 0 2011 0 0 (by decide) _ _ uAPq
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem uAl8:
  affineMoments 1048575 2010 7458 9469=umw:=by
 apply udB 1048575 2010 7458 7459 1005 1 2009 2 2009 2 (-2) (by decide) _ _ uAPr
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def umg:Fin 8→ℕ:= ![14980823,70878020253,1352424145,74320905042296543,429669540293364854973,11995505639261804150,11439818493535,1358848916705]
private theorem uAEA:
  affineMoments 1048575 2009 7454 2010 = ![2021055,2706866330,0,2838351008546585,4277394969879703595,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEB:
  affineMoments 1048575 2009 7454 7454 = ![12960773,54468143408,0,57113921134397953,289413176604626960963,0,0,0]:=by
 apply udB 1048575 2009 7454 2010 2722 0 2009 0 2010 0 0 (by decide) _ _ uAEA
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEC:
  affineMoments 1048575 2009 7454 7455 = ![12962782,54483118494,0,57129623633183367,289530223030573436919,0,0,0]:=by
 rw[show (7455:ℕ)=7454+1 by decide,momentsNext,uAEB]
 decide +kernel
private theorem uAED:
  affineMoments 1048575 2009 7454 9463 = ![14980822,70878010790,1352422136,74320895119633327,429669446395202841965,11995485704631403206,11439799482368,1358844880624]:=by
 apply udB 1048575 2009 7454 7455 1004 1 2009 2 2007 2 (-2) (by decide) _ _ uAEC
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem uAau:
  affineMoments 1048575 2009 7454 9464=umg:=by
 rw[show (9464:ℕ)=9463+1 by decide,momentsNext,uAED]
 decide +kernel
theorem uAeH (t n₀ n₁ v E z r B F:ℤ) (hf:0≤F) (hle:F≤n₁)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤424556) (hzt:z≤t) (supply:z≤r+n₀+v+E+F+B)
  (band:(8388608+160*v≤12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1688966001447300176289+6090625641655515*t+12765460934547088*n₀+6381103350938010*n₁-6690213818193250*v+478985249670864*E-821267674753955*z+820101957977670*r+10640146321534*F ∧
  0 < -1689313661772936228119+6090625087365064*t+12765601011542690*n₀+6381244008953418*n₁-6689705794074272*v+478730946583472*E-821317714447320*z+819049614520080*r+10572048584992*F ∧
  0 < -1689514733886161259624+6090575047671699*t+12765742124155490*n₀+6381385121566218*n₁-6689705794074272*v+478826616151472*E-821217560318740*z+818899383401580*r+10561734209692*F ∧
  0 < -3377931998740528770726+12181251268330207*t+25530921837695738*n₀+12762206686180820*n₁-13380427619930922*v+957970498163424*E-1642535347487860*z+1640203913937300*r+21280292616848*F ∧
  0 < -3378627319391800874386+12181250159749305*t+25531201991686942*n₀+12762488002211636*n₁-13379411571692966*v+957461891988640*E-1642635426874590*z+1638099227022120*r+21144097143764*F ∧
  0 < -3379029463618250937396+12181150080362575*t+25531484216912542*n₀+12762770227437236*n₁-13379411571692966*v+957653231124640*E-1642435118617430*z+1637798764785120*r+21123468393164*F:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
section
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Part 1: Plan Constants, `64.51` P64 Allowance Receipt, and Moment Receipts -/
abbrev uc0:Plan:=⟨3400,2010,944,7458,0,406566220,0,69,304,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,1416,10615160508,101,90,428155,14578129201,(if q=1 then 25191192557 else 43094401042),0,0⟩
theorem uAhd (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 2456 15498 16752205003 371550851 q (406650640*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def uiF (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem uA3b:
  rankKerD 2455 2009=8510898705∧localMoment 2455 2009=20505197528345:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3c:
  rankKerD 2456 2009=8518750324∧localMoment 2456 2009=20529432027510:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3d:
  rankKerD 2456 2010=8521867201∧localMoment 2456 2010=20540664666430:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3h:
  rankKerD 2524 2009=9062088990∧localMoment 2524 2009=22224112269190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3i:
  rankKerD 2525 2010=9073539865∧localMoment 2525 2010=22261816566905:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3o:
  rankKerD 2758 2009=11073820569∧localMoment 2758 2009=28788374604262:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3p:
  rankKerD 2760 2010=11096055145∧localMoment 2760 2010=28864937893310:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3s:
  rankKerD 3397 2009=17688388812∧localMoment 3397 2009=53199928871623:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3t:
  rankKerD 3398 2009=17700026329∧localMoment 3398 2009=53246322231782:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3u:
  rankKerD 3400 2010=17730061865∧localMoment 3400 2010=53366751812030:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def ukW (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(3116877,8518750324,-11232638920),
  (10968496,8510898705,-35467138085),
  (11450875,9062088990,-37704297715),
  (30035536,17700026329,-120429580248),
  (22234576,11073820569,-76563289048),
  (41673053,17688388812,-166822940407)] c
def ukY:Fin 6→ℤ:= ![0,0,0,3409728,0,0]
def ukw:Fin 6→ℤ:= ![0,0,573804,0,703456,0]
def ukx:Fin 6→ℤ:= ![0,0,1402726185,0,7328560528,0]
def umj:ℕ:=14565465
theorem uAEy:
  (∑ i:Fin 1005,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 1005,(a+2*i.val+1))=1005*(a+1)+2*(1005*1004/2):=by
  have eq (i:Fin 1005):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1005,if h:i<1005 then (⟨i,h⟩:Fin 1005).val else 0) =
    ∑ i∈Finset.range 1005,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
  usa s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem uAmg:
  (∑ i∈Finset.range 304,(((((2010:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=703456:=by
 have h:=uxM 304 2011 2 0
 have eq:(∑ i∈Finset.range 304,(((((2010:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 304,((2011:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 304,((2011:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmi:
  (∑ i∈Finset.range 304,
   (((((2010:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7458+2010:ℕ):ℤ)+5*i+1)))) =
   7328560528:=by
 have h:=uxM 304 19042159 31004 12
 have eq:(∑ i∈Finset.range 304,
   (((((2010:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7458+2010:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 304,((19042159:ℤ)+(31004:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 304,((19042159:ℤ)+(31004:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmh:
  (∑ i∈Finset.range 69,(((((2010:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=573804:=by
 have h:=uxM 69 8044 8 0
 have eq:(∑ i∈Finset.range 69,(((((2010:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 69,((8044:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 69,((8044:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmj:
  (∑ i∈Finset.range 69,
   (((((2010:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((7458+2010:ℕ):ℤ)+5*i+1)))) =
   1402726185:=by
 have h:=uxM 69 19042159 37037 18
 have eq:(∑ i∈Finset.range 69,
   (((((2010:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((7458+2010:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 69,((19042159:ℤ)+(37037:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 69,((19042159:ℤ)+(37037:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def rebate75:Fin 6→ℤ:= ![0,0,0,46547495400,0,0]
def uie (q H:ℕ) (n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-rebate75 c*q +
  ukw c*(T+1)+ukx c*H)
theorem uAEc (q H:ℕ) (n:Fin 6→ℕ):
  uxv uc0 q H n=uie q H (fun c=> n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt uc0 q H c =
   (ukW c).1*(q*uc0.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[primaryDebt,ukW,uc0,Plan.base,classOrder,classPrimary,classMiss,
    uA3b.1,uA3b.2,
    uA3c.1,uA3c.2,
    uA3d.1,uA3d.2,
    uA3h.1,uA3h.2,
    uA3i.1,uA3i.2,
    uA3o.1,uA3o.2,
    uA3p.1,uA3p.2,
    uA3s.1,uA3s.2,
    uA3t.1,uA3t.2,
    uA3u.1,uA3u.2] <;>
   ring
 have hr:regularDebt uc0 q H c =
   ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-rebate75 c*q:=by
  fin_cases c
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice,Plan.base,classPrimary,classMiss]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a => Fin.elim0 a.1.1⟩
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·change (Fintype.card (ubo.TightTests 3400 2010 944 7458 q
    (q*406566220+2010*H)):ℤ)=3409728*((q:ℤ)*406566220+2010*H+1)-46547495400*q
   have ct:=ubo.uvV 3400 2010 944 7458 q (q*406566220+2010*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 3400 2010 944 7458=279284972400 by decide] at ct
   generalize Fintype.card (ubo.TightTests 3400 2010 944 7458 q (q*406566220+2010*H))=nn at ct ⊢
   clear * - ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c =
   ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 2010 (7458+2010) (q*406566220) H 69 4 =
    573804*((q:ℤ)*406566220+1)+1402726185*H
   rw[u81,uAmh,uAmj]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 2010 (7458+2010) (q*406566220) H 304 1 =
    703456*((q:ℤ)*406566220+1)+7328560528*H
   rw[u81,uAmg,uAmi]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (n:Fin 6→ℤ):ℤ:=
 2*((uc0.base:ℤ)*A6430+(∑ c,n c*classMiss uc0 c) +
  ((uc0.b:ℤ)+uc0.boost)*n 5)-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.counts
 let T:ℤ:=q*uc0.seed
 momentFormula umw W T q h a.tau 1 -
  momentFormula umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 2010*(umU umw T q h -
     umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.counts+2010*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s≤ W ∧
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem uAE0 (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5667430)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤527181)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<333107001+1053*a.n3)
  (band:(8388608+160*a.n3≤12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))))
  (hEv:a.e2+3*a.n3≤282504):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:unW a.counts =
   11213562815-1888*(a.n0+a.n1)-1280*a.e2+138*a.e1:=by
  unfold unW Profile.counts uc0 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((7458:ℤ)+2010)+a.tau*2010≤_
  omega
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((7458:ℤ)+2010-5)+a.tau*(2010-1)≤_
  omega
 ·have all:=uAeH t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -1688966001447300176289+6090625641655515*t+12765460934547088*a.n0+6381103350938010*a.n1-6690213818193250*a.n3+478985249670864*a.e2-821267674753955*a.tau+820101957977670*r+10640146321534*a.e1 :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -1689313661772936228119+6090625087365064*t+12765601011542690*a.n0+6381244008953418*a.n1-6689705794074272*a.n3+478730946583472*a.e2-821317714447320*a.tau+819049614520080*r+10572048584992*a.e1 :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -1689514733886161259624+6090575047671699*t+12765742124155490*a.n0+6381385121566218*a.n1-6689705794074272*a.n3+478826616151472*a.e2-821217560318740*a.tau+818899383401580*r+10561734209692*a.e1 :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -3377931998740528770726+12181251268330207*t+25530921837695738*a.n0+12762206686180820*a.n1-13380427619930922*a.n3+957970498163424*a.e2-1642535347487860*a.tau+1640203913937300*r+21280292616848*a.e1 :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -3378627319391800874386+12181250159749305*t+25531201991686942*a.n0+12762488002211636*a.n1-13379411571692966*a.n3+957461891988640*a.e2-1642635426874590*a.tau+1638099227022120*r+21144097143764*a.e1 :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -3379029463618250937396+12181150080362575*t+25531484216912542*a.n0+12762770227437236*a.n1-13379411571692966*a.n3+957653231124640*a.e2-1642435118617430*a.tau+1637798764785120*r+21123468393164*a.e1 :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[hval];exact c5
end
section
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(uc0.base*A6430+(∑ i,missed uc0 f i) +
  (uc0.b+uc0.boost)*(three f).card)-1
def u3c {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+2010*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (primaryTest uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=> missed uc0 f e.val)) +
  Fintype.card (uwS 1005 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=> missed uc0 f e.val) (fun e=> tailDegree f e.val))
def u3b {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*1005*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree≤ uc0.J →
  u0J f.F rho 1005 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0 →
  umZ (rho^(2*1005))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem uAE1 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts =
   (42*(q:ℤ)-H)*uie q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
   h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=uABE umw q H h (unW a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=uABE umg q H h (unW a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r =
   (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
   h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0≤42*(q:ℤ)-H:=by omega
 have z₁:0≤(H:ℤ)-5*q-h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem uAQE {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3):
  (ulZ f:ℤ)=unW (fun c=> classCount f c):=by
 exact uBQM uc0 (by decide) (missed uc0 f) (pointClass f) (classCount f) (three f)
  (fun i=> (uAAB uc0 f i (cap i)).2.1) (sum_class f (classMiss uc0))
  (uASf f cap).2.2.2.2.2.symm
theorem uAPv {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i≤3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (pass:uxV (nativeProfile native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+2010*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=unW a.counts+2010*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← uAAQ native cap tau,uAQE f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)≤ W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J-4+(p.s-1))+h*(p.s-1)≤ T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=uAE1 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2010 q (q*406566220) 7458 tau h 1 =
   momentFormula umw W ((q:ℤ)*406566220) q h tau 1
  have ht:((q*406566220:ℕ):ℤ)=(q:ℤ)*406566220:=by push_cast;rfl
  rw[← ht]
  exact (ufm 1048575 W 2010 q (q*406566220) 7458 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*406566220:ℕ) q h tau 1) uAl8)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 2009 q (q*406566220-H) 7454 tau h 2 =
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*406566220-H) q h tau 2
  have ht:((q*406566220-H:ℕ):ℤ)=(q:ℤ)*406566220-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (ufm 1048575 (W-f.WF) 2009 q (q*406566220-H) 7454 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*406566220-H:ℕ) q h tau 2) uAau)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤5500:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=uAin p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (classCount f)≤ uie q H a.counts:=
  le_of_eq ((uAEc q H (classCount f)).trans
   (congrArg (uie q H) (uAAQ native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 1005 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[uAeG,uAEy]
  push_cast;rfl
 have hwfEq:momentFormula umw W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU momentFormula
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < momentFormula umw W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2010*rho.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+2010*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤15498 ∧
  E.card≤2097152*(42*q)+10000000000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤406650640*q) ∧
  ubm Q wY≤16752205003 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2456:ℤ)*((Az z).card-(A6430:ℤ))≤371550851)
private theorem uAiv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430≤ Az.card):
  ulZ f < ∑ i,if i∈Az then 2*primary uc0 f i else 2*missed uc0 f i:=by
 exact uA3S f.k (missed uc0 f) Az uc0.base (uc0.b+uc0.boost) A6430
  (uld.upI d) (by decide) agreement
private theorem uAeR (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1888*reg ≤
    2*(2456*(A6430:ℤ)+944*reg+69*ex1+304*ex2 +
     944*ex3)-1+2010*(wf-1048574))
  (hord:(2*2456)*c+2*944*ex3+2010*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤81300) (he:ex2≤282504) (hu:ex1≤263590):
  w-lineSum+2*2456*(c-(A6430:ℤ))≤371550851:=by
 linarith only[hwt,hord,charge,hg,he,hu]
private theorem uAGW (a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=944*r+69*u+304*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem uAhe (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf≤5667430)
  (hev:ex2+3*ex3≤282504) (hv:ex3≤94168) (hu:ex1≤263590)
  (h:w+2*944*reg ≤
   2*(2456*1476820+(944*reg+69*ex1+304*ex2)+(944+0)*ex3)-1 +
   2010*(wf-1048574)):w≤16752205003:=by
 have h1:wf-1048574≤4618856:=by omega
 have hx:1≤2*(2456*1476820+(944*reg+69*ex1+304*ex2)+(944+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu,Nat.zero_le ex3]
private theorem uAhf (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574≤ wf)
  (h:w+2*944*reg ≤
   2*(2456*1476820+(944*reg+69*ex1+304*ex2)+(944+0)*ex3)-1 +
   2010*(wf-1048574)):
  (w:ℤ)+1888*(reg:ℤ) ≤
   2*(2456*(1476820:ℤ)+944*(reg:ℤ)+69*(ex1:ℤ)+304*(ex2:ℤ)+944*(ex3:ℤ))-1 +
   2010*((wf:ℤ)-1048574):=by
 have hx:1≤2*(2456*1476820+(944*reg+69*ex1+304*ex2)+(944+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
/-- Use depth 69 on the finite first-order sites. The exterior supply
    involves the count of exactly these sites, so we retain that count in
    every corner. In the final degree bound we charge their full cost. -/
theorem uAEz {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤527181)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card≤282504)
  (vCap:(three f).card≤94168)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<81301)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(8388608+160*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:u9X d.D rho.natDegree)
  (bad:Finset K) (badCard:bad.card≤10000000000000000*q)
  (units: ∀ t∈S,t ∉ bad→IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
  (jetFactor:u3b f den rho):
  u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤527181:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤282504:=by
  rw[← hExEq,c3,← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=uqc.uAYB s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (nativeProfile d den.natDegree) rho.natDegree:=by
  apply uAE0 (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast u0L d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,← stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤527181:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=uAPv hq f height d kcap den red rho hpass
 have hH:mixed q f.F≤ q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ uc0.seed))
 have hwf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  uAiX uc0 rfl (by decide) (by decide) (ulZ f) 1005
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*1005=2010 by decide];exact hsurp)
 have qd':Q.natDegree≤15498:=qd.trans (by decide:uc0.J+4*uc0.s≤15498)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤406650640*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F≤406650640*q:=by
   change q*406566220+2010*mixed q f.F≤406650640*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[← same,urY]
  exact (ucu.uss d).symm
 have hU:(ex1 f).card≤263590:=by
  have cnt:(ex1 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  clear * - cnt plane
  omega
 have hms:(∑ i,missed uc0 f i)=944*(regular f).card+69*(ex1 f).card+304*(ex2 f).card:=by
  exact uAGW _ _ _ _ (uAiT uc0 rfl f kcap)
 have hbase3000:uc0.base=2456:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:ubm Q wY≤16752205003:=by
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card≤282504:=by rw[hEx2Eq];exact evCap
  exact uAhe _ _ _ _ _ _ wfHi hev' vCap hU wt
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (uAiv b (agreement t ht))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2456:ℤ)*((Az t).card-(A6430:ℤ))≤371550851:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤81300:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=uAjL uc0 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hfl:1048574≤ f.WF:=by omega
  have hwtZ:(ubm Q wY:ℤ)+1888*((regular f).card:ℤ) ≤
    2*(2456*(A6430:ℤ)+944*((regular f).card:ℤ)+69*((ex1 f).card:ℤ)+304*((ex2 f).card:ℤ) +
     944*((three f).card:ℤ))-1+2010*((f.WF:ℤ)-1048574):=
   uAhf _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)≤282504:=by rw[hEx2Eq];omega
  change (2*(2456:ℤ))*((Az t).card:ℤ)+2*(944:ℤ)*((three f).card:ℤ) +
   (2010:ℤ)*_≤_ at hord
  exact uAeR _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem uAGi {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤527181)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card≤282504)
  (vCap:(three f).card≤94168)
  (geom:ujF.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<81301)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(8388608+160*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  u3a u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  uAip hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=uAiq S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree≤424556:=by omega
 have cm:rho.natDegree*mixed q f.F≤424556*(42*q):=Nat.mul_le_mul dr height
 have reserve:424556*(42*q)≤10000000000000000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact uAio f den red mzero
   (ulZ f+2*1005*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 1005
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact uAEz hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.uAQd
end UnitZ45OuterExteriorJetCap1_6430
end ProofsZ45OuterSecond72
