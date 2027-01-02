import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uom
open Polynomial ubi ucq
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 175000
variable {K:Type} [Field K] [CharP K 2]
def Bound(p:(BiPoly (Polynomial K)))(d:ℕ):Prop:=∀ j:ℕ,(X:(Polynomial K)[X])^(2*(j-d))∣p.coeff j
variable {p q:Polynomial (Polynomial (Polynomial K))}{d e:ℕ}
lemma Bound.mono(h:Bound p d)(a:d<=e):Bound p e:=by
 intro i
 exact dvd_trans (pow_dvd_pow _ (by omega:2*(i-e)<=2*(i-d))) (h i)
lemma simple(h:p.natDegree<=d):Bound p d:=by
 intro i
 by_cases a:i<=d
 ·simp[Nat.sub_eq_zero_of_le a]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree < i)]
 exact dvd_zero _
lemma Bound.product(u:Bound p d)(v:Bound q e):Bound (p*q) (d+e):=by
 intro j
 rw[coeff_mul]
 apply Finset.dvd_sum
 intro z b
 have c:=Finset.mem_antidiagonal.mp b
 have a:=mul_dvd_mul (u z.1) (v z.2)
 rw[<-pow_add] at a
 exact dvd_trans (pow_dvd_pow _ oQ) a
lemma Bound.QB(h:Bound p d)(i:ℕ):Bound (p^i) (d*i):=by
 induction i with
 | zero=>rw[pow_zero];apply simple;simp
 | succ i ih=>rw[pow_succ,Nat.mul_succ];exact ih.product h
lemma Bound.sum{ι:Type}{S:Finset ι}{p:ι->(BiPoly (Polynomial K))}(h:∀ i∈S,Bound (p i) d):
  Bound (∑i∈S,p i) d:=by
 intro j
 rw[udi]
 exact Finset.dvd_sum fun i a=>h i a j
lemma cap(x:K)(y:(Polynomial K))(h:p.natDegree<=d):Bound (uiq x y p) d:=by
 apply simple
 unfold uiq
 simp only[RingHom.coe_comp,Function.comp_apply,coe_mapRingHom,coe_compRingHom]
 exact natDegree_map_le.trans (natDegree_comp_le.trans (by simpa using h))
lemma drop(x:K)(y:(Polynomial K))(h:p.natDegree<=d+1)
 (top:(X:(Polynomial K)[X])^2∣(p.coeff (d+1)).comp (X+C (C x))):
 Bound (uiq x y p) d:=by
 classical
 rw[p.as_sum_range' (d+2) oQ,map_sum]
 apply Bound.sum
 intro i a
 rw[<-C_mul_X_pow_eq_monomial,map_mul,map_pow,hy4,egj]
 rw[Finset.mem_range] at a
 let Q:(BiPoly (Polynomial K)):=(X+C (C y))^i
 have b:Q.natDegree<=i:=natDegree_pow_le.trans (by simp)
 intro j
 rw[coeff_C_mul]
 by_cases l:j<=d
 ·simp[Nat.sub_eq_zero_of_le l]
 by_cases m:j<=i
 ·have e:i=d+1:=by omega
  subst i
  rw[show 2*(j-d)=2 by omega]
  exact dvd_mul_of_dvd_left top _
 change _∣_*Q.coeff j
 rw[coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree<j),mul_zero]
 exact dvd_zero _
lemma high(x:K)(y:(Polynomial K))(F G:ContactPoly (Polynomial K))(s J:ℕ)
 (a:Bound (uiq x y (F.coeff 0)) 4)
 (b:Bound (uiq x y (F.coeff 1)) 3)
 (c:∀ j ≤s,G.coeff j≠0->(G.coeff j).natDegree+j<=J):
 Bound (uiq x y (resultant F G 1 s)) (J+3*s):=by
 rw[unr,map_sum]
 apply Bound.sum
 intro i d
 rw[map_mul,map_mul,map_pow,map_pow]
 rw[Finset.mem_range] at d
 by_cases z:G.coeff i=0
 ·rw[z,map_zero,zero_mul,zero_mul];apply simple;simp
 have v:=c i oQ z
 exact(((cap x y (le_refl (G.coeff i).natDegree)).product (a.QB i)).product
  (b.QB (s-i))).mono oQ
lemma iCG{p:(BiPoly (Polynomial K))}{J s i j:ℕ}(h:Bound p (J+3*s))(a:J+3*s+i<j):
  (p.coeff j).coeff (2*i)=0:=by
 have v:=h j
 rw[X_pow_dvd_iff] at v
 exact v (2*i) oQ
end uom
namespace uom
open Polynomial ubi ucq
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 250000
variable {K:Type} [Field K] [CharP K 2]
lemma fQq{R:Type} [CommRing R](v:R[X])(z:R)
 (h:v.eval z=0)(d:v.derivative.eval z=0):
 X^2∣v.comp (X+C z):=by
 let p:=v.comp (X+C z)
 have q:p.eval 0=0:=by simp[p,eval_comp,h]
 have t:p.derivative.eval 0=0:=by simp[p,derivative_comp,eval_comp,d]
 obtain⟨a,ha⟩:X∣p:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact q
 change _∣p
 rw[ha,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero] at t
 rw[ha,sq]
 exact mul_dvd_mul dvd_rfl (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact t)
lemma lZ0(F:ContactPoly (Polynomial K))(x:K)(y:Polynomial K)
 (c:(F.coeff 0).natDegree<=5)(d:(F.coeff 1).natDegree<=4)
 (a:contactDeriv F=0)
 (b:((F.coeff 0).coeff 5).eval (C x)=0)
 (j:((F.coeff 1).coeff 4).eval (C x)=0):
 Bound (uiq x y (F.coeff 0)) 4/\Bound (uiq x y (F.coeff 1)) 3:=by
 have f:KN (F.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun p:ContactPoly (Polynomial K)=>p.coeff 0) a
 have h:KN (F.coeff 1)+(F.coeff 0).derivative=0:=by
  simpa [uhv] using congrArg (fun p:ContactPoly (Polynomial K)=>p.coeff 1) a
 constructor
 ·apply drop x y c
  apply fQq _ _ b
  have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 5) f
  simp only[coeff_dXBi,coeff_zero] at e
  rw[e,eval_zero]
 ·apply drop x y d
  apply fQq _ _ j
  have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 4) h
  simp only[coeff_add,coeff_dXBi,coeff_derivative,coeff_zero] at e
  have g:=congrArg (fun p:(Polynomial K)[X]=>p.eval (C x)) e
  simp only[eval_add,eval_mul,eval_zero,show 4+1=5 by rfl,b,zero_mul,mul_zero,add_zero] at g
  exact g
end uom
namespace uom
open Polynomial ubi ubw ucq
open ucK uck ucz uf8
open ufW Fa DG
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 450000
variable {K:Type} [Field K] [CharP K 2]
def uyh(m s i:ℕ):=2*m+s-2*i
abbrev iJT(m s b J:ℕ):=Σ i:Fin b,Fin (J+3*s+i-uyh m s i+1)
abbrev bcY(m s b J cap:ℕ):=iJT m s b J×Fin (cap+1)
variable {w W s q T:ℕ}
noncomputable def eqX (F:ContactPoly (Polynomial K))(x:K)(y:K[X])
  (m b J cap:ℕ):afD K w W s q T→ₗ[K] (bcY m s b J cap->K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (uyh m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only[eyN,bQr,Pi.add_apply]
 map_smul' c u:=by funext r;simp only[esz,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
lemma aO1(F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J H:ℕ)
  (r:0< w)(t:y.natDegree<=q)(f:mixed q F<=H)(u:afD K w W s q T)
  (p:eqX F x y m b J (T+s*H) u=0)
  (i j:ℕ)(g:i< b)(v:2*m+s<=2*i+j)(d:j<=J+3*s+i):
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l
 have a:uyh m s i<=j:=by unfold uyh;omega
 have h:j-uyh m s i<J+3*s+i-uyh m s i+1:=by omega
 by_cases k:l< T+s*H+1
 ·have e:=congrFun p (⟨⟨⟨i,g⟩,⟨j-uyh m s i,h⟩⟩,⟨l,k⟩⟩:bcY m s b J (T+s*H))
  change (((phi F x y u).coeff (uyh m s i+(j-uyh m s i))).coeff (2*i)).coeff l=0 at e
  simpa only[Nat.add_sub_of_le a,coeff_zero] using e
 ·rw[coeff_zero]
  by_contra n
  have o:=uv9 F (source q T u) q H T s f (unI r u).2.2.2
  have c:=ut7.uw4 _ x y q (T+s*H) o t (2*i) j l n
  simp only[zero_mul,zero_add,one_mul] at c
  omega
lemma count(m s b J cap:ℕ)(d:2*m<=J+2*s)(c:b<=m):
 Fintype.card (bcY m s b J cap)=(b*(J+2*s-2*m+1)+3*(b*(b-1)/2))*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=>J+3*s+i-uyh m s i+1)]
 rw[Finset.sum_congr rfl (g:=fun i=>J+2*s-2*m+1+3*i) (by
  intro i a
  rw[Finset.mem_range] at a
  unfold uyh
  omega)]
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,<-Finset.mul_sum,Finset.sum_range_id]
lemma jc1(F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J H:ℕ)
  (n:0<w)(o:y.natDegree<=q)(g:mixed q F<=H)(u:afD K w W s q T)
  (l:eqX F x y m b J (T+s*H) u=0)
  (e:(F.coeff 0).natDegree<=5)(f:(F.coeff 1).natDegree<=4)
  (c:contactDeriv F=0)
  (r:((F.coeff 0).coeff 5).eval (C x)=0)
  (p:((F.coeff 1).coeff 4).eval (C x)=0)
  (h:∀ j ≤s,(source q T u).coeff j≠0->((source q T u).coeff j).natDegree+j<=J)
  (i j:ℕ)(k:i<b)(d:2*m+s<=2*i+j):
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 by_cases a:j<=J+3*s+i
 ·exact aO1 F x y m b J H n o g u l i j k d a
 obtain⟨h1,h2⟩:=lZ0 F x y e f c r p
 exact iCG (high x y F (source q T u) s J h1 h2 h) oQ
end uom
namespace dhc
open Polynomial ubi ubw ucq
open ujb ucz ucK umH
open LA Sc Fa
open ul7 und
open scoped BigOperators
set_option maxHeartbeats 480000
variable {K:Type} [Field K] [CharP K 2]
noncomputable def bcT (F:ContactPoly (Polynomial K))(x:K)(k:ℕ):=
 ((F.coeff 1).coeff (2*k)).eval (C x)
lemma one{w WF:ℕ}(M:0< w)(x:K)(y:K[X])(n:KerDIdx w WF 1->K[X])
  (F:ContactPoly (Polynomial K))(J:F=∑ e,cC (n e)*ucS e.1)
  (m:twOrdGE (localized x y n) 1)(t:F.natDegree=1)(A:contactDeriv F=0)
  (k:(F.coeff 1).natDegree<=4)(jS:quartic F x=0):
  let p:=al1 x y (F.coeff 1)
  p=monomial 2 (bcT F x 1):=by
 intro p
 have q:F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt oQ
 have B:KN (0:BiPoly (Polynomial K))=0:=by apply Polynomial.ext;intro j;simp[coeff_dXBi]
 have o:(F.coeff 1).derivative=0:=by
  have h:=congrArg (fun g:ContactPoly (Polynomial K)=>g.coeff 2) A
  simpa [uhv,q,B] using h
 have z:p.derivative=0:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).derivative=0
  rw[<-taylor_derivative,derivative_map,o,Polynomial.map_zero,map_zero]
 have H:p.coeff 3=0:=by
  have s:=congrArg (fun h:Polynomial (Polynomial K)=>h.coeff 2) z
  have u:(3:Polynomial K)=1:=by
   have v:(2:Polynomial K)=0:=CharTwo.two_eq_zero
   calc
    (3:Polynomial K)=2+1:=by norm_num
    _=_:=by rw[v,zero_add]
  have f:p.coeff 3*((2:Polynomial K)+1)=0:=by simpa only[coeff_derivative,Nat.cast_ofNat,coeff_zero] using s
  rwa [CharTwo.two_eq_zero,zero_add,mul_one] at f
 have l:p.natDegree<=4:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).natDegree<=4
  rw[natDegree_taylor];exact natDegree_map_le.trans k
 have I:p.coeff 4=0:=(top F x y k).trans jS
 have d:p.natDegree<=2:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j P
  rcases show j=3\/j=4\/4<j by omega with rfl|rfl|L
  ·exact H
  ·exact I
  exact coeff_eq_zero_of_natDegree_lt (l.trans_lt L)
 have s:p.coeff 0=0:=by
  have a:=dhC M x y n m
  dsimp only[p];rw[cLT,J]
  exact a.2 0 0 (by decide)
 have E:p.coeff 1=0:=by
  have b:=congrArg (fun h:Polynomial (Polynomial K)=>h.coeff 0) z
  simpa[coeff_derivative] using b
 have G:p.coeff 2=bcT F x 1:=by
  let g:=GU (F.coeff 1) x
  have O:g.natDegree<=2:=by change (taylor y g).natDegree<=2 at d;rwa[natDegree_taylor] at d
  have c:g.coeff 2=bcT F x 1:=by simp[g,GU,bcT]
  rw[<-c]
  change (taylor y g).coeff 2=g.coeff 2
  by_cases D:g.natDegree=2
  ·rw[<-D,coeff_taylor_natDegree,coeff_natDegree]
  have r:(taylor y g).natDegree<2:=by rw[natDegree_taylor];omega
  rw[coeff_eq_zero_of_natDegree_lt r,coeff_eq_zero_of_natDegree_lt (by omega:g.natDegree<2)]
 apply Polynomial.ext
 intro j
 rw[coeff_monomial,Finsupp.single_apply]
 rcases show j=0\/j=1\/j=2\/2<j by omega with rfl|rfl|rfl|N
 ·simpa using s
 ·simpa using E
 ·simpa using G
 rw[if_neg (by omega:¬2=j)]
 exact coeff_eq_zero_of_natDegree_lt (d.trans_lt N)
lemma dGQ{w WF k:ℕ}(h:0<w)(x:K)(y:K[X])(d:KerDIdx w WF 1->K[X])
  (F:ContactPoly (Polynomial K))(g:F=∑ e,cC (d e)*ucS e.1)
  (b:twOrdGE (localized x y d) k)(a:F.natDegree=1)(f:contactDeriv F=0)
  (c:(F.coeff 1).natDegree<=4)(j:k=2\/k=1/\quartic F x=0):
  al1 x y (F.coeff 1)=monomial (2*k) (bcT F x k):=by
 rcases j with rfl|⟨rfl,z⟩
 ·change _=monomial 4 (quartic F x)
  rw[<-top F x y c]
  exact u9P.form h x y d F g b a f c
 exact one h x y d F g b a f c z
lemma l2B{q H:ℕ}(F:ContactPoly (Polynomial K))(x:K)(k:ℕ)(c:mixed q F<=H):
  (bcT F x k).natDegree<=H:=by
 unfold bcT
 apply uoN.di6 ((F.coeff 1).coeff (2*k)) x H
 intro a;by_cases b:((F.coeff 1).coeff (2*k)).coeff a=0
 ·simp[b]
 ·have d:=(ujW _ _ _).mp c 1 (2*k) a b;omega
lemma aMR(F G:ContactPoly (Polynomial K))(x:K)(y:K[X])(z:K)(P:K[X])(s b k:ℕ)
  (f:F.natDegree<=1)(g:G.natDegree<=s)(e:evalContact (ubu F z) P=0)
  (c:al1 x y (F.coeff 1)=monomial (2*k) (bcT F x k))
  (a:(bcT F x k).eval z≠0)(aMR:P.eval x≠y.eval z)
  (h:C ((Polynomial.X:(Polynomial K)[X])-C (C x))^(2*b)∣resultant F G 1 s):
  (Polynomial.X-C x)^(2*b)∣evalContact (ubu G z) P:=by
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 apply hAP (ubu F z) (ubu G z) P x s b
  (natDegree_map_le.trans f) (natDegree_map_le.trans g) e (hUe F x y z P _ _ c a aMR)
 obtain⟨p,hp⟩:=h
 refine⟨φ p,?_⟩
 have d:=congrArg φ hp
 rw[map_mul,map_pow] at d
 have j:φ (C ((Polynomial.X:(Polynomial K)[X])-C (C x)))=C (Polynomial.X-C x):=by simp[φ]
 rw[j] at d
 change Polynomial.resultant (F.map φ) (G.map φ) 1 s=_
 exact(Polynomial.resultant_map_map F G 1 s φ).trans d
variable {I:Type*}
lemma nonzero(F:ContactPoly (Polynomial K))(x:K)(y:K[X])(k:ℕ)
  (b:GU (F.coeff 1) x≠0)
  (a:al1 x y (F.coeff 1)=monomial (2*k) (bcT F x k)):
  bcT F x k≠0:=by
 intro c
 rw[c,monomial_zero_right] at a
 change taylor y (GU (F.coeff 1) x)=0 at a
 exact b ((taylor_eq_zero _ _).mp a)
lemma afx(F:ContactPoly (Polynomial K))(q H:ℕ)(height:mixed q F<=H)
  (x:I->K)(k:I->ℕ)(a:Finset I)(b: ∀ i∈a,bcT F (x i) (k i)≠0):
  ∃ E:Finset K,E.card<=a.card*H/\∀ z∉E,∀ i∈a,(bcT F (x i) (k i)).eval z≠0:=by
 classical
 let E:=a.biUnion fun i=>(bcT F (x i) (k i)).roots.toFinset
 refine⟨E,?_,?_⟩
 ·calc
   E.card <= ∑ i∈a,(bcT F (x i) (k i)).roots.toFinset.card:=Finset.card_biUnion_le
   _ <= ∑ _i∈a,H:=by
       apply Finset.sum_le_sum;intro i _
       exact(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (l2B F (x i) (k i) height))
   _=_:=by simp
 ·intro z e i c d
  apply e;apply Finset.mem_biUnion.mpr
  exact⟨i,c,Multiset.mem_toFinset.mpr ((mem_roots (b _ c)).mpr d)⟩
end dhc
namespace MX
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [Fintype R]
end MX
namespace MX
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
section
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
end
end MX
namespace uom
open Polynomial ubi ubw ucq
open ucK uck ucz uf8
open ufW Fa DG MX
open scoped BigOperators
set_option maxHeartbeats 700000
variable {K:Type} [Field K] [CharP K 2]
def aWw(k m s b J q cap:ℕ):Type:=
 match k with
 | 1=>bcY m s b J cap
 | _=>aap m s b J q cap
instance (k m s b J q cap:ℕ):Fintype (aWw k m s b J q cap):=by
 match k with
 | 1=>exact inferInstanceAs (Fintype (bcY m s b J cap))
 | 0 | _+2=>exact inferInstanceAs (Fintype (aap m s b J q cap))
lemma erk(m s b J q cap:ℕ):
 Fintype.card (aWw 1 m s b J q cap)=Fintype.card (bcY m s b J cap):=by
 rfl
lemma b0b(m s b J q cap:ℕ):
 Fintype.card (aWw 2 m s b J q cap)=Fintype.card (aap m s b J q cap):=by
 rfl
variable {w W s q T:ℕ}
noncomputable def ess (F:ContactPoly (Polynomial K))(x:K)(y:K[X])
  (k m b J cap:ℕ):afD K w W s q T→ₗ[K] (aWw k m s b J q cap->K):=by
 match k with
 | 1=>exact eqX F x y m b J cap
 | 0 | _+2=>exact bly F x y m b J cap
lemma iC7(F:ContactPoly (Polynomial K))(x:K)(y:K[X])(k m b J H:ℕ)
  (h:0<w)(l:y.natDegree<=q)(e:mixed q F<=H)(u:afD K w W s q T)
  (g:ess F x y k m b J (T+s*H) u=0)
  (n:(F.coeff 0).natDegree<=5)(o:(F.coeff 1).natDegree<=4)
  (d:contactDeriv F=0)
  (r:k=2\/k=1/\((F.coeff 0).coeff 5).eval (C x)=0/\und.quartic F x=0)
  (p:∀ j ≤s,(source q T u).coeff j≠0->((source q T u).coeff j).natDegree+j<=J)
  (i j:ℕ)(f:i<b)(c:UL m k s<=2*i+j)(a:j<=J+4*s):
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 rcases r with rfl|⟨rfl,v,t⟩
 ·exact cpS F x y m b J H h l e u g i j f (by simpa [UL,mul_comm s 3] using c) a
 ·exact jc1 F x y m b J H h l e u g n o d v t p i j f (by simpa [UL] using c)
