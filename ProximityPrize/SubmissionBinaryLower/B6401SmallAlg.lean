import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
import ProximityPrize.SubmissionBinaryLower.ProtocolBridge6410
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace ProximityPrize.SubmissionBinaryLower
namespace utP
open Polynomial ubl ubi ubw umb
open NQ ukp
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
def eec {α:Type*} (e d:α->ℕ×ℕ) (b a:ℕ):ℕ->ℕ->List α->Bool
 | curN,curD,[]=>decide (b*curD<=curN*a)
 | curN,curD,c::cs=>
  (e c).2 != 0 && (d c).2 != 0 &&
  decide ((e c).1*curD<=curN*(e c).2) &&
  eec e d b a (d c).1 (d c).2 cs
def cP2 {α:Type*} (g f:α->ℕ×ℕ) (b a e d:ℕ):List α->Bool
 | []=>false
 | c::cs=>
  (g c).2 != 0 && (f c).2 != 0 &&
  decide ((g c).1*a<=b*(g c).2) &&
  eec g f e d (f c).1 (f c).2 cs
private lemma fve {a b c d:ℕ} (g:0<b) (j:0<d) (h:a*d<=c*b):
  (a:ℚ)/(b:ℚ)<=(c:ℚ)/(d:ℚ):=by
 have e:(0:ℚ)<b:=by exact_mod_cast g
 have f:(0:ℚ)<d:=by exact_mod_cast j
 rw[div_le_div_iff₀ e f]
 exact_mod_cast h
private lemma loX {α:Type*} (r k:α->ℕ×ℕ) (g f:ℕ) (l:0<f):
  ∀ (L:List α) (b a:ℕ) (_:0<a),
   eec r k g f b a L=true ->
   ∀ x:ℚ,(b:ℚ)/(a:ℚ)<x->x<=(g:ℚ)/(f:ℚ) ->
   ∃ c∈L,((r c).1:ℚ)/((r c).2:ℚ)<=x/\x<=((k c).1:ℚ)/((k c).2:ℚ):=by
 intro L
 induction L with
 | nil=>
   intro b a e d x v t
   have w:g*a<=b*f:=decide_eq_true_eq.mp d
   have y:=fve l e w
   linarith
 | cons c cs ih=>
   intro b a e d x v t
   unfold eec at d
   simp only[Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at d
   rcases d with ⟨⟨⟨n,m⟩,h⟩,o⟩
   have u:0<(r c).2:=Nat.pos_of_ne_zero n
   have s:0<(k c).2:=Nat.pos_of_ne_zero m
   have j:((r c).1:ℚ)/((r c).2:ℚ)<=x:=
    (fve u e h).trans v.le
   rcases le_or_gt x (((k c).1:ℚ)/((k c).2:ℚ)) with q | p
   ·exact⟨c,by simp,j,q⟩
   ·obtain⟨c',hc',w,y⟩:=ih (k c).1 (k c).2 s o x p t
    exact⟨c',by simp[hc'],w,y⟩
lemma hJN {α:Type*} (r j:α->ℕ×ℕ)
  (e a f b:ℕ) (g:0<a) (l:0<b)
  (L:List α) (d:cP2 r j e a f b L=true)
  (x:ℚ) (v:(e:ℚ)/(a:ℚ)<=x) (u:x<=(f:ℚ)/(b:ℚ)):
  ∃ c∈L,((r c).1:ℚ)/((r c).2:ℚ)<=x/\x<=((j c).1:ℚ)/((j c).2:ℚ):=by
 cases L with
 | nil=>simp[cP2] at d
 | cons c cs=>
   unfold cP2 at d
   simp only[Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at d
   rcases d with ⟨⟨⟨n,m⟩,h⟩,o⟩
   have t:0<(r c).2:=Nat.pos_of_ne_zero n
   have s:0<(j c).2:=Nat.pos_of_ne_zero m
   have k:((r c).1:ℚ)/((r c).2:ℚ)<=x:=
    (fve t g h).trans v
   rcases le_or_gt x (((j c).1:ℚ)/((j c).2:ℚ)) with q | p
   ·exact⟨c,by simp,k,q⟩
   ·obtain⟨c',hc',h1,h2⟩:=loX r j f b l cs (j c).1 (j c).2 s o x p u
    exact⟨c',by simp[hc'],h1,h2⟩
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
noncomputable def agy (wY:ℕ) (f:BiPoly A):ℕ:=
 f.support.sup fun j=>(f.coeff j).natDegree+j*wY
lemma urH (wY W:ℕ) (f:BiPoly A):
  agy wY f<=W↔∀ j i,(f.coeff j).coeff i≠0->i+j*wY<=W:=by
 unfold agy;rw[Finset.sup_le_iff]
 constructor
 ·intro h j i a
  have b:j∈f.support:=Polynomial.mem_support_iff.mpr fun d=>a (by simp[d])
  have e:i<=(f.coeff j).natDegree:=Polynomial.le_natDegree_of_ne_zero a
  have:=h j b;omega
 ·intro h j b
  have c:f.coeff j≠0:=Polynomial.mem_support_iff.mp b
  exact h j _ (Polynomial.leadingCoeff_ne_zero.mpr c)
noncomputable def aoq (x0 y0:A) (f:BiPoly A):ℕ:=by
 classical
 let s:=tU x0 y0 f
 let a:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
 exact if h:a.Nonempty then a.min' h else 0
private lemma uzO (x0 y0:A) (f:BiPoly A):tU x0 y0 f=0↔f=0:=by
 constructor
 ·intro h
  have a:tU (-x0) (-y0) (tU x0 y0 f)=f:=by
   unfold tU
   rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
    Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp]
   have d:(Polynomial.compRingHom (C (-x0)+X)) (C y0)=C y0:=by
    simp[Polynomial.compRingHom]
   rw[d,show C (C y0)+(C (C (-y0))+X)=X by rw[<- add_assoc,<- map_add,<- map_add];simp,
    Polynomial.comp_X,Polynomial.map_map]
   have b:(Polynomial.compRingHom (C (-x0)+X)).comp (Polynomial.compRingHom (C x0+X))=
     RingHom.id (Polynomial A):=by
    ext
    ·simp[Polynomial.compRingHom]
    ·simp[Polynomial.compRingHom]
   rw[b,Polynomial.map_id]
  rw[h] at a
  have c:tU (-x0) (-y0) (0:BiPoly A)=0:=by unfold tU;simp
  rw[c] at a;exact a.symm
 ·rintro rfl;unfold tU;simp
lemma um7 (x0 y0:A) (f:BiPoly A):ave x0 y0 f (aoq x0 y0 f):=by
 classical
 intro i j h
 by_contra d
 let s:=tU x0 y0 f
 let a:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
 have b:i+j∈a:=Finset.mem_biUnion.mpr ⟨j,
  Polynomial.mem_support_iff.mpr fun e=>d (by change (s.coeff j).coeff i=0;rw[e,Polynomial.coeff_zero]),
  Finset.mem_image.mpr ⟨i,Polynomial.mem_support_iff.mpr d,rfl⟩⟩
 have c:a.Nonempty:=⟨i+j,b⟩
 have g:aoq x0 y0 f=a.min' c:=by unfold aoq;simp only[a,s,c, ↓reduceDIte]
 have k:a.min' c<=i+j:=Finset.min'_le a (i+j) b
 omega
lemma dh8 (x0 y0:A) {f:BiPoly A} (n:f≠0) {m:ℕ}
  (p:ave x0 y0 f m):m<=aoq x0 y0 f:=by
 classical
 let s:=tU x0 y0 f
 have q:s≠0:=fun h=>n ((uzO x0 y0 f).mp h)
 obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr q
 obtain⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
 let a:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
 have e:a.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
 have g:aoq x0 y0 f=a.min' e:=by unfold aoq;simp only[a,s,e, ↓reduceDIte]
 rw[g]
 apply Finset.le_min';intro d l
 rcases Finset.mem_biUnion.mp l with ⟨t,o,k⟩
 rcases Finset.mem_image.mp k with ⟨r,b,rfl⟩
 by_contra c;push Not at c
 exact Polynomial.mem_support_iff.mp b (p r t c)
lemma fmw (x0 y0:A) (f g:BiPoly A) (e l:ℕ)
  (n:ave x0 y0 f e) (o:ave x0 y0 g l):
  ave x0 y0 (f*g) (e+l):=by
 intro i j q
 rw[ukZ,Polynomial.coeff_mul,udi]
 apply Finset.sum_eq_zero;intro⟨d,k⟩ r
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero;intro⟨c,h⟩ p
 have b:d+k=j:=Finset.mem_antidiagonal.mp r
 have a:c+h=i:=Finset.mem_antidiagonal.mp p
 by_cases m:c+d < e
 ·rw[n c d m,zero_mul]
 ·rw[o h k (by omega),mul_zero]
lemma cP1 (x0 y0:A) {f g:BiPoly A} (F:f≠0) (hg:g≠0):
  aoq x0 y0 (f*g)=aoq x0 y0 f+aoq x0 y0 g:=by
 classical
 apply le_antisymm
 ·
  let D:=tU x0 y0 f
  let E:=tU x0 y0 g
  have L:D≠0:=fun h=>F ((uzO x0 y0 f).mp h)
  have M:E≠0:=fun h=>hg ((uzO x0 y0 g).mp h)
  let e:=aoq x0 y0 f
  let k:=aoq x0 y0 g
  have c:∀ (s:BiPoly A) (hs:s≠0) (m:ℕ),
    (∀ i j,i+j < m->(s.coeff j).coeff i=0) ->
    (∃ i j,i+j=m/\(s.coeff j).coeff i≠0) ->
    ∃ C,C<=m/\(s.coeff C).coeff (m-C)≠0 /\
     ∀ o<C,(s.coeff o).coeff (m-o)=0:=by
   intro s _ m _ S
   let G:=(Finset.range (m+1)).filter fun j=>(s.coeff j).coeff (m-j)≠0
   have H:G.Nonempty:=by
    obtain⟨i,j,hij,K⟩:=S
    exact⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [show m-j=i by omega]⟩⟩
   let C:=G.min' H
   have y:=Finset.mem_filter.mp (Finset.min'_mem G H)
   refine⟨C,by have:=Finset.mem_range.mp y.1;omega,y.2,fun o wa=> ?_⟩
   by_contra K
   have d:o∈G:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=Finset.mem_range.mp y.1;omega),K⟩
   have:=Finset.min'_le G o d;omega
  have u:∃ i j,i+j=e/\(D.coeff j).coeff i≠0:=by
   let a:=D.support.biUnion fun j=>(D.coeff j).support.image fun i=>i+j
   obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr L
   obtain⟨i,w⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have b:a.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,w,rfl⟩⟩⟩
   have r:e=a.min' b:=by dsimp[e];unfold aoq;simp only[a,D,b, ↓reduceDIte]
   have d:a.min' b∈a:=Finset.min'_mem a b
   rcases Finset.mem_biUnion.mp d with ⟨o,_,x⟩
   rcases Finset.mem_image.mp x with ⟨W,l,t⟩
   exact⟨W,o,t.trans r.symm,Polynomial.mem_support_iff.mp l⟩
  have v:∃ i j,i+j=k/\(E.coeff j).coeff i≠0:=by
   let a:=E.support.biUnion fun j=>(E.coeff j).support.image fun i=>i+j
   obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr M
   obtain⟨i,w⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have b:a.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,w,rfl⟩⟩⟩
   have r:k=a.min' b:=by dsimp[k];unfold aoq;simp only[a,E,b, ↓reduceDIte]
   have d:a.min' b∈a:=Finset.min'_mem a b
   rcases Finset.mem_biUnion.mp d with ⟨o,_,x⟩
   rcases Finset.mem_image.mp x with ⟨W,l,t⟩
   exact⟨W,o,t.trans r.symm,Polynomial.mem_support_iff.mp l⟩
  obtain⟨j1,hj1_le,hj1_nz,hj1_min⟩:=c D L e (um7 x0 y0 f) u
  obtain⟨j2,hj2_le,hj2_nz,hj2_min⟩:=c E M k (um7 x0 y0 g) v
  have n:((tU x0 y0 (f*g)).coeff (j1+j2)).coeff ((e-j1)+(k-j2))≠0:=by
   rw[ukZ,Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   ·rw[Polynomial.coeff_mul,Finset.sum_eq_single (e-j1,k-j2)]
    ·exact mul_ne_zero hj1_nz hj2_nz
    ·intro⟨p,q⟩ w b
     have N:p+q=(e-j1)+(k-j2):=Finset.mem_antidiagonal.mp w
     by_cases O:p+j1 < e
     ·rw[um7 x0 y0 f p j1 O,zero_mul]
     ·have P:q+j2 < k:=by by_contra T;apply b;ext<;>dsimp<;>omega
      rw[um7 x0 y0 g q j2 P,mul_zero]
    ·intro h;simp at h
   ·intro⟨z,B⟩ hb b
    have N:z+B=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro⟨p,q⟩ w
    have V:p+q=(e-j1)+(k-j2):=Finset.mem_antidiagonal.mp w
    by_cases O:p+z < e
    ·rw[um7 x0 y0 f p z O,zero_mul]
    ·by_cases P:q+B < k
     ·rw[um7 x0 y0 g q B P,mul_zero]
     ·have I:p=e-z:=by omega
      have J:q=k-B:=by omega
      by_cases Q:z<j1
      ·rw[I,hj1_min z Q,zero_mul]
      ·have R:B<j2:=by by_contra T;apply b;ext<;>dsimp<;>omega
       rw[J,hj2_min B R,mul_zero]
   ·intro h;simp at h
  by_contra U;push Not at U
  exact n (um7 x0 y0 (f*g) ((e-j1)+(k-j2)) (j1+j2) (by omega))
 ·exact dh8 x0 y0 (mul_ne_zero F hg)
   (fmw x0 y0 f g _ _ (um7 x0 y0 f) (um7 x0 y0 g))
lemma fmx [CharP A 2] (x0 y0:A) (g:BiPoly A)
  (B:∀ j i,(g.coeff j).coeff i≠0->i % 2=0/\j % 2=0):
  aoq x0 y0 g % 2=0:=by
 classical
 have o:∀ j i,((tU x0 y0 g).coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  have y:∀ u v:Polynomial A,(u+v)^2=u^2+v^2:=by
   intro u v
   have K:(2:Polynomial A)=0:=CharTwo.two_eq_zero
   calc
    (u+v)^2=u^2+2*u*v+v^2:=by ring
    _=u^2+v^2:=by rw[K];ring
  have z:∀ u v:BiPoly A,(u+v)^2=u^2+v^2:=by
   intro u v
   have K:(2:BiPoly A)=0:=CharTwo.two_eq_zero
   calc
    (u+v)^2=u^2+2*u*v+v^2:=by ring
    _=u^2+v^2:=by rw[K];ring
  have f:∀ (c:A) (a b:ℕ) (j i:ℕ),
    ((tU x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff j).coeff i≠0 ->
    i % 2=0/\j % 2=0:=by
   intro c a b j i d
   unfold tU at d
   rw[Polynomial.map_monomial,Polynomial.coe_compRingHom] at d
   dsimp only at d
   rw[Polynomial.monomial_comp,Polynomial.monomial_comp] at d
   have L:(C x0+X:Polynomial A)^(2*a)=(C (x0^2)+X^2)^a:=by
    rw[pow_mul,y,map_pow]
   have M:(C (C y0)+X:BiPoly A)^(2*b)=(C (C (y0^2))+X^2)^b:=by
    rw[pow_mul,z,map_pow,map_pow]
   rw[L,M,add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,
    udi,udi] at d
   obtain⟨l,_,hlnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero d
   by_contra I
   have e:∀ (u:Polynomial A) (k m:ℕ),
     (∀ r,u.coeff r≠0->r % 2=0) ->
     (((C u*((C (C (y0^2))^k*(X^2)^m)*(Nat.choose b k:BiPoly A))).coeff j).coeff i=0):=by
    intro u k m hu
    have U:C u*((C (C (y0^2))^k*(X^2)^m)*(Nat.choose b k:BiPoly A))=
      C (u*C (y0^2)^k*(Nat.choose b k:Polynomial A))*X^(2*m):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul];ring
    rw[U,Polynomial.coeff_C_mul_X_pow]
    split_ifs with W
    ·rw[mul_assoc,<- map_pow C,<- map_natCast C,<- map_mul C,Polynomial.coeff_mul_C]
     by_cases p:i % 2=0
     ·exfalso;exact I ⟨p,by omega⟩
     ·have:u.coeff i=0:=by by_contra h;exact p (hu i h)
      rw[this,zero_mul]
    ·simp
   have E:∀ r,(C c * ∑ m∈Finset.range (a+1),C (x0^2)^m*(X^2)^(a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0 ->
     r % 2=0:=by
    intro r T
    rw[Polynomial.coeff_C_mul,udi] at T
    have t: ∑ m∈Finset.range (a+1),(C (x0^2)^m*(X^2)^(a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0:=
     right_ne_zero_of_mul T
    obtain⟨m,_,hm⟩:=Finset.exists_ne_zero_of_sum_ne_zero t
    have R:C (x0^2)^m*(X^2)^(a-m)*(Nat.choose a m:Polynomial A)=
      C ((x0^2)^m*(Nat.choose a m:A))*X^(2*(a-m)):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul];ring
    rw[R,Polynomial.coeff_C_mul_X_pow] at hm
    split_ifs at hm with F
    ·omega
    ·exact absurd rfl hm
   have w:=e _ l (b-l) E
   rw[Finset.mul_sum] at w
   exact hlnz w
  intro j i d
  have x:g= ∑ b∈g.support, ∑ a∈(g.coeff b).support,
    Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a)):=by
   conv_lhs=>rw[g.as_sum_support]
   apply Finset.sum_congr rfl;intro b _
   conv_lhs=>rw[(g.coeff b).as_sum_support]
   rw[map_sum]
  have q:tU x0 y0 g= ∑ b∈g.support, ∑ a∈(g.coeff b).support,
    tU x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a))):=by
   conv_lhs=>rw[x]
   unfold tU;simp only[Polynomial.map_sum,Polynomial.sum_comp]
  rw[q,udi,udi] at d
  obtain⟨b,hb,hbnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero d
  rw[udi,udi] at hbnz
  obtain⟨a,ha,hanz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hbnz
  have J:=B b a (Polynomial.mem_support_iff.mp ha)
  have O:b=2*(b/2):=by omega
  have N:a=2*(a/2):=by omega
  rw[O,N] at hanz
  exact f _ (a/2) (b/2) j i hanz
 by_cases S:g=0
 ·subst S;simp[aoq,tU]
 ·let s:=tU x0 y0 g
  have hs:s≠0:=fun h=>S ((uzO x0 y0 g).mp h)
  let n:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
  obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
  obtain⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
  have D:n.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
  have P:aoq x0 y0 g=n.min' D:=by unfold aoq;simp only[n,s,D, ↓reduceDIte]
  rw[P]
  have H:=Finset.min'_mem n D
  rcases Finset.mem_biUnion.mp H with ⟨j',_,Q⟩
  rcases Finset.mem_image.mp Q with ⟨i',G,V⟩
  have J:=o j' i' (Polynomial.mem_support_iff.mp G)
  omega
end BiPolyAlgebra
section KerDResultants
end KerDResultants
section KerD2UFD
variable {F:Type*} [Field F] [CharP F 2]
lemma u1w {A:Type*} [CommRing A] [CharP A 2] (p:Polynomial A):
  p.derivative=0↔∀ j,j % 2=1->p.coeff j=0:=by
 constructor
 ·intro h j e
  have c:=congrArg (fun q:Polynomial A=>q.coeff (j-1)) h
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,<- Nat.cast_succ,Nat.succ_eq_add_one,
   show j-1+1=j by omega] at c
  have a:((j:ℕ):A)=1:=by
   have:j=2*(j/2)+1:=by omega
   rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    CharTwo.two_eq_zero,zero_mul,zero_add]
  rwa [a,mul_one] at c
 ·intro h;ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,<- Nat.cast_succ]
  by_cases d:(n+1) % 2=1
  ·rw[h (n+1) d,zero_mul]
  ·have b:((n+1:ℕ):A)=0:=by
    have:n+1=2*((n+1)/2):=by omega
    rw[this,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
   rw[b,mul_zero]
lemma co9 {A:Type*} [CommRing A] [CharP A 2] {p:Polynomial A}
  (d:p.derivative=0):p.natDegree % 2=0:=by
 by_cases b:p=0
 ·simp[b]
 ·by_contra c
  have a:p.natDegree % 2=1:=by omega
  have e:=(u1w p).mp d p.natDegree a
  exact Polynomial.leadingCoeff_ne_zero.mpr b e
lemma egU (g:BiPoly F):(ubi.KN g).natDegree<=g.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j a
 rw[ubi.coeff_dXBi,Polynomial.coeff_eq_zero_of_natDegree_lt a,Polynomial.derivative_zero]
lemma cLL (f g:BiPoly F) (h:f.derivative=ubi.KN g):
  f.natDegree<=g.natDegree+1\/f.natDegree % 2=0:=by
 by_cases b:f.natDegree % 2=0
 ·exact Or.inr b
 ·left
  have d:f≠0:=by intro m;simp[m] at b
  have k:f.natDegree % 2=1:=by omega
  have l:1<=f.natDegree:=by omega
  have a:(f.derivative).coeff (f.natDegree-1)≠0:=by
   rw[Polynomial.coeff_derivative,<- Nat.cast_succ,Nat.succ_eq_add_one,
    show f.natDegree-1+1=f.natDegree by omega]
   have c:((f.natDegree:ℕ):Polynomial F)=1:=by
    have:f.natDegree=2*(f.natDegree/2)+1:=by omega
    rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
     CharTwo.two_eq_zero,zero_mul,zero_add]
   rw[c,mul_one]
   exact Polynomial.leadingCoeff_ne_zero.mpr d
  have e:f.natDegree-1<=(f.derivative).natDegree:=Polynomial.le_natDegree_of_ne_zero a
  have j:(f.derivative).natDegree<=g.natDegree:=by rw[h];exact egU g
  omega
lemma egb {Fpoly:ContactPoly F} (a:contactDeriv Fpoly=0) (k:Fpoly.natDegree<=2):
  (Fpoly.coeff 2).derivative=0 /\
  (Fpoly.coeff 2).natDegree % 2=0 /\
  (Fpoly.coeff 1).derivative=ubi.KN (Fpoly.coeff 2) /\
  ((Fpoly.coeff 1).natDegree<=(Fpoly.coeff 2).natDegree+1\/(Fpoly.coeff 1).natDegree % 2=0) /\
  (Fpoly.coeff 0).derivative=ubi.KN (Fpoly.coeff 1) /\
  ((Fpoly.coeff 0).natDegree<=(Fpoly.coeff 1).natDegree+1\/(Fpoly.coeff 0).natDegree % 2=0):=by
 have g:ubi.KN (0:BiPoly F)=0:=by
  rw[Polynomial.ext_iff];intro j;simp[ubi.coeff_dXBi]
 have b:=congrArg (fun Q:ContactPoly F=>Q.coeff 3) a
 rw[uhv,Polynomial.coeff_zero,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Fpoly.natDegree<3),g,zero_add] at b
 simp only[show (3:ℕ)≠0 by omega, ↓reduceIte,show 3-1=2 by rfl] at b
 have f:=congrArg (fun Q:ContactPoly F=>Q.coeff 2) a
 rw[uhv,Polynomial.coeff_zero] at f
 simp only[show (2:ℕ)≠0 by omega, ↓reduceIte,show 2-1=1 by rfl] at f
 have d:(Fpoly.coeff 1).derivative=ubi.KN (Fpoly.coeff 2):=by
  have h:=congrArg (·+ubi.KN (Fpoly.coeff 2)) f
  rw[zero_add,add_comm,<- add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 have e:=congrArg (fun Q:ContactPoly F=>Q.coeff 1) a
 rw[uhv,Polynomial.coeff_zero] at e
 simp only[one_ne_zero, ↓reduceIte,Nat.sub_self] at e
 have c:(Fpoly.coeff 0).derivative=ubi.KN (Fpoly.coeff 1):=by
  have h:=congrArg (·+ubi.KN (Fpoly.coeff 1)) e
  rw[zero_add,add_comm,<- add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact⟨b,co9 b,d,
  cLL _ _ d,c,
  cLL _ _ c⟩
