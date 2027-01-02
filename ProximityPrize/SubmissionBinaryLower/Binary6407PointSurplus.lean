import ProximityPrize.SubmissionBinaryLower.Derivations68
import ProximityPrize.SubmissionBinaryLower.QuotRows67
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace ProximityPrize.SubmissionBinaryLower
namespace u3V
open ubl
open ubx (A)
open Polynomial ubi ubw umb
open NQ ukp Og uke
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
section
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
noncomputable def agy (wY:ℕ) (f:BiPoly A):ℕ :=
 f.support.sup fun j=>(f.coeff j).natDegree+j*wY
lemma urH (wY W:ℕ) (f:BiPoly A) :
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
lemma ehK (wY:ℕ) (p:Polynomial A):agy wY (C p)=p.natDegree:=by
 by_cases a:p=0
 ·subst a;simp[agy]
 ·unfold agy;rw[Polynomial.support_C a];simp
theorem cMz (wY:ℕ) {p q:BiPoly A} (hp:p≠0) (hq:q≠0) :
  agy wY (p*q)=agy wY p+agy wY q:=by
 classical
 apply le_antisymm
 ·rw[urH];intro j i J
  rw[Polynomial.coeff_mul,udi] at J
  obtain⟨⟨j1,j2⟩,hjmem,hjnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero J
  rw[Polynomial.coeff_mul] at hjnz
  obtain⟨⟨i1,i2⟩,himem,hinz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hjnz
  have R:(p.coeff j1).coeff i1≠0:=left_ne_zero_of_mul hinz
  have S:(q.coeff j2).coeff i2≠0:=right_ne_zero_of_mul hinz
  have T:=(urH wY (agy wY p) p).mp le_rfl j1 i1 R
  have U:=(urH wY (agy wY q) q).mp le_rfl j2 i2 S
  have y:j1+j2=j:=Finset.mem_antidiagonal.mp hjmem
  have v:i1+i2=i:=Finset.mem_antidiagonal.mp himem
  have:i+j*wY=(i1+j1*wY)+(i2+j2*wY):=by rw[<- v,<- y];ring
  omega
 ·
  have C:p.support.Nonempty:=Polynomial.support_nonempty.mpr hp
  have D:q.support.Nonempty:=Polynomial.support_nonempty.mpr hq
  let E:=p.support.filter fun j=>(p.coeff j).natDegree+j*wY=agy wY p
  let G:=q.support.filter fun j=>(q.coeff j).natDegree+j*wY=agy wY q
  have H:E.Nonempty:=by
   obtain⟨j,hj,hmax⟩:=Finset.exists_mem_eq_sup p.support C (fun j=>(p.coeff j).natDegree+j*wY)
   exact⟨j,Finset.mem_filter.mpr ⟨hj,hmax.symm⟩⟩
  have I:G.Nonempty:=by
   obtain⟨j,hj,hmax⟩:=Finset.exists_mem_eq_sup q.support D (fun j=>(q.coeff j).natDegree+j*wY)
   exact⟨j,Finset.mem_filter.mpr ⟨hj,hmax.symm⟩⟩
  let j1:=E.max' H
  let j2:=G.max' I
  have k:j1∈E:=Finset.max'_mem E H
  have m:j2∈G:=Finset.max'_mem G I
  have w:j1∈p.support:=(Finset.mem_filter.mp k).1
  have x:j2∈q.support:=(Finset.mem_filter.mp m).1
  have l:(p.coeff j1).natDegree+j1*wY=agy wY p:=(Finset.mem_filter.mp k).2
  have n:(q.coeff j2).natDegree+j2*wY=agy wY q:=(Finset.mem_filter.mp m).2
  let i1:=(p.coeff j1).natDegree
  let i2:=(q.coeff j2).natDegree
  have e:((p*q).coeff (j1+j2)).coeff (i1+i2)≠0:=by
   rw[Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   ·rw[Polynomial.coeff_mul,Finset.sum_eq_single (i1,i2)]
    ·exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp w))
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp x))
    ·intro ⟨c,d⟩ N B
     have t:c+d=i1+i2:=Finset.mem_antidiagonal.mp N
     by_cases O:i1<c
     ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt O,zero_mul]
     ·have P:i2<d:=by
       by_contra Q;apply B;ext<;>dsimp<;>omega
      rw[Polynomial.coeff_eq_zero_of_natDegree_lt P,mul_zero]
    ·intro h;simp at h
   ·intro ⟨a,b⟩ hb B
    have t:a+b=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro ⟨c,d⟩ N
    have u:c+d=i1+i2:=Finset.mem_antidiagonal.mp N
    by_cases o:(p.coeff a).coeff c=0
    ·rw[o,zero_mul]
    ·by_cases r:(q.coeff b).coeff d=0
     ·rw[r,mul_zero]
     ·exfalso
      have wa:=(urH wY (agy wY p) p).mp le_rfl a c o
      have wb:=(urH wY (agy wY q) q).mp le_rfl b d r
      have F:(c+a*wY)+(d+b*wY)=agy wY p+agy wY q:=by
       have:(c+a*wY)+(d+b*wY)=(i1+j1*wY)+(i2+j2*wY):=by
        have T:c+d=i1+i2:=u
        have U:a+b=j1+j2:=t
        calc
         (c+a*wY)+(d+b*wY)=(c+d)+(a+b)*wY:=by ring
         _=(i1+i2)+(j1+j2)*wY:=by rw[T,U]
         _=(i1+j1*wY)+(i2+j2*wY):=by ring
       rw[this,l,n]
      have V:c+a*wY=agy wY p:=by omega
      have W:d+b*wY=agy wY q:=by omega
      have f:a∈E:=by
       refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h=>o (by simp[h]), ?_⟩
       have s:c<=(p.coeff a).natDegree:=Polynomial.le_natDegree_of_ne_zero o
       have z:=(urH wY (agy wY p) p).mp le_rfl a _
        (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp
         (Polynomial.mem_support_iff.mpr fun h=>o (by simp[h]))))
       omega
      have g:b∈G:=by
       refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h=>r (by simp[h]), ?_⟩
       have s:d<=(q.coeff b).natDegree:=Polynomial.le_natDegree_of_ne_zero r
       have z:=(urH wY (agy wY q) q).mp le_rfl b _
        (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp
         (Polynomial.mem_support_iff.mpr fun h=>r (by simp[h]))))
       omega
      have K:a<=j1:=Finset.le_max' E a f
      have L:b<=j2:=Finset.le_max' G b g
      exact B (by ext<;>dsimp<;>omega)
   ·intro h;simp at h
  have Q:=(urH wY (agy wY (p*q)) (p*q)).mp le_rfl (j1+j2) (i1+i2) e
  have M:(i1+i2)+(j1+j2)*wY=agy wY p+agy wY q:=by
   calc
    (i1+i2)+(j1+j2)*wY=(i1+j1*wY)+(i2+j2*wY):=by ring
    _=agy wY p+agy wY q:=by rw[l,n]
  omega
noncomputable def aoq (x0 y0:A) (f:BiPoly A):ℕ:=by
 classical
 let s:=tU x0 y0 f
 let a:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
 exact if h:a.Nonempty then a.min' h else 0
lemma uzO (x0 y0:A) (f:BiPoly A):tU x0 y0 f=0↔f=0:=by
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
   have b:(Polynomial.compRingHom (C (-x0)+X)).comp (Polynomial.compRingHom (C x0+X)) =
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
  (n:ave x0 y0 f e) (o:ave x0 y0 g l) :
  ave x0 y0 (f*g) (e+l):=by
 intro i j q
 rw[ukZ,Polynomial.coeff_mul,udi]
 apply Finset.sum_eq_zero;intro ⟨d,k⟩ r
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero;intro ⟨c,h⟩ p
 have b:d+k=j:=Finset.mem_antidiagonal.mp r
 have a:c+h=i:=Finset.mem_antidiagonal.mp p
 by_cases m:c+d < e
 ·rw[n c d m,zero_mul]
 ·rw[o h k (by omega),mul_zero]
end BiPolyAlgebra
end
section
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
theorem cP1 (x0 y0:A) {f g:BiPoly A} (V:f≠0) (W:g≠0) :
  aoq x0 y0 (f*g)=aoq x0 y0 f+aoq x0 y0 g:=by
 classical
 apply le_antisymm
 ·
  let C:=tU x0 y0 f
  let D:=tU x0 y0 g
  have J:C≠0:=fun h=>V ((uzO x0 y0 f).mp h)
  have K:D≠0:=fun h=>W ((uzO x0 y0 g).mp h)
  let e:=aoq x0 y0 f
  let k:=aoq x0 y0 g
  have c:∀ (s:BiPoly A) (hs:s≠0) (m:ℕ),
    (∀ i j,i+j < m->(s.coeff j).coeff i=0) ->
    (∃ i j,i+j=m/\(s.coeff j).coeff i≠0) ->
    ∃ j0,j0<=m/\(s.coeff j0).coeff (m-j0)≠0 /\
     ∀ o<j0,(s.coeff o).coeff (m-o)=0:=by
   intro s _ m _ Q
   let E:=(Finset.range (m+1)).filter fun j=>(s.coeff j).coeff (m-j)≠0
   have G:E.Nonempty:=by
    obtain⟨i,j,hij,hnz⟩:=Q
    exact⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [show m-j=i by omega]⟩⟩
   let j0:=E.min' G
   have y:=Finset.mem_filter.mp (Finset.min'_mem E G)
   refine⟨j0,by have:=Finset.mem_range.mp y.1;omega,y.2,fun o wa => ?_⟩
   by_contra hnz
   have d:o∈E:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=Finset.mem_range.mp y.1;omega),hnz⟩
   have:=Finset.min'_le E o d;omega
  have u:∃ i j,i+j=e/\(C.coeff j).coeff i≠0:=by
   let a:=C.support.biUnion fun j=>(C.coeff j).support.image fun i=>i+j
   obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr J
   obtain⟨i,w⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have b:a.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,w,rfl⟩⟩⟩
   have r:e=a.min' b:=by dsimp[e];unfold aoq;simp only[a,C,b, ↓reduceDIte]
   have d:a.min' b∈a:=Finset.min'_mem a b
   rcases Finset.mem_biUnion.mp d with ⟨o,_,x⟩
   rcases Finset.mem_image.mp x with ⟨U,l,t⟩
   exact⟨U,o,t.trans r.symm,Polynomial.mem_support_iff.mp l⟩
  have v:∃ i j,i+j=k/\(D.coeff j).coeff i≠0:=by
   let a:=D.support.biUnion fun j=>(D.coeff j).support.image fun i=>i+j
   obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr K
   obtain⟨i,w⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have b:a.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,w,rfl⟩⟩⟩
   have r:k=a.min' b:=by dsimp[k];unfold aoq;simp only[a,D,b, ↓reduceDIte]
   have d:a.min' b∈a:=Finset.min'_mem a b
   rcases Finset.mem_biUnion.mp d with ⟨o,_,x⟩
   rcases Finset.mem_image.mp x with ⟨U,l,t⟩
   exact⟨U,o,t.trans r.symm,Polynomial.mem_support_iff.mp l⟩
  obtain⟨j1,hj1_le,hj1_nz,hj1_min⟩:=c C J e (um7 x0 y0 f) u
  obtain⟨j2,hj2_le,hj2_nz,hj2_min⟩:=c D K k (um7 x0 y0 g) v
  have n:((tU x0 y0 (f*g)).coeff (j1+j2)).coeff ((e-j1)+(k-j2))≠0:=by
   rw[ukZ,Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   ·rw[Polynomial.coeff_mul,Finset.sum_eq_single (e-j1,k-j2)]
    ·exact mul_ne_zero hj1_nz hj2_nz
    ·intro ⟨p,q⟩ w b
     have L:p+q=(e-j1)+(k-j2):=Finset.mem_antidiagonal.mp w
     by_cases M:p+j1 < e
     ·rw[um7 x0 y0 f p j1 M,zero_mul]
     ·have N:q+j2 < k:=by by_contra R;apply b;ext<;>dsimp<;>omega
      rw[um7 x0 y0 g q j2 N,mul_zero]
    ·intro h;simp at h
   ·intro ⟨z,B⟩ F b
    have L:z+B=j1+j2:=Finset.mem_antidiagonal.mp F
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro ⟨p,q⟩ w
    have T:p+q=(e-j1)+(k-j2):=Finset.mem_antidiagonal.mp w
    by_cases M:p+z < e
    ·rw[um7 x0 y0 f p z M,zero_mul]
    ·by_cases N:q+B < k
     ·rw[um7 x0 y0 g q B N,mul_zero]
     ·have H:p=e-z:=by omega
      have I:q=k-B:=by omega
      by_cases O:z<j1
      ·rw[H,hj1_min z O,zero_mul]
      ·have P:B<j2:=by by_contra R;apply b;ext<;>dsimp<;>omega
       rw[I,hj2_min B P,mul_zero]
   ·intro h;simp at h
  by_contra S;push Not at S
  exact n (um7 x0 y0 (f*g) ((e-j1)+(k-j2)) (j1+j2) (by omega))
 ·exact dh8 x0 y0 (mul_ne_zero V W)
   (fmw x0 y0 f g _ _ (um7 x0 y0 f) (um7 x0 y0 g))
lemma fmx [CharP A 2] (x0 y0:A) (g:BiPoly A)
  (B:∀ j i,(g.coeff j).coeff i≠0->i % 2=0/\j % 2=0) :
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
    have U:C u*((C (C (y0^2))^k*(X^2)^m)*(Nat.choose b k:BiPoly A)) =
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
    have t : ∑ m∈Finset.range (a+1),(C (x0^2)^m*(X^2)^(a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0 :=
     right_ne_zero_of_mul T
    obtain⟨m,_,hm⟩:=Finset.exists_ne_zero_of_sum_ne_zero t
    have R:C (x0^2)^m*(X^2)^(a-m)*(Nat.choose a m:Polynomial A) =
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
  have x:g = ∑ b∈g.support, ∑ a∈(g.coeff b).support,
    Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a)):=by
   conv_lhs=>rw[g.as_sum_support]
   apply Finset.sum_congr rfl;intro b _
   conv_lhs=>rw[(g.coeff b).as_sum_support]
   rw[map_sum]
  have q:tU x0 y0 g = ∑ b∈g.support, ∑ a∈(g.coeff b).support,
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
theorem djJ {R:Type*} [CommRing R] [IsDomain R]
  (f g q:R[X]) (j dg:ℕ)
  (H:f.natDegree<=j) (E:(f+q*g).natDegree<=j) (I:g.natDegree=dg) :
  Polynomial.resultant (f+q*g) g j dg=Polynomial.resultant f g j dg:=by
 by_cases w:g=0
 ·subst w;simp
 let K:=FractionRing R
 have A:Function.Injective (algebraMap R K):=IsFractionRing.injective R K
 let x:K[X]:=g.map (algebraMap R K)
 let L:=x.SplittingField
 have z:Function.Injective (algebraMap K L):=(algebraMap K L).injective
 let φ:R →+* L:=(algebraMap K L).comp (algebraMap R K)
 have u:Function.Injective φ:=z.comp A
 apply u
 rw[<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 have d:(f+q*g).map φ=f.map φ+q.map φ*g.map φ:=by
  rw[Polynomial.map_add,Polynomial.map_mul]
 rw[d]
 have n:g.map φ≠0:=(Polynomial.map_ne_zero_iff u).mpr w
 have k:(g.map φ).natDegree=dg:=by rw[Polynomial.natDegree_map_eq_of_injective u,I]
 have e:(g.map φ).Splits:=by
  have D:g.map φ=x.map (algebraMap K L):=by simp[φ,x,Polynomial.map_map]
  rw[D];exact Polynomial.SplittingField.splits x
 have v:g.map φ=C (g.map φ).leadingCoeff*((g.map φ).roots.map fun r=>X-C r).prod :=
  e.eq_prod_roots
 have b:(g.map φ).roots.card=dg:=by
  rw[<- k];exact e.natDegree_eq_card_roots.symm
 have c:∀ (p:L[X]),p.natDegree<=j ->
   Polynomial.resultant p (g.map φ) j dg =
    (g.map φ).leadingCoeff^j*(((-1:L)^j)^dg*((g.map φ).roots.map fun r=>p.eval r).prod):=by
  intro p G
  have h:∀ (S:Multiset L),
    Polynomial.resultant p (S.map fun r=>X-C r).prod j S.card =
     ((-1:L)^j)^S.card*(S.map fun r=>p.eval r).prod:=by
   intro S
   induction S using Multiset.induction_on with
   | empty=>simp[Polynomial.resultant_one_right]
   | cons r T ih =>
     rw[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons]
     have l:(T.map fun a=>X-C a).prod.natDegree=T.card:=by
      rw[Polynomial.natDegree_multiset_prod]
      ·simp
      ·intro y;rcases Multiset.mem_map.mp y with ⟨a,_,B⟩;exact Polynomial.X_sub_C_ne_zero a B
     have o:(X-C r:L[X]).natDegree=1:=Polynomial.natDegree_X_sub_C r
     rw[show T.card+1=(X-C r:L[X]).natDegree+(T.map fun a=>X-C a).prod.natDegree by omega,
      Polynomial.resultant_mul_right p (X-C r) _ j G,o,l,
      Polynomial.resultant_X_sub_C_right p j r G,ih,pow_add,pow_one]
     ring
  conv_lhs=>rw[v]
  have s:((g.map φ).roots.map fun r=>X-C r).prod.natDegree=dg:=by
   rw[Polynomial.natDegree_multiset_prod,<- b]
   ·simp
   ·intro y;rcases Multiset.mem_map.mp y with ⟨a,_,B⟩;exact Polynomial.X_sub_C_ne_zero a B
  rw[Polynomial.resultant_C_mul_right,
   <- b,h (g.map φ).roots]
 rw[c (f.map φ+q.map φ*g.map φ) (by rw[<- d];exact Polynomial.natDegree_map_le.trans E),
  c (f.map φ) (Polynomial.natDegree_map_le.trans H)]
 refine congrArg (fun m:Multiset L=>(g.map φ).leadingCoeff^j * (((-1)^j)^dg * m.prod)) ?_
 apply Multiset.map_congr rfl;intro r J
 have t:(g.map φ).eval r=0:=(Polynomial.mem_roots n).mp J
 simp[Polynomial.eval_add,Polynomial.eval_mul,t]
theorem u8Z {F:Type*} [Field F]
  (f g:BiPoly F) (h:f≠0) (j:g≠0)
  (c:IsRelPrime (f.map (algebraMap (Polynomial F) (RatFunc F)))
   (g.map (algebraMap (Polynomial F) (RatFunc F)))) :
  Polynomial.resultant f g f.natDegree g.natDegree≠0:=by
 classical
 let ψ:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have d:Function.Injective ψ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 intro k
 have e:Polynomial.resultant (f.map ψ) (g.map ψ) (f.map ψ).natDegree (g.map ψ).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective d,Polynomial.natDegree_map_eq_of_injective d,
   Polynomial.resultant_map_map,k,map_zero]
 have b:IsCoprime (f.map ψ) (g.map ψ):=by
  obtain⟨u,hu⟩:=c (EuclideanDomain.gcd_dvd_left (f.map ψ) (g.map ψ))
   (EuclideanDomain.gcd_dvd_right (f.map ψ) (g.map ψ))
  refine⟨EuclideanDomain.gcdA (f.map ψ) (g.map ψ) * ↑u⁻¹,
      EuclideanDomain.gcdB (f.map ψ) (g.map ψ) * ↑u⁻¹, ?_⟩
  have a:=EuclideanDomain.gcd_eq_gcd_ab (f.map ψ) (g.map ψ)
  rw[<- hu] at a
  calc
   EuclideanDomain.gcdA (f.map ψ) (g.map ψ) * ↑u⁻¹*f.map ψ +
     EuclideanDomain.gcdB (f.map ψ) (g.map ψ) * ↑u⁻¹*g.map ψ
    = (f.map ψ*EuclideanDomain.gcdA (f.map ψ) (g.map ψ) +
      g.map ψ*EuclideanDomain.gcdB (f.map ψ) (g.map ψ)) * ↑u⁻¹:=by ring
   _=↑u * ↑u⁻¹:=by rw[<- a]
   _=1:=Units.mul_inv u
 exact Polynomial.resultant_ne_zero (f.map ψ) (g.map ψ) b e
lemma u4L {R:Type*} [CommRing R] (f:R[X])
  (b:∀ j,j % 2=1->f.coeff j=0) :
  ∃ g:R[X],f=Polynomial.expand R 2 g/\2*g.natDegree<=f.natDegree /\
   (∀ j,g.coeff j=f.coeff (2*j)):=by
 let g:R[X] := ∑ j∈Finset.range (f.natDegree/2+1),Polynomial.monomial j (f.coeff (2*j))
 have a:∀ j,g.coeff j=f.coeff (2*j):=by
  intro j
  dsimp[g];rw[udi]
  by_cases m:j<f.natDegree/2+1
  ·rw[Finset.sum_eq_single j]
   ·simp
   ·intro k _ e;simp[Polynomial.coeff_monomial,e]
   ·intro h;exact absurd (Finset.mem_range.mpr m) h
  ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro k o;have:=Finset.mem_range.mp o;simp[Polynomial.coeff_monomial,show k≠j by omega]
 have d:f=Polynomial.expand R 2 g:=by
  ext n
  rw[Polynomial.coeff_expand (by norm_num:0<2)]
  by_cases l:2∣n
  ·rw[if_pos l,a,show 2*(n/2)=n by omega]
  ·rw[if_neg l];exact b n (by omega)
 have c:2*g.natDegree<=f.natDegree:=by
  have:g.natDegree<=f.natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j m
   rw[a];exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  omega
 exact⟨g,d,c,a⟩
lemma fvJ {F:Type*} [Field F] [CharP F 2] (x0 y0:F) (e:BiPoly F) :
  tU x0 y0 (Polynomial.expand (Polynomial F) 2 e) =
   Polynomial.expand (Polynomial F) 2
    ((e.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0^2))+X)):=by
 unfold tU
 have f:(C (C y0)+X:BiPoly F)^2=C (C (y0^2))+X^2:=by
  have d:(2:BiPoly F)=0:=CharTwo.two_eq_zero
  calc
   (C (C y0)+X:BiPoly F)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[d,map_pow,map_pow];ring
 induction e using Polynomial.induction_on' with
 | add a b ha hb=>rw[map_add,Polynomial.map_add,Polynomial.add_comp,ha,hb,Polynomial.map_add,Polynomial.add_comp,map_add]
 | monomial n c =>
   rw[Polynomial.expand_monomial,Polynomial.map_monomial,Polynomial.map_monomial,
    Polynomial.monomial_comp,Polynomial.monomial_comp,
    map_mul,map_pow,Polynomial.expand_C,map_add,Polynomial.expand_C,Polynomial.expand_X,
    mul_comm n 2,pow_mul,f]
lemma fnS {F:Type*} [Field F] (y0:F) (p:BiPoly F) (n:ℕ)
  (e:p.natDegree<=n):(p.comp (C (C y0)+X)).coeff n=p.coeff n:=by
 conv_lhs=>rw[p.as_sum_range' (n+1) (by omega)]
 rw[Polynomial.sum_comp,udi,Finset.sum_eq_single n]
 ·rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul,add_comm,add_pow,
   udi,Finset.sum_eq_single n]
  ·simp[Polynomial.coeff_X_pow]
  ·intro l _ a
   have:X^l*(C (C y0):BiPoly F)^(n-l)*(Nat.choose n l:BiPoly F) =
     C (C (y0^(n-l)*(Nat.choose n l:F)))*X^l:=by
    simp only[map_mul,map_pow,map_natCast];ring
   rw[this,Polynomial.coeff_C_mul_X_pow,if_neg a.symm]
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro m d a
  have c:m<n:=by have:=Finset.mem_range.mp d;omega
  rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul]
  have b:((C (C y0)+X:BiPoly F)^m).natDegree<=m :=
   Polynomial.natDegree_pow_le.trans (by
    have:(C (C y0)+X:BiPoly F).natDegree<=1 :=
     (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith only[this])
  rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=(C (C y0)+X:BiPoly F)^m) (by omega),mul_zero]
 ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
private lemma bNK {F:Type*} [Field F] (x0 y0:F) (p:BiPoly F):
  (tU x0 y0 p).natDegree=p.natDegree:=by
 unfold tU
 have d:Function.Injective (Polynomial.compRingHom (C x0+X):Polynomial F→+*Polynomial F):=by
  intro a b f;have:=congrArg (fun r=>r.comp (X-C x0)) f
  simpa[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
 have g:(p.map (Polynomial.compRingHom (C x0+X))).natDegree=p.natDegree:=
  Polynomial.natDegree_map_eq_of_injective d _
 have e:∀ (q:BiPoly F) (c:Polynomial F),(q.comp (C c+X)).natDegree<=q.natDegree:=fun q c=>
  Polynomial.natDegree_comp_le.trans (by
   have h:(C c+X:BiPoly F).natDegree<=1:=(Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   exact(Nat.mul_le_mul_left _ h).trans (by simp))
 apply le_antisymm
 ·exact(e _ _).trans g.le
 ·have j:(((p.map (Polynomial.compRingHom (C x0+X))).comp (C (C y0)+X)).comp (C (-C y0)+X)).natDegree=p.natDegree:=by
   rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
    show C (C y0)+(C (-C y0)+X)=X by rw[<-add_assoc,<-map_add,add_neg_cancel,map_zero,zero_add],
    Polynomial.comp_X,g]
  exact j ▸ e _ _
theorem lZD {F:Type*} [Field F] [CharP F 2] {wY W_F k:ℕ} (N:0<wY)
  (x0 y0:F) (c:KerDIdx wY W_F 1->F)
  (H:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (c e)*udF x0 y0 e.1) k) :
  let Fpoly:ContactPoly F := ∑ e:KerDIdx wY W_F 1,cC (c e)*ucS e.1
  let o:=(Fpoly.coeff 0).natDegree
  let d:=(Fpoly.coeff 1).natDegree
  let g:=max o (d+1)
  2<=d ->
  (X-C x0)^utu o d k ∣
   (Fpoly.coeff 1).leadingCoeff^(g-o) *
    Polynomial.resultant (Fpoly.coeff 0) (Fpoly.coeff 1) o d:=by
 intro Fpoly o d g wb
 by_cases W:k=0
 ·subst W;simp[utu]
 have Q:(k == 0)=false:=beq_false_of_ne W
 have J:(d/2 == 0)=false:=beq_false_of_ne (by omega)
 unfold utu
 simp only[Q,J,Bool.false_eq_true, ↓reduceIte,cpc]
 have x:∀ (a b:ℕ) (R:Polynomial F),
   (X-C x0)^a∣R->(X-C x0)^b∣R->(X-C x0)^max a b∣R:=by
  intro a b R ha hb;rcases le_total a b with h | h
  ·rwa [Nat.max_eq_right h]
  ·rwa [Nat.max_eq_left h]
 apply x
 ·
  obtain⟨_,hbm1⟩:=dh7 N x0 y0 c H
  obtain⟨Pe,Po,hdecomp,hPe_d,hPo_d,_,_,hP_ord⟩:=lZE N x0 y0 c H
  have v:∀ j,j % 2=1->(tU x0 y0 (Fpoly.coeff 1)).coeff j=0:=by
   have P:∀ j,j % 2=1->(Fpoly.coeff 1).coeff j=0:=by
    intro j hj
    dsimp[Fpoly];rw[udi,udi]
    apply Finset.sum_eq_zero;intro ⟨⟨k1,r1,m,l⟩,B⟩ _
    have hm:=(uew wY W_F 1 N k1 r1 m l).mp B
    unfold ucS cC cR cY cX;dsimp only
    rcases(show (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1) by omega) with
     ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·rw[pow_zero,pow_zero,one_mul,one_mul,
      show C (C (C (c ⟨(0,0,m,l),B⟩)))*((C (C X)^2)^l*(C X^2)^m) =
       C (C (C (c ⟨(0,0,m,l),B⟩))*C (X^2)^l*(X^2)^m) by
       simp only[map_mul,map_pow];ring,
      Polynomial.coeff_C,if_neg (by omega),Polynomial.coeff_zero]
    ·rw[pow_one,pow_zero,mul_one,
      show C (C (C (c ⟨(1,0,m,l),B⟩)))*(X*(C (C X)^2)^l*(C X^2)^m) =
       C (C (C (c ⟨(1,0,m,l),B⟩))*C (X^2)^l*(X^2)^m)*X by
       simp only[map_mul,map_pow];ring,
      Polynomial.coeff_C_mul_X,if_pos rfl,
      show C (C (c ⟨(1,0,m,l),B⟩))*C (X^2)^l*(X^2)^m =
       C (C (c ⟨(1,0,m,l),B⟩)*(X^2)^l)*X^(2*m) by
       simp only[map_mul,map_pow,pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
    ·rw[pow_zero,pow_one,one_mul,
      show C (C (C (c ⟨(0,1,m,l),B⟩)))*((C X+C (C X)*X)*(C (C X)^2)^l*(C X^2)^m) =
       C (C (C (c ⟨(0,1,m,l),B⟩))*X*C (X^2)^l*(X^2)^m) +
       C (C (C (c ⟨(0,1,m,l),B⟩))*C X*C (X^2)^l*(X^2)^m)*X by
       simp only[map_mul,map_pow,map_add];ring,
      Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
      Polynomial.coeff_C_mul_X,if_pos rfl,
      show C (C (c ⟨(0,1,m,l),B⟩))*C X*C (X^2)^l*(X^2)^m =
       C (C (c ⟨(0,1,m,l),B⟩)*X*(X^2)^l)*X^(2*m) by
       simp only[map_mul,map_pow,pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   obtain⟨g0,hg0_eq,_,_⟩:=u4L (Fpoly.coeff 1) P
   have G:tU x0 y0 (Fpoly.coeff 1) =
     Polynomial.expand (Polynomial F) 2
      ((g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0^2))+X)):=by
    rw[hg0_eq,fvJ]
   intro j hj
   rw[G,Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
  have T:d % 2=0:=by
   have K:Fpoly.coeff 1≠0:=by intro h0;simp[d,h0] at wb
   have E:(tU x0 y0 (Fpoly.coeff 1)).natDegree=d:=bNK x0 y0 (Fpoly.coeff 1)
   by_contra wd
   have wc:(tU x0 y0 (Fpoly.coeff 1)).coeff d≠0:=by
    rw[<- E];exact Polynomial.leadingCoeff_ne_zero.mpr
     (fun h=>K ((uzO x0 y0 _).mp h))
   exact wc (v d (by omega))
  obtain⟨g1,hg1_eq,_,hg1_c⟩:=u4L (tU x0 y0 (Fpoly.coeff 1)) v
  have f:(tU x0 y0 (Fpoly.coeff 1)).natDegree=d:=bNK x0 y0 (Fpoly.coeff 1)
  have u:g1.natDegree=d/2:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[<- hg1_eq,f] at h2;omega
  have D:upY 2 (2*k-1) g1:=by
   intro j;rw[hg1_c j]
   simpa only [one_mul] using (u6K x0 y0 (Fpoly.coeff 1) (2*k-1)).mp hbm1 (2*j)
  have O:2*Pe.natDegree<=g:=by dsimp[g,o,d,Fpoly] at *;omega
  have V:2*Po.natDegree+1<=g:=by dsimp[g,o,d,Fpoly] at *;omega
  have z:Polynomial.resultant (tU x0 y0 (Fpoly.coeff 0)*C X+tU x0 y0 (Fpoly.coeff 1)*X)
    (tU x0 y0 (Fpoly.coeff 1)) g d =
    Polynomial.resultant (Pe^2+X*Po^2) g1 g (d/2):=by
   conv_lhs=>rw[hdecomp,hg1_eq,show d=2*(d/2) by omega]
   exact fvt Pe Po g1 g (d/2) O V u
  have r:(tU x0 y0 (Fpoly.coeff 0)).natDegree<=o:=(bNK x0 y0 _).le
  have A:Polynomial.resultant (tU x0 y0 (Fpoly.coeff 0)*C X+tU x0 y0 (Fpoly.coeff 1)*X)
    (tU x0 y0 (Fpoly.coeff 1)) g d =
    X^d*(tU x0 y0 (Fpoly.coeff 1)).leadingCoeff^(g-o) *
     Polynomial.resultant (tU x0 y0 (Fpoly.coeff 0)) (tU x0 y0 (Fpoly.coeff 1)) o d:=by
   have q:(tU x0 y0 (Fpoly.coeff 0)*C X).natDegree<=g:=by
    refine Polynomial.natDegree_mul_le.trans ?_;simp only[Polynomial.natDegree_C,add_zero]
    exact r.trans (le_max_left _ _)
   have w:(tU x0 y0 (Fpoly.coeff 0)*C X+X*tU x0 y0 (Fpoly.coeff 1)).natDegree<=g:=by
    refine(Polynomial.natDegree_add_le _ _).trans (max_le q ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have:(X:BiPoly F).natDegree=1:=Polynomial.natDegree_X
    rw[this,f];dsimp[g];omega
   have S:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs =>
    rw[mul_comm (tU x0 y0 (Fpoly.coeff 1)) X,
     djJ _ _ X g d q w f,
     mul_comm (tU x0 y0 (Fpoly.coeff 0)) (C X),
     Polynomial.resultant_C_mul_left,
     show g=o+(g-o) by dsimp[g];omega,
     Polynomial.resultant_add_left_deg _ _ o d (g-o) r,
     show (tU x0 y0 (Fpoly.coeff 1)).coeff d=(tU x0 y0 (Fpoly.coeff 1)).leadingCoeff by
      rw[Polynomial.leadingCoeff,f],
     S,one_pow,one_mul]
   ring
  have s:X^uk7 g (4*k+2) (d/2) (2*k-1) 2 ∣
    Polynomial.resultant (Pe^2+X*Po^2) g1 g (d/2):=by
   apply ehj X (Pe^2+X*Po^2) g1 g (4*k+2) (d/2) (2*k-1) 2
   ·refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·exact Polynomial.natDegree_pow_le.trans O
    ·refine Polynomial.natDegree_mul_le.trans ?_
     rw[Polynomial.natDegree_X]
     have:=Polynomial.natDegree_pow_le (p:=Po) (n:=2)
     omega
   ·exact le_of_eq u
   ·exact hP_ord
   ·exact D
  rw[<- z,A] at s
  have t:X^(uk7 g (4*k+2) (d/2) (2*k-1) 2-2*(d/2)) ∣
    (tU x0 y0 (Fpoly.coeff 1)).leadingCoeff^(g-o) *
     Polynomial.resultant (tU x0 y0 (Fpoly.coeff 0)) (tU x0 y0 (Fpoly.coeff 1)) o d:=by
   have I:2*(d/2)=d:=by omega
   rw[I]
   by_cases i:d<=uk7 g (4*k+2) (d/2) (2*k-1) 2
   ·have M:(X:Polynomial F)^uk7 g (4*k+2) (d/2) (2*k-1) 2 =
      (X:Polynomial F)^d*(X:Polynomial F)^(uk7 g (4*k+2) (d/2) (2*k-1) 2-d):=by
     rw[<- pow_add,Nat.add_sub_of_le i]
    rw[M,mul_assoc] at s
    exact(mul_dvd_mul_iff_left (pow_ne_zero d Polynomial.X_ne_zero)).mp s
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge i),pow_zero];exact one_dvd _
  have L:(tU x0 y0 (Fpoly.coeff 1)).leadingCoeff =
    (Fpoly.coeff 1).leadingCoeff.comp (C x0+X):=by
   rw[Polynomial.leadingCoeff,f]
   unfold tU
   have y:((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree<=d :=
    Polynomial.natDegree_map_le
   rw[fnS y0 _ d y,Polynomial.coeff_map,Polynomial.leadingCoeff];rfl
  rw[L,u8a x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) o d le_rfl le_rfl,
   <- Polynomial.pow_comp,<- Polynomial.mul_comp] at t
  exact bW3 x0 _ _ t
 ·
  obtain⟨hbm0,hbm1⟩:=dh7 N x0 y0 c H
  have h1:=u8C x0 y0 (Fpoly.coeff 1) d (2*k-1) rfl hbm1
  have wa:(X-C x0)^((g-o)*(2*k-1-d))∣(Fpoly.coeff 1).leadingCoeff^(g-o):=by
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h1 (g-o)
  have U:=djv x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) o (2*k-1) d (2*k-1)
   hbm0 hbm1 le_rfl le_rfl
  rw[u8a x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) o d le_rfl le_rfl] at U
  have h2:=bW3 x0 _ _ U
  rw[add_comm,pow_add]
  exact mul_dvd_mul wa h2
end KerDResultants
end
section
section KerDResultants
theorem lZH {F:Type*} [Field F] [CharP F 2] {wY W_F k:ℕ} (wd:0<wY)
  (x0 y0:F) (a:KerDIdx wY W_F 2->F)
  (S:twOrdGE (∑ e:KerDIdx wY W_F 2,locC (a e)*udF x0 y0 e.1) k)
  (g:BiPoly F) (wa:g≠0) (K:∀ j,j % 2=1->g.coeff j=0)
  (I:g∣(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 1)
  (J:g∣(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 2)
  (dStar:ℕ)
  (h:max ((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0).natDegree
    (max (((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 2).natDegree+2)
     (((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 1).natDegree+1))<=dStar) :
  let Fpoly:ContactPoly F := ∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1
  let f:=(Fpoly.coeff 0).natDegree
  let b:=g.natDegree
  let r:=aoq x0 y0 g
  (X-C x0)^(uk7 dStar (4*k+4) (b/2) r 2-2*b) ∣
   g.leadingCoeff^(dStar-f)*Polynomial.resultant (Fpoly.coeff 0) g f b /\
  (X-C x0)^(ug0 f (2*k-2) b r+(dStar-f)*(r-b)) ∣
   g.leadingCoeff^(dStar-f)*Polynomial.resultant (Fpoly.coeff 0) g f b:=by
 intro Fpoly f b r
 have T:f<=dStar:=le_trans (le_max_left _ _) h
 have U:(Fpoly.coeff 1).natDegree+1<=dStar :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h
 have V:(Fpoly.coeff 2).natDegree+2<=dStar :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h
 obtain⟨hbm0,_,_,Pe,Po,hdecomp,hPe_d,hPo_d,_,_,hP_ord⟩:=ega wd x0 y0 a S
 have w:ave x0 y0 g r:=um7 x0 y0 g
 constructor
 ·
  obtain⟨g0,hg0_eq,_,_⟩:=u4L g K
  have d:tU x0 y0 g =
    Polynomial.expand (Polynomial F) 2
     ((g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0^2))+X)):=by
   rw[hg0_eq,fvJ]
  set z:BiPoly F:=(g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0^2))+X)
  have c:(tU x0 y0 g).natDegree=b:=bNK x0 y0 g
  have W:b % 2=0:=by
   have G:=Polynomial.natDegree_expand (R:=Polynomial F) 2 z
   rw[<- d,c] at G;omega
  have o:z.natDegree=b/2:=by
   have G:=Polynomial.natDegree_expand (R:=Polynomial F) 2 z
   rw[<- d,c] at G;omega
  have y:upY 2 r z:=by
   intro j
   have hc:(tU x0 y0 g).coeff (2*j)=z.coeff j:=by
    rw[d,Polynomial.coeff_expand (by norm_num:0<2),if_pos ⟨j,rfl⟩,
     Nat.mul_div_cancel_left j (by norm_num)]
   rw[<- hc]
   simpa only [one_mul] using (u6K x0 y0 g r).mp w (2*j)
  have D:2*Pe.natDegree<=dStar:=by omega
  have P:2*Po.natDegree+1<=dStar:=by omega
  have t:Polynomial.resultant
    (tU x0 y0 (Fpoly.coeff 0)*C (X^2) +
     tU x0 y0 (Fpoly.coeff 1)*(C X*X) +
     tU x0 y0 (Fpoly.coeff 2)*X^2)
    (tU x0 y0 g) dStar b =
    Polynomial.resultant (Pe^2+X*Po^2) z dStar (b/2):=by
   conv_lhs=>rw[hdecomp,d,show b=2*(b/2) by omega]
   exact fvt Pe Po z dStar (b/2) D P o
  rcases I with ⟨h1,wb⟩
  rcases J with ⟨G,wc⟩
  have v:(tU x0 y0 (Fpoly.coeff 0)).natDegree<=f:=(bNK x0 y0 _).le
  have M:(tU x0 y0 (Fpoly.coeff 1)).natDegree<=(Fpoly.coeff 1).natDegree:=(bNK x0 y0 _).le
  have N:(tU x0 y0 (Fpoly.coeff 2)).natDegree<=(Fpoly.coeff 2).natDegree:=(bNK x0 y0 _).le
  have u:Polynomial.resultant
    (tU x0 y0 (Fpoly.coeff 0)*C (X^2) +
     tU x0 y0 (Fpoly.coeff 1)*(C X*X) +
     tU x0 y0 (Fpoly.coeff 2)*X^2)
    (tU x0 y0 g) dStar b =
    X^(2*b)*(tU x0 y0 g).leadingCoeff^(dStar-f) *
     Polynomial.resultant (tU x0 y0 (Fpoly.coeff 0)) (tU x0 y0 g) f b:=by
   set q:BiPoly F:=tU x0 y0 h1*(C X*X)+tU x0 y0 G*X^2
   have E:tU x0 y0 (Fpoly.coeff 0)*C (X^2) +
     tU x0 y0 (Fpoly.coeff 1)*(C X*X) +
     tU x0 y0 (Fpoly.coeff 2)*X^2 =
     tU x0 y0 (Fpoly.coeff 0)*C (X^2)+q*tU x0 y0 g:=by
    dsimp[q];rw[wb,wc,ukZ,ukZ];ring
   have x:(tU x0 y0 (Fpoly.coeff 0)*C (X^2)).natDegree<=dStar:=by
    refine Polynomial.natDegree_mul_le.trans ?_;simp only[Polynomial.natDegree_C,add_zero];omega
   have H:(tU x0 y0 (Fpoly.coeff 0)*C (X^2)+q*tU x0 y0 g).natDegree<=dStar:=by
    rw[<- E]
    refine(Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le x ?_)) ?_)
    ·refine Polynomial.natDegree_mul_le.trans ?_
     have we:(C X*X:BiPoly F).natDegree<=1 :=
      Polynomial.natDegree_mul_le.trans (by simp[Polynomial.natDegree_X])
     omega
    ·refine Polynomial.natDegree_mul_le.trans ?_
     have wf:(X^2:BiPoly F).natDegree<=2 :=
      Polynomial.natDegree_pow_le.trans (by simp[Polynomial.natDegree_X])
     omega
   have L:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs =>
    rw[E,djJ _ _ q dStar b x H c,
     mul_comm (tU x0 y0 (Fpoly.coeff 0)) (C (X^2)),
     Polynomial.resultant_C_mul_left,
     <- pow_mul,show dStar=f+(dStar-f) by omega,
     Polynomial.resultant_add_left_deg _ _ f b (dStar-f) v,
     show (tU x0 y0 g).coeff b=(tU x0 y0 g).leadingCoeff by rw[Polynomial.leadingCoeff,c],
     L,one_pow,one_mul]
   ring
  have l:X^uk7 dStar (4*k+4) (b/2) r 2 ∣
    Polynomial.resultant (Pe^2+X*Po^2) z dStar (b/2):=by
   apply ehj X (Pe^2+X*Po^2) z dStar (4*k+4) (b/2) r 2
   ·refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·exact Polynomial.natDegree_pow_le.trans D
    ·refine Polynomial.natDegree_mul_le.trans ?_
     rw[Polynomial.natDegree_X]
     have:=Polynomial.natDegree_pow_le (p:=Po) (n:=2)
     omega
   ·exact le_of_eq o
   ·exact hP_ord
   ·exact y
  rw[<- t,u] at l
  have m:X^(uk7 dStar (4*k+4) (b/2) r 2-2*b) ∣
    (tU x0 y0 g).leadingCoeff^(dStar-f) *
     Polynomial.resultant (tU x0 y0 (Fpoly.coeff 0)) (tU x0 y0 g) f b:=by
   by_cases Q:2*b<=uk7 dStar (4*k+4) (b/2) r 2
   ·have B:(X:Polynomial F)^uk7 dStar (4*k+4) (b/2) r 2 =
      (X:Polynomial F)^(2*b)*(X:Polynomial F)^(uk7 dStar (4*k+4) (b/2) r 2-2*b):=by
     rw[<- pow_add,Nat.add_sub_of_le Q]
    rw[B,mul_assoc] at l
    exact(mul_dvd_mul_iff_left (pow_ne_zero (2*b) Polynomial.X_ne_zero)).mp l
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge Q),pow_zero];exact one_dvd _
  have A:(tU x0 y0 g).leadingCoeff=g.leadingCoeff.comp (C x0+X):=by
   rw[Polynomial.leadingCoeff,c];unfold tU
   have s:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=b:=Polynomial.natDegree_map_le
   rw[fnS y0 _ b s,Polynomial.coeff_map,Polynomial.leadingCoeff];rfl
  rw[A,u8a x0 y0 (Fpoly.coeff 0) g f b le_rfl le_rfl,
   <- Polynomial.pow_comp,<- Polynomial.mul_comp] at m
  exact bW3 x0 _ _ m
 ·
  have h1:=u8C x0 y0 g b r rfl w
  have i:(X-C x0)^((dStar-f)*(r-b))∣g.leadingCoeff^(dStar-f):=by
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h1 (dStar-f)
  have O:=djv x0 y0 (Fpoly.coeff 0) g f (2*k-2) b r hbm0 w le_rfl le_rfl
  rw[u8a x0 y0 (Fpoly.coeff 0) g f b le_rfl le_rfl] at O
  have G:=bW3 x0 _ _ O
  rw[add_comm,pow_add]
  exact mul_dvd_mul i G
noncomputable def KN {F:Type*} [CommRing F] (p:BiPoly F):BiPoly F :=
 ∑ j∈p.support,Polynomial.monomial j (p.coeff j).derivative
lemma coeff_dXBi {F:Type*} [CommRing F] (p:BiPoly F) (j:ℕ) :
  (KN p).coeff j=(p.coeff j).derivative:=by
 unfold KN;rw[udi]
 by_cases b:j∈p.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro k _ c;simp[Polynomial.coeff_monomial,c]
  ·intro h;exact absurd b h
 ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp b,map_zero]
  intro k d;simp[Polynomial.coeff_monomial,show k≠j by intro a;subst a;exact b d]
lemma ar0 {F:Type*} [CommRing F] (p q:BiPoly F) :
  KN (p*q)=KN p*q+p*KN q:=by
 rw[Polynomial.ext_iff];intro j
 rw[coeff_dXBi,Polynomial.coeff_add,Polynomial.coeff_mul,Polynomial.coeff_mul,Polynomial.coeff_mul,
  map_sum,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
 rw[Polynomial.derivative_mul,coeff_dXBi,coeff_dXBi]
lemma flz {F:Type*} [CommRing F] [CharP F 2] (p:BiPoly F)
  (b:∀ j i,i % 2=1->(p.coeff j).coeff i=0):KN p=0:=by
 ext j i
 rw[coeff_dXBi,Polynomial.coeff_derivative,Polynomial.coeff_zero,Polynomial.coeff_zero]
 by_cases e:(i+1) % 2=1
 ·rw[b j (i+1) e,zero_mul]
 ·have d:((i:F)+1)=0:=by
   have a:i+1=2*((i+1)/2):=by omega
   have c:(2:F)=0:=CharTwo.two_eq_zero
   calc
    (i:F)+1=((i+1:ℕ):F):=by push_cast;rfl
    _=((2*((i+1)/2):ℕ):F):=congrArg Nat.cast a
    _=(2:F)*(((i+1)/2:ℕ):F):=by push_cast;rfl
    _=0:=by rw[c,zero_mul]
  rw[d,mul_zero]
lemma l4M {F:Type*} [CommRing F] (p:BiPoly F) :
  (KN p).natDegree<=p.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j a
 rw[coeff_dXBi,Polynomial.coeff_eq_zero_of_natDegree_lt a,map_zero]
noncomputable def bOF {F:Type*} [Semiring F] (p:Polynomial F):Polynomial F :=
 ∑ i∈Finset.range (p.natDegree/2+1),Polynomial.monomial (2*i) (p.coeff (2*i))
lemma u0A {F:Type*} [Semiring F] (p:Polynomial F) (n:ℕ) :
  (bOF p).coeff n=if n % 2=0 then p.coeff n else 0:=by
 unfold bOF;rw[udi]
 split_ifs with d
 ·by_cases a:n/2<p.natDegree/2+1
  ·rw[Finset.sum_eq_single (n/2)]
   ·simp[Polynomial.coeff_monomial,show 2*(n/2)=n by omega]
   ·intro k _ c;simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
   ·intro h;exact absurd (Finset.mem_range.mpr a) h
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   apply Finset.sum_eq_zero;intro k b
   have:=Finset.mem_range.mp b;simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
 ·apply Finset.sum_eq_zero;intro k _
  simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
lemma lL0 {F:Type*} [CommRing F] (p q:Polynomial F)
  (f:∀ i,i % 2=1->p.coeff i=0) :
  bOF (p*q)=p*bOF q:=by
 ext n
 rw[u0A,Polynomial.coeff_mul]
 split_ifs with g
 ·rw[Polynomial.coeff_mul]
  apply Finset.sum_congr rfl;intro ⟨a,b⟩ c
  have d:a+b=n:=Finset.mem_antidiagonal.mp c
  rw[u0A]
  by_cases e:b % 2=0
  ·rw[if_pos e]
  ·rw[if_neg e,f a (by omega),zero_mul,zero_mul]
 ·symm;rw[Polynomial.coeff_mul];apply Finset.sum_eq_zero;intro ⟨a,b⟩ c
  have d:a+b=n:=Finset.mem_antidiagonal.mp c
  rw[u0A]
  by_cases e:b % 2=0
  ·rw[f a (by omega),zero_mul]
  ·rw[if_neg e,mul_zero]
lemma u23 {F:Type*} [Field F] [CharP F 2] (x0 y0:F) (p:BiPoly F)
  (D:∀ j i,(p.coeff j).coeff i≠0->i % 2=0/\j % 2=0) :
  ∀ j i,((tU x0 y0 p).coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
 intro j i o
 have h:∀ u v:Polynomial F,(u+v)^2=u^2+v^2:=by
  intro u v
  have s:(2:Polynomial F)=0:=CharTwo.two_eq_zero
  calc
   (u+v)^2=u^2+2*u*v+v^2:=by ring
   _=u^2+v^2:=by rw[s];ring
 have k:∀ u v:BiPoly F,(u+v)^2=u^2+v^2:=by
  intro u v
  have s:(2:BiPoly F)=0:=CharTwo.two_eq_zero
  calc
   (u+v)^2=u^2+2*u*v+v^2:=by ring
   _=u^2+v^2:=by rw[s];ring
 have e:∀ (c:F) (a b:ℕ) (y x:ℕ),
   ((tU x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff y).coeff x≠0 ->
   x % 2=0/\y % 2=0:=by
  intro c a b y x d
  have q:Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c) =
    C (C c)*C (X^2)^a*(X^2)^b:=by
   rw[<- Polynomial.C_mul_X_pow_eq_monomial,<- Polynomial.C_mul_X_pow_eq_monomial,
    pow_mul,pow_mul,map_mul,map_pow]
  rw[q,ukZ,ukZ,aLu,uoE,aLu,uoE,uoE,bcU] at d
  simp only[Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,<- map_pow] at d
  rw[h (C x0) X,k (C (C y0)) X,
   add_pow (C x0^2) (X^2) a,add_pow (C (C y0)^2) (X^2) b] at d
  have r:C (C c)*C (∑ l∈Finset.range (a+1),(C x0^2)^l*(X^2)^(a-l)*((a.choose l:ℕ):Polynomial F)) *
    (∑ m∈Finset.range (b+1),(C (C y0)^2)^m*(X^2)^(b-m)*((b.choose m:ℕ):BiPoly F)) =
    ∑ m∈Finset.range (b+1),
     C (∑ l∈Finset.range (a+1),
      C (c*(x0^2)^l*(a.choose l:F)*((y0^2)^m*(b.choose m:F)))*X^(2*(a-l))) *
      X^(2*(b-m)):=by
   rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
   have n:(C (C y0)^2:BiPoly F)^m*(X^2)^(b-m)*((b.choose m:ℕ):BiPoly F) =
     C (C ((y0^2)^m*(b.choose m:F)))*X^(2*(b-m)):=by
    simp only[map_mul,map_pow,map_natCast,<- pow_mul];ring
   rw[n,<- mul_assoc,<- map_mul,<- map_mul,Finset.mul_sum,Finset.sum_mul]
   apply congrArg (fun p=>C p * X^(2 * (b-m)))
   apply Finset.sum_congr rfl;intro l _
   simp only[map_mul,map_pow,map_natCast,<- pow_mul];ring
  rw[r,udi,udi] at d
  obtain⟨m,_,hmnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero d
  rw[Polynomial.coeff_C_mul_X_pow] at hmnz
  split_ifs at hmnz with B
  ·rw[udi] at hmnz
   obtain⟨l,_,hlnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmnz
   rw[Polynomial.coeff_C_mul_X_pow] at hlnz
   split_ifs at hlnz with A
   ·omega
   ·exact absurd rfl hlnz
  ·simp at hmnz
 have g:p = ∑ b∈p.support, ∑ a∈(p.coeff b).support,
   Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a)):=by
  conv_lhs=>rw[p.as_sum_support]
  apply Finset.sum_congr rfl;intro b _
  conv_lhs=>rw[(p.coeff b).as_sum_support]
  rw[map_sum]
 rw[g] at o
 have f:tU x0 y0 (∑ b∈p.support, ∑ a∈(p.coeff b).support,
   Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a))) =
   ∑ b∈p.support, ∑ a∈(p.coeff b).support,
    tU x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a))):=by
  unfold tU;simp only[Polynomial.map_sum,Polynomial.sum_comp]
 rw[f,udi,udi] at o
 obtain⟨b,_,hbnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero o
 rw[udi,udi] at hbnz
 obtain⟨a,ha,hanz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hbnz
 have z:=D b a (Polynomial.mem_support_iff.mp ha)
 have w:b=2*(b/2):=by omega
 have t:a=2*(a/2):=by omega
 rw[w,t] at hanz
 exact e _ (a/2) (b/2) j i hanz
lemma ehd {F:Type*} [Field F] (p:BiPoly F) :
  tU (0:F) 0 p=p:=by
 unfold tU
 have a:Polynomial.compRingHom (C (0:F)+X)=RingHom.id (Polynomial F):=by
  ext<;>simp[Polynomial.compRingHom]
 rw[a,Polynomial.map_id,map_zero,map_zero,zero_add,Polynomial.comp_X]
private lemma ith {F:Type*} [Field F] [CharP F 2] {wY W_F:ℕ} (l:0<wY)
  (a:KerDIdx wY W_F 2->F) :
  let Fpoly:ContactPoly F := ∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1
  (Fpoly.coeff 0 = ∑ e:KerDIdx wY W_F 2,
   if e.1.1=0/\e.1.2.1=0 then C (C (a e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else if e.1.1=0/\e.1.2.1=1 then C (C (a e))*X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else 0) /\
  (Fpoly.coeff 1 = ∑ e:KerDIdx wY W_F 2,
   if e.1.1=1/\e.1.2.1=0 then C (C (a e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else if e.1.1=0/\e.1.2.1=1 then C (C (a e))*C X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else if e.1.1=1/\e.1.2.1=1 then C (C (a e))*X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else 0) /\
  (Fpoly.coeff 2 = ∑ e:KerDIdx wY W_F 2,
   if e.1.1=2/\e.1.2.1=0 then C (C (a e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else if e.1.1=1/\e.1.2.1=1 then C (C (a e))*C X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1
   else 0):=by
 intro Fpoly
 have k:∀ (c:F) (d b:ℕ),
   let B:BiPoly F:=C (C c)*C (X^2)^b*(X^2)^d
   (cC c*ucS (0,0,d,b)=C B)/\(cC c*ucS (1,0,d,b)=X*C B)/\(cC c*ucS (2,0,d,b)=X*(X*C B))/\
   (cC c*ucS (0,1,d,b)=C (C (C c)*X*C (X^2)^b*(X^2)^d)+X*C (C (C c)*C X*C (X^2)^b*(X^2)^d))/\
   (cC c*ucS (1,1,d,b)=X*C (C (C c)*X*C (X^2)^b*(X^2)^d)+X*(X*C (C (C c)*C X*C (X^2)^b*(X^2)^d))):=by
  intro c d b;unfold ucS cC cR cY cX
  refine⟨?_,?_,?_,?_,?_⟩
  ·simp only[pow_zero,one_mul,map_mul,map_pow];ring
  ·simp only[pow_one,pow_zero,mul_one,map_mul,map_pow];ring
  ·simp only[pow_zero,mul_one,sq,map_mul,map_pow];ring
  ·simp only[pow_zero,pow_one,one_mul,map_mul,map_pow,map_add];ring
  ·simp only[pow_one,map_mul,map_pow,map_add];ring
 refine⟨?_, ?_, ?_⟩
 ·dsimp only[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨f,g,d,b⟩,j⟩ _
  have m:=(uew wY W_F 2 l f g d b).mp j;have h:=k (a ⟨(f,g,d,b),j⟩) d b
  rcases(show (f=0/\g=0)\/(f=1/\g=0)\/(f=2/\g=0)\/(f=0/\g=1)\/(f=1/\g=1) by omega) with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·rw[h.1,Polynomial.coeff_C_zero];simp only[true_and,↓reduceIte]
  ·rw[h.2.1,Polynomial.coeff_X_mul_zero];simp only[one_ne_zero,false_and,↓reduceIte]
  ·rw[h.2.2.1,Polynomial.coeff_X_mul_zero];simp only[show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
  ·rw[h.2.2.2.1,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero];simp only[one_ne_zero,and_false,↓reduceIte,true_and]
  ·rw[h.2.2.2.2,Polynomial.coeff_add,Polynomial.coeff_X_mul_zero,Polynomial.coeff_X_mul_zero,add_zero];simp only[one_ne_zero,false_and,↓reduceIte]
 ·dsimp only[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨f,g,d,b⟩,j⟩ _
  have m:=(uew wY W_F 2 l f g d b).mp j;have h:=k (a ⟨(f,g,d,b),j⟩) d b
  rcases(show (f=0/\g=0)\/(f=1/\g=0)\/(f=2/\g=0)\/(f=0/\g=1)\/(f=1/\g=1) by omega) with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·rw[h.1,Polynomial.coeff_C];simp only[zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte]
  ·rw[h.2.1,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero];simp only[true_and,↓reduceIte]
  ·rw[h.2.2.1,Polynomial.coeff_X_mul,Polynomial.coeff_X_mul_zero];simp only[show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
  ·rw[h.2.2.2.1,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero];simp only[zero_ne_one,one_ne_zero,false_and,true_and,↓reduceIte,zero_add]
  ·rw[h.2.2.2.2,Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul,Polynomial.coeff_X_mul_zero,add_zero];simp only[one_ne_zero,zero_ne_one,and_false,false_and,true_and,↓reduceIte]
 ·dsimp only[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨f,g,d,b⟩,j⟩ _
  have m:=(uew wY W_F 2 l f g d b).mp j;have h:=k (a ⟨(f,g,d,b),j⟩) d b
  rcases(show (f=0/\g=0)\/(f=1/\g=0)\/(f=2/\g=0)\/(f=0/\g=1)\/(f=1/\g=1) by omega) with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·rw[h.1,Polynomial.coeff_C];simp only[show (0:ℕ)≠2 by decide,show (2:ℕ)≠0 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte]
  ·rw[h.2.1,Polynomial.coeff_X_mul,Polynomial.coeff_C];simp only[show (1:ℕ)≠2 by decide,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte]
  ·rw[h.2.2.1,Polynomial.coeff_X_mul,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero];simp only[true_and,↓reduceIte]
  ·rw[h.2.2.2.1,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,Polynomial.coeff_C];simp only[show (0:ℕ)≠2 by decide,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,add_zero]
  ·rw[h.2.2.2.2,Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_C,Polynomial.coeff_X_mul,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero];simp only[show (1:ℕ)≠2 by decide,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,false_and,and_false,true_and,↓reduceIte,zero_add]
theorem lZG {F:Type*} [Field F] [CharP F 2] {wY W_F k:ℕ} (xR:0<wY)
  (x0 y0:F) (r:KerDIdx wY W_F 2->F)
  (xQ:twOrdGE (∑ e:KerDIdx wY W_F 2,locC (r e)*udF x0 y0 e.1) k)
  (qX:Polynomial F) (o A0:BiPoly F)
  (wJ:qX≠0) (wI:o≠0)
  (wb:∀ j i,(o.coeff j).coeff i≠0->i % 2=0/\j % 2=0)
  (wW:∀ j,A0.coeff j=((∑ e:KerDIdx wY W_F 2,cC (r e)*ucS e.1).coeff 0).coeff (2*j))
  (xz:o∣(∑ e:KerDIdx wY W_F 2,cC (r e)*ucS e.1).coeff 1)
  (xA:o∣(∑ e:KerDIdx wY W_F 2,cC (r e)*ucS e.1).coeff 2)
  (d:ℕ) (xV:d % 2=0)
  (xX:2*A0.natDegree<=d)
  (xB:((∑ e:KerDIdx wY W_F 2,cC (r e)*ucS e.1).coeff 1).natDegree<=d)
  (x3:((∑ e:KerDIdx wY W_F 2,cC (r e)*ucS e.1).coeff 2).natDegree+2<=d) :
  let g:BiPoly F:=C qX*o
  let w:=g.natDegree
  let dA:=(Polynomial.expand (Polynomial F) 2 A0).natDegree
  (X-C x0)^uja 3 w d k (aoq x0 y0 g) ∣
   g.leadingCoeff^(d-dA) *
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA w:=by
 intro g w dA
 by_cases xL:k=0
 ·subst xL;simp[uja]
 set u:ContactPoly F := ∑ e:KerDIdx wY W_F 2,cC (r e)*ucS e.1 with we
 set rr:ℕ:=aoq x0 y0 g
 set rq:ℕ:=aoq x0 y0 (C qX)
 set E:ℕ:=aoq x0 y0 o
 have xW:rr=rq+E:=cP1 x0 y0 (Polynomial.C_ne_zero.mpr wJ) wI
 have xe:E % 2=0:=fmx x0 y0 o wb
 have wh:w=o.natDegree:=by
  dsimp[w,g];rw[Polynomial.natDegree_C_mul wJ]
 have xT:dA=2*A0.natDegree:=by
  dsimp[dA];rw[Polynomial.natDegree_expand,mul_comm]
 have U:∀ (l:List ℕ) (f:ℕ->ℕ) (ws x:ℕ),x∈l ->
   l.foldl (fun wV y=>Nat.min wV (f y)) ws<=f x:=by
  intro l f;induction l with
  | nil=>intro _ _ hx;cases hx
  | cons a t ih =>
    intro ws x hx;simp only[List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    ·have wS:∀ (l':List ℕ) (z:ℕ),l'.foldl (fun wV y=>Nat.min wV (f y)) z<=z:=by
      intro l';induction l' with
      | nil=>intro _;exact le_rfl
      | cons b bs ih'=>intro z;simp only[List.foldl_cons];exact(ih' _).trans (Nat.min_le_left _ _)
     exact(wS t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x ht
 have xd:rq∈(List.range (rr+1)).filter (fun q=>(rr-q) % 2 == 0):=by
  rw[List.mem_filter];refine⟨List.mem_range.mpr (by omega), ?_⟩
  simp only[beq_iff_eq,show rr-rq=E by omega];exact xe
 have xM:(k == 0)=false:=beq_false_of_ne xL
 have wy:uja 3 w d k rr <=
   max ((2*uk7 (d/2) (2*k+2) (w/2) E 2-2*w)+d*rq)
    (((List.range (d+1)).map (fun d0 =>
     ug0 d0 (2*k-2) w E+(d-d0)*(E-w))).foldl Nat.min
      (ug0 0 (2*k-2) w E+d*(E-w))+d*rq):=by
  unfold uja;simp only[xM,Bool.false_eq_true, ↓reduceIte,beq_self_eq_true,cpc]
  let wa:ℕ->ℕ:=fun q =>
   max ((2*uk7 (d/2) (2*k+2) (w/2) (rr-q) 2-2*w)+d*q)
    (((List.range (d+1)).map (fun d0 =>
     ug0 d0 (2*k-2) w (rr-q)+(d-d0)*((rr-q)-w))).foldl Nat.min
      (ug0 0 (2*k-2) w (rr-q)+d*((rr-q)-w))+d*q)
  have h:=U ((List.range (rr+1)).filter (fun q=>(rr-q) % 2 == 0))
   wa (wa rr) rq xd
  simpa only [wa,show rr-rq=E by omega] using h
 refine(pow_dvd_pow (X-C x0) wy).trans ?_
 have xn:g.leadingCoeff^(d-dA) *
   Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA w =
   qX^d*(o.leadingCoeff^(d-dA) *
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) o dA w):=by
  have xE:g.leadingCoeff=qX*o.leadingCoeff:=by
   dsimp[g];rw[Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C]
  have xs:Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA w =
    qX^dA*Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) o dA w:=by
   dsimp[g];rw[Polynomial.resultant_C_mul_right]
  rw[xE,mul_pow,xs]
  have xu:(d-dA)+dA=d:=by omega
  calc
   qX^(d-dA)*o.leadingCoeff^(d-dA) *
     (qX^dA*Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) o dA w)
    = (qX^(d-dA)*qX^dA)*(o.leadingCoeff^(d-dA) *
      Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) o dA w):=by ring
   _=_:=by rw[<- pow_add,xu]
 rw[xn]
 have wB:(X-C x0)^(d*rq)∣qX^d:=by
  have T:=u8C x0 y0 (C qX) 0 rq (Polynomial.natDegree_C qX) (um7 x0 y0 (C qX))
  simp only[Nat.sub_zero,Polynomial.leadingCoeff_C] at T
  rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd T d
 have A:=ith xR r;rw[<- we] at A
 clear_value u
 have wc:∀ (c:F) (a1 b1:ℕ),KN (C (C c)*C (X^2)^a1*(X^2)^b1)=0:=by
  intro c a1 b1;apply flz;intro j i hi
  rw[show C (C c)*C (X^2)^a1*(X^2)^b1=C (C c*X^(2*a1))*X^(2*b1) by
   simp only[map_mul,map_pow,<- pow_mul],Polynomial.coeff_C_mul_X_pow]
  split_ifs
  ·rw[Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
  ·simp
 have wn:∀ (c:F) (a1 b1:ℕ),KN (C (C c)*C X*C (X^2)^a1*(X^2)^b1)=C (C c)*C (X^2)^a1*(X^2)^b1:=by
  intro c a1 b1
  rw[show C (C c)*C X*C (X^2)^a1*(X^2)^b1=C X*(C (C c)*C (X^2)^a1*(X^2)^b1) by ring,
   ar0,wc,mul_zero,add_zero]
  have xI:KN (C X:BiPoly F)=1:=by
   rw[Polynomial.ext_iff];intro j;rw[coeff_dXBi,Polynomial.coeff_C,Polynomial.coeff_one];split_ifs<;>simp
  rw[xI,one_mul]
 have J:∀ (P:KerDIdx wY W_F 2->Prop) [DecidablePred P] (Q:BiPoly F),
   Q=(∑ e:KerDIdx wY W_F 2,if P e then C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 else 0) ->
   ∀ j i,(Q.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  intro P _ Q hQ j i hnz;rw[hQ,udi,udi] at hnz
  obtain⟨e,_,henz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at henz
  ·rw[show C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 =
     C (C (r e)*X^(2*e.1.2.2.2))*X^(2*e.1.2.2.1) by
     simp only[map_mul,map_pow,<- pow_mul],Polynomial.coeff_C_mul_X_pow] at henz
   split_ifs at henz
   ·rw[Polynomial.coeff_C_mul_X_pow] at henz;split_ifs at henz<;>[omega;exact absurd rfl henz]
   ·simp at henz
  ·simp at henz
 set v:BiPoly F:=KN (u.coeff 1)
 have wi:v = ∑ e:KerDIdx wY W_F 2,
   if e.1.1=0/\e.1.2.1=1 then C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 else 0:=by
  have wz:∀ (c:F) (a1 b1:ℕ),KN (C (C c)*X*C (X^2)^a1*(X^2)^b1)=0:=by
   intro c a1 b1;apply flz;intro j i hi
   rw[show C (C c)*X*C (X^2)^a1*(X^2)^b1=C (C c*X^(2*a1))*X^(2*b1+1) by
    simp only[map_mul,map_pow,<- pow_mul,pow_succ];ring,Polynomial.coeff_C_mul_X_pow]
   split_ifs
   ·rw[Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·simp
  rw[Polynomial.ext_iff];intro j;rw[coeff_dXBi,A.2.1,udi,map_sum,udi]
  apply Finset.sum_congr rfl;intro e _
  by_cases T:e.1.1=1/\e.1.2.1=0
  ·rw[if_pos T,if_neg (by omega),<- coeff_dXBi,wc,Polynomial.coeff_zero]
  ·rw[if_neg T]
   by_cases H:e.1.1=0/\e.1.2.1=1
   ·rw[if_pos H,if_pos H,<- coeff_dXBi,wn]
   ·rw[if_neg H,if_neg H]
    by_cases h3:e.1.1=1/\e.1.2.1=1
    ·rw[if_pos h3,<- coeff_dXBi,wz,Polynomial.coeff_zero]
    ·rw[if_neg h3,Polynomial.coeff_zero,Polynomial.derivative_zero]
 have ww:u.coeff 0=Polynomial.expand (Polynomial F) 2 A0+X*v:=by
  have wX:Polynomial.expand (Polynomial F) 2 A0 = ∑ e:KerDIdx wY W_F 2,
    if e.1.1=0/\e.1.2.1=0 then C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 else 0:=by
   rw[Polynomial.ext_iff];intro j;rw[Polynomial.coeff_expand (by norm_num:0<2)]
   split_ifs with hj
   ·rw[wW,show 2*(j/2)=j by omega,A.1,udi,udi]
    apply Finset.sum_congr rfl;intro e _
    by_cases xk:e.1.1=0/\e.1.2.1=0
    ·rw[if_pos xk,if_pos xk]
    ·rw[if_neg xk,if_neg xk]
     by_cases xJ:e.1.1=0/\e.1.2.1=1
     ·rw[if_pos xJ,
       show C (C (r e))*X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 =
        C (C (r e)*X^(2*e.1.2.2.2))*X^(2*e.1.2.2.1+1) by
        simp only[map_mul,map_pow,<- pow_mul,pow_succ];ring,
       Polynomial.coeff_C_mul_X_pow,if_neg (by omega),Polynomial.coeff_zero]
     ·rw[if_neg xJ]
   ·symm;rw[udi];apply Finset.sum_eq_zero;intro e _
    split_ifs
    ·rw[show C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 =
       C (C (r e)*X^(2*e.1.2.2.2))*X^(2*e.1.2.2.1) by
       simp only[map_mul,map_pow,<- pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
    ·simp
  rw[A.1,wX,wi,Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro e _
  by_cases T:e.1.1=0/\e.1.2.1=0
  ·rw[if_pos T,if_pos T,if_neg (by omega),mul_zero,add_zero]
  ·rw[if_neg T,if_neg T,zero_add]
   by_cases H:e.1.1=0/\e.1.2.1=1
   ·rw[if_pos H,if_pos H];ring
   ·rw[if_neg H,if_neg H,mul_zero]
 have w2:o∣v:=by
  rcases xz with ⟨q1,x6⟩
  refine⟨KN q1, ?_⟩
  dsimp[v];rw[x6,ar0,flz o (fun j i hi=>by
   by_contra hnz;have:=wb j i hnz;omega),zero_mul,zero_add]
 have wZ:v.natDegree<=d:=(l4M (u.coeff 1)).trans xB
 clear_value v
 have wK:∀ j i,((Polynomial.expand (Polynomial F) 2 A0).coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  intro j i hnz
  rw[Polynomial.coeff_expand (by norm_num:0<2)] at hnz
  split_ifs at hnz with hj
  ·rw[wW,A.1,udi,udi] at hnz
   obtain⟨e,_,henz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   split_ifs at henz
   ·rw[show C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 =
      C (C (r e)*X^(2*e.1.2.2.2))*X^(2*e.1.2.2.1) by
      simp only[map_mul,map_pow,<- pow_mul],
     Polynomial.coeff_C_mul_X_pow] at henz
    split_ifs at henz
    ·rw[Polynomial.coeff_C_mul_X_pow] at henz;split_ifs at henz<;>[omega;exact absurd rfl henz]
    ·simp at henz
   ·rw[show C (C (r e))*X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 =
      C (C (r e)*X^(2*e.1.2.2.2))*X^(2*e.1.2.2.1+1) by
      simp only[map_mul,map_pow,<- pow_mul,pow_succ];ring,
     Polynomial.coeff_C_mul_X_pow,if_neg (by omega)] at henz;simp at henz
   ·simp at henz
  ·simp at hnz
 have O:∀ j i,(v.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=J _ v wi
 set s:BiPoly F :=
  tU x0 y0 (Polynomial.expand (Polynomial F) 2 A0)+C (C y0)*tU x0 y0 v
 have wf:tU x0 y0 (u.coeff 0)=s+X*tU x0 y0 v:=by
  dsimp[s];rw[ww,uwC,ukZ,bcU];ring
 have wd:∀ j i,(s.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  intro j i hnz
  dsimp[s] at hnz
  rw[Polynomial.coeff_C_mul,Polynomial.coeff_C_mul] at hnz
  by_cases T:((tU x0 y0 (Polynomial.expand (Polynomial F) 2 A0)).coeff j).coeff i≠0
  ·exact u23 x0 y0 _ wK j i T
  ·push Not at T;rw[T,zero_add] at hnz
   exact u23 x0 y0 _ O j i (right_ne_zero_of_mul hnz)
 have G:∀ p:BiPoly F,(tU x0 y0 p).natDegree<=p.natDegree:=fun p=>(bNK x0 y0 p).le
 have B:(tU x0 y0 o).natDegree=w:=wh ▸ bNK x0 y0 o
 have xq:(tU x0 y0 o).leadingCoeff=o.leadingCoeff.comp (C x0+X):=by
  rw[Polynomial.leadingCoeff,B];unfold tU
  have wT:(o.map (Polynomial.compRingHom (C x0+X))).natDegree<=w:=by
   rw[wh];exact Polynomial.natDegree_map_le
  rw[fnS y0 _ w wT,Polynomial.coeff_map,Polynomial.leadingCoeff,wh];rfl
 have xw:s.natDegree<=d:=by
  dsimp[s]
  refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact(G _).trans (by omega)
  ·exact(Polynomial.natDegree_C_mul_le _ _).trans ((G _).trans wZ)
 have wr:Polynomial.resultant s (tU x0 y0 o) d w =
   (o.leadingCoeff^(d-dA) *
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) o dA w).comp (C x0+X):=by
  rcases w2 with ⟨qC,x7⟩
  have wt:s=tU x0 y0 (Polynomial.expand (Polynomial F) 2 A0) +
    (C (C y0)*tU x0 y0 qC)*tU x0 y0 o:=by
   dsimp[s];rw[x7,ukZ];ring
  have wQ:(tU x0 y0 (Polynomial.expand (Polynomial F) 2 A0)).natDegree<=d :=
   (G _).trans (by omega)
  have wH:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
  conv_lhs=>rw[wt,
   djJ _ _ _ d w wQ (by rwa [<- wt]) B,
   show d=dA+(d-dA) by omega,
   Polynomial.resultant_add_left_deg _ _ dA w (d-dA) (G _),
   show (tU x0 y0 o).coeff w=(tU x0 y0 o).leadingCoeff by rw[Polynomial.leadingCoeff,B],
   xq,u8a x0 y0 (Polynomial.expand (Polynomial F) 2 A0) o dA w le_rfl (le_of_eq wh.symm),
   wH,one_pow,one_mul,<- Polynomial.pow_comp,<- Polynomial.mul_comp]
 have wR:∀ (a b:ℕ) (R:Polynomial F),
   (X-C x0)^a∣R->(X-C x0)^b∣R->(X-C x0)^max a b∣R:=by
  intro a b R ha hb;rcases le_total a b with h | h
  ·rwa [Nat.max_eq_right h]
  ·rwa [Nat.max_eq_left h]
 clear_value s
 obtain⟨hbm0,_,_,Pe,Po,hdecomp,_,_,hPe_ord,_,_⟩:=ega xR x0 y0 r xQ
 rw[<- we] at hbm0 hdecomp
 apply wR
 ·
  rw[add_comm,pow_add];apply mul_dvd_mul wB
  apply bW3 x0 _ _
  rw[<- wr]
  obtain⟨A0_loc,hA0_loc_eq,hA0_loc_deg,hA0_loc_c⟩ :=
   u4L s (fun j hj=>by ext i;by_contra hnz;have:=wd j i hnz;omega)
  have I:=u23 x0 y0 o wb
  obtain⟨g1,hg1_eq,_,hg1_c⟩ :=
   u4L (tU x0 y0 o) (fun j hj=>by ext i;by_contra hnz;have:=I j i hnz;omega)
  have xU:w % 2=0:=by
   have H:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[<- hg1_eq,B] at H;omega
  have wm:g1.natDegree=w/2:=by
   have H:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[<- hg1_eq,B] at H;omega
  have w6:upY 2 E g1:=by
   intro j;rw[hg1_c j]
   simpa only [one_mul] using (u6K x0 y0 o E).mp (um7 x0 y0 o) (2*j)
  have w4:∀ j,j % 2=1->(u.coeff 2).coeff j=0:=by
   intro j hj;rw[A.2.2,udi]
   apply Finset.sum_eq_zero;intro e _;split_ifs
   ·rw[show C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 =
      C (C (r e)*X^(2*e.1.2.2.2))*X^(2*e.1.2.2.1) by
      simp only[map_mul,map_pow,<- pow_mul],Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·rw[show C (C (r e))*C X*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 =
      C (C (r e)*X*X^(2*e.1.2.2.2))*X^(2*e.1.2.2.1) by
      simp only[map_mul,map_pow,<- pow_mul],Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·simp
  have wo:∀ j,j % 2=1->(tU x0 y0 (u.coeff 2)).coeff j=0:=by
   obtain⟨f2h,hf2h_eq,_,_⟩:=u4L (u.coeff 2) w4
   have xf:tU x0 y0 (u.coeff 2) =
     Polynomial.expand (Polynomial F) 2
      ((f2h.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0^2))+X)):=by
    rw[hf2h_eq,fvJ]
   intro j hj;rw[xf,Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
  obtain⟨f2_loc,hf2_loc_eq,_,hf2_loc_c⟩:=u4L (tU x0 y0 (u.coeff 2)) wo
  set M:BiPoly F := ∑ j∈f2_loc.support,Polynomial.monomial j (bOF (f2_loc.coeff j))
  have W:∀ j,M.coeff j=bOF (f2_loc.coeff j):=by
   intro j;dsimp[M];rw[udi]
   by_cases hj:j∈f2_loc.support
   ·rw[Finset.sum_eq_single j]
    ·simp
    ·intro k _ hne;simp[Polynomial.coeff_monomial,hne]
    ·intro h;exact absurd hj h
   ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp hj]
    ·ext n;rw[u0A];split_ifs<;>simp
    ·intro k hk;simp[Polynomial.coeff_monomial,show k≠j by intro heq;subst heq;exact hj hk]
  clear_value M
  have wx:g1∣M:=by
   rcases xA with ⟨H,x4⟩
   have wD:tU x0 y0 (u.coeff 2)=tU x0 y0 o*tU x0 y0 H:=by
    rw[x4,ukZ]
   have wU:∀ j,j % 2=1->(tU x0 y0 H).coeff j=0:=by
    by_contra hne;push Not at hne
    let wE:=(tU x0 y0 H).support.filter fun j=>j % 2=1
    have wA:wE.Nonempty:=by
     obtain⟨j,hj1,hj2⟩:=hne
     exact⟨j,Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hj2,hj1⟩⟩
    let jm:=wE.max' wA
    have w9:=Finset.mem_filter.mp (Finset.max'_mem wE wA)
    have xp:(tU x0 y0 H).coeff jm≠0:=Polynomial.mem_support_iff.mp w9.1
    have xK:jm % 2=1:=w9.2
    have wq:(tU x0 y0 o*tU x0 y0 H).coeff (w+jm)≠0:=by
     rw[Polynomial.coeff_mul,Finset.sum_eq_single (w,jm)]
     have x5:(tU x0 y0 o).coeff w≠0:=by
      rw[<- B];exact Polynomial.leadingCoeff_ne_zero.mpr
       (fun h=>wI ((uzO x0 y0 o).mp h))
     exact mul_ne_zero x5 xp
     ·intro ⟨a,b⟩ xZ xO
      have x9:a+b=w+jm:=Finset.mem_antidiagonal.mp xZ
      by_cases ha:w<a
      ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
      ·by_cases xS:a % 2=1
       ·have:(tU x0 y0 o).coeff a=0:=by
         ext i;by_contra hnz;have:=I a i hnz;omega
        rw[this,zero_mul]
       ·have x1:jm<b:=by by_contra wS;apply xO;ext<;>dsimp<;>omega
        have xi:b % 2=1:=by omega
        have xG:(tU x0 y0 H).coeff b=0:=by
         by_contra xH
         have x2:b∈wE:=Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr xH,xi⟩
         have:=Finset.le_max' wE b x2;omega
        rw[xG,mul_zero]
     ·intro h;simp at h
    rw[<- wD] at wq
    exact wq (wo (w+jm) (by omega))
   obtain⟨h2_loc,hh2_loc_eq,_,_⟩:=u4L (tU x0 y0 H) wU
   have w5:f2_loc=g1*h2_loc:=by
    have T:Polynomial.expand (Polynomial F) 2 f2_loc=Polynomial.expand (Polynomial F) 2 (g1*h2_loc):=by
     rw[map_mul,<- hf2_loc_eq,<- hg1_eq,<- hh2_loc_eq,wD]
    rw[Polynomial.ext_iff];intro j
    have:=congrArg (fun p:BiPoly F=>p.coeff (2*j)) T
    simp only[Polynomial.coeff_expand (by norm_num:0<2),dvd_mul_right, ↓reduceIte,
     Nat.mul_div_cancel_left _ (by norm_num:0<2)] at this
    exact this
   refine⟨∑ j∈h2_loc.support,Polynomial.monomial j (bOF (h2_loc.coeff j)), ?_⟩
   rw[Polynomial.ext_iff];intro j
   rw[W,w5,Polynomial.coeff_mul,Polynomial.coeff_mul]
   have xN:∀ (S:Finset (ℕ×ℕ)) (fn:ℕ×ℕ->Polynomial F),
     bOF (∑ x∈S,fn x) = ∑ x∈S,bOF (fn x):=by
    intro S fn;ext n;rw[u0A,udi,udi]
    split_ifs with hn
    ·apply Finset.sum_congr rfl;intro x _;rw[u0A,if_pos hn]
    ·symm;apply Finset.sum_eq_zero;intro x _;rw[u0A,if_neg hn]
   rw[xN]
   apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
   have w7:∀ i,i % 2=1->(g1.coeff a).coeff i=0:=fun i hi=>by
    rw[hg1_c a];by_contra hnz;have:=I (2*a) i hnz;omega
   rw[lL0 _ _ w7]
   apply congrArg (g1.coeff a * ·);rw[udi]
   by_cases hb:b∈h2_loc.support
   ·rw[Finset.sum_eq_single b]
    ·simp
    ·intro k _ hne;simp[Polynomial.coeff_monomial,hne]
    ·intro h;exact absurd hb h
   ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp hb]
    ·ext n;rw[u0A];split_ifs<;>simp
    ·intro k hk;simp[Polynomial.coeff_monomial,show k≠b by intro heq;subst heq;exact hb hk]
  have wk:Pe=C (X^2)*A0_loc+X*M:=by
   set D:BiPoly F:=KN (u.coeff 2)
   have wj:D = ∑ e:KerDIdx wY W_F 2,
     if e.1.1=1/\e.1.2.1=1 then C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 else 0:=by
    rw[Polynomial.ext_iff];intro j;rw[coeff_dXBi,A.2.2,udi,map_sum,udi]
    apply Finset.sum_congr rfl;intro e _
    by_cases T:e.1.1=2/\e.1.2.1=0
    ·rw[if_pos T,if_neg (by omega),<- coeff_dXBi,wc,Polynomial.coeff_zero]
    ·rw[if_neg T]
     by_cases H:e.1.1=1/\e.1.2.1=1
     ·rw[if_pos H,if_pos H,<- coeff_dXBi,wn]
     ·rw[if_neg H,if_neg H,Polynomial.coeff_zero,Polynomial.derivative_zero]
   clear_value D
   have wO:∀ j i,(D.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=J _ D wj
   have K:=u23 x0 y0 D wO
   have wl:∀ j i,((tU x0 y0 (u.coeff 1)).coeff (2*j+1)).coeff i =
     ((tU x0 y0 D).coeff (2*j)).coeff i:=by
    intro j i
    set L:BiPoly F := ∑ e:KerDIdx wY W_F 2,
     if e.1.1=1/\e.1.2.1=0 then C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 else 0
    have xl:u.coeff 1=L+C X*v+X*D:=by
     rw[A.2.1,wi,wj,Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     by_cases T:e.1.1=1/\e.1.2.1=0
     ·rw[if_pos T,if_pos T,if_neg (by omega),if_neg (by omega),mul_zero,mul_zero,add_zero,add_zero]
     ·rw[if_neg T,if_neg T,zero_add]
      by_cases H:e.1.1=0/\e.1.2.1=1
      ·rw[if_pos H,if_pos H,if_neg (by omega),mul_zero,add_zero];ring
      ·rw[if_neg H,if_neg H,mul_zero,zero_add]
       by_cases h3:e.1.1=1/\e.1.2.1=1
       ·rw[if_pos h3,if_pos h3];ring
       ·rw[if_neg h3,if_neg h3,mul_zero]
    have wM:∀ j' i',(L.coeff j').coeff i'≠0->i' % 2=0/\j' % 2=0:=J _ L rfl
    clear_value L
    rw[xl,uwC,uwC,ukZ,ukZ,aLu,Polynomial.X_comp,bcU,
     add_mul (C (C y0))]
    have xg:(tU x0 y0 L).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=u23 x0 y0 L wM (2*j+1) i' hnz;omega
    have xh:(tU x0 y0 v).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=u23 x0 y0 v O (2*j+1) i' hnz;omega
    have x8:(tU x0 y0 D).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=K (2*j+1) i' hnz;omega
    simp only[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,
     xg,xh,x8,mul_zero,zero_add,Polynomial.coeff_zero]
   have wF:∀ j i,((tU x0 y0 (u.coeff 2)).coeff (2*j)).coeff (2*i+1) =
     ((tU x0 y0 D).coeff (2*j)).coeff (2*i):=by
    intro j i
    set N:BiPoly F := ∑ e:KerDIdx wY W_F 2,
     if e.1.1=2/\e.1.2.1=0 then C (C (r e))*C (X^2)^e.1.2.2.2*(X^2)^e.1.2.2.1 else 0
    have xm:u.coeff 2=N+C X*D:=by
     rw[A.2.2,wj,Finset.mul_sum,<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     by_cases T:e.1.1=2/\e.1.2.1=0
     ·rw[if_pos T,if_pos T,if_neg (by omega),mul_zero,add_zero]
     ·rw[if_neg T,if_neg T,zero_add]
      by_cases H:e.1.1=1/\e.1.2.1=1
      ·rw[if_pos H,if_pos H];ring
      ·rw[if_neg H,if_neg H,mul_zero]
    have wN:∀ j' i',(N.coeff j').coeff i'≠0->i' % 2=0/\j' % 2=0:=J _ N rfl
    clear_value N
    rw[xm,uwC,ukZ,aLu,Polynomial.X_comp,Polynomial.coeff_add,
     Polynomial.coeff_C_mul,add_mul,Polynomial.coeff_add,Polynomial.coeff_add,
     Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
    have xg:((tU x0 y0 N).coeff (2*j)).coeff (2*i+1)=0:=by
     by_contra hnz;have:=u23 x0 y0 N wN (2*j) (2*i+1) hnz;omega
    have xh:((tU x0 y0 D).coeff (2*j)).coeff (2*i+1)=0:=by
     by_contra hnz;have:=K (2*j) (2*i+1) hnz;omega
    rw[xg,xh,mul_zero,zero_add,zero_add]
   ext j i
   have hc:=congrArg (fun p:BiPoly F=>(p.coeff (2*j)).coeff i) hdecomp
   have w0:((Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po).coeff (2*j)).coeff i =
     (Pe.coeff j).coeff i:=by
    rw[Polynomial.coeff_add,Polynomial.coeff_expand (by norm_num:0<2),if_pos ⟨j,rfl⟩,
     Nat.mul_div_cancel_left j (by norm_num)]
    have xF:(X*Polynomial.expand (Polynomial F) 2 Po).coeff (2*j)=0:=by
     cases j with
     | zero=>rw[Polynomial.coeff_X_mul_zero]
     | succ j'=>rw[show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_X_mul,
       Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
    rw[xF,add_zero]
   rw[w0] at hc
   rw[<- hc]
   have xY:((tU x0 y0 (u.coeff 0)*C (X^2)).coeff (2*j)).coeff i =
     ((C (X^2)*A0_loc).coeff j).coeff i:=by
    rw[Polynomial.coeff_mul_C,Polynomial.coeff_C_mul,mul_comm _ (X^2),Polynomial.coeff_X_pow_mul',
     Polynomial.coeff_X_pow_mul']
    split_ifs with yb
    ·rw[wf,Polynomial.coeff_add,hA0_loc_c j]
     have w1:(X*tU x0 y0 v).coeff (2*j)=0:=by
      cases j with
      | zero=>rw[Polynomial.coeff_X_mul_zero]
      | succ j' =>
        rw[show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_X_mul]
        ext i';by_contra hnz;have:=u23 x0 y0 v O (2*j'+1) i' hnz;omega
     rw[w1,add_zero]
    ·rfl
   rw[Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add,
    Polynomial.coeff_add,Polynomial.coeff_add,xY]
   cases j with
   | zero =>
     have xg:((tU x0 y0 (u.coeff 1)*(C X*X)).coeff 0)=0:=by
      rw[<- mul_assoc,Polynomial.coeff_mul_X_zero]
     have xh:((tU x0 y0 (u.coeff 2)*X^2).coeff 0)=0:=by
      rw[mul_comm,Polynomial.coeff_X_pow_mul'];simp
     rw[mul_zero,xg,xh,Polynomial.coeff_X_mul_zero,Polynomial.coeff_zero,add_zero,add_zero]
   | succ j' =>
     have T:((tU x0 y0 (u.coeff 1)*(C X*X)).coeff (2*(j'+1))).coeff i =
       if i=0 then 0 else ((tU x0 y0 (u.coeff 1)).coeff (2*j'+1)).coeff (i-1):=by
      rw[<- mul_assoc,show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C]
      cases i with
      | zero=>rw[Polynomial.coeff_mul_X_zero];rfl
      | succ i'=>rw[Polynomial.coeff_mul_X];simp
     have H:((tU x0 y0 (u.coeff 2)*X^2).coeff (2*(j'+1))).coeff i =
       ((tU x0 y0 (u.coeff 2)).coeff (2*j')).coeff i:=by
      rw[mul_comm,Polynomial.coeff_X_pow_mul',if_pos (by omega),show 2*(j'+1)-2=2*j' by omega]
     rw[T,H,Polynomial.coeff_X_mul,W,hf2_loc_c,u0A]
     by_cases hi:i % 2=0
     ·rw[if_pos hi]
      have xC:(if i=0 then 0 else ((tU x0 y0 (u.coeff 1)).coeff (2*j'+1)).coeff (i-1))=0:=by
       split_ifs with ya
       ·rfl
       ·rw[wl];by_contra hnz;have:=K (2*j') (i-1) hnz;omega
      rw[xC,add_zero]
     ·rw[if_neg hi,add_zero,if_neg (by omega),wl]
      set m:=i/2
      have w8:i=2*m+1:=by omega
      have xo:i-1=2*m:=by omega
      conv_lhs=>rw[xo,w8,wF]
      rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,<- w8]
  rcases wx with ⟨xv,xc⟩
  have wu:Pe=C (X^2)*A0_loc+(X*xv)*g1:=by
   rw[wk,xc];ring
  have V:A0_loc.natDegree<=d/2:=by omega
  have xx:M.natDegree<=(u.coeff 2).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   rw[W,hf2_loc_c]
   have wS:=G (u.coeff 2)
   rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   ext n;rw[u0A];split_ifs<;>simp
  have xy:Pe.natDegree<=d/2:=by
   rw[wk]
   refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
   ·exact(Polynomial.natDegree_C_mul_le _ _).trans V
   ·refine Polynomial.natDegree_mul_le.trans ?_;rw[Polynomial.natDegree_X];omega
  have xr:Polynomial.resultant Pe g1 (d/2) (w/2) =
    X^w*Polynomial.resultant A0_loc g1 (d/2) (w/2):=by
   rw[wu,
    djJ _ _ _ (d/2) (w/2)
     ((Polynomial.natDegree_C_mul_le _ _).trans V) (by rwa [<- wu]) wm,
    Polynomial.resultant_C_mul_left,
    <- pow_mul,show 2*(w/2)=w by omega]
  have xj:X^uk7 (d/2) (2*k+2) (w/2) E 2 ∣
    Polynomial.resultant Pe g1 (d/2) (w/2) :=
   ehj X Pe g1 (d/2) (2*k+2) (w/2) E 2
    xy (le_of_eq wm) hPe_ord w6
  have wv:X^(2*uk7 (d/2) (2*k+2) (w/2) E 2) ∣
    X^(2*w)*Polynomial.resultant s (tU x0 y0 o) d w:=by
   have xP:=pow_dvd_pow_of_dvd xj 2
   rw[<- pow_mul,mul_comm _ 2,xr,mul_pow,<- pow_mul,mul_comm w 2] at xP
   have w3:=mkB A0_loc g1 (d/2) (w/2) V wm
   rw[<- hA0_loc_eq,<- hg1_eq,show 2*(d/2)=d by omega,
    show 2*(w/2)=w by omega] at w3
   rwa [<- w3] at xP
  by_cases wS:2*w<=2*uk7 (d/2) (2*k+2) (w/2) E 2
  ·have xt:(X:Polynomial F)^(2*uk7 (d/2) (2*k+2) (w/2) E 2) =
     (X:Polynomial F)^(2*w)*(X:Polynomial F)^(2*uk7 (d/2) (2*k+2) (w/2) E 2-2*w):=by
    rw[<- pow_add,Nat.add_sub_of_le wS]
   rw[xt] at wv
   exact(mul_dvd_mul_iff_left (pow_ne_zero (2*w) Polynomial.X_ne_zero)).mp wv
  ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge wS),pow_zero];exact one_dvd _
 ·
  rw[add_comm,pow_add];apply mul_dvd_mul wB
  apply bW3 x0 _ _
  rw[<- wr]
  set wg:ℕ:=s.natDegree
  have wP:wg∈List.range (d+1):=List.mem_range.mpr (by omega)
  have xb:((List.range (d+1)).map (fun d0 =>
    ug0 d0 (2*k-2) w E+(d-d0)*(E-w))).foldl Nat.min
     (ug0 0 (2*k-2) w E+d*(E-w)) <=
    ug0 wg (2*k-2) w E+(d-wg)*(E-w):=by
   have wG:∀ (l:List ℕ) (f:ℕ->ℕ) (ws:ℕ),
     (l.map f).foldl Nat.min ws=l.foldl (fun wV y=>Nat.min wV (f y)) ws:=by
    intro l f;induction l with
    | nil=>intro _;rfl
    | cons a t ih=>intro ws;simp only[List.map_cons,List.foldl_cons];exact ih _
   rw[wG]
   exact U (List.range (d+1)) _ _ wg wP
  refine(pow_dvd_pow X xb).trans ?_
  have wL:ave (0:F) 0 s (2*k-2):=by
   intro i j xD;rw[ehd]
   by_cases hj:j % 2=0
   ·have heq:=congrArg (fun p:BiPoly F=>(p.coeff j).coeff i) wf
    have w1:(X*tU x0 y0 v).coeff j=0:=by
     cases j with
     | zero=>rw[Polynomial.coeff_X_mul_zero]
     | succ j' =>
       rw[Polynomial.coeff_X_mul]
       ext i';by_contra hnz;have:=u23 x0 y0 v O j' i' hnz;omega
    rw[Polynomial.coeff_add,w1,add_zero] at heq
    rw[<- heq];exact hbm0 i j xD
   ·by_contra hnz;have:=wd j i hnz;omega
  have wp:ave (0:F) 0 (tU x0 y0 o) E:=by
   intro i j xD;rw[ehd];exact um7 x0 y0 o i j xD
  have wC:Polynomial.resultant s (tU x0 y0 o) d w =
    (tU x0 y0 o).leadingCoeff^(d-wg) *
     Polynomial.resultant s (tU x0 y0 o) wg w:=by
   have wH:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs =>
    rw[show d=wg+(d-wg) by omega,
     Polynomial.resultant_add_left_deg _ _ wg w (d-wg) le_rfl,
     show (tU x0 y0 o).coeff w=(tU x0 y0 o).leadingCoeff by
      rw[Polynomial.leadingCoeff,B],
     wH,one_pow,one_mul]
  rw[wC,add_comm,pow_add]
  apply mul_dvd_mul
  ·have xa:X^(E-w)∣(tU x0 y0 o).leadingCoeff:=by
    have T:=u8C (0:F) 0 (tU x0 y0 o) w E B wp
    simpa using T
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd xa (d-wg)
  ·have H:=djv (0:F) 0 s (tU x0 y0 o) wg (2*k-2) w E
    wL wp le_rfl (le_of_eq B)
   rwa [ehd,ehd] at H
end KerDResultants
section KerD2UFD
variable {F:Type*} [Field F] [CharP F 2]
end KerD2UFD
end
section
section KerD2UFD
variable {F:Type*} [Field F] [CharP F 2]
section
lemma u1w {A:Type*} [CommRing A] [CharP A 2] (p:Polynomial A) :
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
lemma hIe (g:BiPoly F) :
  ubi.KN g=0↔∀ j i,i % 2=1->(g.coeff j).coeff i=0:=by
 constructor
 ·intro h j i a
  have b:(g.coeff j).derivative=0:=by
   have:=congrArg (fun p:BiPoly F=>p.coeff j) h
   rwa [ubi.coeff_dXBi,Polynomial.coeff_zero] at this
  exact(u1w (g.coeff j)).mp b i a
 ·intro h;rw[Polynomial.ext_iff];intro j
  rw[ubi.coeff_dXBi,Polynomial.coeff_zero]
  exact(u1w (g.coeff j)).mpr (h j)
lemma iVN (g:BiPoly F):ubi.KN (g^2)=0:=by
 rw[sq,ubi.ar0,mul_comm g (ubi.KN g),CharTwo.add_self_eq_zero]
lemma lup (g:BiPoly F) (k:ℕ):ubi.KN (g^(2*k))=0:=by
 rw[mul_comm,pow_mul];exact iVN (g^k)
lemma i6c (p:Polynomial F):ubi.KN (C p)=C p.derivative:=by
 rw[Polynomial.ext_iff];intro j
 rw[ubi.coeff_dXBi,Polynomial.coeff_C,Polynomial.coeff_C]
 split_ifs<;>simp
lemma egU (g:BiPoly F):(ubi.KN g).natDegree<=g.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j a
 rw[ubi.coeff_dXBi,Polynomial.coeff_eq_zero_of_natDegree_lt a,Polynomial.derivative_zero]
lemma lul {A:Type*} [CommRing A] [CharP A 2] (p:Polynomial A) (k:ℕ) :
  (p^(2*k)).derivative=0:=by
 rw[mul_comm,pow_mul,sq,Polynomial.derivative_mul,mul_comm (p^k) _,CharTwo.add_self_eq_zero]
lemma cLL (f g:BiPoly F) (h:f.derivative=ubi.KN g) :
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
theorem lZC {Fpoly:ContactPoly F} (c:contactDeriv Fpoly=0) (f:Fpoly.natDegree<=1) :
  (Fpoly.coeff 1).derivative=0 /\
  (Fpoly.coeff 1).natDegree % 2=0 /\
  (Fpoly.coeff 0).derivative=ubi.KN (Fpoly.coeff 1) /\
  ((Fpoly.coeff 0).natDegree<=(Fpoly.coeff 1).natDegree+1\/(Fpoly.coeff 0).natDegree % 2=0):=by
 have a:=congrArg (fun Q:ContactPoly F=>Q.coeff 2) c
 rw[uhv,Polynomial.coeff_zero,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Fpoly.natDegree<2)] at a
 have e:ubi.KN (0:BiPoly F)=0:=by
  rw[Polynomial.ext_iff];intro j;simp[ubi.coeff_dXBi]
 rw[e,zero_add] at a
 simp only[show (2:ℕ)≠0 by omega, ↓reduceIte,show 2-1=1 by rfl] at a
 have d:=congrArg (fun Q:ContactPoly F=>Q.coeff 1) c
 rw[uhv,Polynomial.coeff_zero] at d
 simp only[one_ne_zero, ↓reduceIte,Nat.sub_self] at d
 have b:(Fpoly.coeff 0).derivative=ubi.KN (Fpoly.coeff 1):=by
  have h:=congrArg (·+ubi.KN (Fpoly.coeff 1)) d
  rw[zero_add,add_comm,<- add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact⟨a,co9 a,b,
  cLL _ _ b⟩
theorem egb {Fpoly:ContactPoly F} (a:contactDeriv Fpoly=0) (k:Fpoly.natDegree<=2) :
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
lemma ft2 {K:Type*} [Field K] {p:K[X]} (a:Irreducible p) :
  0<p.natDegree :=
 Nat.pos_of_ne_zero fun b=>a.not_isUnit
  (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree a.ne_zero,b];rfl))
open scoped Classical in
lemma efV {p:BiPoly F} (a:p.IsPrimitive) :
  ∀ n:ℕ,(p^n).IsPrimitive
 | 0=>by rw[pow_zero];exact Polynomial.isPrimitive_one
 | n+1=>by rw[pow_succ];exact(efV a n).mul a
lemma hJP {K:Type*} [Field K] [CharP K 2] :
  ∀ n:ℕ,∀ g:K[X],g.natDegree<=n->g.derivative≠0 ->
   ∃ (p r:K[X]) (k:ℕ),Irreducible p/\p.derivative≠0/\g=p^(2*k+1)*r/\¬ p∣r:=by
 classical
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
  intro g S x
  have B:g≠0:=by intro h0;subst h0;simp at x
  have L:0<g.natDegree:=by
   by_contra h0
   have Q:=Polynomial.eq_C_of_natDegree_eq_zero (p:=g) (by omega)
   rw[Q,Polynomial.derivative_C] at x;exact x rfl
  have y:¬ IsUnit g:=fun U=>by
   have:=Polynomial.natDegree_eq_zero_of_isUnit U;omega
  obtain⟨p,hp_irr,hp_dvd⟩:=WfDvdMonoid.exists_irreducible_factor y B
  have D:Prime p:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have j:0<p.natDegree:=ft2 hp_irr
  have q:∃ m:ℕ,1<=m/\p^m∣g/\¬ p^(m+1)∣g:=by
   have t:∃ m:ℕ,¬ p^(m+1)∣g:=by
    refine⟨g.natDegree,fun R => ?_⟩
    have G:=Polynomial.natDegree_le_of_dvd R B
    rw[Polynomial.natDegree_pow] at G;nlinarith only[G,j]
   let z:=Nat.find t
   have a:¬ p^(z+1)∣g:=Nat.find_spec t
   have v:1<=z:=by
    by_contra h0
    have I:z=0:=by omega
    rw[I,zero_add,pow_one] at a;exact a hp_dvd
   have u:p^z∣g:=by
    have H:=Nat.find_min t (show z-1 < z by omega)
    push Not at H;rwa [show z-1+1=z by omega] at H
   exact⟨z,v,u,a⟩
  obtain⟨m,hm1,⟨r,hr_eq⟩,hnot_succ⟩:=q
  have d:¬ p∣r:=by
   intro ⟨s,T⟩;apply hnot_succ;refine⟨s, ?_⟩
   rw[hr_eq,T,pow_succ];ring
  have N:r≠0:=by intro h0;subst h0;rw[mul_zero] at hr_eq;exact B hr_eq
  have O:r.natDegree<g.natDegree:=by
   rw[hr_eq,Polynomial.natDegree_mul (pow_ne_zero m hp_irr.ne_zero) N,Polynomial.natDegree_pow]
   nlinarith only[hm1,j]
  by_cases e:p.derivative≠0/\m % 2=1
  ·exact⟨p,r,m/2,hp_irr,e.1,by rwa [show 2*(m/2)+1=m by omega],d⟩
  ·have C:(p^m).derivative=0:=by
    by_cases A:p.derivative=0
    ·rw[Polynomial.derivative_pow,A,mul_zero]
    ·have M:m % 2≠1:=fun h=>e ⟨A,h⟩
     have J:m=2*(m/2):=by omega
     rw[J];exact lul p (m/2)
   have P:r.derivative≠0:=by
    intro h0;apply x
    rw[hr_eq,Polynomial.derivative_mul,C,h0,zero_mul,mul_zero,add_zero]
   obtain⟨p',r',k',hp'_irr,hp'_d,hr'_eq,hp'_ndvd⟩:=ih r.natDegree (by omega) r le_rfl P
   have b:Prime p':=UniqueFactorizationMonoid.irreducible_iff_prime.mp hp'_irr
   have l:¬ p'∣p^m:=by
    intro E
    have f:p'∣p:=b.dvd_of_dvd_pow E
    have w:Associated p' p:=hp'_irr.associated_of_dvd hp_irr f
    have o:p∣r:=(w.symm.dvd).trans (by rw[hr'_eq];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    exact d o
   have c:¬ p'∣p^m*r':=fun h =>
    (b.dvd_or_dvd h).elim l hp'_ndvd
   exact⟨p',p^m*r',k',hp'_irr,hp'_d,by rw[hr_eq,hr'_eq];ring,c⟩
lemma u4M (c:Polynomial (RatFunc F)) (G:c≠0) :
  ∃ p:BiPoly F,p.IsPrimitive/\p≠0/\p.natDegree=c.natDegree /\
   Associated (p.map (algebraMap (Polynomial F) (RatFunc F))) c:=by
 classical
 let ι:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have v:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have t:∀ j:ℕ,∃ (n d:Polynomial F),d≠0/\c.coeff j*ι d=ι n:=by
  intro j
  obtain⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial F)) (c.coeff j)
  exact⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using t
 let D:Polynomial F := ∏ j∈Finset.range (c.natDegree+1),den j
 have o:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>hden_ne j
 let q:BiPoly F := ∑ j∈Finset.range (c.natDegree+1),
  Polynomial.monomial j (num j * ∏ l∈(Finset.range (c.natDegree+1)).erase j,den l)
 have b:q.map ι=C (ι D)*c:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases J:j<c.natDegree+1
  ·have e:j∈Finset.range (c.natDegree+1):=Finset.mem_range.mpr J
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have k:D=den j * ∏ l∈(Finset.range (c.natDegree+1)).erase j,den l :=
     (Finset.mul_prod_erase _ _ e).symm
    rw[k,map_mul,map_prod,<- hden_eq j];ring
   ·intro l _ E;simp[Polynomial.coeff_monomial,E]
   ·intro A;exact absurd e A
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:c.natDegree<j),mul_zero]
   dsimp only[q];rw[udi]
   have B:(∑ x∈Finset.range (c.natDegree+1),
     (Polynomial.monomial x (num x * ∏ l∈(Finset.range (c.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero;intro x L
    have:=Finset.mem_range.mp L
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[B,map_zero]
 have y:q≠0:=by
  intro B;rw[B,Polynomial.map_zero] at b
  have z:ι D≠0:=fun h=>o (v (by rwa [map_zero]))
  exact(mul_ne_zero (Polynomial.C_ne_zero.mpr z) G) b.symm
 let p:BiPoly F:=q.primPart
 have s:p.IsPrimitive:=q.isPrimitive_primPart
 have w:p≠0:=q.primPart_ne_zero
 have m:q.content≠0:=(Polynomial.content_eq_zero_iff).not.mpr y
 have a:ι q.content≠0:=fun h=>m (v (by rwa [map_zero]))
 have r:ι D≠0:=fun h=>o (v (by rwa [map_zero]))
 have f:p.map ι=C ((ι q.content)⁻¹*ι D)*c:=by
  have g:=congrArg (Polynomial.map ι) q.eq_C_content_mul_primPart
  rw[Polynomial.map_mul,Polynomial.map_C,b] at g
  have I:=congrArg (C (ι q.content)⁻¹ * ·) g
  simp only[<- mul_assoc,<- map_mul,inv_mul_cancel₀ a,map_one,one_mul] at I
  rw[<- I,map_mul,mul_assoc]
 have K:IsUnit (C ((ι q.content)⁻¹*ι D):Polynomial (RatFunc F)) :=
  Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero a) r))
 obtain⟨u,hu_eq⟩:=K
 refine⟨p,s,w, ?_,⟨u⁻¹, ?_⟩⟩
 ·have H:=congrArg Polynomial.natDegree f
  rw[Polynomial.natDegree_map_eq_of_injective v,
   Polynomial.natDegree_C_mul (mul_ne_zero (inv_ne_zero a) r)] at H
  exact H
 ·rw[f,<- hu_eq,mul_comm (↑u:Polynomial (RatFunc F)) c,mul_assoc,Units.mul_inv,mul_one]
lemma fpV {p f:BiPoly F}
  (b:p.IsPrimitive) (g:Irreducible (p.map (algebraMap (Polynomial F) (RatFunc F))))
  (l:p.derivative≠0) (G:f≠0) (x:f.derivative=0)
  (m:ℕ) (r:BiPoly F) (z:f=p^m*r) (s:¬ p∣r) :
  m % 2=0:=by
 classical
 let ι:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have w:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 by_contra D
 have B:1<=m:=by omega
 have t:((m:ℕ):Polynomial F)=1:=by
  have:m=2*(m/2)+1:=by omega
  rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
   CharTwo.two_eq_zero,zero_mul,zero_add]
 have y:=congrArg Polynomial.derivative z
 rw[x,Polynomial.derivative_mul,Polynomial.derivative_pow] at y
 have d:((m:ℕ):BiPoly F)=1:=by rw[<- map_natCast C,t,map_one]
 simp only[Polynomial.C_eq_natCast,d,one_mul] at y
 have a:p∣p.derivative*r:=by
  have u:p^(m-1)≠0:=pow_ne_zero _ b.ne_zero
  have k:p^m=p^(m-1)*p:=by rw[<- pow_succ,Nat.sub_add_cancel B]
  rw[k] at y
  have o:p^(m-1)*(p.derivative*r+p*r.derivative)=0:=by
   linear_combination -y
  have v:p.derivative*r+p*r.derivative=0:=(mul_eq_zero.mp o).resolve_left u
  refine⟨r.derivative, ?_⟩
  have:=congrArg (·+p*r.derivative) v
  rw[zero_add,add_assoc,CharTwo.add_self_eq_zero,add_zero] at this
  exact this
 have e:p.map ι∣(p.derivative).map ι*r.map ι:=by
  rcases a with ⟨q,I⟩
  exact⟨q.map ι,by rw[<- Polynomial.map_mul,I,Polynomial.map_mul]⟩
 have c:Prime (p.map ι):=UniqueFactorizationMonoid.irreducible_iff_prime.mp g
 rcases c.dvd_or_dvd e with h | j
 ·have n:(p.derivative).map ι≠0:=(Polynomial.map_ne_zero_iff w).mpr l
  have A:=Polynomial.natDegree_le_of_dvd h n
  rw[Polynomial.natDegree_map_eq_of_injective w,Polynomial.natDegree_map_eq_of_injective w] at A
  have H:=Polynomial.natDegree_derivative_lt (p:=p) (fun E =>
   l (by rw[Polynomial.eq_C_of_natDegree_eq_zero E,Polynomial.derivative_C]))
  omega
 ·exact s (b.dvd_of_fraction_map_dvd_fraction_map j)
theorem lZF {Fpoly:ContactPoly F}
  (wE:contactDeriv Fpoly=0) (wA:Fpoly.natDegree<=2)
  (j:Fpoly.coeff 1≠0) (g:Fpoly.coeff 2≠0) :
  let V:=Fpoly.coeff 1
  let f2:=Fpoly.coeff 2
  let ι:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
  ∃ (qX:Polynomial F) (gPrim h1 h2:BiPoly F),
   qX≠0/\gPrim.IsPrimitive/\gPrim≠0/\h1≠0/\h2≠0 /\
   V=C qX*gPrim*h1 /\
   f2=C qX*gPrim*h2 /\
   IsRelPrime (h1.map ι) (h2.map ι) /\
   gPrim.derivative=0 /\
   (C qX*gPrim).derivative=0 /\
   h2.derivative=0 /\
   (C qX*gPrim).natDegree=gPrim.natDegree /\
   gPrim.natDegree % 2=0 /\
   gPrim∣ubi.KN gPrim*h2:=by
 intro V f2 ι
 classical
 change V≠0 at j
 change f2≠0 at g
 have x:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have⟨hf2_d,_,hf1_d,_,_,_⟩:=egb wE wA
 set I:Polynomial (RatFunc F):=V.map ι
 set J:Polynomial (RatFunc F):=f2.map ι
 have wC:I≠0:=(Polynomial.map_ne_zero_iff x).mpr j
 have wb:J≠0:=(Polynomial.map_ne_zero_iff x).mpr g
 let gK:Polynomial (RatFunc F):=EuclideanDomain.gcd I J
 have wp:gK≠0:=fun h0=>wb (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
 obtain⟨gPrim,hgP_prim,hgP_ne,hgP_deg,hgP_assoc⟩:=u4M gK wp
 have Q:gPrim∣V :=
  hgP_prim.dvd_of_fraction_map_dvd_fraction_map (hgP_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left I J))
 have R:gPrim∣f2 :=
  hgP_prim.dvd_of_fraction_map_dvd_fraction_map (hgP_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right I J))
 rcases Q with ⟨n,z⟩
 rcases R with ⟨o,A⟩
 have wD:n≠0:=fun h0=>j (by rw[z,h0,mul_zero])
 have wd:o≠0:=fun h0=>g (by rw[A,h0,mul_zero])
 let qX:Polynomial F:=EuclideanDomain.gcd n.content o.content
 have l:qX≠0:=fun h0 =>
  (Polynomial.content_eq_zero_iff.not.mpr wd) (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
 have T:C qX∣n :=
  (_root_.map_dvd C (EuclideanDomain.gcd_dvd_left _ _)).trans n.C_content_dvd
 have U:C qX∣o :=
  (_root_.map_dvd C (EuclideanDomain.gcd_dvd_right _ _)).trans o.C_content_dvd
 rcases T with ⟨h1,wR⟩
 rcases U with ⟨h2,wS⟩
 have f:V=C qX*gPrim*h1:=by rw[z,wR];ring
 have c:f2=C qX*gPrim*h2:=by rw[A,wS];ring
 have wr:h1≠0:=fun h0=>j (by rw[f,h0,mul_zero])
 have ws:h2≠0:=fun h0=>g (by rw[c,h0,mul_zero])
 have wI:IsRelPrime (h1.map ι) (h2.map ι):=by
  intro d hd1 wL
  have wi:ι qX≠0:=fun h=>l (x (by rwa [map_zero]))
  have wY:IsUnit (C (ι qX):Polynomial (RatFunc F)):=Polynomial.isUnit_C.mpr (IsUnit.mk0 _ wi)
  have ww:I=C (ι qX)*gPrim.map ι*h1.map ι:=by
   dsimp[I];rw[f,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C]
  have wx:J=C (ι qX)*gPrim.map ι*h2.map ι:=by
   dsimp[J];rw[c,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C]
  have wj:gPrim.map ι*d∣gK:=by
   apply EuclideanDomain.dvd_gcd
   ·rw[ww];rcases hd1 with ⟨a,ha⟩;exact⟨C (ι qX)*a,by rw[ha];ring⟩
   ·rw[wx];rcases wL with ⟨b,hb⟩;exact⟨C (ι qX)*b,by rw[hb];ring⟩
  have W:gPrim.map ι*d∣gPrim.map ι:=wj.trans hgP_assoc.symm.dvd
  rcases W with ⟨w,hw⟩
  have wG:gPrim.map ι≠0:=(Polynomial.map_ne_zero_iff x).mpr hgP_ne
  have wO:d*w=1:=mul_left_cancel₀ wG (by
   calc
    gPrim.map ι*(d*w)=gPrim.map ι*d*w:=by ring
    _=gPrim.map ι:=hw.symm
    _=gPrim.map ι*1:=(mul_one _).symm)
  exact isUnit_iff_exists_inv.mpr ⟨w,wO⟩
 have L:gPrim.derivative=0:=by
  by_contra wQ
  have wq:(gPrim.map ι).derivative≠0:=by
   rw[Polynomial.derivative_map];exact(Polynomial.map_ne_zero_iff x).mpr wQ
  obtain⟨pK,rK,k,hpK_irr,hpK_d,hgK_fac,hpK_ndvd_r⟩ :=
   hJP (gPrim.map ι).natDegree (gPrim.map ι) le_rfl wq
  obtain⟨p,hp_prim,hp_ne,hp_deg,hp_assoc⟩:=u4M pK hpK_irr.ne_zero
  have D:Irreducible (p.map ι):=hp_assoc.irreducible_iff.mpr hpK_irr
  have wg:p.derivative≠0:=by
   intro h0;apply hpK_d
   obtain⟨u,hu⟩:=hp_assoc
   have wJ:(u:Polynomial (RatFunc F)).derivative=0:=by
    have wN:=Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw[Polynomial.eq_C_of_natDegree_eq_zero wN,Polynomial.derivative_C]
   rw[<- hu,Polynomial.derivative_mul,Polynomial.derivative_map,h0,Polynomial.map_zero,wJ]
   simp
  have y:∀ (q:BiPoly F),q≠0 -> ∃ m r,q=p^m*r/\¬ p∣r:=by
   intro q wV
   have wu:0<p.natDegree:=by rw[hp_deg];exact ft2 hpK_irr
   have v:∃ m:ℕ,¬ p^(m+1)∣q:=by
    refine⟨q.natDegree,fun hd => ?_⟩
    have S:=Polynomial.natDegree_le_of_dvd hd wV
    rw[Polynomial.natDegree_pow] at S;nlinarith only[S,wu]
   let m:=Nat.find v
   have wH:¬ p^(m+1)∣q:=Nat.find_spec v
   have wB:p^m∣q:=by
    by_cases wT:m=0
    ·rw[wT,pow_zero];exact one_dvd _
    ·have wt:=Nat.find_min v (show m-1 < m by omega)
     push Not at wt;rwa [show m-1+1=m by omega] at wt
   rcases wB with ⟨r,hr⟩
   refine⟨m,r,hr,fun ⟨s,P⟩ => wH ⟨s, ?_⟩⟩
   rw[hr,P,pow_succ];ring
  obtain⟨e2,q2,hf2_p,hp_ndvd_q2⟩:=y f2 g
  have wK:e2 % 2=0:=fpV hp_prim D wg g hf2_d e2 q2 hf2_p hp_ndvd_q2
  obtain⟨e1,q1,hf1_p,hp_ndvd_q1⟩:=y V j
  have t:p^(2*k+1)∣gPrim:=by
   refine(efV hp_prim (2*k+1)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rw[Polynomial.map_pow,hgK_fac]
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_assoc.dvd _) _
  have E:¬ p^(2*k+2)∣gPrim:=by
   intro hd
   have wM:pK^(2*k+2)∣pK^(2*k+1)*rK:=by
    rw[<- hgK_fac]
    exact(pow_dvd_pow_of_dvd hp_assoc.symm.dvd _).trans (by
     rcases hd with ⟨s,P⟩;exact⟨s.map ι,by rw[P,Polynomial.map_mul,Polynomial.map_pow]⟩)
   have M:pK∣rK:=by
    rcases wM with ⟨s,P⟩
    have h1:pK^(2*k+1)*rK=pK^(2*k+1)*(pK*s):=by
     rw[P,pow_succ];ring
    exact⟨s,mul_left_cancel₀ (pow_ne_zero _ hpK_irr.ne_zero) h1⟩
   exact hpK_ndvd_r M
  have wf:2*k+1<=e1/\2*k+1<=e2:=by
   have O:∀ (q r:BiPoly F) (e:ℕ),q=p^e*r -> ¬ p∣r->p^(2*k+1)∣q->2*k+1<=e:=by
    intro q r e wW wU hd
    by_contra wt
    have S:e+1<=2*k+1:=by omega
    have hd1:p^(e+1)∣p^e*r:=(pow_dvd_pow p S).trans (wW ▸ hd)
    rcases hd1 with ⟨s,P⟩
    have h1:p^e*r=p^e*(p*s):=by rw[P,pow_succ];ring
    exact wU ⟨s,mul_left_cancel₀ (pow_ne_zero _ hp_ne) h1⟩
   exact⟨O V q1 e1 hf1_p hp_ndvd_q1 (t.trans (by rw[f];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)),
       O f2 q2 e2 hf2_p hp_ndvd_q2 (t.trans (by rw[c];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))⟩
  have wn:e1=2*k+1:=by
   by_contra wG
   have h1:2*k+2<=e1:=by omega
   have h2:2*k+2<=e2:=by omega
   apply E
   refine(efV hp_prim (2*k+2)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rw[Polynomial.map_pow]
   refine(EuclideanDomain.dvd_gcd ?_ ?_).trans hgP_assoc.symm.dvd
   ·exact(pow_dvd_pow _ h1).trans (by
     dsimp[I];rw[hf1_p,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
   ·exact(pow_dvd_pow _ h2).trans (by
     dsimp[J];rw[hf2_p,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
  have wo:2*k+1<=e2:=wf.2
  have G:p^e2∣ubi.KN f2:=by
   rw[hf2_p,ubi.ar0,show e2=2*(e2/2) by omega,lup,zero_mul,zero_add]
   exact dvd_mul_right _ _
  have N:p^(2*k+1)∣V.derivative :=
   (pow_dvd_pow p wo).trans (hf1_d.symm ▸ G)
  have wa:V.derivative=p^(2*k)*p.derivative*q1+p^(2*k+1)*q1.derivative:=by
   rw[hf1_p,wn,Polynomial.derivative_mul,Polynomial.derivative_pow]
   have wz:((2*k+1:ℕ):Polynomial F)=1:=by
    rw[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,CharTwo.two_eq_zero,zero_mul,zero_add]
   have we:((2*k+1:ℕ):BiPoly F)=1:=by rw[<- map_natCast C,wz,map_one]
   simp only[Polynomial.C_eq_natCast,we,one_mul,show 2*k+1-1=2*k by omega]
  have H:p^(2*k+1)∣p^(2*k)*p.derivative*q1:=by
   rcases N with ⟨s,P⟩
   refine⟨s+q1.derivative, ?_⟩
   have h:=congrArg (·+p^(2*k+1)*q1.derivative) (P.symm.trans wa)
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
   linear_combination -h
  have B:p∣p.derivative*q1:=by
   rcases H with ⟨s,P⟩
   have h1:p^(2*k)*(p.derivative*q1)=p^(2*k)*(p*s):=by
    rw[pow_succ] at P;linear_combination P
   exact⟨s,mul_left_cancel₀ (pow_ne_zero _ hp_ne) h1⟩
  have wh:p.map ι∣(p.derivative).map ι*q1.map ι:=by
   rcases B with ⟨s,P⟩;exact⟨s.map ι,by rw[<- Polynomial.map_mul,P,Polynomial.map_mul]⟩
  rcases(UniqueFactorizationMonoid.irreducible_iff_prime.mp D).dvd_or_dvd wh with wl | wm
  ·have S:=Polynomial.natDegree_le_of_dvd wl ((Polynomial.map_ne_zero_iff x).mpr wg)
   rw[Polynomial.natDegree_map_eq_of_injective x,Polynomial.natDegree_map_eq_of_injective x] at S
   have wt:=Polynomial.natDegree_derivative_lt (p:=p) (fun h0 =>
    wg (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C]))
   omega
  ·exact hp_ndvd_q1 (hp_prim.dvd_of_fraction_map_dvd_fraction_map wm)
 have wc:(C qX*gPrim).derivative=0:=by
  rw[Polynomial.derivative_mul,Polynomial.derivative_C,L,zero_mul,mul_zero,add_zero]
 have wy:h2.derivative=0:=by
  have hd:=congrArg Polynomial.derivative c
  rw[hf2_d,Polynomial.derivative_mul,wc,zero_mul,zero_add] at hd
  exact(mul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero (Polynomial.C_ne_zero.mpr l) hgP_ne)
 have i:gPrim∣ubi.KN gPrim*h2:=by
  have wP:(C qX*gPrim)*h1.derivative =
    (C qX.derivative*gPrim+C qX*ubi.KN gPrim)*h2 +
     (C qX*gPrim)*ubi.KN h2:=by
   have hL:V.derivative=(C qX*gPrim)*h1.derivative:=by
    rw[f,Polynomial.derivative_mul,wc,zero_mul,zero_add]
   have hR:ubi.KN f2 =
     (C qX.derivative*gPrim+C qX*ubi.KN gPrim)*h2 +
      (C qX*gPrim)*ubi.KN h2:=by
    rw[c,ubi.ar0,ubi.ar0,i6c]
   rw[<- hL,<- hR,hf1_d]
  have wk:gPrim∣C qX*(ubi.KN gPrim*h2):=by
   refine⟨C qX*h1.derivative+C qX*ubi.KN h2+C qX.derivative*h2, ?_⟩
   have h0:C qX*(ubi.KN gPrim*h2) +
     gPrim*(C qX*h1.derivative+C qX*ubi.KN h2+C qX.derivative*h2)=0:=by
    have wv:=congrArg (·+(C qX*gPrim)*h1.derivative) wP
    rw[CharTwo.add_self_eq_zero] at wv
    have wX:∀ a:BiPoly F,a+a=0:=CharTwo.add_self_eq_zero
    linear_combination -wv
   have v:=congrArg (·+gPrim*(C qX*h1.derivative+C qX*ubi.KN h2+C qX.derivative*h2)) h0
   rw[zero_add,add_assoc,CharTwo.add_self_eq_zero,add_zero] at v
   exact v
  refine hgP_prim.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
  rcases wk with ⟨w,hw⟩
  have wi:ι qX≠0:=fun h=>l (x (h.trans (map_zero ι).symm))
  refine⟨C (ι qX)⁻¹*w.map ι, ?_⟩
  have hm:=congrArg (Polynomial.map ι) hw
  rw[Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C] at hm
  have wF:=congrArg (C (ι qX)⁻¹ * ·) hm
  simp only[<- mul_assoc,<- map_mul,inv_mul_cancel₀ wi,map_one,one_mul] at wF
  change (ubi.KN gPrim*h2).map ι=gPrim.map ι*(C (ι qX)⁻¹*w.map ι)
  rw[Polynomial.map_mul,wF,Polynomial.map_mul];ring
 exact⟨qX,gPrim,h1,h2,l,hgP_prim,hgP_ne,wr,ws,
  f,c,wI,L,wc,wy,Polynomial.natDegree_C_mul l,
  co9 L,i⟩
end
section
lemma hIf {a:BiPoly F} (r:a≠0)
  (n:a∣ubi.KN a):ubi.KN a=0:=by
 classical
 rcases n with ⟨c,o⟩
 by_cases k:c=0
 ·rw[o,k,mul_zero]
 ·exfalso
  have g:c.natDegree=0:=by
   have t:=egU a
   rw[o,Polynomial.natDegree_mul r k] at t;omega
  have m:c=C (c.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero g
  have e:c.coeff 0≠0:=fun h=>k (by rw[m,h,map_zero])
  have l:a.support.Nonempty:=Polynomial.support_nonempty.mpr r
  obtain⟨j0,hj0_mem,hj0_max⟩:=Finset.exists_max_image a.support (fun j=>(a.coeff j).natDegree) l
  have f:a.coeff j0≠0:=Polynomial.mem_support_iff.mp hj0_mem
  have b:=congrArg (fun p:BiPoly F=>p.coeff j0) o
  rw[ubi.coeff_dXBi,m,Polynomial.coeff_mul_C] at b
  have d:(a.coeff j0).derivative≠0:=by
   rw[b];exact mul_ne_zero f e
  have q:=Polynomial.natDegree_derivative_lt (p:=a.coeff j0) (fun s =>
   d (by rw[Polynomial.eq_C_of_natDegree_eq_zero s,Polynomial.derivative_C]))
  rw[b,Polynomial.natDegree_mul f e] at q
  omega
theorem hzi {a h1 h2:BiPoly F}
  (t:a.IsPrimitive) (b:a≠0) (wy:h1≠0) (e:h2≠0)
  (D:a.derivative=0) (wg:h2.derivative=0)
  (wt:IsRelPrime (h1.map (algebraMap (Polynomial F) (RatFunc F)))
            (h2.map (algebraMap (Polynomial F) (RatFunc F))))
  (y:a∣ubi.KN a*h2) :
  (h2.natDegree=0 -> ∀ j i,(a.coeff j).coeff i≠0->i % 2=0/\j % 2=0) /\
  (a.natDegree=6->h2.natDegree=2 ->
   (∀ j i,(a.coeff j).coeff i≠0->i % 2=0/\j % 2=0) \/
   ∃ (uX:Polynomial F) (q O:BiPoly F),
    uX≠0/\q.IsPrimitive/\q≠0/\O≠0 /\
    q.natDegree=2/\O.natDegree=4 /\
    q.derivative=0/\O.derivative=0 /\
    h2=C uX*q/\a=q*O /\
    IsRelPrime (h1.map (algebraMap (Polynomial F) (RatFunc F)))
          (q.map (algebraMap (Polynomial F) (RatFunc F)))):=by
 classical
 let ι:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have wk:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have l:ubi.KN a=0 ->
   ∀ j i,(a.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  intro wn j i wh
  constructor
  ·by_contra wG
   exact wh ((hIe a).mp wn j i (by omega))
  ·by_contra wG
   have wE:=(u1w a).mp D j (by omega)
   rw[wE,Polynomial.coeff_zero] at wh;exact wh rfl
 constructor
 ·intro wf
  have V:h2=C (h2.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero wf
  have P:h2.coeff 0≠0:=fun h=>e (by rw[V,h,map_zero])
  have B:a∣ubi.KN a:=by
   refine t.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rcases y with ⟨w,hw⟩
   have wm:ι (h2.coeff 0)≠0:=fun h=>P (wk (h.trans (map_zero ι).symm))
   refine⟨C (ι (h2.coeff 0))⁻¹*w.map ι, ?_⟩
   have hm:=congrArg (Polynomial.map ι) hw
   rw[Polynomial.map_mul,Polynomial.map_mul,V,Polynomial.map_C] at hm
   have wr:=congrArg (· * C (ι (h2.coeff 0))⁻¹) hm
   simp only[mul_assoc,<- map_mul,mul_inv_cancel₀ wm,map_one,mul_one] at wr
   change (ubi.KN a).map ι=a.map ι*(C (ι (h2.coeff 0))⁻¹*w.map ι)
   rw[wr];ring
  exact l (hIf b B)
 ·intro wo L
  let qK:Polynomial (RatFunc F):=EuclideanDomain.gcd (a.map ι) (h2.map ι)
  have G:qK≠0:=fun h0=>((Polynomial.map_ne_zero_iff wk).mpr b) (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain⟨q,hq_prim,hq_ne,hq_deg,hq_assoc⟩:=u4M qK G
  have o:q∣a :=
   hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))
  have c:q∣h2 :=
   hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
  have M:q.derivative=0:=by
   by_contra wK
   have wj:(q.map ι).derivative≠0:=by
    rw[Polynomial.derivative_map];exact(Polynomial.map_ne_zero_iff wk).mpr wK
   obtain⟨pK,rK,k,hpK_irr,hpK_d,hqK_fac,hpK_ndvd_r⟩ :=
    hJP (q.map ι).natDegree (q.map ι) le_rfl wj
   obtain⟨p,hp_prim,hp_ne,hp_deg,hp_assoc⟩:=u4M pK hpK_irr.ne_zero
   have A:Irreducible (p.map ι):=hp_assoc.irreducible_iff.mpr hpK_irr
   have W:p.derivative≠0:=by
    intro h0;apply hpK_d
    obtain⟨u,hu⟩:=hp_assoc
    have wv:(u:Polynomial (RatFunc F)).derivative=0:=by
     rw[Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit),Polynomial.derivative_C]
    rw[<- hu,Polynomial.derivative_mul,Polynomial.derivative_map,h0,Polynomial.map_zero,wv];simp
   have z:∀ (f:BiPoly F),f≠0 -> ∃ m r,f=p^m*r/\¬ p∣r:=by
    intro f wD
    have R:0<p.natDegree:=by rw[hp_deg];exact ft2 hpK_irr
    have I:∃ m:ℕ,¬ p^(m+1)∣f:=⟨f.natDegree,fun hd=>by
     have wq:=Polynomial.natDegree_le_of_dvd hd wD;rw[Polynomial.natDegree_pow] at wq;nlinarith only[wq,R]⟩
    let m:=Nat.find I
    have ws:¬ p^(m+1)∣f:=Nat.find_spec I
    have wp:p^m∣f:=by
     by_cases wF:m=0
     ·rw[wF,pow_zero];exact one_dvd _
     ·have Q:=Nat.find_min I (show m-1 < m by omega)
      push Not at Q;rwa [show m-1+1=m by omega] at Q
    rcases wp with ⟨r,hr⟩
    exact⟨m,r,hr,fun ⟨s,hs⟩ => ws ⟨s,by rw[hr,hs,pow_succ];ring⟩⟩
   obtain⟨e1,r1,hgP_p,hp_ndvd1⟩:=z a b
   obtain⟨e2,r2,hh2_p,hp_ndvd2⟩:=z h2 e
   have ww:=fpV hp_prim A W b D e1 r1 hgP_p hp_ndvd1
   have wx:=fpV hp_prim A W e wg e2 r2 hh2_p hp_ndvd2
   have v:p^(2*k+1)∣q :=
    (efV hp_prim (2*k+1)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) (by
     rw[Polynomial.map_pow,hqK_fac];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_assoc.dvd _) _)
   have wL:2*k+1<=e1:=by
    by_contra Q
    have wa:p^(e1+1)∣p^e1*r1:=(pow_dvd_pow p (by omega)).trans (hgP_p ▸ v.trans o)
    rcases wa with ⟨s,hs⟩
    exact hp_ndvd1 ⟨s,mul_left_cancel₀ (pow_ne_zero _ hp_ne) (by rw[hs,pow_succ];ring)⟩
   have wM:2*k+1<=e2:=by
    by_contra Q
    have wA:p^(e2+1)∣p^e2*r2:=(pow_dvd_pow p (by omega)).trans (hh2_p ▸ v.trans c)
    rcases wA with ⟨s,hs⟩
    exact hp_ndvd2 ⟨s,mul_left_cancel₀ (pow_ne_zero _ hp_ne) (by rw[hs,pow_succ];ring)⟩
   have wd:2*k+2<=e1:=by omega
   have we:2*k+2<=e2:=by omega
   have wB:pK^(2*k+2)∣pK^(2*k+1)*rK:=by
    rw[<- hqK_fac]
    refine(pow_dvd_pow_of_dvd hp_assoc.symm.dvd _).trans ((EuclideanDomain.dvd_gcd ?_ ?_).trans hq_assoc.symm.dvd)
    ·exact(pow_dvd_pow _ wd).trans (by rw[hgP_p,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
    ·exact(pow_dvd_pow _ we).trans (by rw[hh2_p,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
   rcases wB with ⟨s,hs⟩
   exact hpK_ndvd_r ⟨s,mul_left_cancel₀ (pow_ne_zero _ hpK_irr.ne_zero) (by rw[hs,pow_succ];ring)⟩
  have wJ:q.natDegree % 2=0:=co9 M
  have wz:q.natDegree<=2:=(Polynomial.natDegree_le_of_dvd c e).trans (le_of_eq L)
  rcases(show q.natDegree=0\/q.natDegree=2 by omega) with wH | wi
  ·
   left
   have wI:IsUnit qK:=Polynomial.isUnit_iff_degree_eq_zero.mpr (by
    rw[Polynomial.degree_eq_natDegree G,<- hq_deg,wH];rfl)
   have wl:IsCoprime (a.map ι) (h2.map ι):=by
    obtain⟨u,hu⟩:=wI
    refine⟨EuclideanDomain.gcdA (a.map ι) (h2.map ι) * ↑u⁻¹,
        EuclideanDomain.gcdB (a.map ι) (h2.map ι) * ↑u⁻¹, ?_⟩
    have H:=EuclideanDomain.gcd_eq_gcd_ab (a.map ι) (h2.map ι)
    change qK=_ at H;rw[<- hu] at H
    calc
     EuclideanDomain.gcdA (a.map ι) (h2.map ι) * ↑u⁻¹*a.map ι +
       EuclideanDomain.gcdB (a.map ι) (h2.map ι) * ↑u⁻¹*h2.map ι
      = (a.map ι*EuclideanDomain.gcdA (a.map ι) (h2.map ι) +
        h2.map ι*EuclideanDomain.gcdB (a.map ι) (h2.map ι)) * ↑u⁻¹:=by ring
     _=↑u * ↑u⁻¹:=by rw[<- H]
     _=1:=Units.mul_inv u
   have wb:a.map ι∣(ubi.KN a).map ι:=by
    refine wl.dvd_of_dvd_mul_right ?_
    rcases y with ⟨w,hw⟩
    exact⟨w.map ι,by rw[<- Polynomial.map_mul,hw,Polynomial.map_mul]⟩
   exact l (hIf b (t.dvd_of_fraction_map_dvd_fraction_map wb))
  ·
   right
   rcases o with ⟨O,n⟩
   rcases c with ⟨g,x⟩
   have E:O≠0:=fun h0=>b (by rw[n,h0,mul_zero])
   have N:g≠0:=fun h0=>e (by rw[x,h0,mul_zero])
   have J:O.natDegree=4:=by
    have h:=congrArg Polynomial.natDegree n
    rw[wo,Polynomial.natDegree_mul hq_ne E,wi] at h;omega
   have U:g.natDegree=0:=by
    have h:=congrArg Polynomial.natDegree x
    rw[L,Polynomial.natDegree_mul hq_ne N,wi] at h;omega
   have wu:g=C (g.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero U
   have T:g.coeff 0≠0:=fun h=>N (by rw[wu,h,map_zero])
   have wc:O.derivative=0:=by
    have hd:=congrArg Polynomial.derivative n
    rw[D,Polynomial.derivative_mul,M,zero_mul,zero_add] at hd
    exact(mul_eq_zero.mp hd.symm).resolve_left hq_ne
   have S:IsRelPrime (h1.map ι) (q.map ι):=by
    intro d wa wC
    exact wt wa (wC.trans (by rw[x,Polynomial.map_mul];exact dvd_mul_right _ _))
   exact⟨g.coeff 0,q,O,T,hq_prim,hq_ne,E,wi,J,M,wc,
    by conv_lhs=>rw[x,wu,mul_comm],n,S⟩
end
end KerD2UFD
end
end u3V
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 1600000
namespace ProximityPrize.SubmissionBinaryLower
namespace u1P
set_option maxRecDepth 6000
open ubl
open ubx (A)
open Polynomial ubi ubw usf
open ubx Og ucq
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
theorem u9F (wY s:ℕ) (g:2<=wY):udw wY 0 s=1:=by
 unfold udw
 rw[Finset.sum_eq_single 0]
 ·rw[Finset.sum_eq_single 0]
  ·simp
  ·intro r f a
   have b:r=1:=by have:=Finset.mem_range.mp f;omega
   subst b;simp only[zero_mul,one_mul,zero_add]
   split_ifs with d e
   ·omega
   ·rfl
   ·rfl
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro k j a
  apply Finset.sum_eq_zero;intro r _
  have c:0<k*(wY-1)+r*wY:=by
   have:0<k*(wY-1):=Nat.mul_pos (Nat.pos_of_ne_zero a) (by omega)
   omega
  dsimp only
  split_ifs with d e
  ·omega
  ·rfl
  ·rfl
 ·intro h;exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h
theorem l7E (wY:ℕ) (a:ℚ) (s:ℕ) (l:0<wY) :
  (1:ℚ)<=uqX wY a s:=by
 have o:(0:ℚ)<(wY:ℚ):=by exact_mod_cast l
 have b:∀ k r:ℕ,(0:ℚ) <=
   if k+r<=s then
    let u:=a-((k*(wY-1)+r*wY:ℕ):ℚ)
    let e:=max 0 (u+(wY:ℚ))
    let h:=max 0 u
    e*e/(8*(wY:ℚ))+h/(2*(wY:ℚ))+1
   else 0:=by
  intro k r
  split_ifs
  ·have n:(0:ℚ)<=max 0 (a-((k*(wY-1)+r*wY:ℕ):ℚ)+(wY:ℚ)):=le_max_left _ _
   have m:(0:ℚ)<=max 0 (a-((k*(wY-1)+r*wY:ℕ):ℚ)):=le_max_left _ _
   positivity
  ·exact le_rfl
 unfold uqX
 have d:(0:ℕ)∈Finset.range (s+1):=Finset.mem_range.mpr (Nat.succ_pos s)
 have c:(0:ℕ)∈Finset.range 2:=Finset.mem_range.mpr (by omega)
 have f:(1:ℚ) <= ∑ r∈Finset.range 2,
   if 0+r<=s then
    let u:=a-((0*(wY-1)+r*wY:ℕ):ℚ)
    let e:=max 0 (u+(wY:ℚ))
    let h:=max 0 u
    e*e/(8*(wY:ℚ))+h/(2*(wY:ℚ))+1
   else 0:=by
  calc
   (1:ℚ)
    <= (if 0+0<=s then
      let u:=a-((0*(wY-1)+0*wY:ℕ):ℚ)
      let e:=max 0 (u+(wY:ℚ))
      let h:=max 0 u
      e*e/(8*(wY:ℚ))+h/(2*(wY:ℚ))+1
     else 0):=by
     simp only[Nat.add_zero,Nat.zero_le, ↓reduceIte]
     have n:(0:ℚ)<=max 0 (a-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ)):=le_max_left _ _
     have m:(0:ℚ)<=max 0 (a-((0*(wY-1)+0*wY:ℕ):ℚ)):=le_max_left _ _
     have j:(0:ℚ)<=max 0 (a-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ)) *
       max 0 (a-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ))/(8*(wY:ℚ)):=by positivity
     have g:(0:ℚ)<=max 0 (a-((0*(wY-1)+0*wY:ℕ):ℚ))/(2*(wY:ℚ)):=by positivity
     linarith only[j,g]
   _<=_:=Finset.single_le_sum (fun r _=>b 0 r) c
 exact f.trans (Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun r _=>b k r) d)
theorem bNf (wY s:ℕ) (c:0<wY) {d e:ℕ} (h:d<=e) :
  udw wY d s<=udw wY e s:=by
 rw[<- u6Q wY d s c,<- u6Q wY e s c]
 apply Finset.card_le_card
 intro ⟨k,r,b,a⟩ g
 have f:=(uew wY d s c k r b a).mp g
 exact(uew wY e s c k r b a).mpr ⟨f.1,f.2.1,f.2.2.trans h⟩
theorem fwU (wY W s:ℕ) (d:0<wY) :
  yWeightSum wY W s<=(udw wY W s-1)*(W/wY):=by
 unfold yWeightSum
 have c:(0,0,0,0)∈ulV wY W s :=
  (uew wY W s d 0 0 0 0).mpr ⟨by omega,by omega,by simp⟩
 rw[<- Finset.add_sum_erase _ _ c]
 simp only[Nat.mul_zero,Nat.add_zero,zero_add]
 calc
  ∑ e∈(ulV wY W s).erase (0,0,0,0),(2*e.2.2.1+e.2.1)
   <= ∑ _e∈(ulV wY W s).erase (0,0,0,0),(W/wY):=by
    apply Finset.sum_le_sum;intro ⟨k,r,b,a⟩ g
    have h:=(uew wY W s d k r b a).mp (Finset.mem_of_mem_erase g)
    have f:(2*b+r)*wY<=W:=by nlinarith [h.2.2]
    exact(Nat.le_div_iff_mul_le d).mpr f
  _=((ulV wY W s).erase (0,0,0,0)).card*(W/wY):=by
    rw[Finset.sum_const,smul_eq_mul]
  _=(udw wY W s-1)*(W/wY):=by
    rw[Finset.card_erase_of_mem c,u6Q wY W s d]
private lemma fz2 {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ}
  (x0:F) (y0:Polynomial F) (z:F) (P:Polynomial F) (c:KerDIdx wY W s->Polynomial F) :
  aEV x0 (y0.eval z) P (akV (∑ e:KerDIdx wY W s,locC (c e)*udF (C x0) y0 e.1) z) =
  evalContact (ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z) P:=by
 rw[show akV (∑ e:KerDIdx wY W s,locC (c e)*udF (C x0) y0 e.1) z =
    ∑ e:KerDIdx wY W s,akV (locC (c e)*udF (C x0) y0 e.1) z
    from by unfold akV;rw[Polynomial.map_sum],
   show ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z =
    ∑ e:KerDIdx wY W s,ubu (cC (c e)*ucS e.1) z
    from by unfold ubu;rw[Polynomial.map_sum],
   map_sum,u4J]
 apply Finset.sum_congr rfl;intro e _
 rw[usr,uwo,uya,map_mul,uwm,u4K,
  show ubu (cC (c e)*ucS e.1) z=ubu (cC (c e)) z*ubu (ucS e.1) z
   from by unfold ubu;rw[Polynomial.map_mul],
  utc,utd,upN,u4I]
private lemma id4 {A:Type*} [CommRing A] [CharP A 2] {wY W s:ℕ} (f:1<=wY) (c:KerDIdx wY W s->A):
  contactDeriv (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)=0 /\
  (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).natDegree<=s /\
  wdeg wY (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=W:=
 (upr f _).mpr ⟨c,rfl,fun n d=>by
  funext ⟨⟨k,r,b,a⟩,he⟩
  have o:=((uew wY W s (by omega) k r b a).mp he).1
  rcases(show r=0\/r=1 by omega) with rfl|rfl
  ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b)).coeff (2*a)) d.symm
   rw[uha (by omega),uha (by omega)] at h;simpa [he] using h
  ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) d.symm
   rw[uha (by omega),uha (by omega)] at h
   have g:(2*b+1)%2=1:=by omega
   have j:(2*a)%2=0:=by omega
   have l:(2*b+1)/2=b:=by omega
   have m:(2*a)/2=a:=by omega
   simpa [g,j,l,m,he] using h⟩
private lemma iaS {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ} (b:1<=wY)
  (c:KerDIdx wY W s->Polynomial F) (z:F) :
  wdeg wY (ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z)<=W:=by
 have a:ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z =
   ∑ e:KerDIdx wY W s,cC ((c e).eval z)*ucS e.1:=by
  unfold ubu;simp only[Polynomial.map_sum,Polynomial.map_mul]
  apply Finset.sum_congr rfl;intro e _
  change ubu (cC (c e)) z*ubu (ucS e.1) z=_
  rw[utc,utd]
 rw[a];exact(id4 b _).2.2
private lemma iti {F:Type*} [Field F] [CharP F 2] {wY W s m:ℕ}
  (k:0<wY) (x0:F) (y0:Polynomial F) (d:KerDIdx wY W s->Polynomial F) :
  twOrdGE ((∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
   ∑ f:IL m s,locC (∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 f) *
    SI f.1) m:=by
 have h:(∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
   ∑ f:IL m s,locC (∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 f) *
    SI f.1 =
   ∑ e:KerDIdx wY W s,locC (d e) *
    (udF (C x0) y0 e.1 -
     ∑ f:IL m s,locC (ugP m s (C x0) y0 e.1 f)*SI f.1):=by
  simp only[locC,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have j:∀ a b c:LocalPoly (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c =>
   eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
  rw[j];congr 1
  refine(Finset.sum_congr rfl fun f _ => ?_).trans (Finset.mul_sum _ _ _).symm
  simp only[map_mul,mul_assoc]
 rw[h];apply upx;intro e _
 have g:=(uew wY W s k e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 simpa only[zero_add] using ulc (unY (locC (d e)))
  (u1I m s (C x0) y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 g.1 g.2.1)
private lemma itj {F:Type*} [Field F] [CharP F 2] {wY W_F d m s mk:ℕ}
  (o:0<wY) (q:d<=s) (x0:F) (y0:Polynomial F)
  (e:KerDIdx wY W_F d->Polynomial F)
  (f:IL mk (s-d)->Polynomial F) :
  twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1) *
   (∑ b:IL mk (s-d),locC (f b)*SI b.1) -
   ∑ g:IL m s,locC (∑ b:IL mk (s-d),
    f b*uhA (C x0) y0 e b.1 g)*SI g.1) m:=by
 have h:(∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1) *
   (∑ b:IL mk (s-d),locC (f b)*SI b.1) -
   ∑ g:IL m s,locC (∑ b:IL mk (s-d),
    f b*uhA (C x0) y0 e b.1 g)*SI g.1 =
   ∑ b:IL mk (s-d),locC (f b) *
    ((∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1)*SI b.1 -
     ∑ g:IL m s,locC (uhA (C x0) y0 e b.1 g)*SI g.1):=by
  have k:(∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1) *
    (∑ b:IL mk (s-d),locC (f b)*SI b.1) =
    ∑ b:IL mk (s-d),
     (∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1) *
     (locC (f b)*SI b.1):=Finset.mul_sum _ _ _
  have l:(∑ g:IL m s,locC (∑ b:IL mk (s-d),
     f b*uhA (C x0) y0 e b.1 g)*SI g.1) =
    ∑ b:IL mk (s-d), ∑ g:IL m s,
     locC (f b*uhA (C x0) y0 e b.1 g)*SI g.1:=by
   trans∑g:IL m s, ∑ b:IL mk (s-d),
     locC (f b*uhA (C x0) y0 e b.1 g)*SI g.1
   ·apply Finset.sum_congr rfl;intro g _;simp only[locC,map_sum,Finset.sum_mul]
   ·exact Finset.sum_comm
  rw[k,l,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro b _
  have n:∀ a j c:LocalPoly (Polynomial F),a*(j-c)=a*j-a*c:=fun a j c =>
   eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
  rw[n]
  refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (f b)),mul_assoc]) ?_
  refine(Finset.sum_congr rfl fun g _ => ?_).trans (Finset.mul_sum _ _ _).symm
  simp only[locC,map_mul,mul_assoc]
 rw[h];apply upx;intro b _
 have p:=((ujg mk (s-d) _ _ _ _).mp b.2).1
 simpa only[zero_add] using ulc (unY (locC (f b)))
  (cMv o q (C x0) y0 e b.1 p)
theorem fqV {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι->Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (w0:2<=wY) (hd:d<=s) (hW:W<W_F) (xc:D_ZF<=D_Z')
  (wc:dy*(W/wY)<=D_Z')
  (hy:∀ i,(y i).natDegree<=dy)
  (c:KerDIdx wY W_F d->Polynomial F)
  (wn:wYZ dy (∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1)<=D_ZF)
  (wI:(∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1)≠0)
  (wk:wdeg wY (∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1)=W_F)
  (k:ι->ℕ)
  (H:∀ i,
   let Fi := ∑ e:KerDIdx wY W_F d,locC (c e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->twOrdGE Fi (k i)/\∃ p q,p+q=k i/\acO Fi p q≠0))
  (wa :
   Fintype.card ι*rankKerD m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,rankKerD (m-k i) (s-d))*(D_Z'-D_ZF+1)) :
  ∃ G:ContactPoly (Polynomial F),
   G≠0/\contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W /\
   wYZ dy G<=D_Z' /\
   (∀ D j' i',(((G.coeff D).coeff j').coeff i').natDegree<=D_Z') /\
   (¬ ∃ Q':ContactPoly (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q') /\
   (∀ (A:ℕ),W<2*A*m -> ∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY ->
    ∀ (Az:Finset ι),A<=Az.card ->
    (∀ i∈Az,P.eval (x i)=(y i).eval z) ->
    evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1) z) P=0 ->
    evalContact (ubu G z) P=0) /\
   (∃ (g_coord:KerDIdx wY W s->Polynomial F)
     (v_coord:∀ i:ι,IL (m-k i) (s-d)->Polynomial F),
    G = ∑ e:KerDIdx wY W s,cC (g_coord e)*ucS e.1 /\
    ∀ i:ι,twOrdGE
     ((∑ e:KerDIdx wY W s,locC (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (c e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (v_coord i b)*SI b.1)) m):=by
 classical
 have J:1<=wY:=by omega
 have l:0<wY:=by omega
 let w:ContactPoly (Polynomial F) := ∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1
 let w5:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let n:ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom w5))
 let wi (e:KerDIdx wY W s):ℕ:=D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have R:∀ e:KerDIdx wY W s,dy*(2*e.1.2.2.1+e.1.2.1)<=dy*(W/wY):=by
  intro ⟨⟨D,r,b,a⟩,he⟩
  have wS:=(uew wY W s l D r b a).mp he
  have h1:(2*b+r)*wY<=W:=by have:=wS.2.2;rw[add_mul];omega
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le l).mpr h1)
 let wb:=Σ e:KerDIdx wY W s,Fin (wi e)
 let wF:=(Σ i:ι,IL (m-k i) (s-d))×Fin (D_Z'-D_ZF+1)
 let B:=wb ⊕ wF
 let K:=ι×IL m s×Fin (D_Z'+1)
 let f (u:B->F) (e:KerDIdx wY W s):Polynomial F :=
  ∑ t:Fin (wi e),Polynomial.C (u (Sum.inl ⟨e,t⟩))*(Polynomial.X:Polynomial F)^t.val
 let g (u:B->F) (i:ι) (b:IL (m-k i) (s-d)):Polynomial F :=
  ∑ t:Fin (D_Z'-D_ZF+1),Polynomial.C (u (Sum.inr (⟨i,b⟩,t)))*(Polynomial.X:Polynomial F)^t.val
 let L:(B->F)→ₗ[F] (K->F) :=
  {toFun:=fun u j =>
    let (i,o,t):=j
    ((∑ e:KerDIdx wY W s,f u e*ugP m s (C (x i)) (y i) e.1 o) -
     (∑ b:IL (m-k i) (s-d),g u i b*uhA (C (x i)) (y i) c b.1 o)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,o,t⟩
    have hg:∀ e,f (u1+u2) e=f u1 e+f u2 e:=fun e=>by
     dsimp only[f];rw[<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro t' _;rw[Pi.add_apply,map_add,add_mul]
    have hv:∀ b,g (u1+u2) i b=g u1 i b+g u2 i b:=fun b=>by
     dsimp only[g];rw[<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro t' _;rw[Pi.add_apply,map_add,add_mul]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,o,t⟩
    have hg:∀ e,f (a • u) e=C a*f u e:=fun e=>by
     dsimp only[f];rw[Finset.mul_sum]
     apply Finset.sum_congr rfl;intro t' _;rw[Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
    have hv:∀ b,g (a • u) i b=C a*g u i b:=fun b=>by
     dsimp only[g];rw[Finset.mul_sum]
     apply Finset.sum_congr rfl;intro t' _;rw[Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
    simp only[hg,hv,mul_assoc,<- Finset.mul_sum,<- mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply]}
 have wx:Fintype.card K<Fintype.card B:=by
  have wD:W-W_F=0:=by omega
  rw[wD,u9F wY (s-d) w0] at wa
  have w3:1<=udw wY W s:=by
   have:=bNf wY s l (Nat.zero_le W)
   rwa [u9F wY s w0] at this
  have w1:Fintype.card wb+dy*yWeightSum wY W s=udw wY W s*(D_Z'+1):=by
   have h1:Fintype.card wb = ∑ e:KerDIdx wY W s,(D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)):=by
    simp only[wb,Fintype.card_sigma,Fintype.card_fin,wi]
   have h2:dy*yWeightSum wY W s = ∑ e:KerDIdx wY W s,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold yWeightSum;rw[Finset.mul_sum]
    symm
    exact Finset.sum_attach (ulV wY W s) (fun e=>dy*(2*e.2.2.1+e.2.1))
   rw[h1,h2,<- Finset.sum_add_distrib]
   have wE:∀ e:KerDIdx wY W s,
     (D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1))+dy*(2*e.1.2.2.1+e.1.2.1)=D_Z'+1:=by
    intro e;have:=(R e).trans wc;omega
   simp_rw[wE,Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W s l]
  have w4:dy*yWeightSum wY W s<=dy*(udw wY W s-1)*(W/wY):=by
   have:=Nat.mul_le_mul_left dy (fwU wY W s l)
   calc
    dy*yWeightSum wY W s<=dy*((udw wY W s-1)*(W/wY)):=this
    _=dy*(udw wY W s-1)*(W/wY):=by ring
  have w2:(udw wY W s-1)*(D_Z'+1) <=
    Fintype.card wb+dy*(udw wY W s-1)*(W/wY):=by
   have h1:(udw wY W s-1)*(D_Z'+1)<=udw wY W s*(D_Z'+1) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   omega
  simp only[B,wF,K,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  have hJ:Fintype.card ι*(rankKerD m s*(D_Z'+1))=Fintype.card ι*rankKerD m s*(D_Z'+1):=by ring
  omega
 obtain⟨u,hu_ne,hLu⟩:=cLo L wx
 let G:ContactPoly (Polynomial F) := ∑ e:KerDIdx wY W s,cC (f u e)*ucS e.1
 have S:∀ e:KerDIdx wY W s,(f u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_Z':=by
  intro e
  have w9:=(R e).trans wc
  have wO:(f u e).natDegree<=D_Z'-dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[f]
   refine(natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
   have ht:=t.isLt;dsimp[wi] at ht
   exact(natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have Q:=cLd l c wn
 have v:∀ i:ι,
   twOrdGE ((∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:KerDIdx wY W_F d,locC (c e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:IL (m-k i) (s-d),locC (g u i b)*SI b.1)) m:=by
  intro i
  have V:∀ o:IL m s,
    (∑ e:KerDIdx wY W s,f u e*ugP m s (C (x i)) (y i) e.1 o) -
    (∑ b:IL (m-k i) (s-d),g u i b*uhA (C (x i)) (y i) c b.1 o)=0:=by
   intro o
   have wz:(∑ e:KerDIdx wY W s,f u e*ugP m s (C (x i)) (y i) e.1 o).natDegree<=D_Z':=by
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>natDegree_mul_le.trans ?_)
    have h1:=S e
    have h2:=egW J (x i) (y i) (hy i) e o
    omega
   have wA:(∑ b:IL (m-k i) (s-d),
     g u i b*uhA (C (x i)) (y i) c b.1 o).natDegree<=D_Z':=by
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun b _=>natDegree_mul_le.trans ?_)
    have hv:(g u i b).natDegree<=D_Z'-D_ZF :=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have xe:=ft3 J (x i) (y i) (hy i) c Q b.1 o
    omega
   have wO:=(natDegree_sub_le _ _).trans (max_le wz wA)
   ext t;rw[coeff_zero]
   by_cases ht:t<D_Z'+1
   ·exact congrFun hLu (i,o,⟨t,ht⟩)
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:=iti (m:=m) l (x i) (y i) (f u)
  have h2:=itj (m:=m) l hd (x i) (y i) c (g u i)
  have wl:(∑ o:IL m s,locC (∑ e:KerDIdx wY W s,
    f u e*ugP m s (C (x i)) (y i) e.1 o)*SI o.1) =
    ∑ o:IL m s,locC (∑ b:IL (m-k i) (s-d),
     g u i b*uhA (C (x i)) (y i) c b.1 o)*SI o.1:=by
   apply Finset.sum_congr rfl;intro o _;rw[sub_eq_zero.mp (V o)]
  have wy:=uxQ h1 h2
  rwa [wl,sub_sub_sub_cancel_right] at wy
 have wq:G≠0:=by
  intro wK
  have wQ:∀ e:KerDIdx wY W s,f u e=0:=by
   intro ⟨⟨D,r,b,a⟩,he⟩
   have hr:=((uew wY W s l D r b a).mp he).1
   rcases(show r=0\/r=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff D).coeff (2*b)).coeff (2*a)) wK
    dsimp only[G] at h;rw[uha l,coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff D).coeff (2*b+1)).coeff (2*a)) wK
    dsimp only[G] at h;rw[uha l,coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have xb:∀ i:ι,∀ b:IL (m-k i) (s-d),g u i b=0:=by
   intro i
   by_cases wR:k i < m
   ·have wr:=v i
    simp only[wQ,locC,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at wr
    have wV:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (c e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (g u i b)*SI b.1)) m:=by
     intro p q xa;have:=wr p q xa
     unfold acO at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact(sub_eq_zero.mp this).symm
    have ww:twOrdGE (∑ b:IL (m-k i) (s-d),locC (g u i b)*SI b.1) (m-k i):=by
     by_contra wW
     have wd:=(H i).2 wR
     have we:=djk wd.1 wd.2 wW
     rw[Nat.add_sub_cancel' (le_of_lt wR)] at we
     exact we wV
    exact u4l (m-k i) (s-d) (g u i) ww
   ·intro b;exfalso
    have w9:=(H i).1
    have h0:m-k i=0:=by omega
    have xd:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).2.1
    omega
  apply hu_ne;funext x'
  rcases x' with ⟨e,t⟩ | ⟨⟨i,b⟩,t⟩
  ·have hc:=wQ e;dsimp only[f] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ wB;have:t'.val≠t.val:=fun h=>wB (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·have hc:=xb i b;dsimp only[g] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ wB;have:t'.val≠t.val:=fun h=>wB (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
 have I:contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W:=by
  refine(upr J G).mpr ⟨f u,rfl, ?_⟩
  intro c' wN;funext ⟨⟨D,r,b,a⟩,he⟩
  have hr:=((uew wY W s l D r b a).mp he).1
  rcases(show r=0\/r=1 by omega) with rfl | rfl
  ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff D).coeff (2*b)).coeff (2*a)) wN
   dsimp only[G] at h;rw[uha l,uha l] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff D).coeff (2*b+1)).coeff (2*a)) wN
   dsimp only[G] at h;rw[uha l,uha l] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have wZ:wYZ dy G<=D_Z':=u9H l (f u) (fun e _=>S e)
 refine⟨G,wq,I.1,I.2.1,I.2.2,wZ,unG wZ, ?_, ?_,⟨f u,g u,rfl,v⟩⟩
 ·
  rintro⟨Q',hQ'0⟩
  have wu:n G=n w*Q':=hQ'0
  have wf:=IsFractionRing.injective (Polynomial F) (RatFunc F)
  have U:n G≠0:=by
   intro h0;apply wq
   refine Polynomial.ext fun D=>Polynomial.ext fun j'=>Polynomial.ext fun i' => ?_
   have h:=congrArg (fun P:ContactPoly (RatFunc F)=>((P.coeff D).coeff j').coeff i') h0
   simp only[n,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact wf (by simp only[coeff_zero,map_zero];exact h)
  have T:n w≠0:=by
   intro h0;apply wI
   refine Polynomial.ext fun D=>Polynomial.ext fun j'=>Polynomial.ext fun i' => ?_
   have h:=congrArg (fun P:ContactPoly (RatFunc F)=>((P.coeff D).coeff j').coeff i') h0
   simp only[n,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact wf (by simp only[coeff_zero,map_zero];exact h)
  have wv:Q'≠0:=by intro h0;rw[h0,mul_zero] at wu;exact U wu
  have wL:wdeg wY (n G)<=W:=by
   rw[ug4];intro D j' i' wp
   simp only[n,coe_mapRingHom,coeff_map] at wp
   have wh:((G.coeff D).coeff j').coeff i'≠0:=fun h0=>wp (by rw[h0,map_zero])
   exact(ug4 wY W G).mp I.2.2 D j' i' wh
  have wJ:W_F<=wdeg wY (n w):=by
   rw[<- wk,ug4];intro D j' i' wp
   have wh:(((n w).coeff D).coeff j').coeff i'≠0:=by
    simp only[n,coe_mapRingHom,coeff_map];intro h0;exact wp (wf (by rw[map_zero];exact h0))
   exact(ug4 wY (wdeg wY (n w)) (n w)).mp le_rfl D j' i' wh
  have wT:=wdeg_mul wY T wv
  rw[<- wu] at wT
  omega
 ·
  intro A' wM z P hP Az w6 wm ws
  by_contra wt
  let E:=evalContact (ubu G z) P
  have N:∀ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i))^(2*m)∣E:=by
   intro i hi
   have wo:=u9B (v i) z
   have wP:=djw (x i) ((y i).eval z) P (wm i hi) wo
   have w7:aEV (x i) ((y i).eval z) P
     (akV ((∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (c e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (g u i b)*SI b.1)) z)=E:=by
    have wX:akV ((∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (c e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (g u i b)*SI b.1)) z =
      akV (∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) z -
      akV (∑ e1:KerDIdx wY W_F d,locC (c e1)*udF (C (x i)) (y i) e1.1) z *
      akV (∑ b:IL (m-k i) (s-d),locC (g u i b)*SI b.1) z:=by
     rw[<- usr]
     exact eq_sub_of_add_eq (G:=LocalPoly F)
      (by rw[<- dh1,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[wX,map_sub,map_mul]
    have wH:aEV (x i) ((y i).eval z) P
      (akV (∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) z)=E:=
     fz2 (x i) (y i) z P (f u)
    have wG:aEV (x i) ((y i).eval z) P
      (akV (∑ e1:KerDIdx wY W_F d,locC (c e1)*udF (C (x i)) (y i) e1.1) z)=0:=
     (fz2 (x i) (y i) z P c).trans ws
    rw[wH,wG,zero_mul,sub_zero]
   rwa [w7] at wP
  have O:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i))^(2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   ·intro i _ j _ w8
    apply IsCoprime.pow
    have wC:x i≠x j:=fun h=>w8 (x.injective h)
    refine⟨Polynomial.C (x j-x i)⁻¹,-Polynomial.C (x j-x i)⁻¹, ?_⟩
    have wU:x j-x i≠0:=sub_ne_zero.mpr wC.symm
    calc
     Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x i)) +
       -Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x j))
      = Polynomial.C (x j-x i)⁻¹*Polynomial.C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[<- map_mul,inv_mul_cancel₀ wU,map_one]
   ·exact N
  have M:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i))^(2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have wg:Az.card*(2*m)<=E.natDegree:=by
   rw[<- M];exact natDegree_le_of_dvd O wt
  have wj:E.natDegree<=W:=uy6 wY W J _ P hP (iaS J (f u) z)
  nlinarith only[wM,w6,wg,wj]
end
section
theorem fqU {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι->Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (r:2<=wY) (u:d<=s) (o:D_ZF<=D_Z')
  (j:dy*(W/wY)<=D_Z')
  (v:∀ i,(y i).natDegree<=dy)
  (a:KerDIdx wY W_F d->Polynomial F)
  (h:wYZ dy (∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1)<=D_ZF)
  (l:(∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1)≠0)
  (n:(∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1).natDegree=d)
  (g:wdeg wY (∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1)=W_F)
  (k:ι->ℕ)
  (c:∀ i,
   let t := ∑ e:KerDIdx wY W_F d,locC (a e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->twOrdGE t (k i)/\∃ p q,p+q=k i/\acO t p q≠0))
  (f :
   Fintype.card ι*rankKerD m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,rankKerD (m-k i) (s-d))*(D_Z'-D_ZF+1)) :
  ∃ G:ContactPoly (Polynomial F),
   G≠0/\contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W /\
   wYZ dy G<=D_Z' /\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=D_Z') /\
   (¬ ∃ Q':ContactPoly (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q') /\
   (∀ (A:ℕ),W<2*A*m -> ∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY ->
    ∀ (Az:Finset ι),A<=Az.card ->
    (∀ i∈Az,P.eval (x i)=(y i).eval z) ->
    evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1) z) P=0 ->
    evalContact (ubu G z) P=0) /\
   (∃ (g_coord:KerDIdx wY W s->Polynomial F)
     (v_coord:∀ i:ι,IL (m-k i) (s-d)->Polynomial F),
    G = ∑ e:KerDIdx wY W s,cC (g_coord e)*ucS e.1 /\
    ∀ i:ι,twOrdGE
     ((∑ e:KerDIdx wY W s,locC (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (a e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (v_coord i b)*SI b.1)) m):=by
 by_cases w:W_F<=W
 ·exact hJR x y (by omega) u w o j v a h
   l n g k c f
 ·exact fqV x y r u (by omega) o j v a h
   l g k c f
lemma hUv {W_F b a:ℕ} (c:0<a)
  (d:(W_F:ℚ)/(wY:ℚ)<=(b:ℚ)/(a:ℚ)) :
  W_F<=aSS (b*wY) a:=by
 have f:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have e:(0:ℚ)<(a:ℚ):=by exact_mod_cast c
 have g:(W_F:ℚ)*(a:ℚ)<=(b:ℚ)*(wY:ℚ):=by
  have:=(div_le_div_iff₀ f e).mp d
  linarith only[this]
 have h:W_F*a<=b*wY:=by exact_mod_cast g
 unfold aSS
 have j:W_F*a<=(b*wY+a-1):=by omega
 have k:W_F<=(b*wY+a-1)/a :=
  (Nat.le_div_iff_mul_le c).mpr j
 exact k
end
end u1P
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace ProximityPrize.SubmissionBinaryLower
namespace hDJ
open ubl
open ubx (A)
open Polynomial ubi ubw umb
open NQ ukp usf ubx Og
open uke
open u3V ucq u1P ukA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
lemma fnG {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 b c a:R) :
  y0+x0*a+(c+y0+(b+x0)*a)=c+b*a:=by
 linear_combination (y0+x0*a)*h2
lemma fnE {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 a:R) :
  x0^2+(a^2+x0^2)=a^2:=by
 linear_combination x0^2*h2
lemma fnF {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 a c b:R) :
  y0^2+((c+y0+(a+x0)*b)^2+(a^2+x0^2)*b^2)=c^2:=by
 linear_combination (y0^2+c*y0+(c+y0)*(a+x0)*b+(a^2+a*x0+x0^2)*b^2)*h2
noncomputable def uoz {A:Type*} [CommRing A] (x0 y0:A) :
  LocalPoly A →+* ContactPoly A :=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)) cR)
   (cY+cC y0+(cX+cC x0)*cR))
  (cX^2+cC (x0^2))
lemma diL {A:Type*} [CommRing A] (x0 y0 c:A) :
  uoz x0 y0 (locC c)=cC c:=by
 simp[uoz,locC,cC]
lemma ftl {A:Type*} [CommRing A] [CharP A 2] (x0 y0:A)
  (e:ℕ×ℕ×ℕ×ℕ) :
  uoz x0 y0 (udF x0 y0 e)=ucS e:=by
 have a:(2:ContactPoly A)=0:=by
  have b:(2:A)=0:=CharTwo.two_eq_zero
  have g:(2:ContactPoly A)=cC (2:A):=by
   unfold cC;simp[show (2:A)=1+1 by norm_num,show (2:ContactPoly A)=1+1 by norm_num]
  rw[g,b];simp[cC]
 have c:uoz x0 y0 adW=cR:=by simp[uoz,adW]
 have f:uoz x0 y0 aee=cY+cC y0+(cX+cC x0)*cR:=by simp[uoz,aee]
 have d:uoz x0 y0 ags=cX^2+cC (x0^2):=by simp[uoz,ags]
 have h:uoz x0 y0 localU =
   (cY+cC y0+(cX+cC x0)*cR)^2+(cX^2+cC (x0^2))*cR^2:=by
  unfold localU;rw[map_add,map_pow,map_mul,map_pow,f,d,c]
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,diL,c,f,d,h]
 have l:cC y0+cC x0*cR+(cY+cC y0+(cX+cC x0)*cR)=cY+cX*cR :=
  fnG a (cC x0) (cC y0) cX cY cR
 have j:cC (x0^2)+(cX^2+cC (x0^2))=cX^2:=by
  have:cC (x0^2)=cC x0^2:=by unfold cC;simp[map_pow]
  rw[this];exact fnE a (cC x0) cX
 have k:cC (y0^2)+((cY+cC y0+(cX+cC x0)*cR)^2+(cX^2+cC (x0^2))*cR^2)=cY^2:=by
  have m:cC (x0^2)=cC x0^2:=by unfold cC;simp[map_pow]
  have n:cC (y0^2)=cC y0^2:=by unfold cC;simp[map_pow]
  rw[m,n];exact fnF a (cC x0) (cC y0) cX cY cR
 rw[l,j,k]
theorem u4m {A:Type*} [CommRing A] [CharP A 2] {wY W d:ℕ}
  (x0 y0:A) (a:KerDIdx wY W d->A)
  (b:(∑ e:KerDIdx wY W d,cC (a e)*ucS e.1)≠0) :
  (∑ e:KerDIdx wY W d,locC (a e)*udF x0 y0 e.1)≠0:=by
 intro f
 apply b
 have c:=congrArg (uoz x0 y0) f
 rw[map_sum,map_zero] at c
 convert c using 1
 apply Finset.sum_congr rfl;intro e _
 rw[map_mul,diL,ftl]
noncomputable def exactTwOrd {A:Type*} [CommRing A] (L:LocalPoly A):ℕ:=by
 classical
 exact if h:∃ n,∃ p q,p+q=n/\acO L p q≠0 then Nat.find h else 0
lemma dh5 {A:Type*} [CommRing A] {L:LocalPoly A} (d:L≠0) :
  ∃ n,∃ p q,p+q=n/\acO L p q≠0:=by
 have b:∃ p,L.coeff p≠0:=by
  by_contra a;push Not at a;apply d;rw[Polynomial.ext_iff];intro p;exact a p
 obtain⟨p,b⟩:=b
 have c:∃ q,(L.coeff p).coeff q≠0:=by
  by_contra a;push Not at a;apply b;rw[Polynomial.ext_iff];intro q;exact a q
 obtain⟨q,c⟩:=c
 exact⟨p+q,p,q,rfl,c⟩
theorem u5r {A:Type*} [CommRing A] {L:LocalPoly A} (d:L≠0) :
  twOrdGE L (exactTwOrd L):=by
 classical
 have a:=dh5 d
 unfold exactTwOrd;rw[dif_pos a]
 intro p q c
 by_contra b
 exact Nat.find_min a c ⟨p,q,rfl,b⟩
theorem uyc {A:Type*} [CommRing A] {L:LocalPoly A} (b:L≠0) :
  ∃ p q,p+q=exactTwOrd L/\acO L p q≠0:=by
 classical
 have a:=dh5 b
 unfold exactTwOrd;rw[dif_pos a]
 exact Nat.find_spec a
lemma u1H {F:Type*} [Field F] {wY W d k:ℕ}
  (x0:F) (y0:Polynomial F) (a:KerDIdx wY W d->Polynomial F) (z:F)
  (h:twOrdGE (∑ e:KerDIdx wY W d,locC (a e)*udF (C x0) y0 e.1) k) :
  twOrdGE (∑ e:KerDIdx wY W d,locC ((a e).eval z)*udF x0 (y0.eval z) e.1) k:=by
 have c:=u9B h z
 have b:akV (∑ e:KerDIdx wY W d,locC (a e)*udF (C x0) y0 e.1) z =
   ∑ e:KerDIdx wY W d,locC ((a e).eval z)*udF x0 (y0.eval z) e.1:=by
  unfold akV;simp only[Polynomial.map_sum]
  apply Finset.sum_congr rfl;intro e _
  change akV (locC (a e)*udF (C x0) y0 e.1) z=_
  rw[usr,uwo,uya]
 rwa [b] at c
lemma usp {F:Type*} [Field F] {wY W d:ℕ}
  (a:KerDIdx wY W d->Polynomial F) (z:F) :
  ubu (∑ e:KerDIdx wY W d,cC (a e)*ucS e.1) z =
   ∑ e:KerDIdx wY W d,cC ((a e).eval z)*ucS e.1:=by
 unfold ubu;simp only[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 change ubu (cC (a e)*ucS e.1) z=_
 rw[show ubu (cC (a e)*ucS e.1) z =
   ubu (cC (a e)) z*ubu (ucS e.1) z
   from by unfold ubu;simp[Polynomial.map_mul],
  utc,utd]
lemma mkn (b z dg a:ℕ) :
  utt b z dg a<=utt b z dg (a+1):=by
 unfold utt
 by_cases v:b=0
 ·subst v;simp
 by_cases w:dg=0
 ·subst w;simp only[zero_mul,Nat.zero_eq,beq_self_eq_true,Bool.or_true, ↓reduceIte,
   Nat.min_zero,Nat.not_lt_zero,Bool.and_false,Nat.sub_zero,add_zero,zero_add]
  split_ifs<;>nlinarith only[]
 have m:(b == 0)=false:=beq_false_of_ne v
 have n:(dg == 0)=false:=beq_false_of_ne w
 simp only[m,n,Bool.false_eq_true, ↓reduceIte]
 set k:=b*dg
 set B:=dg*min b (z/2)
 set L:=if z % 2 == 1 && z/2<b then dg else 0
 set j:=b*min dg (a/2)
 set s:=if a % 2 == 1 && a/2<dg then b else 0
 set f:=b*min dg ((a+1)/2)
 set e:=if (a+1) % 2 == 1 && (a+1)/2<dg then b else 0
 have r:(f=j/\e<=s+b)\/(f=j+b/\s=b/\e=0):=by
  by_cases N:a % 2=0
  ·left
   have D:(a+1)/2=a/2:=by omega
   dsimp only[f,j,e,s];rw[D]
   refine⟨rfl, ?_⟩
   split_ifs<;>omega
  ·have y:a % 2=1:=by omega
   have D:(a+1)/2=a/2+1:=by omega
   have l:(a+1) % 2=0:=by omega
   by_cases J:a/2<dg
   ·right
    have p:min dg (a/2)=a/2:=Nat.min_eq_right (by omega)
    have q:min dg ((a+1)/2)=a/2+1:=by rw[D];exact Nat.min_eq_right (by omega)
    dsimp only[f,j,e,s]
    rw[p,q]
    have C:((a % 2 == 1 && a/2<dg):Bool)=true:=by simp[y,J]
    have t:(((a+1) % 2 == 1 && (a+1)/2<dg):Bool)=false:=by simp[l]
    rw[if_pos C,if_neg (by simp[t])]
    exact⟨by ring,rfl,rfl⟩
   ·left
    have p:min dg (a/2)=dg:=Nat.min_eq_left (by omega)
    have q:min dg ((a+1)/2)=dg:=by rw[D];exact Nat.min_eq_left (by omega)
    dsimp only[f,j,e,s]
    rw[p,q]
    have t:(((a+1) % 2 == 1 && (a+1)/2<dg):Bool)=false:=by simp[l]
    rw[if_neg (by simp[t])]
    exact⟨rfl,by omega⟩
 set h:=min k (B+j)
 set A:=min (k-h) (L+s)
 set c:=min k (B+f)
 set g:=min (k-c) (L+e)
 have I:2*c+g<=2*h+A+b:=by
  rcases r with ⟨d,M⟩ | ⟨d,H,u⟩
  ·have K:c=h:=by dsimp[c,h];rw[d]
   rw[K];dsimp only[g,A];omega
  ·by_cases o:k<=B+j
   ·have C:h=k:=Nat.min_eq_left o
    have t:c=k:=Nat.min_eq_left (by omega)
    have O:A=0:=by dsimp[A];rw[C];simp
    have P:g=0:=by dsimp[g];rw[t];simp
    omega
   ·have C:h=B+j:=Nat.min_eq_right (by omega)
    have E:h<=c:=by dsimp[c,h];rw[d];omega
    have G:c<=h+b:=by dsimp[c,h];rw[d];omega
    dsimp only[g,A]
    rw[H,u,add_zero]
    omega
 have x:b*(a+1)=b*a+b:=by ring
 rw[x];omega
theorem fvp (c d dg:ℕ) {a b:ℕ} (h:a<=b) :
  utt c d dg a<=utt c d dg b:=by
 induction h with
 | refl=>exact le_rfl
 | step _ ih=>exact ih.trans (mkn c d dg _)
theorem ehA (c j dg:ℕ) {e f:ℕ} (h:e<=f) :
  ug0 c j dg e<=ug0 c j dg f:=by
 unfold ug0
 split_ifs with q r
 ·exact le_rfl
 ·exact Nat.mul_le_mul_left c h
 ·have d:∀ a b:ℕ,a<=b->c*a+(c-j)*(dg-a)<=c*b+(c-j)*(dg-b):=by
   intro a b l
   induction l with
   | refl=>exact le_rfl
   | @step m _ ih =>
     refine ih.trans ?_
     have n:c-j<=c:=Nat.sub_le _ _
     by_cases p:m<dg
     ·have g:dg-m=(dg-(m+1))+1:=by omega
      rw[Nat.succ_eq_add_one,g,mul_add,mul_one,mul_add,mul_one];omega
     ·have o:dg-m=0:=by omega
      have k:dg-(m+1)=0:=by omega
      rw[Nat.succ_eq_add_one,o,k,mul_zero,add_zero,add_zero];nlinarith only[n]
  have:=d e f h;omega
lemma hKs {α:Type*} (f g:α->ℕ) (l:List α)
  (d:∀ x∈l,f x<=g x) (a b:ℕ) (c:a<=b) :
  (l.map f).foldl Nat.min a<=(l.map g).foldl Nat.min b:=by
 induction l generalizing a b with
 | nil=>exact c
 | cons x xs ih =>
   simp only[List.map_cons,List.foldl_cons]
   exact ih (fun y e=>d y (List.mem_cons_of_mem _ e)) _ _
    (min_le_min c (d x List.mem_cons_self))
lemma fro {α:Type*} (f:α->ℕ) (l:List α) (c:ℕ) (x:α) (g:x∈l) :
  l.foldl (fun d y=>Nat.min d (f y)) c<=f x:=by
 induction l generalizing c with
 | nil=>cases g
 | cons a t ih =>
   simp only[List.foldl_cons,List.mem_cons] at g ⊢
   rcases g with rfl | j
   ·have e:∀ (h:List α) (z:ℕ),h.foldl (fun d y=>Nat.min d (f y)) z<=z:=by
     intro h;induction h with
     | nil=>intro _;exact le_rfl
     | cons b bs ih'=>intro z;simp only[List.foldl_cons];exact(ih' _).trans (Nat.min_le_left _ _)
    exact(e t _).trans (Nat.min_le_right _ _)
   ·exact ih _ j
lemma hKr {α:Type*} (f:α->ℕ) (l:List α) (b:ℕ) (x:α) (g:x∈l) :
  (l.map f).foldl Nat.min b<=f x:=by
 have c:∀ (d:List α) (z:ℕ),(d.map f).foldl Nat.min z=d.foldl (fun e y=>Nat.min e (f y)) z:=by
  intro d;induction d with
  | nil=>intro _;rfl
  | cons a t ih=>intro z;simp only[List.map_cons,List.foldl_cons];exact ih _
 rw[c];exact fro f l b x g
theorem mKR (mode dg a k:ℕ) (b:mode≠3) {d e:ℕ} (h:d<=e) :
  uja mode dg a k d<=uja mode dg a k e:=by
 unfold uja
 have c:(mode == 3)=false:=beq_false_of_ne b
 simp only[c,Bool.false_eq_true, ↓reduceIte]
 split_ifs
 ·exact le_rfl
 ·apply max_le_max
  ·exact Nat.sub_le_sub_right (fvp a (4*k+4) (dg/2) h) _
  ·exact hKs _ _ _
    (fun f _=>Nat.add_le_add (ehA f (2*k-2) dg h)
     (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
    _ _ (Nat.add_le_add (ehA 0 (2*k-2) dg h)
     (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
 ·exact Nat.sub_le_sub_right (fvp a (4*k+4) (dg/2) h) _
theorem mKQ (dg b k c:ℕ) :
  uja 3 dg b k (min (2*k) c)<=uja 3 dg b k c:=by
 by_cases y:c<=2*k
 ·rw[Nat.min_eq_right y]
 ·rw[Nat.min_eq_left (le_of_not_ge y)]
  by_cases v:k=0
  ·subst v;simp[uja]
  have w:(k == 0)=false:=beq_false_of_ne v
  unfold uja
  simp only[w,Bool.false_eq_true, ↓reduceIte,beq_self_eq_true]
  let a (tot f:ℕ):ℕ :=
   let p:=tot-f
   let J:=(2*utt (b/2) (2*k+2) (dg/2) p-2*dg)+b*f
   let D:=ug0 0 (2*k-2) dg p+b*(p-dg)
   let K:=((List.range (b+1)).map (fun B =>
    ug0 B (2*k-2) dg p+(b-B)*(p-dg))).foldl Nat.min D+b*f
   max J K
  have e:∀ rq1 rre1 d rre2,rq1<=d->rre1<=rre2 ->
    a (rq1+rre1) rq1<=a (d+rre2) d:=by
   intro rq1 rre1 d rre2 G A
   dsimp only[a]
   rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
   apply max_le_max
   ·exact Nat.add_le_add
     (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (fvp _ _ _ A)) _)
     (Nat.mul_le_mul_left _ G)
   ·exact Nat.add_le_add
     (hKs _ _ _
      (fun B _=>Nat.add_le_add (ehA B _ dg A)
       (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right A _)))
      _ _ (Nat.add_le_add (ehA 0 _ dg A)
       (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right A _))))
     (Nat.mul_le_mul_left _ G)
  have m:∀ (l:List ℕ) (j:ℕ),
    (∀ d∈l,d<=c/\(c-d) % 2=0) ->
    ((List.range (2*k+1)).filter (fun f=>(2*k-f) % 2 == 0)).foldl
      (fun g f=>Nat.min g (a (2*k) f)) (a (2*k) (2*k))<=j ->
    ((List.range (2*k+1)).filter (fun f=>(2*k-f) % 2 == 0)).foldl
      (fun g f=>Nat.min g (a (2*k) f)) (a (2*k) (2*k)) <=
     l.foldl (fun g f=>Nat.min g (a c f)) j:=by
   intro l
   induction l with
   | nil=>intro j _ h;exact h
   | cons d t ih =>
     intro j E h
     simp only[List.foldl_cons]
     apply ih _ (fun x I=>E x (List.mem_cons_of_mem _ I))
     apply le_min h
     have⟨hq2_le,hpar2⟩:=E d List.mem_cons_self
     set rre2:=c-d
     set rre1:=min (2*k) rre2
     set rq1:=2*k-rre1
     have q:rq1∈(List.range (2*k+1)).filter (fun f=>(2*k-f) % 2 == 0):=by
      rw[List.mem_filter];refine⟨List.mem_range.mpr (by omega), ?_⟩
      simp only[beq_iff_eq]
      have:2*k-rq1=rre1:=by omega
      rw[this];dsimp[rre1];by_cases r:2*k<=rre2
      ·rw[Nat.min_eq_left r];omega
      ·rw[Nat.min_eq_right (le_of_not_ge r)];exact hpar2
     have H:=fro (a (2*k)) _ (a (2*k) (2*k)) rq1 q
     have C:a (2*k) rq1<=a c d:=by
      have s:rq1+rre1=2*k:=by omega
      have u:d+rre2=c:=by omega
      rw[<- s,<- u]
      exact e rq1 rre1 d rre2 (by dsimp[rq1,rre1,rre2];omega) (Nat.min_le_right _ _)
     exact H.trans C
  apply m
  ·intro d o
   rw[List.mem_filter,List.mem_range] at o
   simp only[beq_iff_eq] at o
   exact⟨by omega,o.2⟩
  ·have n:((List.range (2*k+1)).filter (fun f=>(2*k-f) % 2 == 0)).foldl
     (fun g f=>Nat.min g (a (2*k) f)) (a (2*k) (2*k))<=a (2*k) (2*k):=by
    have z:2*k∈(List.range (2*k+1)).filter (fun f=>(2*k-f) % 2 == 0):=by
     rw[List.mem_filter];exact⟨List.mem_range.mpr (by omega),by simp⟩
    exact fro (a (2*k)) _ _ (2*k) z
   refine n.trans ?_
   have C:=e (2*k) 0 c 0 (by omega) le_rfl
   simpa only [add_zero] using C
lemma u3Q {F:Type*} [Field F] {wY W:ℕ} {Fpoly:ContactPoly F}
  (e:wdeg wY Fpoly<=W) (k:ℕ) (c:Fpoly.coeff k≠0) :
  wdegBi wY (Fpoly.coeff k)+k*(wY-1)<=W:=by
 have b:(Fpoly.coeff k).support.Nonempty:=Polynomial.support_nonempty.mpr c
 have g:wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
  rw[uoe];intro j i d
  have:=(ug4 wY W Fpoly).mp e k j i d;omega
 have f:k*(wY-1)<=W:=by
  obtain⟨j,hj⟩:=b
  have a:(Fpoly.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have:=(ug4 wY W Fpoly).mp e k j _ (Polynomial.leadingCoeff_ne_zero.mpr a)
  omega
 omega
lemma uACg {F:Type*} [Field F] {wY W:ℕ} {Fpoly:ContactPoly F}
  (b:wdeg wY Fpoly<=W) (k:ℕ) :
  wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
 rw[uoe];intro j i a
 have:=(ug4 wY W Fpoly).mp b k j i a;omega
end
section
lemma fqT {K:Type*} [Field K]
  (b:Polynomial (RatFunc K)) (I:b≠0) :
  ∃ p:BiPoly K,p.IsPrimitive/\p≠0/\p.natDegree=b.natDegree /\
   Associated (p.map (algebraMap (Polynomial K) (RatFunc K))) b:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have k:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have v:∀ j:ℕ,∃ (n d:Polynomial K),d≠0/\b.coeff j*ι d=ι n:=by
  intro j
  obtain⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial K)) (b.coeff j)
  exact⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using v
 let D:Polynomial K := ∏ j∈Finset.range (b.natDegree+1),den j
 have f:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>hden_ne j
 let q:BiPoly K := ∑ j∈Finset.range (b.natDegree+1),
  Polynomial.monomial j (num j * ∏ l∈(Finset.range (b.natDegree+1)).erase j,den l)
 have a:q.map ι=C (ι D)*b:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases L:j<b.natDegree+1
  ·have m:j∈Finset.range (b.natDegree+1):=Finset.mem_range.mpr L
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have r:D=den j * ∏ l∈(Finset.range (b.natDegree+1)).erase j,den l :=
     (Finset.mul_prod_erase _ _ m).symm
    rw[r,map_mul,map_prod,<- hden_eq j];ring
   ·intro l _ H;simp[Polynomial.coeff_monomial,H]
   ·intro E;exact absurd m E
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:b.natDegree<j),mul_zero]
   dsimp only[q];rw[udi]
   have G:(∑ x∈Finset.range (b.natDegree+1),
     (Polynomial.monomial x (num x * ∏ l∈(Finset.range (b.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero;intro x N
    have:=Finset.mem_range.mp N
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[G,map_zero]
 have z:q≠0:=by
  intro G;rw[G,Polynomial.map_zero] at a
  have c:ι D≠0:=fun h=>f (k (by rwa [map_zero]))
  exact(mul_ne_zero (Polynomial.C_ne_zero.mpr c) I) a.symm
 let p:BiPoly K:=q.primPart
 have s:p.IsPrimitive:=q.isPrimitive_primPart
 have w:p≠0:=q.primPart_ne_zero
 have g:q.content≠0:=Polynomial.content_eq_zero_iff.not.mpr z
 have y:q=C q.content*p:=q.eq_C_content_mul_primPart
 have o:p.map ι=C (ι D*(ι q.content)⁻¹)*b:=by
  have e:ι q.content≠0:=fun h=>g (k (by rwa [map_zero]))
  have J:=congrArg (Polynomial.map ι) y
  rw[a,Polynomial.map_mul,Polynomial.map_C] at J
  have B:=congrArg (C (ι q.content)⁻¹ * ·) J
  simp only[<- mul_assoc,<- map_mul,inv_mul_cancel₀ e,map_one,one_mul] at B
  rw[<- B,mul_comm (ι D)]
 have M:IsUnit (C (ι D*(ι q.content)⁻¹):Polynomial (RatFunc K)):=by
  have c:ι D≠0:=fun h=>f (k (by rwa [map_zero]))
  have e:ι q.content≠0:=fun h=>g (k (by rwa [map_zero]))
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero c (inv_ne_zero e)))
 obtain⟨u,hu_eq⟩:=M
 have t:Associated (p.map ι) b :=
  ⟨u⁻¹,by rw[o,<- hu_eq,mul_comm (↑u:Polynomial (RatFunc K)) b,mul_assoc,Units.mul_inv,mul_one]⟩
 have A:p.natDegree=b.natDegree:=by
  rw[<- Polynomial.natDegree_map_eq_of_injective k,o]
  exact Polynomial.natDegree_C_mul (by
   have c:ι D≠0:=fun h=>f (k (by rwa [map_zero]))
   have e:ι q.content≠0:=fun h=>g (k (by rwa [map_zero]))
   exact mul_ne_zero c (inv_ne_zero e))
 exact⟨p,s,w,A,t⟩
theorem djj {K:Type*} [Field K] {F:ContactPoly K}
  (e:Irreducible F) (A:1<=F.natDegree) :
  let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
  ∀ p:Polynomial (RatFunc K),(∀ k,p∣(F.coeff k).map ι)->IsUnit p:=by
 classical
 intro ι p B
 by_contra t
 have b:p≠0:=by
  intro h0;subst h0
  have f:F=0:=by
   rw[Polynomial.ext_iff];intro k
   have o:=zero_dvd_iff.mp (B k)
   exact(Polynomial.map_eq_zero_iff (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp o
  exact e.ne_zero f
 obtain⟨q,hq_prim,hq_ne,hq_deg,hq_assoc⟩:=fqT p b
 have g:0<q.natDegree:=by
  rw[hq_deg]
  by_contra h0
  have n:p.natDegree=0:=by omega
  have z:=Polynomial.eq_C_of_natDegree_eq_zero n
  have m:p.coeff 0≠0:=fun h=>b (by rw[z,h,map_zero])
  exact t (by rw[z];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ m))
 have d:∀ k,q∣F.coeff k:=fun k =>
  hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (B k))
 choose c hc using d
 let G:ContactPoly K := ∑ k∈Finset.range (F.natDegree+1),Polynomial.monomial k (c k)
 have a:F=Polynomial.C q*G:=by
  rw[Polynomial.ext_iff];intro k
  rw[Polynomial.coeff_C_mul]
  dsimp only[G];rw[udi]
  by_cases o:k<F.natDegree+1
  ·rw[Finset.sum_eq_single k]
   ·simp[hc k]
   ·intro l _ s;simp[Polynomial.coeff_monomial,s]
   ·intro h;exact absurd (Finset.mem_range.mpr o) h
  ·rw[Finset.sum_eq_zero,mul_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l D;have:=Finset.mem_range.mp D;simp[Polynomial.coeff_monomial,show l≠k by omega]
 rcases e.isUnit_or_isUnit a with x | w
 ·have v:IsUnit q:=by
   rcases x with ⟨u,E⟩
   have y:=congrArg (fun r:ContactPoly K=>r.coeff 0) u.mul_inv
   rw[E,Polynomial.coeff_C_mul,Polynomial.coeff_one_zero] at y
   exact isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹:ContactPoly K).coeff 0,y⟩
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit v
  omega
 ·have j:=Polynomial.natDegree_eq_zero_of_isUnit w
  have f:F.natDegree=0:=by
   rw[a,Polynomial.natDegree_C_mul hq_ne,j]
  omega
theorem fvs {K:Type*} [Field K]
  (F:ContactPoly K) (g:Irreducible F) (n:F.natDegree=1)
  (u:1<=(F.coeff 1).natDegree) :
  F.coeff 0≠0/\F.coeff 1≠0 /\
  Polynomial.resultant (F.coeff 0) (F.coeff 1) (F.coeff 0).natDegree (F.coeff 1).natDegree≠0:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have e:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have l:F≠0:=g.ne_zero
 have c:F.coeff 1≠0:=by
  rw[<- n,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr l
 have o:=djj g (by omega)
 have f:IsCoprime ((F.coeff 0).map ι) ((F.coeff 1).map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
  ·rintro⟨_,h1⟩;exact((Polynomial.map_ne_zero_iff e).mpr c) h1
  ·intro p w _ r s
   apply w
   apply o p
   intro k
   rcases(show k=0\/k=1\/2<=k by omega) with rfl | rfl | v
   ·exact r
   ·exact s
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero p
 have d:F.coeff 0≠0:=by
  intro t
  have h1:IsUnit ((F.coeff 1).map ι):=by
   rcases f with ⟨a,b,m⟩
   rw[t,Polynomial.map_zero,mul_zero,zero_add] at m
   exact isUnit_iff_exists_inv.mpr ⟨b,by rw[mul_comm];exact m⟩
  have q:=Polynomial.natDegree_eq_zero_of_isUnit h1
  rw[Polynomial.natDegree_map_eq_of_injective e] at q
  omega
 refine⟨d,c, ?_⟩
 intro h
 have j:Polynomial.resultant ((F.coeff 0).map ι) ((F.coeff 1).map ι)
   ((F.coeff 0).map ι).natDegree ((F.coeff 1).map ι).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective e,Polynomial.natDegree_map_eq_of_injective e,
   Polynomial.resultant_map_map,h,map_zero]
 exact Polynomial.resultant_ne_zero _ _ f j
theorem u06 (Fpoly:ContactPoly (Polynomial Fld))
  (l:Irreducible (adY Fpoly)) (j:Fpoly.natDegree=1)
  (o:1<=(Fpoly.coeff 1).natDegree) :
  let m:=Fpoly.coeff 0
  let n:=Fpoly.coeff 1
  m≠0/\n≠0 /\
  Polynomial.resultant m n m.natDegree n.natDegree≠0:=by
 intro m n
 let f:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have h:Function.Injective f:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have a:Function.Injective (Polynomial.mapRingHom f):=Polynomial.map_injective f h
 have d:Function.Injective (aQ4 (F:=Fld)) :=
  Polynomial.map_injective _ a
 have c:(adY Fpoly).natDegree=1:=by
  rw[adY,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective d,j]
 have b:∀ k,(adY Fpoly).coeff k=(Fpoly.coeff k).map (Polynomial.mapRingHom f):=fun k=>by
  simp only[adY,aQ4,Polynomial.coe_mapRingHom,Polynomial.coeff_map];rfl
 have e:1<=((adY Fpoly).coeff 1).natDegree:=by
  rw[b 1,Polynomial.natDegree_map_eq_of_injective a];exact o
 have⟨hf0_rat,hf1_rat,hres_rat⟩:=fvs (adY Fpoly) l c e
 refine⟨fun p=>hf0_rat (by rw[b 0,show Fpoly.coeff 0=0 from p,Polynomial.map_zero]),
  fun q=>hf1_rat (by rw[b 1,show Fpoly.coeff 1=0 from q,Polynomial.map_zero]),
  fun g=>hres_rat ?_⟩
 rw[b 0,b 1,Polynomial.natDegree_map_eq_of_injective a,
  Polynomial.natDegree_map_eq_of_injective a,Polynomial.resultant_map_map,g,map_zero]
theorem lNC {K:Type*} [Field K]
  (v:Fld →+* K) (wa:Function.Injective v)
  (F:ContactPoly K) (wh:Irreducible F) (wJ:F.natDegree=2)
  (wb:F.coeff 1≠0) (L:F.coeff 2≠0)
  (wD:(F.coeff 0).natDegree<=25) :
  F.coeff 0≠0/\∃ t:Fld,
   let ht:=F.coeff 1+Polynomial.C (Polynomial.C (v t))*F.coeff 2
   ht≠0/\Polynomial.resultant (F.coeff 0) ht (F.coeff 0).natDegree ht.natDegree≠0:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have H:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have J:F.coeff 0≠0:=by
  intro B
  have wi:F=Polynomial.X*(Polynomial.C (F.coeff 1)+Polynomial.C (F.coeff 2)*Polynomial.X):=by
   rw[Polynomial.ext_iff];intro k
   cases k with
   | zero=>simp[B]
   | succ k' =>
     cases k' with
     | zero=>simp
     | succ k'' =>
       cases k'' with
       | zero=>simp
       | succ k''' =>
         rw[Polynomial.coeff_X_mul,Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),
          zero_add,Polynomial.coeff_mul_X,Polynomial.coeff_C,if_neg (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  rcases wh.isUnit_or_isUnit wi with hX | hQ
  ·have:=Polynomial.natDegree_eq_zero_of_isUnit hX;simp at this
  ·have wj:(Polynomial.C (F.coeff 1)+Polynomial.C (F.coeff 2)*Polynomial.X).natDegree=0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hQ
   have h1:=congrArg (fun p:ContactPoly K=>p.coeff 1)
    (Polynomial.eq_C_of_natDegree_eq_zero wj)
   simp only[Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero, ↓reduceIte,zero_add,
    Polynomial.coeff_mul_X] at h1
   exact L h1
 have wy:=djj wh (by omega)
 let l:Polynomial (RatFunc K):=(F.coeff 0).map ι
 let f:Polynomial (RatFunc K):=(F.coeff 1).map ι
 let d:Polynomial (RatFunc K):=(F.coeff 2).map ι
 have o:l≠0:=(Polynomial.map_ne_zero_iff H).mpr J
 have wx:f≠0:=(Polynomial.map_ne_zero_iff H).mpr wb
 have R:d≠0:=(Polynomial.map_ne_zero_iff H).mpr L
 let b:Fld →+* RatFunc K:=ι.comp (Polynomial.C.comp v)
 have r:Function.Injective b :=
  H.comp (Polynomial.C_injective.comp wa)
 let e:Fin 27->Fld:=fun i=>BinaryIRSProfile.domain ⟨i.val,lt_trans i.isLt (by norm_num)⟩
 have A:Function.Injective e:=fun i j wF=>by
  have:=BinaryIRSProfile.domain.injective wF
  exact Fin.ext (by simpa using congrArg Fin.val this)
 let g:Finset (Polynomial (RatFunc K)):=(UniqueFactorizationMonoid.normalizedFactors l).toFinset
 have P:∀ p∈g,(Finset.univ.filter fun j:Fin 27=>p∣f+Polynomial.C (b (e j))*d).card<=1:=by
  intro p hp
  have M:p∈UniqueFactorizationMonoid.normalizedFactors l:=Multiset.mem_toFinset.mp hp
  have wd:Irreducible p:=UniqueFactorizationMonoid.irreducible_of_normalized_factor p M
  have T:p∣l:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors M
  refine Finset.card_le_one.mpr fun I wn O wo => ?_
  by_contra wp
  have G:e I≠e O:=fun h=>wp (A h)
  have ww:p∣f+Polynomial.C (b (e I))*d:=(Finset.mem_filter.mp wn).2
  have wE:p∣f+Polynomial.C (b (e O))*d:=(Finset.mem_filter.mp wo).2
  have wA:p∣Polynomial.C (b (e I-e O))*d:=by
   have h:=dvd_sub ww wE
   have wl:(f+Polynomial.C (b (e I))*d)-(f+Polynomial.C (b (e O))*d) =
     Polynomial.C (b (e I-e O))*d:=by
    rw[map_sub,map_sub];ring
   rwa [wl] at h
  have E:b (e I-e O)≠0:=fun B=>sub_ne_zero.mpr G (r (B.trans (map_zero b).symm))
  have z:p∣d:=by
   rcases wA with ⟨w,hw⟩
   refine⟨Polynomial.C (b (e I-e O))⁻¹*w, ?_⟩
   have h1:=congrArg (Polynomial.C (b (e I-e O))⁻¹ * ·) hw
   simp only[<- mul_assoc,<- map_mul,inv_mul_cancel₀ E,map_one,one_mul] at h1
   rw[h1];ring
  have U:p∣f:=by
   have h:=dvd_sub ww (dvd_mul_of_dvd_right z (Polynomial.C (b (e I))))
   simpa using h
  apply wd.not_isUnit
  apply wy p
  intro k
  rcases(show k=0\/k=1\/k=2\/3<=k by omega) with rfl | rfl | rfl | wK
  ·exact T
  ·exact U
  ·exact z
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero p
 have D:(Finset.univ.filter fun j:Fin 27=>f+Polynomial.C (b (e j))*d=0).card<=1:=by
  refine Finset.card_le_one.mpr fun I wn O wo => ?_
  by_contra wp
  have G:e I≠e O:=fun h=>wp (A h)
  have h1:=(Finset.mem_filter.mp wn).2
  have h2:=(Finset.mem_filter.mp wo).2
  have wk:Polynomial.C (b (e I-e O))*d=0:=by
   have:=congrArg₂ (· - ·) h1 h2
   rw[sub_self] at this
   have wl:(f+Polynomial.C (b (e I))*d)-(f+Polynomial.C (b (e O))*d) =
     Polynomial.C (b (e I-e O))*d:=by rw[map_sub,map_sub];ring
   rwa [wl] at this
  have E:b (e I-e O)≠0:=fun B=>sub_ne_zero.mpr G (r (B.trans (map_zero b).symm))
  exact R ((mul_eq_zero.mp wk).resolve_left (Polynomial.C_ne_zero.mpr E))
 have wg:g.card<=25:=by
  have h1:g.card<=(UniqueFactorizationMonoid.normalizedFactors l).card:=Multiset.toFinset_card_le _
  have h2:(UniqueFactorizationMonoid.normalizedFactors l).card<=l.natDegree:=by
   have wr:=UniqueFactorizationMonoid.prod_normalizedFactors o
   obtain⟨u,hu⟩:=wr
   have Q:((UniqueFactorizationMonoid.normalizedFactors l).prod).natDegree=l.natDegree:=by
    have wI:(u:Polynomial (RatFunc K)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have wz:(UniqueFactorizationMonoid.normalizedFactors l).prod≠0:=fun B =>
     o (by rw[<- hu,B,zero_mul])
    conv_rhs=>rw[<- hu]
    rw[Polynomial.natDegree_mul wz u.ne_zero,wI,add_zero]
   have wB:∀ (m:Multiset (Polynomial (RatFunc K))),
     (∀ p∈m,Irreducible p)->m.card<=m.prod.natDegree:=by
    intro m
    induction m using Multiset.induction_on with
    | empty=>intro _;simp
    | cons a s ih =>
      intro h
      have x:Irreducible a:=h a (Multiset.mem_cons_self a s)
      have N:∀ p∈s,Irreducible p:=fun p hp=>h p (Multiset.mem_cons_of_mem hp)
      have wC:1<=a.natDegree :=
       Nat.pos_of_ne_zero fun B=>x.not_isUnit
        (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree x.ne_zero,B];rfl))
      have wu:s.prod≠0:=Multiset.prod_ne_zero fun B=>(N 0 B).ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul x.ne_zero wu]
      have:=ih N;omega
   exact(wB _ fun p hp=>UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp).trans (le_of_eq Q)
  have h3:l.natDegree=(F.coeff 0).natDegree:=Polynomial.natDegree_map_eq_of_injective H (F.coeff 0)
  omega
 let n:Finset (Fin 27) :=
  (Finset.univ.filter fun j:Fin 27=>f+Polynomial.C (b (e j))*d=0) ∪
  g.biUnion (fun p=>Finset.univ.filter fun j:Fin 27=>p∣f+Polynomial.C (b (e j))*d)
 have wf:n.card<(Finset.univ:Finset (Fin 27)).card:=by
  have h1:n.card<=1+g.card:=by
   calc
    n.card
     <= (Finset.univ.filter fun j:Fin 27=>f+Polynomial.C (b (e j))*d=0).card +
      (g.biUnion (fun p=>Finset.univ.filter fun j:Fin 27=>p∣f+Polynomial.C (b (e j))*d)).card :=
      Finset.card_union_le _ _
    _<=1 + ∑ p∈g,(Finset.univ.filter fun j:Fin 27=>p∣f+Polynomial.C (b (e j))*d).card :=
      Nat.add_le_add D Finset.card_biUnion_le
    _<=1 + ∑ _p∈g,1:=Nat.add_le_add_left (Finset.sum_le_sum P) 1
    _=1+g.card:=by simp
  rw[Finset.card_univ,Fintype.card_fin]
  omega
 have wm:∃ j:Fin 27,j ∉ n:=by
  by_contra we;push Not at we
  have wL:=Finset.card_le_card (show (Finset.univ:Finset (Fin 27))⊆n from fun j _=>we j)
  omega
 obtain⟨j,hj⟩:=wm
 refine⟨J,e j, ?_⟩
 set c:BiPoly K:=F.coeff 1+Polynomial.C (Polynomial.C (v (e j)))*F.coeff 2
 have y:c.map ι=f+Polynomial.C (b (e j))*d:=by
  simp[c,f,d,b,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
 have S:c.map ι≠0:=by
  rw[y];intro B;apply hj
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,B⟩)
 have wc:c≠0:=fun B=>S (by rw[B,Polynomial.map_zero])
 have wv:IsCoprime l (c.map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd (fun h=>o h.1) ?_
  intro p hp wq wG wH
  obtain⟨p',hp'_irr,hp'_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hp wq
  obtain⟨q,hq_mem,hq_assoc⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd o hp'_irr (hp'_dvd.trans wG)
  have W:q∈g:=Multiset.mem_toFinset.mpr hq_mem
  have V:q∣f+Polynomial.C (b (e j))*d:=by
   rw[<- y];exact hq_assoc.symm.dvd.trans (hp'_dvd.trans wH)
  apply hj
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,W,Finset.mem_filter.mpr ⟨Finset.mem_univ _,V⟩⟩)
 refine⟨wc, ?_⟩
 intro ws
 have wt:Polynomial.resultant l (c.map ι) l.natDegree (c.map ι).natDegree=0:=by
  dsimp only[l]
  rw[Polynomial.natDegree_map_eq_of_injective H,Polynomial.natDegree_map_eq_of_injective H,
   Polynomial.resultant_map_map,ws,map_zero]
 exact Polynomial.resultant_ne_zero _ _ wv wt
theorem lNB (Fpoly:ContactPoly (Polynomial Fld))
  (v:Irreducible (adY Fpoly)) (u:Fpoly.natDegree=2)
  (o:Fpoly.coeff 1≠0) (p:Fpoly.coeff 2≠0)
  (n:(Fpoly.coeff 0).natDegree<=25) :
  let w:=Fpoly.coeff 0
  let x:=Fpoly.coeff 1
  let y:=Fpoly.coeff 2
  w≠0/\∃ t:Fld,
   let s:=x+Polynomial.C (Polynomial.C (Polynomial.C t))*y
   s≠0/\Polynomial.resultant w s w.natDegree s.natDegree≠0:=by
 intro w x y
 let e:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have q:Function.Injective e:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have a:Function.Injective (Polynomial.mapRingHom e):=Polynomial.map_injective e q
 have g:Function.Injective (aQ4 (F:=Fld)) :=
  Polynomial.map_injective _ a
 have f:(adY Fpoly).natDegree=2:=by
  rw[adY,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective g,u]
 have b:∀ k,(adY Fpoly).coeff k=(Fpoly.coeff k).map (Polynomial.mapRingHom e):=fun k=>by
  simp only[adY,aQ4,Polynomial.coe_mapRingHom,Polynomial.coeff_map];rfl
 let c:Fld →+* RatFunc Fld:=e.comp Polynomial.C
 have m:Function.Injective c:=q.comp Polynomial.C_injective
 have j:(adY Fpoly).coeff 1≠0:=by
  rw[b 1];exact(Polynomial.map_ne_zero_iff a).mpr o
 have l:(adY Fpoly).coeff 2≠0:=by
  rw[b 2];exact(Polynomial.map_ne_zero_iff a).mpr p
 have h:((adY Fpoly).coeff 0).natDegree<=25:=by
  rw[b 0,Polynomial.natDegree_map_eq_of_injective a];exact n
 obtain⟨hf0_rat,t,hht_rat,hres_rat⟩ :=
  lNC c m (adY Fpoly) v f j l h
 refine⟨fun z=>hf0_rat (by rw[b 0,show Fpoly.coeff 0=0 from z,Polynomial.map_zero]),t, ?_⟩
 set s:BiPoly (Polynomial Fld):=x+Polynomial.C (Polynomial.C (Polynomial.C t))*y
 have d:s.map (Polynomial.mapRingHom e) =
   (adY Fpoly).coeff 1+Polynomial.C (Polynomial.C (c t))*(adY Fpoly).coeff 2:=by
  rw[b 1,b 2]
  simp only[s,x,y,c,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.coe_mapRingHom,RingHom.comp_apply]
 refine⟨fun z=>hht_rat (by rw[<- d,z,Polynomial.map_zero]),fun r=>hres_rat ?_⟩
 rw[b 0,<- d,Polynomial.natDegree_map_eq_of_injective a,
  Polynomial.natDegree_map_eq_of_injective a,Polynomial.resultant_map_map,r,map_zero]
