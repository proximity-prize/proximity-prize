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
open Polynomial  ubi ubw umb
open ucn ukp udo uke
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
noncomputable def AiB (wY:ℕ) (f:Nd A):ℕ:=
 f.support.sup fun j=>(f.coeff j).natDegree+j*wY
lemma urH (wY W:ℕ) (f:Nd A):
  AiB wY f≤W↔∀ j i,(f.coeff j).coeff i≠0→i+j*wY≤W:=by
 unfold AiB;rw[Finset.sup_le_iff]
 constructor
 ·intro h j i hnz
  have hj:j∈f.support:=Polynomial.mem_support_iff.mpr fun h0=>hnz (by simp[h0])
  have hi:i≤(f.coeff j).natDegree:=Polynomial.le_natDegree_of_ne_zero hnz
  have:=h j hj;omega
 ·intro h j hj
  have UA:f.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  exact h j _ (Polynomial.leadingCoeff_ne_zero.mpr UA)
lemma IDf (wY:ℕ) (p:Polynomial A):AiB wY (C p)=p.natDegree:=by
 by_cases hp:p=0
 ·subst hp;simp[AiB]
 ·unfold AiB;rw[Polynomial.support_C hp];simp
theorem GA3 (wY:ℕ) {p q:Nd A} (hp:p≠0) (hq:q≠0):
  AiB wY (p*q)=AiB wY p+AiB wY q:=by
 classical
 apply le_antisymm
 ·rw[urH];intro j i hnz
  rw[Polynomial.coeff_mul,udi] at hnz
  obtain ⟨⟨j1,j2⟩,hjmem,hjnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw[Polynomial.coeff_mul] at hjnz
  obtain ⟨⟨i1,i2⟩,himem,hinz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hjnz
  have hp1:(p.coeff j1).coeff i1≠0:=left_ne_zero_of_mul hinz
  have hq2:(q.coeff j2).coeff i2≠0:=right_ne_zero_of_mul hinz
  have h1:=(urH wY (AiB wY p) p).mp le_rfl j1 i1 hp1
  have h2:=(urH wY (AiB wY q) q).mp le_rfl j2 i2 hq2
  have FKM:j1+j2=j:=Finset.mem_antidiagonal.mp hjmem
  have Fr5:i1+i2=i:=Finset.mem_antidiagonal.mp himem
  have:i+j*wY=(i1+j1*wY)+(i2+j2*wY):=by rw[← Fr5,← FKM];ring
  omega
 ·
  have Bu4:p.support.Nonempty:=Polynomial.support_nonempty.mpr hp
  have C7U:q.support.Nonempty:=Polynomial.support_nonempty.mpr hq
  let S1:=p.support.filter fun j=>(p.coeff j).natDegree+j*wY=AiB wY p
  let S2:=q.support.filter fun j=>(q.coeff j).natDegree+j*wY=AiB wY q
  have hS1:S1.Nonempty:=by
   obtain ⟨j,hj,CfF⟩:=Finset.exists_mem_eq_sup p.support Bu4 (fun j=>(p.coeff j).natDegree+j*wY)
   exact ⟨j,Finset.mem_filter.mpr ⟨hj,CfF.symm⟩⟩
  have hS2:S2.Nonempty:=by
   obtain ⟨j,hj,CfF⟩:=Finset.exists_mem_eq_sup q.support C7U (fun j=>(q.coeff j).natDegree+j*wY)
   exact ⟨j,Finset.mem_filter.mpr ⟨hj,CfF.symm⟩⟩
  let j1:=S1.max' hS1
  let j2:=S2.max' hS2
  have SS:j1∈S1:=Finset.max'_mem S1 hS1
  have Sm:j2∈S2:=Finset.max'_mem S2 hS2
  have jg:j1∈p.support:=(Finset.mem_filter.mp SS).1
  have ji:j2∈q.support:=(Finset.mem_filter.mp Sm).1
  have SW:(p.coeff j1).natDegree+j1*wY=AiB wY p:=(Finset.mem_filter.mp SS).2
  have Sn:(q.coeff j2).natDegree+j2*wY=AiB wY q:=(Finset.mem_filter.mp Sm).2
  let i1:=(p.coeff j1).natDegree
  let i2:=(q.coeff j2).natDegree
  have Uq:((p*q).coeff (j1+j2)).coeff (i1+i2)≠0:=by
   rw[Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   ·rw[Polynomial.coeff_mul,Finset.sum_eq_single (i1,i2)]
    ·exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp jg))
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp ji))
    ·intro ⟨a1,a2⟩ ha UA
     have ACa:a1+a2=i1+i2:=Finset.mem_antidiagonal.mp ha
     by_cases ha1:i1<a1
     ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt ha1,zero_mul]
     ·have ha2:i2<a2:=by
       by_contra hle;apply UA;ext<;>dsimp<;>omega
      rw[Polynomial.coeff_eq_zero_of_natDegree_lt ha2,mul_zero]
    ·intro h;simp at h
   ·intro ⟨b1,b2⟩ hb UA
    have ACa:b1+b2=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro ⟨a1,a2⟩ ha
    have j5:a1+a2=i1+i2:=Finset.mem_antidiagonal.mp ha
    by_cases hp0:(p.coeff b1).coeff a1=0
    ·rw[hp0,zero_mul]
    ·by_cases hq0:(q.coeff b2).coeff a2=0
     ·rw[hq0,mul_zero]
     ·exfalso
      have hw1:=(urH wY (AiB wY p) p).mp le_rfl b1 a1 hp0
      have hw2:=(urH wY (AiB wY q) q).mp le_rfl b2 a2 hq0
      have Bko:(a1+b1*wY)+(a2+b2*wY)=AiB wY p+AiB wY q:=by
       have:(a1+b1*wY)+(a2+b2*wY)=(i1+j1*wY)+(i2+j2*wY):=by
        have h1:a1+a2=i1+i2:=j5
        have h2:b1+b2=j1+j2:=ACa
        calc
         (a1+b1*wY)+(a2+b2*wY)=(a1+a2)+(b1+b2)*wY:=by ring
         _=(i1+i2)+(j1+j2)*wY:=by rw[h1,h2]
         _=(i1+j1*wY)+(i2+j2*wY):=by ring
       rw[this,SW,Sn]
      have FRl:a1+b1*wY=AiB wY p:=by omega
      have FRm:a2+b2*wY=AiB wY q:=by omega
      have Ve:b1∈S1:=by
       refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h=>hp0 (by simp[h]),?_⟩
       have Zq:a1≤(p.coeff b1).natDegree:=Polynomial.le_natDegree_of_ne_zero hp0
       have jr:=(urH wY (AiB wY p) p).mp le_rfl b1 _
        (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp
         (Polynomial.mem_support_iff.mpr fun h=>hp0 (by simp[h]))))
       omega
      have Vn:b2∈S2:=by
       refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h=>hq0 (by simp[h]),?_⟩
       have Zq:a2≤(q.coeff b2).natDegree:=Polynomial.le_natDegree_of_ne_zero hq0
       have jr:=(urH wY (AiB wY q) q).mp le_rfl b2 _
        (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp
         (Polynomial.mem_support_iff.mpr fun h=>hq0 (by simp[h]))))
       omega
      have kb:b1≤j1:=Finset.le_max' S1 b1 Ve
      have kc:b2≤j2:=Finset.le_max' S2 b2 Vn
      exact UA (by ext<;>dsimp<;>omega)
   ·intro h;simp at h
  have hle:=(urH wY (AiB wY (p*q)) (p*q)).mp le_rfl (j1+j2) (i1+i2) Uq
  have LXV:(i1+i2)+(j1+j2)*wY=AiB wY p+AiB wY q:=by
   calc
    (i1+i2)+(j1+j2)*wY=(i1+j1*wY)+(i2+j2*wY):=by ring
    _=AiB wY p+AiB wY q:=by rw[SW,Sn]
  omega
noncomputable def BIh (x0 y0:A) (f:Nd A):ℕ:=by
 classical
 let s:=VZ x0 y0 f
 let A09:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
 exact if h:A09.Nonempty then A09.min' h else 0
lemma uzO (x0 y0:A) (f:Nd A):VZ x0 y0 f=0↔f=0:=by
 constructor
 ·intro h
  have hinv:VZ (-x0) (-y0) (VZ x0 y0 f)=f:=by
   unfold VZ
   rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
    Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp]
   have hC:(Polynomial.compRingHom (C (-x0)+X)) (C y0)=C y0:=by
    simp[Polynomial.compRingHom]
   rw[hC,show C (C y0)+(C (C (-y0))+X)=X by rw[← add_assoc,← map_add,← map_add];simp,
    Polynomial.comp_X,Polynomial.map_map]
   have hcomp:(Polynomial.compRingHom (C (-x0)+X)).comp (Polynomial.compRingHom (C x0+X))=
     RingHom.id (Polynomial A):=by
    ext
    ·simp[Polynomial.compRingHom]
    ·simp[Polynomial.compRingHom]
   rw[hcomp,Polynomial.map_id]
  rw[h] at hinv
  have h0:VZ (-x0) (-y0) (0:Nd A)=0:=by unfold VZ;simp
  rw[h0] at hinv;exact hinv.symm
 ·rintro rfl;unfold VZ;simp
lemma um7 (x0 y0:A) (f:Nd A):BR8 x0 y0 f (BIh x0 y0 f):=by
 classical
 intro i j hij
 by_contra hnz
 let s:=VZ x0 y0 f
 let A09:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
 have AEr:i+j∈A09:=Finset.mem_biUnion.mpr ⟨j,
  Polynomial.mem_support_iff.mpr fun h0=>hnz (by change (s.coeff j).coeff i=0;rw[h0,Polynomial.coeff_zero]),
  Finset.mem_image.mpr ⟨i,Polynomial.mem_support_iff.mpr hnz,rfl⟩⟩
 have UA:A09.Nonempty:=⟨i+j,AEr⟩
 have hbm:BIh x0 y0 f=A09.min' UA:=by unfold BIh;simp only[A09,s,UA,↓reduceDIte]
 have hle:A09.min' UA≤ i+j:=Finset.min'_le A09 (i+j) AEr
 omega
lemma G2U (x0 y0:A) {f:Nd A} (hf:f≠0) {m:ℕ}
  (hm:BR8 x0 y0 f m):m≤BIh x0 y0 f:=by
 classical
 let s:=VZ x0 y0 f
 have hs:s≠0:=fun h=>hf ((uzO x0 y0 f).mp h)
 obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
 obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
 let A09:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
 have UA:A09.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
 have hbm:BIh x0 y0 f=A09.min' UA:=by unfold BIh;simp only[A09,s,UA,↓reduceDIte]
 rw[hbm]
 apply Finset.le_min';intro d hd
 rcases Finset.mem_biUnion.mp hd with ⟨j',hj',hi'⟩
 rcases Finset.mem_image.mp hi' with ⟨i',hi'm,rfl⟩
 by_contra hlt;push Not at hlt
 exact Polynomial.mem_support_iff.mp hi'm (hm i' j' hlt)
lemma JiX (x0 y0:A) (f g:Nd A) (mf mg:ℕ)
  (hf:BR8 x0 y0 f mf) (hg:BR8 x0 y0 g mg):
  BR8 x0 y0 (f*g) (mf+mg):=by
 intro i j hij
 rw[ukZ,Polynomial.coeff_mul,udi]
 apply Finset.sum_eq_zero;intro ⟨j1,j2⟩ hj
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero;intro ⟨i1,i2⟩ hi
 have FKM:j1+j2=j:=Finset.mem_antidiagonal.mp hj
 have Fr5:i1+i2=i:=Finset.mem_antidiagonal.mp hi
 by_cases h1:i1+j1<mf
 ·rw[hf i1 j1 h1,zero_mul]
 ·rw[hg i2 j2 (by omega),mul_zero]
end BiPolyAlgebra
end
section
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
theorem GSr (x0 y0:A) {f g:Nd A} (hf:f≠0) (hg:g≠0):
  BIh x0 y0 (f*g)=BIh x0 y0 f+BIh x0 y0 g:=by
 classical
 apply le_antisymm
 ·
  let sf:=VZ x0 y0 f
  let sg:=VZ x0 y0 g
  have hsf:sf≠0:=fun h=>hf ((uzO x0 y0 f).mp h)
  have hsg:sg≠0:=fun h=>hg ((uzO x0 y0 g).mp h)
  let mf:=BIh x0 y0 f
  let mg:=BIh x0 y0 g
  have GTh:∀ (s:Nd A) (hs:s≠0) (m:ℕ),
    (∀ i j,i+j<m→(s.coeff j).coeff i=0)→
    (∃ i j,i+j=m∧(s.coeff j).coeff i≠0)→
    ∃ j0,j0≤m∧(s.coeff j0).coeff (m-j0)≠0∧
     ∀ j'<j0,(s.coeff j').coeff (m-j')=0:=by
   intro s _ m _ hex
   let Js:=(Finset.range (m+1)).filter fun j=>(s.coeff j).coeff (m-j)≠0
   have hJs:Js.Nonempty:=by
    obtain ⟨i,j,hij,hnz⟩:=hex
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [show m-j=i by omega]⟩⟩
   let j0:=Js.min' hJs
   have hj0:=Finset.mem_filter.mp (Finset.min'_mem Js hJs)
   refine ⟨j0,by have:=Finset.mem_range.mp hj0.1;omega,hj0.2,fun j' hj'=>?_⟩
   by_contra hnz
   have AEr:j'∈Js:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=Finset.mem_range.mp hj0.1;omega),hnz⟩
   have:=Finset.min'_le Js j' AEr;omega
  have IuG:∃ i j,i+j=mf∧(sf.coeff j).coeff i≠0:=by
   let A09:=sf.support.biUnion fun j=>(sf.coeff j).support.image fun i=>i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hsf
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have UA:A09.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have hbm:mf=A09.min' UA:=by dsimp[mf];unfold BIh;simp only[A09,sf,UA,↓reduceDIte]
   have AEr:A09.min' UA∈A09:=Finset.min'_mem A09 UA
   rcases Finset.mem_biUnion.mp AEr with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans hbm.symm,Polynomial.mem_support_iff.mp hi'm⟩
  have IuH:∃ i j,i+j=mg∧(sg.coeff j).coeff i≠0:=by
   let A09:=sg.support.biUnion fun j=>(sg.coeff j).support.image fun i=>i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hsg
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have UA:A09.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have hbm:mg=A09.min' UA:=by dsimp[mg];unfold BIh;simp only[A09,sg,UA,↓reduceDIte]
   have AEr:A09.min' UA∈A09:=Finset.min'_mem A09 UA
   rcases Finset.mem_biUnion.mp AEr with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans hbm.symm,Polynomial.mem_support_iff.mp hi'm⟩
  obtain ⟨j1,hj1_le,hj1_nz,hj1_min⟩:=GTh sf hsf mf (um7 x0 y0 f) IuG
  obtain ⟨j2,hj2_le,hj2_nz,hj2_min⟩:=GTh sg hsg mg (um7 x0 y0 g) IuH
  have Ilv:((VZ x0 y0 (f*g)).coeff (j1+j2)).coeff ((mf-j1)+(mg-j2))≠0:=by
   rw[ukZ,Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   ·rw[Polynomial.coeff_mul,Finset.sum_eq_single (mf-j1,mg-j2)]
    ·exact mul_ne_zero hj1_nz hj2_nz
    ·intro ⟨i1,i2⟩ hi UA
     have ACa:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
     by_cases h1:i1+j1<mf
     ·rw[um7 x0 y0 f i1 j1 h1,zero_mul]
     ·have h2:i2+j2<mg:=by by_contra hge;apply UA;ext<;>dsimp<;>omega
      rw[um7 x0 y0 g i2 j2 h2,mul_zero]
    ·intro h;simp at h
   ·intro ⟨b1,b2⟩ hb UA
    have ACa:b1+b2=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro ⟨i1,i2⟩ hi
    have O9Q:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
    by_cases h1:i1+b1<mf
    ·rw[um7 x0 y0 f i1 b1 h1,zero_mul]
    ·by_cases h2:i2+b2<mg
     ·rw[um7 x0 y0 g i2 b2 h2,mul_zero]
     ·have FRl:i1=mf-b1:=by omega
      have FRm:i2=mg-b2:=by omega
      by_cases hb1:b1<j1
      ·rw[FRl,hj1_min b1 hb1,zero_mul]
      ·have hb2:b2<j2:=by by_contra hge;apply UA;ext<;>dsimp<;>omega
       rw[FRm,hj2_min b2 hb2,mul_zero]
   ·intro h;simp at h
  by_contra hgt;push Not at hgt
  exact Ilv (um7 x0 y0 (f*g) ((mf-j1)+(mg-j2)) (j1+j2) (by omega))
 ·exact G2U x0 y0 (mul_ne_zero hf hg)
   (JiX x0 y0 f g _ _ (um7 x0 y0 f) (um7 x0 y0 g))
lemma JiY [CharP A 2] (x0 y0:A) (g:Nd A)
  (Dbn:∀ j i,(g.coeff j).coeff i≠0→i % 2=0∧j % 2=0):
  BIh x0 y0 g % 2=0:=by
 classical
 have Ie3:∀ j i,((VZ x0 y0 g).coeff j).coeff i≠0→i % 2=0∧j % 2=0:=by
  have GYd:∀ u v:Polynomial A,(u+v) ^ 2=u ^ 2+v ^ 2:=by
   intro u v
   have h2:(2:Polynomial A)=0:=CharTwo.two_eq_zero
   calc
    (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
    _=u ^ 2+v ^ 2:=by rw[h2];ring
  have GYe:∀ u v:Nd A,(u+v) ^ 2=u ^ 2+v ^ 2:=by
   intro u v
   have h2:(2:Nd A)=0:=CharTwo.two_eq_zero
   calc
    (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
    _=u ^ 2+v ^ 2:=by rw[h2];ring
  have GTj:∀ (c:A) (a b:ℕ) (j i:ℕ),
    ((VZ x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff j).coeff i≠0→
    i % 2=0∧j % 2=0:=by
   intro c a b j i hnz
   unfold VZ at hnz
   rw[Polynomial.map_monomial,Polynomial.coe_compRingHom] at hnz
   dsimp only at hnz
   rw[Polynomial.monomial_comp,Polynomial.monomial_comp] at hnz
   have hX2:(C x0+X:Polynomial A) ^ (2*a)=(C (x0 ^ 2)+X ^ 2) ^ a:=by
    rw[pow_mul,GYd,map_pow]
   have hY2:(C (C y0)+X:Nd A) ^ (2*b)=(C (C (y0 ^ 2))+X ^ 2) ^ b:=by
    rw[pow_mul,GYe,map_pow,map_pow]
   rw[hX2,hY2,add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,
    udi,udi] at hnz
   obtain ⟨l,_,hlnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   by_contra hnot
   have IdH:∀ (u:Polynomial A) (k m:ℕ),
     (∀ r,u.coeff r≠0→ r % 2=0)→
     (((C u*((C (C (y0 ^ 2)) ^ k*(X ^ 2) ^ m)*(Nat.choose b k:Nd A))).coeff j).coeff i=0):=by
    intro u k m hu
    have h1:C u*((C (C (y0 ^ 2)) ^ k*(X ^ 2) ^ m)*(Nat.choose b k:Nd A))=
      C (u*C (y0 ^ 2) ^ k*(Nat.choose b k:Polynomial A))*X ^ (2*m):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul];ring
    rw[h1,Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjm
    ·rw[mul_assoc,← map_pow C,← map_natCast C,← map_mul C,Polynomial.coeff_mul_C]
     by_cases hi_ev:i % 2=0
     ·exfalso;exact hnot ⟨hi_ev,by omega⟩
     ·have:u.coeff i=0:=by by_contra h;exact hi_ev (hu i h)
      rw[this,zero_mul]
    ·simp
   have Iun:∀ r,(C c*∑ m∈Finset.range (a+1),C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0→
     r % 2=0:=by
    intro r hr
    rw[Polynomial.coeff_C_mul,udi] at hr
    have GWn:∑ m∈Finset.range (a+1),(C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0:=
     right_ne_zero_of_mul hr
    obtain ⟨m,_,hm⟩:=Finset.exists_ne_zero_of_sum_ne_zero GWn
    have hm':C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)=
      C ((x0 ^ 2) ^ m*(Nat.choose a m:A))*X ^ (2*(a-m)):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul];ring
    rw[hm',Polynomial.coeff_C_mul_X_pow] at hm
    split_ifs at hm with hrm
    ·omega
    ·exact absurd rfl hm
   have hzero:=IdH _ l (b-l) Iun
   rw[Finset.mul_sum] at hzero
   exact hlnz hzero
  intro j i hnz
  have A6X:g=∑ b∈g.support,∑ a∈(g.coeff b).support,
    Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a)):=by
   conv_lhs=>rw[g.as_sum_support]
   apply Finset.sum_congr rfl;intro b _
   conv_lhs=>rw[(g.coeff b).as_sum_support]
   rw[map_sum]
  have GWl:VZ x0 y0 g=∑ b∈g.support,∑ a∈(g.coeff b).support,
    VZ x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a))):=by
   conv_lhs=>rw[A6X]
   unfold VZ;simp only[Polynomial.map_sum,Polynomial.sum_comp]
  rw[GWl,udi,udi] at hnz
  obtain ⟨b,hb,hbnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw[udi,udi] at hbnz
  obtain ⟨a,ha,hanz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hbnz
  have D7M:=Dbn b a (Polynomial.mem_support_iff.mp ha)
  have hb2:b=2*(b/2):=by omega
  have ha2:a=2*(a/2):=by omega
  rw[hb2,ha2] at hanz
  exact GTj _ (a/2) (b/2) j i hanz
 by_cases hg:g=0
 ·subst hg;simp[BIh,VZ]
 ·let s:=VZ x0 y0 g
  have hs:s≠0:=fun h=>hg ((uzO x0 y0 g).mp h)
  let A09:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
  obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
  obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
  have UA:A09.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
  have hbm:BIh x0 y0 g=A09.min' UA:=by unfold BIh;simp only[A09,s,UA,↓reduceDIte]
  rw[hbm]
  have AEr:=Finset.min'_mem A09 UA
  rcases Finset.mem_biUnion.mp AEr with ⟨j',_,hi'⟩
  rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
  have D7M:=Ie3 j' i' (Polynomial.mem_support_iff.mp hi'm)
  omega
end BiPolyAlgebra
section KerDResultants
theorem G4E {R:Type*} [CommRing R] [IsDomain R]
  (f g q:R[X]) (df dg:ℕ)
  (hf:f.natDegree≤df) (k9:(f+q*g).natDegree≤df) (hg:g.natDegree=dg):
  Polynomial.resultant (f+q*g) g df dg=Polynomial.resultant f g df dg:=by
 by_cases hg0:g=0
 ·subst hg0;simp
 let K:=FractionRing R
 have hRK:Function.Injective (algebraMap R K):=IsFractionRing.injective R K
 let gK:K[X]:=g.map (algebraMap R K)
 let L:=gK.SplittingField
 have hKL:Function.Injective (algebraMap K L):=(algebraMap K L).injective
 let φ:R→+*L:=(algebraMap K L).comp (algebraMap R K)
 have hφ:Function.Injective φ:=hKL.comp hRK
 apply hφ
 rw[← Polynomial.resultant_map_map,← Polynomial.resultant_map_map]
 have HUj:(f+q*g).map φ=f.map φ+q.map φ*g.map φ:=by
  rw[Polynomial.map_add,Polynomial.map_mul]
 rw[HUj]
 have Zh:g.map φ≠0:=(Polynomial.map_ne_zero_iff hφ).mpr hg0
 have Xb:(g.map φ).natDegree=dg:=by rw[Polynomial.natDegree_map_eq_of_injective hφ,hg]
 have Re:(g.map φ).Splits:=by
  have heq:g.map φ=gK.map (algebraMap K L):=by simp[φ,gK,Polynomial.map_map]
  rw[heq];exact Polynomial.SplittingField.splits gK
 have C1O:g.map φ=C (g.map φ).leadingCoeff*((g.map φ).roots.map fun r=>X-C r).prod:=
  Re.eq_prod_roots
 have Nz:(g.map φ).roots.card=dg:=by
  rw[← Xb];exact Re.natDegree_eq_card_roots.symm
 have Pq:∀ (p:L[X]),p.natDegree≤df→
   Polynomial.resultant p (g.map φ) df dg=
    (g.map φ).leadingCoeff ^ df*(((-1:L) ^ df) ^ dg*((g.map φ).roots.map fun r=>p.eval r).prod):=by
  intro p hp
  have UR:∀ (S:Multiset L),
    Polynomial.resultant p (S.map fun r=>X-C r).prod df S.card=
     ((-1:L) ^ df) ^ S.card*(S.map fun r=>p.eval r).prod:=by
   intro S
   induction S using Multiset.induction_on with
   | empty=>simp[Polynomial.resultant_one_right]
   | cons r T ih=>
     rw[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons]
     have Ilg:(T.map fun a=>X-C a).prod.natDegree=T.card:=by
      rw[Polynomial.natDegree_multiset_prod]
      ·simp
      ·intro h0;rcases Multiset.mem_map.mp h0 with ⟨a,_,ha⟩;exact Polynomial.X_sub_C_ne_zero a ha
     have ft:(X-C r:L[X]).natDegree=1:=Polynomial.natDegree_X_sub_C r
     rw[show T.card+1=(X-C r:L[X]).natDegree+(T.map fun a=>X-C a).prod.natDegree by omega,
      Polynomial.resultant_mul_right p (X-C r) _ df hp,ft,Ilg,
      Polynomial.resultant_X_sub_C_right p df r hp,ih,pow_add,pow_one]
     ring
  conv_lhs=>rw[C1O]
  have Oi0:((g.map φ).roots.map fun r=>X-C r).prod.natDegree=dg:=by
   rw[Polynomial.natDegree_multiset_prod,← Nz]
   ·simp
   ·intro h0;rcases Multiset.mem_map.mp h0 with ⟨a,_,ha⟩;exact Polynomial.X_sub_C_ne_zero a ha
  rw[Polynomial.resultant_C_mul_right,
   ← Nz,UR (g.map φ).roots]
 rw[Pq (f.map φ+q.map φ*g.map φ) (by rw[← HUj];exact Polynomial.natDegree_map_le.trans k9),
  Pq (f.map φ) (Polynomial.natDegree_map_le.trans hf)]
 refine congrArg (fun m:Multiset L=>(g.map φ).leadingCoeff ^ df*(((-1) ^ df) ^ dg*m.prod)) ?_
 apply Multiset.map_congr rfl;intro r hr
 have D25:(g.map φ).eval r=0:=(Polynomial.mem_roots Zh).mp hr
 simp[Polynomial.eval_add,Polynomial.eval_mul,D25]
theorem u8Z {F:Type*} [Field F]
  (f g:Nd F) (kx:f≠0) (ky:g≠0)
  (BHW:IsRelPrime (f.map (algebraMap (Polynomial F) (RatFunc F)))
   (g.map (algebraMap (Polynomial F) (RatFunc F)))):
  Polynomial.resultant f g f.natDegree g.natDegree≠0:=by
 classical
 let ψ:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hψ:Function.Injective ψ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 intro h0
 have k8:Polynomial.resultant (f.map ψ) (g.map ψ) (f.map ψ).natDegree (g.map ψ).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective hψ,Polynomial.natDegree_map_eq_of_injective hψ,
   Polynomial.resultant_map_map,h0,map_zero]
 have j6:IsCoprime (f.map ψ) (g.map ψ):=by
  obtain ⟨u,hu⟩:=BHW (EuclideanDomain.gcd_dvd_left (f.map ψ) (g.map ψ))
   (EuclideanDomain.gcd_dvd_right (f.map ψ) (g.map ψ))
  refine ⟨EuclideanDomain.gcdA (f.map ψ) (g.map ψ)*↑u⁻¹,
      EuclideanDomain.gcdB (f.map ψ) (g.map ψ)*↑u⁻¹,?_⟩
  have CAi:=EuclideanDomain.gcd_eq_gcd_ab (f.map ψ) (g.map ψ)
  rw[← hu] at CAi
  calc
   EuclideanDomain.gcdA (f.map ψ) (g.map ψ)*↑u⁻¹*f.map ψ+
     EuclideanDomain.gcdB (f.map ψ) (g.map ψ)*↑u⁻¹*g.map ψ
    =(f.map ψ*EuclideanDomain.gcdA (f.map ψ) (g.map ψ)+
      g.map ψ*EuclideanDomain.gcdB (f.map ψ) (g.map ψ))*↑u⁻¹:=by ring
   _=↑u*↑u⁻¹:=by rw[← CAi]
   _=1:=Units.mul_inv u
 exact Polynomial.resultant_ne_zero (f.map ψ) (g.map ψ) j6 k8
lemma u4L {R:Type*} [CommRing R] (f:R[X])
  (Dbn:∀ j,j % 2=1→f.coeff j=0):
  ∃ g:R[X],f=Polynomial.expand R 2 g∧2*g.natDegree≤f.natDegree∧
   (∀ j,g.coeff j=f.coeff (2*j)):=by
 let g:R[X]:=∑ j∈Finset.range (f.natDegree/2+1),Polynomial.monomial j (f.coeff (2*j))
 have Gpy:∀ j,g.coeff j=f.coeff (2*j):=by
  intro j
  dsimp[g];rw[udi]
  by_cases hj:j<f.natDegree/2+1
  ·rw[Finset.sum_eq_single j]
   ·simp
   ·intro k _ UA;simp[Polynomial.coeff_monomial,UA]
   ·intro h;exact absurd (Finset.mem_range.mpr hj) h
  ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro k hk;have:=Finset.mem_range.mp hk;simp[Polynomial.coeff_monomial,show k≠j by omega]
 have DSz:f=Polynomial.expand R 2 g:=by
  ext n
  rw[Polynomial.coeff_expand (by norm_num:0<2)]
  by_cases h2:2∣n
  ·rw[if_pos h2,Gpy,show 2*(n/2)=n by omega]
  ·rw[if_neg h2];exact Dbn n (by omega)
 have AOH:2*g.natDegree≤f.natDegree:=by
  have:g.natDegree≤f.natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   rw[Gpy];exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  omega
 exact ⟨g,DSz,AOH,Gpy⟩
lemma Jrh {F:Type*} [Field F] [CharP F 2] (x0 y0:F) (g0:Nd F):
  VZ x0 y0 (Polynomial.expand (Polynomial F) 2 g0)=
   Polynomial.expand (Polynomial F) 2
    ((g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)):=by
 unfold VZ
 have h2:(C (C y0)+X:Nd F) ^ 2=C (C (y0 ^ 2))+X ^ 2:=by
  have jw:(2:Nd F)=0:=CharTwo.two_eq_zero
  calc
   (C (C y0)+X:Nd F) ^ 2=C (C y0) ^ 2+2*C (C y0)*X+X ^ 2:=by ring
   _=C (C (y0 ^ 2))+X ^ 2:=by rw[jw,map_pow,map_pow];ring
 induction g0 using Polynomial.induction_on' with
 | add a b ha hb=>rw[map_add,Polynomial.map_add,Polynomial.add_comp,ha,hb,Polynomial.map_add,Polynomial.add_comp,map_add]
 | monomial n c=>
   rw[Polynomial.expand_monomial,Polynomial.map_monomial,Polynomial.map_monomial,
    Polynomial.monomial_comp,Polynomial.monomial_comp,
    map_mul,map_pow,Polynomial.expand_C,map_add,Polynomial.expand_C,Polynomial.expand_X,
    mul_comm n 2,pow_mul,h2]
lemma Jjr {F:Type*} [Field F] (y0:F) (p:Nd F) (n:ℕ)
  (hpn:p.natDegree≤n):(p.comp (C (C y0)+X)).coeff n=p.coeff n:=by
 conv_lhs=>rw[p.as_sum_range' (n+1) (by omega)]
 rw[Polynomial.sum_comp,udi,Finset.sum_eq_single n]
 ·rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul,add_comm,add_pow,
   udi,Finset.sum_eq_single n]
  ·simp[Polynomial.coeff_X_pow]
  ·intro l _ UA
   have:X ^ l*(C (C y0):Nd F) ^ (n-l)*(Nat.choose n l:Nd F)=
     C (C (y0 ^ (n-l)*(Nat.choose n l:F)))*X ^ l:=by
    simp only[map_mul,map_pow,map_natCast];ring
   rw[this,Polynomial.coeff_C_mul_X_pow,if_neg UA.symm]
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro m hm UA
  have hlt:m<n:=by have:=Finset.mem_range.mp hm;omega
  rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul]
  have AOH:((C (C y0)+X:Nd F) ^ m).natDegree≤m:=
   Polynomial.natDegree_pow_le.trans (by
    have:(C (C y0)+X:Nd F).natDegree≤1:=
     (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith only[this])
  rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=(C (C y0)+X:Nd F) ^ m) (by omega),mul_zero]
 ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
theorem SNh {F:Type*} [Field F] [CharP F 2] {wY Mg k:ℕ} (hwY:0<wY)
  (x0 y0:F) (WZ:UK wY Mg 1→F)
  (Amv:AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF x0 y0 e.1) k):
  let XB:Wa F:=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  let d0:=(XB.coeff 0).natDegree
  let d1:=(XB.coeff 1).natDegree
  let dp:=max d0 (d1+1)
  2≤d1→
  (X-C x0) ^ utu d0 d1 k∣
   (XB.coeff 1).leadingCoeff ^ (dp-d0)*
    Polynomial.resultant (XB.coeff 0) (XB.coeff 1) d0 d1:=by
 intro XB d0 d1 dp hd1
 by_cases hk0:k=0
 ·subst hk0;simp[utu]
 have jk:(k==0)=false:=beq_false_of_ne hk0
 have Yn:(d1/2==0)=false:=beq_false_of_ne (by omega)
 unfold utu
 simp only[jk,Yn,Bool.false_eq_true,↓reduceIte,FWn]
 have MP:∀ (a b:ℕ) (R:Polynomial F),
   (X-C x0) ^ a∣R→(X-C x0) ^ b∣R→(X-C x0) ^ max a b∣R:=by
  intro a b R ha hb;rcases le_total a b with h | h
  ·rwa [Nat.max_eq_right h]
  ·rwa [Nat.max_eq_left h]
 apply MP
 ·
  obtain ⟨_,EeE⟩:=G2T hwY x0 y0 WZ Amv
  obtain ⟨Pe,Po,hdecomp,N2,hPo_d,_,_,hP_ord⟩:=SNi hwY x0 y0 WZ Amv
  have Rh:∀ j,j % 2=1→(VZ x0 y0 (XB.coeff 1)).coeff j=0:=by
   have jK:∀ j,j % 2=1→(XB.coeff 1).coeff j=0:=by
    intro j hj
    dsimp[XB];rw[udi,udi]
    apply Finset.sum_eq_zero;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
    have hm:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
    unfold ucS cC cR cY cX;dsimp only
    rcases (show (k1=0∧r1=0)∨(k1=1∧r1=0)∨(k1=0∧r1=1) by omega) with
     ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·rw[pow_zero,pow_zero,one_mul,one_mul,
      show C (C (C (WZ ⟨(0,0,b1,a1),he⟩)))*((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1)=
       C (C (C (WZ ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
       simp only[map_mul,map_pow];ring,
      Polynomial.coeff_C,if_neg (by omega),Polynomial.coeff_zero]
    ·rw[pow_one,pow_zero,mul_one,
      show C (C (C (WZ ⟨(1,0,b1,a1),he⟩)))*(X*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1)=
       C (C (C (WZ ⟨(1,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)*X by
       simp only[map_mul,map_pow];ring,
      Polynomial.coeff_C_mul_X,if_pos rfl,
      show C (C (WZ ⟨(1,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=
       C (C (WZ ⟨(1,0,b1,a1),he⟩)*(X ^ 2) ^ a1)*X ^ (2*b1) by
       simp only[map_mul,map_pow,pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
    ·rw[pow_zero,pow_one,one_mul,
      show C (C (C (WZ ⟨(0,1,b1,a1),he⟩)))*((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1)=
       C (C (C (WZ ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)+
       C (C (C (WZ ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)*X by
       simp only[map_mul,map_pow,map_add];ring,
      Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
      Polynomial.coeff_C_mul_X,if_pos rfl,
      show C (C (WZ ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=
       C (C (WZ ⟨(0,1,b1,a1),he⟩)*X*(X ^ 2) ^ a1)*X ^ (2*b1) by
       simp only[map_mul,map_pow,pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   obtain ⟨g0,hg0_eq,_,_⟩:=u4L (XB.coeff 1) jK
   have K9:VZ x0 y0 (XB.coeff 1)=
     Polynomial.expand (Polynomial F) 2
      ((g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)):=by
    rw[hg0_eq,Jrh]
   intro j hj
   rw[K9,Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
  have Onj:d1 % 2=0:=by
   have A92:XB.coeff 1≠0:=by intro h0;simp[d1,h0] at hd1
   have YT:(VZ x0 y0 (XB.coeff 1)).natDegree=d1:=by
    unfold VZ
    have hlc:((XB.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree=d1:=by
     apply Polynomial.natDegree_map_eq_of_injective
     intro p q hpq
     have:=congrArg (fun r=>r.comp (X-C x0)) hpq
     simpa [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
    have hcomp:∀ (p:Nd F) (c:Polynomial F),(p.comp (C c+X)).natDegree=p.natDegree:=by
     intro p c
     apply le_antisymm
     ·refine Polynomial.natDegree_comp_le.trans ?_
      have h1:(C c+X:Nd F).natDegree≤1:=
       (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith only[h1]
     ·have C7P:((p.comp (C c+X)).comp (C (-c)+X)).natDegree=p.natDegree:=by
       rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
        show C c+(C (-c)+X)=X by rw[← add_assoc,← map_add,add_neg_cancel,map_zero,zero_add],
        Polynomial.comp_X]
      rw[← C7P]
      refine Polynomial.natDegree_comp_le.trans ?_
      have h1:(C (-c)+X:Nd F).natDegree≤1:=
       (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith only[h1]
    rw[hcomp,hlc]
   by_contra A1z
   have hnz:(VZ x0 y0 (XB.coeff 1)).coeff d1≠0:=by
    rw[← YT];exact Polynomial.leadingCoeff_ne_zero.mpr
     (fun h=>A92 ((uzO x0 y0 _).mp h))
   exact hnz (Rh d1 (by omega))
  obtain ⟨g1,hg1_eq,_,hg1_c⟩:=u4L (VZ x0 y0 (XB.coeff 1)) Rh
  have L7:(VZ x0 y0 (XB.coeff 1)).natDegree=d1:=by
   have A92:XB.coeff 1≠0:=by intro h0;simp[d1,h0] at hd1
   unfold VZ
   have hinj:Function.Injective (Polynomial.compRingHom (C x0+X):Polynomial F→+*Polynomial F):=by
    intro p q hpq;have:=congrArg (fun r=>r.comp (X-C x0)) hpq
    simpa [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
   have h1:((XB.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree=d1:=
    Polynomial.natDegree_map_eq_of_injective hinj _
   have hcomp:∀ (p:Nd F) (c:Polynomial F),(p.comp (C c+X)).natDegree=p.natDegree:=by
    intro p c;apply le_antisymm
    ·refine Polynomial.natDegree_comp_le.trans ?_
     have h2:(C c+X:Nd F).natDegree≤1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[h2]
    ·have hb:((p.comp (C c+X)).comp (C (-c)+X)).natDegree=p.natDegree:=by
      rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
       show C c+(C (-c)+X)=X by rw[← add_assoc,← map_add,add_neg_cancel,map_zero,zero_add],
       Polynomial.comp_X]
     rw[← hb];refine Polynomial.natDegree_comp_le.trans ?_
     have h2:(C (-c)+X:Nd F).natDegree≤1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[h2]
   rw[hcomp,h1]
  have K4:g1.natDegree=d1/2:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← hg1_eq,L7] at h2;omega
  have LC:upY 2 (2*k-1) g1:=by
   intro j;rw[hg1_c j]
   simpa only [one_mul] using (u6K x0 y0 (XB.coeff 1) (2*k-1)).mp EeE (2*j)
  have LP:2*Pe.natDegree≤dp:=by dsimp[dp,d0,d1,XB] at*;omega
  have N5:2*Po.natDegree+1≤dp:=by dsimp[dp,d0,d1,XB] at*;omega
  have MZ:Polynomial.resultant (VZ x0 y0 (XB.coeff 0)*C X+VZ x0 y0 (XB.coeff 1)*X)
    (VZ x0 y0 (XB.coeff 1)) dp d1=
    Polynomial.resultant (Pe ^ 2+X*Po ^ 2) g1 dp (d1/2):=by
   conv_lhs=>rw[hdecomp,hg1_eq,show d1=2*(d1/2) by omega]
   exact JrP Pe Po g1 dp (d1/2) LP N5 K4
  have Lo:(VZ x0 y0 (XB.coeff 0)).natDegree≤d0:=by
   unfold VZ;refine Polynomial.natDegree_comp_le.trans ?_
   have hm:((XB.coeff 0).map (Polynomial.compRingHom (C x0+X))).natDegree≤d0:=Polynomial.natDegree_map_le
   have hX:(C (C y0)+X:Nd F).natDegree≤1:=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   nlinarith only[hm,hX]
  have Mc:Polynomial.resultant (VZ x0 y0 (XB.coeff 0)*C X+VZ x0 y0 (XB.coeff 1)*X)
    (VZ x0 y0 (XB.coeff 1)) dp d1=
    X ^ d1*(VZ x0 y0 (XB.coeff 1)).leadingCoeff ^ (dp-d0)*
     Polynomial.resultant (VZ x0 y0 (XB.coeff 0)) (VZ x0 y0 (XB.coeff 1)) d0 d1:=by
   have Dm5:(VZ x0 y0 (XB.coeff 0)*C X).natDegree≤dp:=by
    refine Polynomial.natDegree_mul_le.trans ?_;simp only[Polynomial.natDegree_C,add_zero]
    exact Lo.trans (le_max_left _ _)
   have DaA:(VZ x0 y0 (XB.coeff 0)*C X+X*VZ x0 y0 (XB.coeff 1)).natDegree≤dp:=by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le Dm5 ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have:(X:Nd F).natDegree=1:=Polynomial.natDegree_X
    rw[this,L7];dsimp[dp];omega
   have Dbq:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs=>
    rw[mul_comm (VZ x0 y0 (XB.coeff 1)) X,
     G4E _ _ X dp d1 Dm5 DaA L7,
     mul_comm (VZ x0 y0 (XB.coeff 0)) (C X),
     Polynomial.resultant_C_mul_left,
     show dp=d0+(dp-d0) by dsimp[dp];omega,
     Polynomial.resultant_add_left_deg _ _ d0 d1 (dp-d0) Lo,
     show (VZ x0 y0 (XB.coeff 1)).coeff d1=(VZ x0 y0 (XB.coeff 1)).leadingCoeff by
      rw[Polynomial.leadingCoeff,L7],
     Dbq,one_pow,one_mul]
   ring
  have K5:X ^ uk7 dp (4*k+2) (d1/2) (2*k-1) 2∣
    Polynomial.resultant (Pe ^ 2+X*Po ^ 2) g1 dp (d1/2):=by
   apply IDD X (Pe ^ 2+X*Po ^ 2) g1 dp (4*k+2) (d1/2) (2*k-1) 2
   ·refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·exact Polynomial.natDegree_pow_le.trans LP
    ·refine Polynomial.natDegree_mul_le.trans ?_
     rw[Polynomial.natDegree_X]
     have:=Polynomial.natDegree_pow_le (p:=Po) (n:=2)
     omega
   ·exact le_of_eq K4
   ·exact hP_ord
   ·exact LC
  rw[← MZ,Mc] at K5
  have L9:X ^ (uk7 dp (4*k+2) (d1/2) (2*k-1) 2-2*(d1/2))∣
    (VZ x0 y0 (XB.coeff 1)).leadingCoeff ^ (dp-d0)*
     Polynomial.resultant (VZ x0 y0 (XB.coeff 0)) (VZ x0 y0 (XB.coeff 1)) d0 d1:=by
   have HZ9:2*(d1/2)=d1:=by omega
   rw[HZ9]
   by_cases hle:d1≤uk7 dp (4*k+2) (d1/2) (2*k-1) 2
   ·have A4x:(X:Polynomial F) ^ uk7 dp (4*k+2) (d1/2) (2*k-1) 2=
      (X:Polynomial F) ^ d1*(X:Polynomial F) ^ (uk7 dp (4*k+2) (d1/2) (2*k-1) 2-d1):=by
     rw[← pow_add,Nat.add_sub_of_le hle]
    rw[A4x,mul_assoc] at K5
    exact (mul_dvd_mul_iff_left (pow_ne_zero d1 Polynomial.X_ne_zero)).mp K5
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge hle),pow_zero];exact one_dvd _
  have LL:(VZ x0 y0 (XB.coeff 1)).leadingCoeff=
    (XB.coeff 1).leadingCoeff.comp (C x0+X):=by
   rw[Polynomial.leadingCoeff,L7]
   unfold VZ
   have FFh:((XB.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree≤d1:=
    Polynomial.natDegree_map_le
   rw[Jjr y0 _ d1 FFh,Polynomial.coeff_map,Polynomial.leadingCoeff];rfl
  rw[LL,u8a x0 y0 (XB.coeff 0) (XB.coeff 1) d0 d1 le_rfl le_rfl,
   ← Polynomial.pow_comp,← Polynomial.mul_comp] at L9
  exact EpN x0 _ _ L9
 ·
  obtain ⟨EzX,EeE⟩:=G2T hwY x0 y0 WZ Amv
  have h1:=u8C x0 y0 (XB.coeff 1) d1 (2*k-1) rfl EeE
  have Nn:(X-C x0) ^ ((dp-d0)*(2*k-1-d1))∣(XB.coeff 1).leadingCoeff ^ (dp-d0):=by
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h1 (dp-d0)
  have h2s:=G3n x0 y0 (XB.coeff 0) (XB.coeff 1) d0 (2*k-1) d1 (2*k-1)
   EzX EeE le_rfl le_rfl
  rw[u8a x0 y0 (XB.coeff 0) (XB.coeff 1) d0 d1 le_rfl le_rfl] at h2s
  have h2:=EpN x0 _ _ h2s
  rw[add_comm,pow_add]
  exact mul_dvd_mul Nn h2
end KerDResultants
end
section
section KerDResultants
theorem SNl {F:Type*} [Field F] [CharP F 2] {wY Mg k:ℕ} (hwY:0<wY)
  (x0 y0:F) (WZ:UK wY Mg 2→F)
  (Amv:AHM (∑ e:UK wY Mg 2,YS (WZ e)*udF x0 y0 e.1) k)
  (g:Nd F) (BML:g≠0) (IuJ:∀ j,j % 2=1→g.coeff j=0)
  (GcI:g∣(∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 1)
  (Doe:g∣(∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 2)
  (AGg:ℕ)
  (Foz:max ((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 0).natDegree
    (max (((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 2).natDegree+2)
     (((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 1).natDegree+1))≤AGg):
  let XB:Wa F:=∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1
  let d0:=(XB.coeff 0).natDegree
  let dg:=g.natDegree
  let r:=BIh x0 y0 g
  (X-C x0) ^ (uk7 AGg (4*k+4) (dg/2) r 2-2*dg)∣
   g.leadingCoeff ^ (AGg-d0)*Polynomial.resultant (XB.coeff 0) g d0 dg∧
  (X-C x0) ^ (ug0 d0 (2*k-2) dg r+(AGg-d0)*(r-dg))∣
   g.leadingCoeff ^ (AGg-d0)*Polynomial.resultant (XB.coeff 0) g d0 dg:=by
 intro XB d0 dg r
 have FHu:d0≤AGg:=le_trans (le_max_left _ _) Foz
 have Ilm:(XB.coeff 1).natDegree+1≤AGg:=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) Foz
 have O1f:(XB.coeff 2).natDegree+2≤AGg:=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) Foz
 obtain ⟨EzX,_,_,Pe,Po,hdecomp,N2,hPo_d,_,_,hP_ord⟩:=IB4 hwY x0 y0 WZ Amv
 have N7:BR8 x0 y0 g r:=um7 x0 y0 g
 constructor
 ·
  obtain ⟨g0,hg0_eq,_,_⟩:=u4L g IuJ
  have K9:VZ x0 y0 g=
    Polynomial.expand (Polynomial F) 2
     ((g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)):=by
   rw[hg0_eq,Jrh]
  set g1:Nd F:=(g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)
  have K3:(VZ x0 y0 g).natDegree=dg:=by
   unfold VZ
   have hinj:Function.Injective (Polynomial.compRingHom (C x0+X):Polynomial F→+*Polynomial F):=by
    intro p q hpq;have:=congrArg (fun r=>r.comp (X-C x0)) hpq
    simpa [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
   have h1:(g.map (Polynomial.compRingHom (C x0+X))).natDegree=dg:=
    Polynomial.natDegree_map_eq_of_injective hinj _
   have hcomp:∀ (p:Nd F) (c:Polynomial F),(p.comp (C c+X)).natDegree=p.natDegree:=by
    intro p c;apply le_antisymm
    ·refine Polynomial.natDegree_comp_le.trans ?_
     have h2:(C c+X:Nd F).natDegree≤1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[h2]
    ·have hb:((p.comp (C c+X)).comp (C (-c)+X)).natDegree=p.natDegree:=by
      rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
       show C c+(C (-c)+X)=X by rw[← add_assoc,← map_add,add_neg_cancel,map_zero,zero_add],
       Polynomial.comp_X]
     rw[← hb];refine Polynomial.natDegree_comp_le.trans ?_
     have h2:(C (-c)+X:Nd F).natDegree≤1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[h2]
   rw[hcomp,h1]
  have HaB:dg % 2=0:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← K9,K3] at h2;omega
  have K4:g1.natDegree=dg/2:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← K9,K3] at h2;omega
  have LC:upY 2 r g1:=by
   intro j
   have hc:(VZ x0 y0 g).coeff (2*j)=g1.coeff j:=by
    rw[K9,Polynomial.coeff_expand (by norm_num:0<2),if_pos ⟨j,rfl⟩,
     Nat.mul_div_cancel_left j (by norm_num)]
   rw[← hc]
   simpa only [one_mul] using (u6K x0 y0 g r).mp N7 (2*j)
  have LP:2*Pe.natDegree≤AGg:=by omega
  have N5:2*Po.natDegree+1≤AGg:=by omega
  have MZ:Polynomial.resultant
    (VZ x0 y0 (XB.coeff 0)*C (X ^ 2)+
     VZ x0 y0 (XB.coeff 1)*(C X*X)+
     VZ x0 y0 (XB.coeff 2)*X ^ 2)
    (VZ x0 y0 g) AGg dg=
    Polynomial.resultant (Pe ^ 2+X*Po ^ 2) g1 AGg (dg/2):=by
   conv_lhs=>rw[hdecomp,K9,show dg=2*(dg/2) by omega]
   exact JrP Pe Po g1 AGg (dg/2) LP N5 K4
  rcases GcI with ⟨h1,mZ⟩
  rcases Doe with ⟨h2,hh2⟩
  have Lo:(VZ x0 y0 (XB.coeff 0)).natDegree≤d0:=by
   unfold VZ;refine Polynomial.natDegree_comp_le.trans ?_
   have hm:((XB.coeff 0).map (Polynomial.compRingHom (C x0+X))).natDegree≤d0:=Polynomial.natDegree_map_le
   have hX:(C (C y0)+X:Nd F).natDegree≤1:=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   nlinarith only[hm,hX]
  have L7:(VZ x0 y0 (XB.coeff 1)).natDegree≤(XB.coeff 1).natDegree:=by
   unfold VZ;refine Polynomial.natDegree_comp_le.trans ?_
   have hm:((XB.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree≤(XB.coeff 1).natDegree:=Polynomial.natDegree_map_le
   have hX:(C (C y0)+X:Nd F).natDegree≤1:=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   nlinarith only[hm,hX]
  have kR:(VZ x0 y0 (XB.coeff 2)).natDegree≤(XB.coeff 2).natDegree:=by
   unfold VZ;refine Polynomial.natDegree_comp_le.trans ?_
   have hm:((XB.coeff 2).map (Polynomial.compRingHom (C x0+X))).natDegree≤(XB.coeff 2).natDegree:=Polynomial.natDegree_map_le
   have hX:(C (C y0)+X:Nd F).natDegree≤1:=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   nlinarith only[hm,hX]
  have Mc:Polynomial.resultant
    (VZ x0 y0 (XB.coeff 0)*C (X ^ 2)+
     VZ x0 y0 (XB.coeff 1)*(C X*X)+
     VZ x0 y0 (XB.coeff 2)*X ^ 2)
    (VZ x0 y0 g) AGg dg=
    X ^ (2*dg)*(VZ x0 y0 g).leadingCoeff ^ (AGg-d0)*
     Polynomial.resultant (VZ x0 y0 (XB.coeff 0)) (VZ x0 y0 g) d0 dg:=by
   set qmul:Nd F:=VZ x0 y0 h1*(C X*X)+VZ x0 y0 h2*X ^ 2
   have Ahi:VZ x0 y0 (XB.coeff 0)*C (X ^ 2)+
     VZ x0 y0 (XB.coeff 1)*(C X*X)+
     VZ x0 y0 (XB.coeff 2)*X ^ 2=
     VZ x0 y0 (XB.coeff 0)*C (X ^ 2)+qmul*VZ x0 y0 g:=by
    dsimp[qmul];rw[mZ,hh2,ukZ,ukZ];ring
   have DQS:(VZ x0 y0 (XB.coeff 0)*C (X ^ 2)).natDegree≤AGg:=by
    refine Polynomial.natDegree_mul_le.trans ?_;simp only[Polynomial.natDegree_C,add_zero];omega
   have Dbm:(VZ x0 y0 (XB.coeff 0)*C (X ^ 2)+qmul*VZ x0 y0 g).natDegree≤AGg:=by
    rw[← Ahi]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le DQS ?_)) ?_)
    ·refine Polynomial.natDegree_mul_le.trans ?_
     have kz:(C X*X:Nd F).natDegree≤1:=
      Polynomial.natDegree_mul_le.trans (by simp[Polynomial.natDegree_X])
     omega
    ·refine Polynomial.natDegree_mul_le.trans ?_
     have hX2:(X ^ 2:Nd F).natDegree≤2:=
      Polynomial.natDegree_pow_le.trans (by simp[Polynomial.natDegree_X])
     omega
   have Dbq:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs=>
    rw[Ahi,G4E _ _ qmul AGg dg DQS Dbm K3,
     mul_comm (VZ x0 y0 (XB.coeff 0)) (C (X ^ 2)),
     Polynomial.resultant_C_mul_left,
     ← pow_mul,show AGg=d0+(AGg-d0) by omega,
     Polynomial.resultant_add_left_deg _ _ d0 dg (AGg-d0) Lo,
     show (VZ x0 y0 g).coeff dg=(VZ x0 y0 g).leadingCoeff by rw[Polynomial.leadingCoeff,K3],
     Dbq,one_pow,one_mul]
   ring
  have K5:X ^ uk7 AGg (4*k+4) (dg/2) r 2∣
    Polynomial.resultant (Pe ^ 2+X*Po ^ 2) g1 AGg (dg/2):=by
   apply IDD X (Pe ^ 2+X*Po ^ 2) g1 AGg (4*k+4) (dg/2) r 2
   ·refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·exact Polynomial.natDegree_pow_le.trans LP
    ·refine Polynomial.natDegree_mul_le.trans ?_
     rw[Polynomial.natDegree_X]
     have:=Polynomial.natDegree_pow_le (p:=Po) (n:=2)
     omega
   ·exact le_of_eq K4
   ·exact hP_ord
   ·exact LC
  rw[← MZ,Mc] at K5
  have L9:X ^ (uk7 AGg (4*k+4) (dg/2) r 2-2*dg)∣
    (VZ x0 y0 g).leadingCoeff ^ (AGg-d0)*
     Polynomial.resultant (VZ x0 y0 (XB.coeff 0)) (VZ x0 y0 g) d0 dg:=by
   by_cases hle:2*dg≤uk7 AGg (4*k+4) (dg/2) r 2
   ·have A4x:(X:Polynomial F) ^ uk7 AGg (4*k+4) (dg/2) r 2=
      (X:Polynomial F) ^ (2*dg)*(X:Polynomial F) ^ (uk7 AGg (4*k+4) (dg/2) r 2-2*dg):=by
     rw[← pow_add,Nat.add_sub_of_le hle]
    rw[A4x,mul_assoc] at K5
    exact (mul_dvd_mul_iff_left (pow_ne_zero (2*dg) Polynomial.X_ne_zero)).mp K5
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge hle),pow_zero];exact one_dvd _
  have LL:(VZ x0 y0 g).leadingCoeff=g.leadingCoeff.comp (C x0+X):=by
   rw[Polynomial.leadingCoeff,K3];unfold VZ
   have FFh:(g.map (Polynomial.compRingHom (C x0+X))).natDegree≤dg:=Polynomial.natDegree_map_le
   rw[Jjr y0 _ dg FFh,Polynomial.coeff_map,Polynomial.leadingCoeff];rfl
  rw[LL,u8a x0 y0 (XB.coeff 0) g d0 dg le_rfl le_rfl,
   ← Polynomial.pow_comp,← Polynomial.mul_comp] at L9
  exact EpN x0 _ _ L9
 ·
  have h1:=u8C x0 y0 g dg r rfl N7
  have Nn:(X-C x0) ^ ((AGg-d0)*(r-dg))∣g.leadingCoeff ^ (AGg-d0):=by
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h1 (AGg-d0)
  have h2s:=G3n x0 y0 (XB.coeff 0) g d0 (2*k-2) dg r EzX N7 le_rfl le_rfl
  rw[u8a x0 y0 (XB.coeff 0) g d0 dg le_rfl le_rfl] at h2s
  have h2:=EpN x0 _ _ h2s
  rw[add_comm,pow_add]
  exact mul_dvd_mul Nn h2
noncomputable def ABp {F:Type*} [CommRing F] (p:Nd F):Nd F:=
 ∑ j∈p.support,Polynomial.monomial j (p.coeff j).derivative
lemma ATa {F:Type*} [CommRing F] (p:Nd F) (j:ℕ):
  (ABp p).coeff j=(p.coeff j).derivative:=by
 unfold ABp;rw[udi]
 by_cases hj:j∈p.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro k _ UA;simp[Polynomial.coeff_monomial,UA]
  ·intro h;exact absurd hj h
 ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp hj,map_zero]
  intro k hk;simp[Polynomial.coeff_monomial,show k≠j by intro heq;subst heq;exact hj hk]
lemma BK1 {F:Type*} [CommRing F] (p q:Nd F):
  ABp (p*q)=ABp p*q+p*ABp q:=by
 rw[Polynomial.ext_iff];intro j
 rw[ATa,Polynomial.coeff_add,Polynomial.coeff_mul,Polynomial.coeff_mul,Polynomial.coeff_mul,
  map_sum,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
 rw[Polynomial.derivative_mul,ATa,ATa]
lemma Jh5 {F:Type*} [CommRing F] [CharP F 2] (p:Nd F)
  (k7:∀ j i,i % 2=1→(p.coeff j).coeff i=0):ABp p=0:=by
 ext j i
 rw[ATa,Polynomial.coeff_derivative,Polynomial.coeff_zero,Polynomial.coeff_zero]
 by_cases hi:(i+1) % 2=1
 ·rw[k7 j (i+1) hi,zero_mul]
 ·have h2:((i:F)+1)=0:=by
   have hdiv:i+1=2*((i+1)/2):=by omega
   have h2F:(2:F)=0:=CharTwo.two_eq_zero
   calc
    (i:F)+1=((i+1:ℕ):F):=by push_cast;rfl
    _=((2*((i+1)/2):ℕ):F):=congrArg Nat.cast hdiv
    _=(2:F)*(((i+1)/2:ℕ):F):=by push_cast;rfl
    _=0:=by rw[h2F,zero_mul]
  rw[h2,mul_zero]
lemma SRr {F:Type*} [CommRing F] (p:Nd F):
  (ABp p).natDegree≤p.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
 rw[ATa,Polynomial.coeff_eq_zero_of_natDegree_lt hj,map_zero]
noncomputable def EWH {F:Type*} [Semiring F] (p:Polynomial F):Polynomial F:=
 ∑ i∈Finset.range (p.natDegree/2+1),Polynomial.monomial (2*i) (p.coeff (2*i))
lemma u0A {F:Type*} [Semiring F] (p:Polynomial F) (n:ℕ):
  (EWH p).coeff n=if n % 2=0 then p.coeff n else 0:=by
 unfold EWH;rw[udi]
 split_ifs with hn
 ·by_cases hlt:n/2<p.natDegree/2+1
  ·rw[Finset.sum_eq_single (n/2)]
   ·simp[Polynomial.coeff_monomial,show 2*(n/2)=n by omega]
   ·intro k _ UA;simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
   ·intro h;exact absurd (Finset.mem_range.mpr hlt) h
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   apply Finset.sum_eq_zero;intro k hk
   have:=Finset.mem_range.mp hk;simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
 ·apply Finset.sum_eq_zero;intro k _
  simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
lemma SBM {F:Type*} [CommRing F] (p q:Polynomial F)
  (hp:∀ i,i % 2=1→p.coeff i=0):
  EWH (p*q)=p*EWH q:=by
 ext n
 rw[u0A,Polynomial.coeff_mul]
 split_ifs with hn
 ·rw[Polynomial.coeff_mul]
  apply Finset.sum_congr rfl;intro ⟨a,b⟩ hab
  have ACa:a+b=n:=Finset.mem_antidiagonal.mp hab
  rw[u0A]
  by_cases hb:b % 2=0
  ·rw[if_pos hb]
  ·rw[if_neg hb,hp a (by omega),zero_mul,zero_mul]
 ·symm;rw[Polynomial.coeff_mul];apply Finset.sum_eq_zero;intro ⟨a,b⟩ hab
  have ACa:a+b=n:=Finset.mem_antidiagonal.mp hab
  rw[u0A]
  by_cases hb:b % 2=0
  ·rw[hp a (by omega),zero_mul]
  ·rw[if_neg hb,mul_zero]
lemma u23 {F:Type*} [Field F] [CharP F 2] (x0 y0:F) (p:Nd F)
  (hp:∀ j i,(p.coeff j).coeff i≠0→i % 2=0∧j % 2=0):
  ∀ j i,((VZ x0 y0 p).coeff j).coeff i≠0→i % 2=0∧j % 2=0:=by
 intro j i hnz
 have GYd:∀ u v:Polynomial F,(u+v) ^ 2=u ^ 2+v ^ 2:=by
  intro u v
  have h2:(2:Polynomial F)=0:=CharTwo.two_eq_zero
  calc
   (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
   _=u ^ 2+v ^ 2:=by rw[h2];ring
 have GYe:∀ u v:Nd F,(u+v) ^ 2=u ^ 2+v ^ 2:=by
  intro u v
  have h2:(2:Nd F)=0:=CharTwo.two_eq_zero
  calc
   (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
   _=u ^ 2+v ^ 2:=by rw[h2];ring
 have GTj:∀ (c:F) (a b:ℕ) (j' i':ℕ),
   ((VZ x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff j').coeff i'≠0→
   i' % 2=0∧j' % 2=0:=by
  intro c a b j' i' CZO
  have BSh:Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c)=
    C (C c)*C (X ^ 2) ^ a*(X ^ 2) ^ b:=by
   rw[← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
    pow_mul,pow_mul,map_mul,map_pow]
  rw[BSh,ukZ,ukZ,B05,uoE,B05,uoE,uoE,C6E] at CZO
  simp only[Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,← map_pow] at CZO
  rw[GYd (C x0) X,GYe (C (C y0)) X,
   add_pow (C x0 ^ 2) (X ^ 2) a,add_pow (C (C y0) ^ 2) (X ^ 2) b] at CZO
  have Ahi:C (C c)*C (∑ l∈Finset.range (a+1),(C x0 ^ 2) ^ l*(X ^ 2) ^ (a-l)*((a.choose l:ℕ):Polynomial F))*
    (∑ m∈Finset.range (b+1),(C (C y0) ^ 2) ^ m*(X ^ 2) ^ (b-m)*((b.choose m:ℕ):Nd F))=
    ∑ m∈Finset.range (b+1),
     C (∑ l∈Finset.range (a+1),
      C (c*(x0 ^ 2) ^ l*(a.choose l:F)*((y0 ^ 2) ^ m*(b.choose m:F)))*X ^ (2*(a-l)))*
      X ^ (2*(b-m)):=by
   rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
   have CRx:(C (C y0) ^ 2:Nd F) ^ m*(X ^ 2) ^ (b-m)*((b.choose m:ℕ):Nd F)=
     C (C ((y0 ^ 2) ^ m*(b.choose m:F)))*X ^ (2*(b-m)):=by
    simp only[map_mul,map_pow,map_natCast,← pow_mul];ring
   rw[CRx,← mul_assoc,← map_mul,← map_mul,Finset.mul_sum,Finset.sum_mul]
   apply congrArg (fun p=>C p*X ^ (2*(b -m)))
   apply Finset.sum_congr rfl;intro l _
   simp only[map_mul,map_pow,map_natCast,← pow_mul];ring
  rw[Ahi,udi,udi] at CZO
  obtain ⟨m,_,hmnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero CZO
  rw[Polynomial.coeff_C_mul_X_pow] at hmnz
  split_ifs at hmnz with hjm
  ·rw[udi] at hmnz
   obtain ⟨l,_,hlnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmnz
   rw[Polynomial.coeff_C_mul_X_pow] at hlnz
   split_ifs at hlnz with hil
   ·omega
   ·exact absurd rfl hlnz
  ·simp at hmnz
 have Zz:p=∑ b∈p.support,∑ a∈(p.coeff b).support,
   Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a)):=by
  conv_lhs=>rw[p.as_sum_support]
  apply Finset.sum_congr rfl;intro b _
  conv_lhs=>rw[(p.coeff b).as_sum_support]
  rw[map_sum]
 rw[Zz] at hnz
 have GWl:VZ x0 y0 (∑ b∈p.support,∑ a∈(p.coeff b).support,
   Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a)))=
   ∑ b∈p.support,∑ a∈(p.coeff b).support,
    VZ x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a))):=by
  unfold VZ;simp only[Polynomial.map_sum,Polynomial.sum_comp]
 rw[GWl,udi,udi] at hnz
 obtain ⟨b,_,hbnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
 rw[udi,udi] at hbnz
 obtain ⟨a,ha,hanz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hbnz
 have D7M:=hp b a (Polynomial.mem_support_iff.mp ha)
 have hb2:b=2*(b/2):=by omega
 have ha2:a=2*(a/2):=by omega
 rw[hb2,ha2] at hanz
 exact GTj _ (a/2) (b/2) j i hanz
lemma IC4 {F:Type*} [Field F] (p:Nd F):
  VZ (0:F) 0 p=p:=by
 unfold VZ
 have hcomp:Polynomial.compRingHom (C (0:F)+X)=RingHom.id (Polynomial F):=by
  ext<;>simp[Polynomial.compRingHom]
 rw[hcomp,Polynomial.map_id,map_zero,map_zero,zero_add,Polynomial.comp_X]
theorem SNk {F:Type*} [Field F] [CharP F 2] {wY Mg k:ℕ} (hwY:0<wY)
  (x0 y0:F) (WZ:UK wY Mg 2→F)
  (Amv:AHM (∑ e:UK wY Mg 2,YS (WZ e)*udF x0 y0 e.1) k)
  (qX:Polynomial F) (ARe A0:Nd F)
  (Da7:qX≠0) (Ciy:ARe≠0)
  (EqT:∀ j i,(ARe.coeff j).coeff i≠0→i % 2=0∧j % 2=0)
  (EI1:∀ j,A0.coeff j=((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 0).coeff (2*j))
  (GcI:ARe∣(∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 1)
  (Doe:ARe∣(∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 2)
  (ABL:ℕ) (ke:ABL % 2=0)
  (kk:2*A0.natDegree≤ABL)
  (Ls:((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 1).natDegree≤ABL)
  (GcK:((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 2).natDegree+2≤ABL):
  let g:Nd F:=C qX*ARe
  let dg:=g.natDegree
  let dA:=(Polynomial.expand (Polynomial F) 2 A0).natDegree
  (X-C x0) ^ uja 3 dg ABL k (BIh x0 y0 g)∣
   g.leadingCoeff ^ (ABL-dA)*
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg:=by
 intro g dg dA
 by_cases hk0:k=0
 ·subst hk0;simp[uja]
 set XB:Wa F:=∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1 with hFpoly_def
 set rr:ℕ:=BIh x0 y0 g
 set rq:ℕ:=BIh x0 y0 (C qX)
 set rre:ℕ:=BIh x0 y0 ARe
 have kh:rr=rq+rre:=GSr x0 y0 (Polynomial.C_ne_zero.mpr Da7) Ciy
 have YN:rre % 2=0:=JiY x0 y0 ARe EqT
 have Fo0:dg=ARe.natDegree:=by
  dsimp[dg,g];rw[Polynomial.natDegree_C_mul Da7]
 have O1g:dA=2*A0.natDegree:=by
  dsimp[dA];rw[Polynomial.natDegree_expand,mul_comm]
 have Nt:∀ (l:List ℕ) (f:ℕ→ℕ) (init x:ℕ),x∈l→
   l.foldl (fun acc y=>Nat.min acc (f y)) init≤f x:=by
  intro l f;induction l with
  | nil=>intro _ _ hx;cases hx
  | cons a t ih=>
    intro init x hx;simp only[List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    ·have hle:∀ (l':List ℕ) (z:ℕ),l'.foldl (fun acc y=>Nat.min acc (f y)) z≤z:=by
      intro l';induction l' with
      | nil=>intro _;exact le_rfl
      | cons b bs ih'=>intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
     exact (hle t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x ht
 have YE:rq∈(List.range (rr+1)).filter (fun q=>(rr-q) % 2==0):=by
  rw[List.mem_filter];refine ⟨List.mem_range.mpr (by omega),?_⟩
  simp only[beq_iff_eq,show rr-rq=rre by omega];exact YN
 have F1q:(k==0)=false:=beq_false_of_ne hk0
 have T9:uja 3 dg ABL k rr≤
   max ((2*uk7 (ABL/2) (2*k+2) (dg/2) rre 2-2*dg)+ABL*rq)
    (((List.range (ABL+1)).map (fun d0=>
     ug0 d0 (2*k-2) dg rre+(ABL-d0)*(rre-dg))).foldl Nat.min
      (ug0 0 (2*k-2) dg rre+ABL*(rre-dg))+ABL*rq):=by
  unfold uja;simp only[F1q,Bool.false_eq_true,↓reduceIte,beq_self_eq_true,FWn]
  let MM:ℕ→ℕ:=fun q=>
   max ((2*uk7 (ABL/2) (2*k+2) (dg/2) (rr-q) 2-2*dg)+ABL*q)
    (((List.range (ABL+1)).map (fun d0=>
     ug0 d0 (2*k-2) dg (rr-q)+(ABL-d0)*((rr-q)-dg))).foldl Nat.min
      (ug0 0 (2*k-2) dg (rr-q)+ABL*((rr-q)-dg))+ABL*q)
  have h:=Nt ((List.range (rr+1)).filter (fun q=>(rr-q) % 2==0))
   MM (MM rr) rq YE
  simpa only [MM,show rr-rq=rre by omega] using h
 refine (pow_dvd_pow (X-C x0) T9).trans ?_
 have ZH:g.leadingCoeff ^ (ABL-dA)*
   Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg=
   qX ^ ABL*(ARe.leadingCoeff ^ (ABL-dA)*
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) ARe dA dg):=by
  have jo:g.leadingCoeff=qX*ARe.leadingCoeff:=by
   dsimp[g];rw[Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C]
  have i5:Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg=
    qX ^ dA*Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) ARe dA dg:=by
   dsimp[g];rw[Polynomial.resultant_C_mul_right]
  rw[jo,mul_pow,i5]
  have GYl:(ABL-dA)+dA=ABL:=by omega
  calc
   qX ^ (ABL-dA)*ARe.leadingCoeff ^ (ABL-dA)*
     (qX ^ dA*Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) ARe dA dg)
    =(qX ^ (ABL-dA)*qX ^ dA)*(ARe.leadingCoeff ^ (ABL-dA)*
      Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) ARe dA dg):=by ring
   _=_:=by rw[← pow_add,GYl]
 rw[ZH]
 have RK:(X-C x0) ^ (ABL*rq)∣qX ^ ABL:=by
  have h1:=u8C x0 y0 (C qX) 0 rq (Polynomial.natDegree_C qX) (um7 x0 y0 (C qX))
  simp only[Nat.sub_zero,Polynomial.leadingCoeff_C] at h1
  rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h1 ABL
 have K8:
   (XB.coeff 0=∑ e:UK wY Mg 2,
    if e.1.1=0∧e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0∧e.1.2.1=1 then C (C (WZ e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0)∧
   (XB.coeff 1=∑ e:UK wY Mg 2,
    if e.1.1=1∧e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0∧e.1.2.1=1 then C (C (WZ e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=1∧e.1.2.1=1 then C (C (WZ e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0)∧
   (XB.coeff 2=∑ e:UK wY Mg 2,
    if e.1.1=2∧e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=1∧e.1.2.1=1 then C (C (WZ e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0):=by
  have Nr:∀ (c:F) (b1 a1:ℕ),
    let B:Nd F:=C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1
    (cC c*ucS (0,0,b1,a1)=C B)∧(cC c*ucS (1,0,b1,a1)=X*C B)∧(cC c*ucS (2,0,b1,a1)=X*(X*C B))∧
    (cC c*ucS (0,1,b1,a1)=C (C (C c)*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)+X*C (C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1))∧
    (cC c*ucS (1,1,b1,a1)=X*C (C (C c)*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)+X*(X*C (C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1))):=by
   intro c b1 a1;unfold ucS cC cR cY cX
   refine ⟨?_,?_,?_,?_,?_⟩
   ·simp only[pow_zero,one_mul,map_mul,map_pow];ring
   ·simp only[pow_one,pow_zero,mul_one,map_mul,map_pow];ring
   ·simp only[pow_zero,mul_one,sq,map_mul,map_pow];ring
   ·simp only[pow_zero,pow_one,one_mul,map_mul,map_pow,map_add];ring
   ·simp only[pow_one,map_mul,map_pow,map_add];ring
  refine ⟨?_,?_,?_⟩
  ·dsimp[XB];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he;have h:=Nr (WZ ⟨(k1,r1,b1,a1),he⟩) b1 a1
   rcases (show (k1=0∧r1=0)∨(k1=1∧r1=0)∨(k1=2∧r1=0)∨(k1=0∧r1=1)∨(k1=1∧r1=1) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·rw[h.1,Polynomial.coeff_C_zero];simp
   ·rw[h.2.1,Polynomial.coeff_X_mul_zero];simp
   ·rw[h.2.2.1,Polynomial.coeff_X_mul_zero];simp
   ·rw[h.2.2.2.1,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero];simp
   ·rw[h.2.2.2.2,Polynomial.coeff_add,Polynomial.coeff_X_mul_zero,Polynomial.coeff_X_mul_zero,add_zero];simp
  ·dsimp[XB];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he;have h:=Nr (WZ ⟨(k1,r1,b1,a1),he⟩) b1 a1
   rcases (show (k1=0∧r1=0)∨(k1=1∧r1=0)∨(k1=2∧r1=0)∨(k1=0∧r1=1)∨(k1=1∧r1=1) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·rw[h.1,Polynomial.coeff_C];simp
   ·rw[h.2.1,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero];simp
   ·rw[h.2.2.1,Polynomial.coeff_X_mul,Polynomial.coeff_X_mul_zero];simp
   ·rw[h.2.2.2.1,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero];simp
   ·rw[h.2.2.2.2,Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul,Polynomial.coeff_X_mul_zero,add_zero];simp
  ·dsimp[XB];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY Mg 2 hwY k1 r1 b1 a1).mp he;have h:=Nr (WZ ⟨(k1,r1,b1,a1),he⟩) b1 a1
   rcases (show (k1=0∧r1=0)∨(k1=1∧r1=0)∨(k1=2∧r1=0)∨(k1=0∧r1=1)∨(k1=1∧r1=1) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·rw[h.1,Polynomial.coeff_C];simp
   ·rw[h.2.1,Polynomial.coeff_X_mul,Polynomial.coeff_C];simp
   ·rw[h.2.2.1,Polynomial.coeff_X_mul,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero];simp
   ·rw[h.2.2.2.1,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,Polynomial.coeff_C];simp
   ·rw[h.2.2.2.2,Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_C,Polynomial.coeff_X_mul,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero];simp
 clear_value XB
 have MT:∀ (c:F) (a1 b1:ℕ),ABp (C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)=0:=by
  intro c a1 b1;apply Jh5;intro j i hi
  rw[show C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=C (C c*X ^ (2*a1))*X ^ (2*b1) by
   simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow]
  split_ifs
  ·rw[Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
  ·simp
 have P9:∀ (c:F) (a1 b1:ℕ),ABp (C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)=C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1:=by
  intro c a1 b1
  rw[show C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=C X*(C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by ring,
   BK1,MT,mul_zero,add_zero]
  have k3:ABp (C X:Nd F)=1:=by
   rw[Polynomial.ext_iff];intro j;rw[ATa,Polynomial.coeff_C,Polynomial.coeff_one];split_ifs<;>simp
  rw[k3,one_mul]
 have Lg:∀ (P:UK wY Mg 2→Prop) [DecidablePred P] (Q:Nd F),
   Q=(∑ e:UK wY Mg 2,if P e then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0)→
   ∀ j i,(Q.coeff j).coeff i≠0→i % 2=0∧j % 2=0:=by
  intro P _ Q hQ j i hnz;rw[hQ,udi,udi] at hnz
  obtain ⟨e,_,henz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at henz
  ·rw[show C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1=
     C (C (WZ e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
     simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow] at henz
   split_ifs at henz
   ·rw[Polynomial.coeff_C_mul_X_pow] at henz;split_ifs at henz<;>[omega;exact absurd rfl henz]
   ·simp at henz
  ·simp at henz
 set C0_exp:Nd F:=ABp (XB.coeff 1)
 have Md:C0_exp=∑ e:UK wY Mg 2,
   if e.1.1=0∧e.1.2.1=1 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0:=by
  have TH:∀ (c:F) (a1 b1:ℕ),ABp (C (C c)*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)=0:=by
   intro c a1 b1;apply Jh5;intro j i hi
   rw[show C (C c)*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=C (C c*X ^ (2*a1))*X ^ (2*b1+1) by
    simp only[map_mul,map_pow,← pow_mul,pow_succ];ring,Polynomial.coeff_C_mul_X_pow]
   split_ifs
   ·rw[Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·simp
  rw[Polynomial.ext_iff];intro j;rw[ATa,K8.2.1,udi,map_sum,udi]
  apply Finset.sum_congr rfl;intro e _
  by_cases h1:e.1.1=1∧e.1.2.1=0
  ·rw[if_pos h1,if_neg (by omega),← ATa,MT,Polynomial.coeff_zero]
  ·rw[if_neg h1]
   by_cases h2:e.1.1=0∧e.1.2.1=1
   ·rw[if_pos h2,if_pos h2,← ATa,P9]
   ·rw[if_neg h2,if_neg h2]
    by_cases h3:e.1.1=1∧e.1.2.1=1
    ·rw[if_pos h3,← ATa,TH,Polynomial.coeff_zero]
    ·rw[if_neg h3,Polynomial.coeff_zero,Polynomial.derivative_zero]
 have T7:XB.coeff 0=Polynomial.expand (Polynomial F) 2 A0+X*C0_exp:=by
  have V1:Polynomial.expand (Polynomial F) 2 A0=∑ e:UK wY Mg 2,
    if e.1.1=0∧e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0:=by
   rw[Polynomial.ext_iff];intro j;rw[Polynomial.coeff_expand (by norm_num:0<2)]
   split_ifs with hj
   ·rw[EI1,show 2*(j/2)=j by omega,K8.1,udi,udi]
    apply Finset.sum_congr rfl;intro e _
    by_cases he1:e.1.1=0∧e.1.2.1=0
    ·rw[if_pos he1,if_pos he1]
    ·rw[if_neg he1,if_neg he1]
     by_cases he2:e.1.1=0∧e.1.2.1=1
     ·rw[if_pos he2,
       show C (C (WZ e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1=
        C (C (WZ e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1+1) by
        simp only[map_mul,map_pow,← pow_mul,pow_succ];ring,
       Polynomial.coeff_C_mul_X_pow,if_neg (by omega),Polynomial.coeff_zero]
     ·rw[if_neg he2]
   ·symm;rw[udi];apply Finset.sum_eq_zero;intro e _
    split_ifs
    ·rw[show C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1=
       C (C (WZ e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
       simp only[map_mul,map_pow,← pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
    ·simp
  rw[K8.1,V1,Md,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro e _
  by_cases h1:e.1.1=0∧e.1.2.1=0
  ·rw[if_pos h1,if_pos h1,if_neg (by omega),mul_zero,add_zero]
  ·rw[if_neg h1,if_neg h1,zero_add]
   by_cases h2:e.1.1=0∧e.1.2.1=1
   ·rw[if_pos h2,if_pos h2];ring
   ·rw[if_neg h2,if_neg h2,mul_zero]
 have Wd:ARe∣C0_exp:=by
  rcases GcI with ⟨q1,hq1⟩
  refine ⟨ABp q1,?_⟩
  dsimp[C0_exp];rw[hq1,BK1,Jh5 ARe (fun j i hi=>by
   by_contra hnz;have:=EqT j i hnz;omega),zero_mul,zero_add]
 have V2:C0_exp.natDegree≤ABL:=(SRr (XB.coeff 1)).trans Ls
 clear_value C0_exp
 have Ua:∀ j i,((Polynomial.expand (Polynomial F) 2 A0).coeff j).coeff i≠0→i % 2=0∧j % 2=0:=by
  intro j i hnz
  rw[Polynomial.coeff_expand (by norm_num:0<2)] at hnz
  split_ifs at hnz with hj
  ·rw[EI1,K8.1,udi,udi] at hnz
   obtain ⟨e,_,henz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   split_ifs at henz
   ·rw[show C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1=
      C (C (WZ e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
      simp only[map_mul,map_pow,← pow_mul],
     Polynomial.coeff_C_mul_X_pow] at henz
    split_ifs at henz
    ·rw[Polynomial.coeff_C_mul_X_pow] at henz;split_ifs at henz<;>[omega;exact absurd rfl henz]
    ·simp at henz
   ·rw[show C (C (WZ e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1=
      C (C (WZ e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1+1) by
      simp only[map_mul,map_pow,← pow_mul,pow_succ];ring,
     Polynomial.coeff_C_mul_X_pow,if_neg (by omega)] at henz;simp at henz
   ·simp at henz
  ·simp at hnz
 have Ln:∀ j i,(C0_exp.coeff j).coeff i≠0→i % 2=0∧j % 2=0:=Lg _ C0_exp Md
 set A0_sh_eff:Nd F:=
  VZ x0 y0 (Polynomial.expand (Polynomial F) 2 A0)+C (C y0)*VZ x0 y0 C0_exp
 have P5:VZ x0 y0 (XB.coeff 0)=A0_sh_eff+X*VZ x0 y0 C0_exp:=by
  dsimp[A0_sh_eff];rw[T7,uwC,ukZ,C6E];ring
 have O2:∀ j i,(A0_sh_eff.coeff j).coeff i≠0→i % 2=0∧j % 2=0:=by
  intro j i hnz
  dsimp[A0_sh_eff] at hnz
  rw[Polynomial.coeff_C_mul,Polynomial.coeff_C_mul] at hnz
  by_cases h1:((VZ x0 y0 (Polynomial.expand (Polynomial F) 2 A0)).coeff j).coeff i≠0
  ·exact u23 x0 y0 _ Ua j i h1
  ·push Not at h1;rw[h1,zero_add] at hnz
   exact u23 x0 y0 _ Ln j i (right_ne_zero_of_mul hnz)
 have L8:∀ p:Nd F,(VZ x0 y0 p).natDegree≤p.natDegree:=by
  intro p;unfold VZ;refine Polynomial.natDegree_comp_le.trans ?_
  have hm:(p.map (Polynomial.compRingHom (C x0+X))).natDegree≤p.natDegree:=Polynomial.natDegree_map_le
  have hX:(C (C y0)+X:Nd F).natDegree≤1:=
   (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  nlinarith only[hm,hX]
 have K3:(VZ x0 y0 ARe).natDegree=dg:=by
  rw[Fo0];unfold VZ
  have hinj:Function.Injective (Polynomial.compRingHom (C x0+X):Polynomial F→+*Polynomial F):=by
   intro p q hpq;have:=congrArg (fun r=>r.comp (X-C x0)) hpq
   simpa [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
  have h1:(ARe.map (Polynomial.compRingHom (C x0+X))).natDegree=ARe.natDegree:=
   Polynomial.natDegree_map_eq_of_injective hinj _
  have hcomp:∀ (p:Nd F) (c:Polynomial F),(p.comp (C c+X)).natDegree=p.natDegree:=by
   intro p c;apply le_antisymm
   ·refine Polynomial.natDegree_comp_le.trans ?_
    have h2:(C c+X:Nd F).natDegree≤1:=
     (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith only[h2]
   ·have hb:((p.comp (C c+X)).comp (C (-c)+X)).natDegree=p.natDegree:=by
     rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
      show C c+(C (-c)+X)=X by rw[← add_assoc,← map_add,add_neg_cancel,map_zero,zero_add],
      Polynomial.comp_X]
    rw[← hb];refine Polynomial.natDegree_comp_le.trans ?_
    have h2:(C (-c)+X:Nd F).natDegree≤1:=
     (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith only[h2]
  rw[hcomp,h1]
 have LL:(VZ x0 y0 ARe).leadingCoeff=ARe.leadingCoeff.comp (C x0+X):=by
  rw[Polynomial.leadingCoeff,K3];unfold VZ
  have FFh:(ARe.map (Polynomial.compRingHom (C x0+X))).natDegree≤dg:=by
   rw[Fo0];exact Polynomial.natDegree_map_le
  rw[Jjr y0 _ dg FFh,Polynomial.coeff_map,Polynomial.leadingCoeff,Fo0];rfl
 have kI:A0_sh_eff.natDegree≤ABL:=by
  dsimp[A0_sh_eff]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact (L8 _).trans (by omega)
  ·exact (Polynomial.natDegree_C_mul_le _ _).trans ((L8 _).trans V2)
 have Q4:Polynomial.resultant A0_sh_eff (VZ x0 y0 ARe) ABL dg=
   (ARe.leadingCoeff ^ (ABL-dA)*
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) ARe dA dg).comp (C x0+X):=by
  rcases Wd with ⟨qC,hqC⟩
  have Q7:A0_sh_eff=VZ x0 y0 (Polynomial.expand (Polynomial F) 2 A0)+
    (C (C y0)*VZ x0 y0 qC)*VZ x0 y0 ARe:=by
   dsimp[A0_sh_eff];rw[hqC,ukZ];ring
  have Uk:(VZ x0 y0 (Polynomial.expand (Polynomial F) 2 A0)).natDegree≤ABL:=
   (L8 _).trans (by omega)
  have Dbq:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
  conv_lhs=>rw[Q7,
   G4E _ _ _ ABL dg Uk (by rwa [← Q7]) K3,
   show ABL=dA+(ABL-dA) by omega,
   Polynomial.resultant_add_left_deg _ _ dA dg (ABL-dA) (L8 _),
   show (VZ x0 y0 ARe).coeff dg=(VZ x0 y0 ARe).leadingCoeff by rw[Polynomial.leadingCoeff,K3],
   LL,u8a x0 y0 (Polynomial.expand (Polynomial F) 2 A0) ARe dA dg le_rfl (le_of_eq Fo0.symm),
   Dbq,one_pow,one_mul,← Polynomial.pow_comp,← Polynomial.mul_comp]
 have MP:∀ (a b:ℕ) (R:Polynomial F),
   (X-C x0) ^ a∣R→(X-C x0) ^ b∣R→(X-C x0) ^ max a b∣R:=by
  intro a b R ha hb;rcases le_total a b with h | h
  ·rwa [Nat.max_eq_right h]
  ·rwa [Nat.max_eq_left h]
 clear_value A0_sh_eff
 obtain ⟨EzX,_,_,Pe,Po,hdecomp,_,_,FGj,_,_⟩:=IB4 hwY x0 y0 WZ Amv
 rw[← hFpoly_def] at EzX hdecomp
 apply MP
 ·
  rw[add_comm,pow_add];apply mul_dvd_mul RK
  apply EpN x0 _ _
  rw[← Q4]
  obtain ⟨A0_loc,hA0_loc_eq,hA0_loc_deg,hA0_loc_c⟩:=
   u4L A0_sh_eff (fun j hj=>by ext i;by_contra hnz;have:=O2 j i hnz;omega)
  have Lw:=u23 x0 y0 ARe EqT
  obtain ⟨g1,hg1_eq,_,hg1_c⟩:=
   u4L (VZ x0 y0 ARe) (fun j hj=>by ext i;by_contra hnz;have:=Lw j i hnz;omega)
  have HaB:dg % 2=0:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← hg1_eq,K3] at h2;omega
  have K4:g1.natDegree=dg/2:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← hg1_eq,K3] at h2;omega
  have LC:upY 2 rre g1:=by
   intro j;rw[hg1_c j]
   simpa only [one_mul] using (u6K x0 y0 ARe rre).mp (um7 x0 y0 ARe) (2*j)
  have IiT:∀ j,j % 2=1→(XB.coeff 2).coeff j=0:=by
   intro j hj;rw[K8.2.2,udi]
   apply Finset.sum_eq_zero;intro e _;split_ifs
   ·rw[show C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1=
      C (C (WZ e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
      simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·rw[show C (C (WZ e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1=
      C (C (WZ e)*X*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
      simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·simp
  have Py:∀ j,j % 2=1→(VZ x0 y0 (XB.coeff 2)).coeff j=0:=by
   obtain ⟨f2h,hf2h_eq,_,_⟩:=u4L (XB.coeff 2) IiT
   have K9:VZ x0 y0 (XB.coeff 2)=
     Polynomial.expand (Polynomial F) 2
      ((f2h.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)):=by
    rw[hf2h_eq,Jrh]
   intro j hj;rw[K9,Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
  obtain ⟨f2_loc,hf2_loc_eq,_,hf2_loc_c⟩:=u4L (VZ x0 y0 (XB.coeff 2)) Py
  set A2_loc:Nd F:=∑ j∈f2_loc.support,Polynomial.monomial j (EWH (f2_loc.coeff j))
  have M8:∀ j,A2_loc.coeff j=EWH (f2_loc.coeff j):=by
   intro j;dsimp[A2_loc];rw[udi]
   by_cases hj:j∈f2_loc.support
   ·rw[Finset.sum_eq_single j]
    ·simp
    ·intro k _ UA;simp[Polynomial.coeff_monomial,UA]
    ·intro h;exact absurd hj h
   ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp hj]
    ·ext n;rw[u0A];split_ifs<;>simp
    ·intro k hk;simp[Polynomial.coeff_monomial,show k≠j by intro heq;subst heq;exact hj hk]
  clear_value A2_loc
  have T8:g1∣A2_loc:=by
   rcases Doe with ⟨h2,hh2⟩
   have Rd:VZ x0 y0 (XB.coeff 2)=VZ x0 y0 ARe*VZ x0 y0 h2:=by
    rw[hh2,ukZ]
   have Uv:∀ j,j % 2=1→(VZ x0 y0 h2).coeff j=0:=by
    by_contra UA;push Not at UA
    let LR:=(VZ x0 y0 h2).support.filter fun j=>j % 2=1
    have Qn:LR.Nonempty:=by
     obtain ⟨j,hj1,hj2⟩:=UA
     exact ⟨j,Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hj2,hj1⟩⟩
    let jm:=LR.max' Qn
    have Sq:=Finset.mem_filter.mp (Finset.max'_mem LR Qn)
    have Zp:(VZ x0 y0 h2).coeff jm≠0:=Polynomial.mem_support_iff.mp Sq.1
    have ka:jm % 2=1:=Sq.2
    have Q3:(VZ x0 y0 ARe*VZ x0 y0 h2).coeff (dg+jm)≠0:=by
     rw[Polynomial.coeff_mul,Finset.sum_eq_single (dg,jm)]
     have hlc:(VZ x0 y0 ARe).coeff dg≠0:=by
      rw[← K3];exact Polynomial.leadingCoeff_ne_zero.mpr
       (fun h=>Ciy ((uzO x0 y0 ARe).mp h))
     exact mul_ne_zero hlc Zp
     ·intro ⟨a,b⟩ hab hneq
      have ACa:a+b=dg+jm:=Finset.mem_antidiagonal.mp hab
      by_cases ha:dg<a
      ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
      ·by_cases ha_odd:a % 2=1
       ·have:(VZ x0 y0 ARe).coeff a=0:=by
         ext i;by_contra hnz;have:=Lw a i hnz;omega
        rw[this,zero_mul]
       ·have ko:jm<b:=by by_contra hle;apply hneq;ext<;>dsimp<;>omega
        have YY:b % 2=1:=by omega
        have jz:(VZ x0 y0 h2).coeff b=0:=by
         by_contra hbnz
         have hbm:b∈LR:=Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hbnz,YY⟩
         have:=Finset.le_max' LR b hbm;omega
        rw[jz,mul_zero]
     ·intro h;simp at h
    rw[← Rd] at Q3
    exact Q3 (Py (dg+jm) (by omega))
   obtain ⟨h2_loc,hh2_loc_eq,_,_⟩:=u4L (VZ x0 y0 h2) Uv
   have Cco:f2_loc=g1*h2_loc:=by
    have h1:Polynomial.expand (Polynomial F) 2 f2_loc=Polynomial.expand (Polynomial F) 2 (g1*h2_loc):=by
     rw[map_mul,← hf2_loc_eq,← hg1_eq,← hh2_loc_eq,Rd]
    rw[Polynomial.ext_iff];intro j
    have:=congrArg (fun p:Nd F=>p.coeff (2*j)) h1
    simp only[Polynomial.coeff_expand (by norm_num:0<2),dvd_mul_right,↓reduceIte,
     Nat.mul_div_cancel_left _ (by norm_num:0<2)] at this
    exact this
   refine ⟨∑ j∈h2_loc.support,Polynomial.monomial j (EWH (h2_loc.coeff j)),?_⟩
   rw[Polynomial.ext_iff];intro j
   rw[M8,Cco,Polynomial.coeff_mul,Polynomial.coeff_mul]
   have ASi:∀ (S:Finset (ℕ × ℕ)) (fn:ℕ × ℕ→Polynomial F),
     EWH (∑ x∈S,fn x)=∑ x∈S,EWH (fn x):=by
    intro S fn;ext n;rw[u0A,udi,udi]
    split_ifs with hn
    ·apply Finset.sum_congr rfl;intro x _;rw[u0A,if_pos hn]
    ·symm;apply Finset.sum_eq_zero;intro x _;rw[u0A,if_neg hn]
   rw[ASi]
   apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
   have XX:∀ i,i % 2=1→(g1.coeff a).coeff i=0:=fun i hi=>by
    rw[hg1_c a];by_contra hnz;have:=Lw (2*a) i hnz;omega
   rw[SBM _ _ XX]
   apply congrArg (g1.coeff a*·);rw[udi]
   by_cases hb:b∈h2_loc.support
   ·rw[Finset.sum_eq_single b]
    ·simp
    ·intro k _ UA;simp[Polynomial.coeff_monomial,UA]
    ·intro h;exact absurd hb h
   ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp hb]
    ·ext n;rw[u0A];split_ifs<;>simp
    ·intro k hk;simp[Polynomial.coeff_monomial,show k≠b by intro heq;subst heq;exact hb hk]
  have P6:Pe=C (X ^ 2)*A0_loc+X*A2_loc:=by
   set C1_exp:Nd F:=ABp (XB.coeff 2)
   have Mo:C1_exp=∑ e:UK wY Mg 2,
     if e.1.1=1∧e.1.2.1=1 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0:=by
    rw[Polynomial.ext_iff];intro j;rw[ATa,K8.2.2,udi,map_sum,udi]
    apply Finset.sum_congr rfl;intro e _
    by_cases h1:e.1.1=2∧e.1.2.1=0
    ·rw[if_pos h1,if_neg (by omega),← ATa,MT,Polynomial.coeff_zero]
    ·rw[if_neg h1]
     by_cases h2:e.1.1=1∧e.1.2.1=1
     ·rw[if_pos h2,if_pos h2,← ATa,P9]
     ·rw[if_neg h2,if_neg h2,Polynomial.coeff_zero,Polynomial.derivative_zero]
   clear_value C1_exp
   have Ue:∀ j i,(C1_exp.coeff j).coeff i≠0→i % 2=0∧j % 2=0:=Lg _ C1_exp Mo
   have Lx:=u23 x0 y0 C1_exp Ue
   have P8:∀ j i,((VZ x0 y0 (XB.coeff 1)).coeff (2*j+1)).coeff i=
     ((VZ x0 y0 C1_exp).coeff (2*j)).coeff i:=by
    intro j i
    set A1_sum:Nd F:=∑ e:UK wY Mg 2,
     if e.1.1=1∧e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0
    have Z5:XB.coeff 1=A1_sum+C X*C0_exp+X*C1_exp:=by
     rw[K8.2.1,Md,Mo,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     by_cases h1:e.1.1=1∧e.1.2.1=0
     ·rw[if_pos h1,if_pos h1,if_neg (by omega),if_neg (by omega),mul_zero,mul_zero,add_zero,add_zero]
     ·rw[if_neg h1,if_neg h1,zero_add]
      by_cases h2:e.1.1=0∧e.1.2.1=1
      ·rw[if_pos h2,if_pos h2,if_neg (by omega),mul_zero,add_zero];ring
      ·rw[if_neg h2,if_neg h2,mul_zero,zero_add]
       by_cases h3:e.1.1=1∧e.1.2.1=1
       ·rw[if_pos h3,if_pos h3];ring
       ·rw[if_neg h3,if_neg h3,mul_zero]
    have Uc:∀ j' i',(A1_sum.coeff j').coeff i'≠0→i' % 2=0∧j' % 2=0:=Lg _ A1_sum rfl
    clear_value A1_sum
    rw[Z5,uwC,uwC,ukZ,ukZ,B05,Polynomial.X_comp,C6E,
     add_mul (C (C y0))]
    have hz1:(VZ x0 y0 A1_sum).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=u23 x0 y0 A1_sum Uc (2*j+1) i' hnz;omega
    have hz2:(VZ x0 y0 C0_exp).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=u23 x0 y0 C0_exp Ln (2*j+1) i' hnz;omega
    have hz3:(VZ x0 y0 C1_exp).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=Lx (2*j+1) i' hnz;omega
    simp only[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,
     hz1,hz2,hz3,mul_zero,zero_add,Polynomial.coeff_zero]
   have U4:∀ j i,((VZ x0 y0 (XB.coeff 2)).coeff (2*j)).coeff (2*i+1)=
     ((VZ x0 y0 C1_exp).coeff (2*j)).coeff (2*i):=by
    intro j i
    set A2_sum:Nd F:=∑ e:UK wY Mg 2,
     if e.1.1=2∧e.1.2.1=0 then C (C (WZ e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0
    have ZB:XB.coeff 2=A2_sum+C X*C1_exp:=by
     rw[K8.2.2,Mo,Finset.mul_sum,← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     by_cases h1:e.1.1=2∧e.1.2.1=0
     ·rw[if_pos h1,if_pos h1,if_neg (by omega),mul_zero,add_zero]
     ·rw[if_neg h1,if_neg h1,zero_add]
      by_cases h2:e.1.1=1∧e.1.2.1=1
      ·rw[if_pos h2,if_pos h2];ring
      ·rw[if_neg h2,if_neg h2,mul_zero]
    have Ud:∀ j' i',(A2_sum.coeff j').coeff i'≠0→i' % 2=0∧j' % 2=0:=Lg _ A2_sum rfl
    clear_value A2_sum
    rw[ZB,uwC,ukZ,B05,Polynomial.X_comp,Polynomial.coeff_add,
     Polynomial.coeff_C_mul,add_mul,Polynomial.coeff_add,Polynomial.coeff_add,
     Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
    have hz1:((VZ x0 y0 A2_sum).coeff (2*j)).coeff (2*i+1)=0:=by
     by_contra hnz;have:=u23 x0 y0 A2_sum Ud (2*j) (2*i+1) hnz;omega
    have hz2:((VZ x0 y0 C1_exp).coeff (2*j)).coeff (2*i+1)=0:=by
     by_contra hnz;have:=Lx (2*j) (2*i+1) hnz;omega
    rw[hz1,hz2,mul_zero,zero_add,zero_add]
   ext j i
   have hc:=congrArg (fun p:Nd F=>(p.coeff (2*j)).coeff i) hdecomp
   have V3:((Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po).coeff (2*j)).coeff i=
     (Pe.coeff j).coeff i:=by
    rw[Polynomial.coeff_add,Polynomial.coeff_expand (by norm_num:0<2),if_pos ⟨j,rfl⟩,
     Nat.mul_div_cancel_left j (by norm_num)]
    have jx:(X*Polynomial.expand (Polynomial F) 2 Po).coeff (2*j)=0:=by
     cases j with
     | zero=>rw[Polynomial.coeff_X_mul_zero]
     | succ j'=>rw[show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_X_mul,
       Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
    rw[jx,add_zero]
   rw[V3] at hc
   rw[← hc]
   have hL1:((VZ x0 y0 (XB.coeff 0)*C (X ^ 2)).coeff (2*j)).coeff i=
     ((C (X ^ 2)*A0_loc).coeff j).coeff i:=by
    rw[Polynomial.coeff_mul_C,Polynomial.coeff_C_mul,mul_comm _ (X ^ 2),Polynomial.coeff_X_pow_mul',
     Polynomial.coeff_X_pow_mul']
    split_ifs with hi2
    ·rw[P5,Polynomial.coeff_add,hA0_loc_c j]
     have N6:(X*VZ x0 y0 C0_exp).coeff (2*j)=0:=by
      cases j with
      | zero=>rw[Polynomial.coeff_X_mul_zero]
      | succ j'=>
        rw[show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_X_mul]
        ext i';by_contra hnz;have:=u23 x0 y0 C0_exp Ln (2*j'+1) i' hnz;omega
     rw[N6,add_zero]
    ·rfl
   rw[Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add,
    Polynomial.coeff_add,Polynomial.coeff_add,hL1]
   cases j with
   | zero=>
     have hz1:((VZ x0 y0 (XB.coeff 1)*(C X*X)).coeff 0)=0:=by
      rw[← mul_assoc,Polynomial.coeff_mul_X_zero]
     have hz2:((VZ x0 y0 (XB.coeff 2)*X ^ 2).coeff 0)=0:=by
      rw[mul_comm,Polynomial.coeff_X_pow_mul'];simp
     rw[mul_zero,hz1,hz2,Polynomial.coeff_X_mul_zero,Polynomial.coeff_zero,add_zero,add_zero]
   | succ j'=>
     have h1:((VZ x0 y0 (XB.coeff 1)*(C X*X)).coeff (2*(j'+1))).coeff i=
       if i=0 then 0 else ((VZ x0 y0 (XB.coeff 1)).coeff (2*j'+1)).coeff (i-1):=by
      rw[← mul_assoc,show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C]
      cases i with
      | zero=>rw[Polynomial.coeff_mul_X_zero];rfl
      | succ i'=>rw[Polynomial.coeff_mul_X];simp
     have h2:((VZ x0 y0 (XB.coeff 2)*X ^ 2).coeff (2*(j'+1))).coeff i=
       ((VZ x0 y0 (XB.coeff 2)).coeff (2*j')).coeff i:=by
      rw[mul_comm,Polynomial.coeff_X_pow_mul',if_pos (by omega),show 2*(j'+1)-2=2*j' by omega]
     rw[h1,h2,Polynomial.coeff_X_mul,M8,hf2_loc_c,u0A]
     by_cases hi:i % 2=0
     ·rw[if_pos hi]
      have jL:(if i=0 then 0 else ((VZ x0 y0 (XB.coeff 1)).coeff (2*j'+1)).coeff (i-1))=0:=by
       split_ifs with hi0
       ·rfl
       ·rw[P8];by_contra hnz;have:=Lx (2*j') (i-1) hnz;omega
      rw[jL,add_zero]
     ·rw[if_neg hi,add_zero,if_neg (by omega),P8]
      set m:=i/2
      have Fr5:i=2*m+1:=by omega
      have Zo:i-1=2*m:=by omega
      conv_lhs=>rw[Zo,Fr5,U4]
      rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,← Fr5]
  rcases T8 with ⟨q2_loc,hq2_loc⟩
  have Q8:Pe=C (X ^ 2)*A0_loc+(X*q2_loc)*g1:=by
   rw[P6,hq2_loc];ring
  have M5:A0_loc.natDegree≤ABL/2:=by omega
  have kL:A2_loc.natDegree≤(XB.coeff 2).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   rw[M8,hf2_loc_c]
   have hle:=L8 (XB.coeff 2)
   rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   ext n;rw[u0A];split_ifs<;>simp
  have N2:Pe.natDegree≤ABL/2:=by
   rw[P6]
   refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
   ·exact (Polynomial.natDegree_C_mul_le _ _).trans M5
   ·refine Polynomial.natDegree_mul_le.trans ?_;rw[Polynomial.natDegree_X];omega
  have i4:Polynomial.resultant Pe g1 (ABL/2) (dg/2)=
    X ^ dg*Polynomial.resultant A0_loc g1 (ABL/2) (dg/2):=by
   rw[Q8,
    G4E _ _ _ (ABL/2) (dg/2)
     ((Polynomial.natDegree_C_mul_le _ _).trans M5) (by rwa [← Q8]) K4,
    Polynomial.resultant_C_mul_left,
    ← pow_mul,show 2*(dg/2)=dg by omega]
  have K5:X ^ uk7 (ABL/2) (2*k+2) (dg/2) rre 2∣
    Polynomial.resultant Pe g1 (ABL/2) (dg/2):=
   IDD X Pe g1 (ABL/2) (2*k+2) (dg/2) rre 2
    N2 (le_of_eq K4) FGj LC
  have Q9:X ^ (2*uk7 (ABL/2) (2*k+2) (dg/2) rre 2)∣
    X ^ (2*dg)*Polynomial.resultant A0_sh_eff (VZ x0 y0 ARe) ABL dg:=by
   have hsq:=pow_dvd_pow_of_dvd K5 2
   rw[← pow_mul,mul_comm _ 2,i4,mul_pow,← pow_mul,mul_comm dg 2] at hsq
   have SF:=Sji A0_loc g1 (ABL/2) (dg/2) M5 K4
   rw[← hA0_loc_eq,← hg1_eq,show 2*(ABL/2)=ABL by omega,
    show 2*(dg/2)=dg by omega] at SF
   rwa [← SF] at hsq
  by_cases hle:2*dg≤2*uk7 (ABL/2) (2*k+2) (dg/2) rre 2
  ·have A4x:(X:Polynomial F) ^ (2*uk7 (ABL/2) (2*k+2) (dg/2) rre 2)=
     (X:Polynomial F) ^ (2*dg)*(X:Polynomial F) ^ (2*uk7 (ABL/2) (2*k+2) (dg/2) rre 2-2*dg):=by
    rw[← pow_add,Nat.add_sub_of_le hle]
   rw[A4x] at Q9
   exact (mul_dvd_mul_iff_left (pow_ne_zero (2*dg) Polynomial.X_ne_zero)).mp Q9
  ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge hle),pow_zero];exact one_dvd _
 ·
  rw[add_comm,pow_add];apply mul_dvd_mul RK
  apply EpN x0 _ _
  rw[← Q4]
  set d0':ℕ:=A0_sh_eff.natDegree
  have Uj:d0'∈List.range (ABL+1):=List.mem_range.mpr (by omega)
  have GWi:((List.range (ABL+1)).map (fun d0=>
    ug0 d0 (2*k-2) dg rre+(ABL-d0)*(rre-dg))).foldl Nat.min
     (ug0 0 (2*k-2) dg rre+ABL*(rre-dg))≤
    ug0 d0' (2*k-2) dg rre+(ABL-d0')*(rre-dg):=by
   have U6:∀ (l:List ℕ) (f:ℕ→ℕ) (init:ℕ),
     (l.map f).foldl Nat.min init=l.foldl (fun acc y=>Nat.min acc (f y)) init:=by
    intro l f;induction l with
    | nil=>intro _;rfl
    | cons a t ih=>intro init;simp only[List.map_cons,List.foldl_cons];exact ih _
   rw[U6]
   exact Nt (List.range (ABL+1)) _ _ d0' Uj
  refine (pow_dvd_pow X GWi).trans ?_
  have Ub:BR8 (0:F) 0 A0_sh_eff (2*k-2):=by
   intro i j hij;rw[IC4]
   by_cases hj:j % 2=0
   ·have heq:=congrArg (fun p:Nd F=>(p.coeff j).coeff i) P5
    have N6:(X*VZ x0 y0 C0_exp).coeff j=0:=by
     cases j with
     | zero=>rw[Polynomial.coeff_X_mul_zero]
     | succ j'=>
       rw[Polynomial.coeff_X_mul]
       ext i';by_contra hnz;have:=u23 x0 y0 C0_exp Ln j' i' hnz;omega
    rw[Polynomial.coeff_add,N6,add_zero] at heq
    rw[← heq];exact EzX i j hij
   ·by_contra hnz;have:=O2 j i hnz;omega
  have Q0:BR8 (0:F) 0 (VZ x0 y0 ARe) rre:=by
   intro i j hij;rw[IC4];exact um7 x0 y0 ARe i j hij
  have To:Polynomial.resultant A0_sh_eff (VZ x0 y0 ARe) ABL dg=
    (VZ x0 y0 ARe).leadingCoeff ^ (ABL-d0')*
     Polynomial.resultant A0_sh_eff (VZ x0 y0 ARe) d0' dg:=by
   have Dbq:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs=>
    rw[show ABL=d0'+(ABL-d0') by omega,
     Polynomial.resultant_add_left_deg _ _ d0' dg (ABL-d0') le_rfl,
     show (VZ x0 y0 ARe).coeff dg=(VZ x0 y0 ARe).leadingCoeff by
      rw[Polynomial.leadingCoeff,K3],
     Dbq,one_pow,one_mul]
  rw[To,add_comm,pow_add]
  apply mul_dvd_mul
  ·have Xs:X ^ (rre-dg)∣(VZ x0 y0 ARe).leadingCoeff:=by
    have h1:=u8C (0:F) 0 (VZ x0 y0 ARe) dg rre K3 Q0
    simpa using h1
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd Xs (ABL-d0')
  ·have h2:=G3n (0:F) 0 A0_sh_eff (VZ x0 y0 ARe) d0' (2*k-2) dg rre
    Ub Q0 le_rfl (le_of_eq K3)
   rwa [IC4,IC4] at h2
end KerDResultants
section KerD2UFD
variable {F:Type*} [Field F] [CharP F 2]
end KerD2UFD
end
section
section KerD2UFD
variable {F:Type*} [Field F] [CharP F 2]
section
lemma u1w {A:Type*} [CommRing A] [CharP A 2] (p:Polynomial A):
  p.derivative=0↔∀ j,j % 2=1→p.coeff j=0:=by
 constructor
 ·intro h j hj
  have h0:=congrArg (fun q:Polynomial A=>q.coeff (j-1)) h
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,← Nat.cast_succ,Nat.succ_eq_add_one,
   show j-1+1=j by omega] at h0
  have A1z:((j:ℕ):A)=1:=by
   have:j=2*(j/2)+1:=by omega
   rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    CharTwo.two_eq_zero,zero_mul,zero_add]
  rwa [A1z,mul_one] at h0
 ·intro h;ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,← Nat.cast_succ]
  by_cases hn:(n+1) % 2=1
  ·rw[h (n+1) hn,zero_mul]
  ·have hev:((n+1:ℕ):A)=0:=by
    have:n+1=2*((n+1)/2):=by omega
    rw[this,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
   rw[hev,mul_zero]
lemma GAE {A:Type*} [CommRing A] [CharP A 2] {p:Polynomial A}
  (hp:p.derivative=0):p.natDegree % 2=0:=by
 by_cases h0:p=0
 ·simp[h0]
 ·by_contra UA
  have A1z:p.natDegree % 2=1:=by omega
  have hz:=(u1w p).mp hp p.natDegree A1z
  exact Polynomial.leadingCoeff_ne_zero.mpr h0 hz
lemma Mwa (g:Nd F):
  ubi.ABp g=0↔∀ j i,i % 2=1→(g.coeff j).coeff i=0:=by
 constructor
 ·intro h j i hi
  have hj:(g.coeff j).derivative=0:=by
   have:=congrArg (fun p:Nd F=>p.coeff j) h
   rwa [ubi.ATa,Polynomial.coeff_zero] at this
  exact (u1w (g.coeff j)).mp hj i hi
 ·intro h;rw[Polynomial.ext_iff];intro j
  rw[ubi.ATa,Polynomial.coeff_zero]
  exact (u1w (g.coeff j)).mpr (h j)
lemma OsA (g:Nd F):ubi.ABp (g ^ 2)=0:=by
 rw[sq,ubi.BK1,mul_comm g (ubi.ABp g),CharTwo.add_self_eq_zero]
lemma Rsr (g:Nd F) (k:ℕ):ubi.ABp (g ^ (2*k))=0:=by
 rw[mul_comm,pow_mul];exact OsA (g ^ k)
lemma Oy1 (p:Polynomial F):ubi.ABp (C p)=C p.derivative:=by
 rw[Polynomial.ext_iff];intro j
 rw[ubi.ATa,Polynomial.coeff_C,Polynomial.coeff_C]
 split_ifs<;>simp
lemma ICk (g:Nd F):(ubi.ABp g).natDegree≤g.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
 rw[ubi.ATa,Polynomial.coeff_eq_zero_of_natDegree_lt hj,Polynomial.derivative_zero]
lemma Rsn {A:Type*} [CommRing A] [CharP A 2] (p:Polynomial A) (k:ℕ):
  (p ^ (2*k)).derivative=0:=by
 rw[mul_comm,pow_mul,sq,Polynomial.derivative_mul,mul_comm (p ^ k) _,CharTwo.add_self_eq_zero]
lemma GAF (f g:Nd F) (h:f.derivative=ubi.ABp g):
  f.natDegree≤g.natDegree+1∨f.natDegree % 2=0:=by
 by_cases hev:f.natDegree % 2=0
 ·exact Or.inr hev
 ·left
  have hf0:f≠0:=by intro h0;simp[h0] at hev
  have A1z:f.natDegree % 2=1:=by omega
  have AGG:1≤f.natDegree:=by omega
  have A2R:(f.derivative).coeff (f.natDegree-1)≠0:=by
   rw[Polynomial.coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,
    show f.natDegree-1+1=f.natDegree by omega]
   have hc1:((f.natDegree:ℕ):Polynomial F)=1:=by
    have:f.natDegree=2*(f.natDegree/2)+1:=by omega
    rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
     CharTwo.two_eq_zero,zero_mul,zero_add]
   rw[hc1,mul_one]
   exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have B6h:f.natDegree-1≤(f.derivative).natDegree:=Polynomial.le_natDegree_of_ne_zero A2R
  have CfE:(f.derivative).natDegree≤g.natDegree:=by rw[h];exact ICk g
  omega
theorem SNg {XB:Wa F} (C9k:ADM XB=0) (AOH:XB.natDegree≤1):
  (XB.coeff 1).derivative=0∧
  (XB.coeff 1).natDegree % 2=0∧
  (XB.coeff 0).derivative=ubi.ABp (XB.coeff 1)∧
  ((XB.coeff 0).natDegree≤(XB.coeff 1).natDegree+1∨(XB.coeff 0).natDegree % 2=0):=by
 have hc2:=congrArg (fun Q:Wa F=>Q.coeff 2) C9k
 rw[uhv,Polynomial.coeff_zero,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:XB.natDegree<2)] at hc2
 have hd0:ubi.ABp (0:Nd F)=0:=by
  rw[Polynomial.ext_iff];intro j;simp[ubi.ATa]
 rw[hd0,zero_add] at hc2
 simp only[show (2:ℕ)≠0 by omega,↓reduceIte,show 2-1=1 by rfl] at hc2
 have hc1:=congrArg (fun Q:Wa F=>Q.coeff 1) C9k
 rw[uhv,Polynomial.coeff_zero] at hc1
 simp only[one_ne_zero,↓reduceIte,Nat.sub_self] at hc1
 have EzZ:(XB.coeff 0).derivative=ubi.ABp (XB.coeff 1):=by
  have h:=congrArg (·+ubi.ABp (XB.coeff 1)) hc1
  rw[zero_add,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact ⟨hc2,GAE hc2,EzZ,
  GAF _ _ EzZ⟩
theorem IB5 {XB:Wa F} (C9k:ADM XB=0) (AOH:XB.natDegree≤2):
  (XB.coeff 2).derivative=0∧
  (XB.coeff 2).natDegree % 2=0∧
  (XB.coeff 1).derivative=ubi.ABp (XB.coeff 2)∧
  ((XB.coeff 1).natDegree≤(XB.coeff 2).natDegree+1∨(XB.coeff 1).natDegree % 2=0)∧
  (XB.coeff 0).derivative=ubi.ABp (XB.coeff 1)∧
  ((XB.coeff 0).natDegree≤(XB.coeff 1).natDegree+1∨(XB.coeff 0).natDegree % 2=0):=by
 have hd0:ubi.ABp (0:Nd F)=0:=by
  rw[Polynomial.ext_iff];intro j;simp[ubi.ATa]
 have hc3:=congrArg (fun Q:Wa F=>Q.coeff 3) C9k
 rw[uhv,Polynomial.coeff_zero,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:XB.natDegree<3),hd0,zero_add] at hc3
 simp only[show (3:ℕ)≠0 by omega,↓reduceIte,show 3-1=2 by rfl] at hc3
 have hc2:=congrArg (fun Q:Wa F=>Q.coeff 2) C9k
 rw[uhv,Polynomial.coeff_zero] at hc2
 simp only[show (2:ℕ)≠0 by omega,↓reduceIte,show 2-1=1 by rfl] at hc2
 have Gpx:(XB.coeff 1).derivative=ubi.ABp (XB.coeff 2):=by
  have h:=congrArg (·+ubi.ABp (XB.coeff 2)) hc2
  rw[zero_add,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 have hc1:=congrArg (fun Q:Wa F=>Q.coeff 1) C9k
 rw[uhv,Polynomial.coeff_zero] at hc1
 simp only[one_ne_zero,↓reduceIte,Nat.sub_self] at hc1
 have EzZ:(XB.coeff 0).derivative=ubi.ABp (XB.coeff 1):=by
  have h:=congrArg (·+ubi.ABp (XB.coeff 1)) hc1
  rw[zero_add,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact ⟨hc3,GAE hc3,Gpx,
  GAF _ _ Gpx,EzZ,
  GAF _ _ EzZ⟩
lemma Jpa {K:Type*} [Field K] {p:K[X]} (hp:Irreducible p):
  0<p.natDegree:=
 Nat.pos_of_ne_zero fun h0=>hp.not_isUnit
  (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree hp.ne_zero,h0];rfl))
open scoped Classical in
lemma IB2 {p:Nd F} (hp:p.IsPrimitive):
  ∀ n:ℕ,(p ^ n).IsPrimitive
 | 0=>by rw[pow_zero];exact Polynomial.isPrimitive_one
 | n+1=>by rw[pow_succ];exact (IB2 hp n).mul hp
lemma Mxx {K:Type*} [Field K] [CharP K 2]:
  ∀ n:ℕ,∀ g:K[X],g.natDegree≤n→g.derivative≠0→
   ∃ (p r:K[X]) (k:ℕ),Irreducible p∧p.derivative≠0∧g=p ^ (2*k+1)*r∧¬ p∣r:=by
 classical
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih=>
  intro g hgn hgd
  have hg0:g≠0:=by intro h0;subst h0;simp at hgd
  have kq:0<g.natDegree:=by
   by_contra h0
   have hC:=Polynomial.eq_C_of_natDegree_eq_zero (p:=g) (by omega)
   rw[hC,Polynomial.derivative_C] at hgd;exact hgd rfl
  have Zn:¬ IsUnit g:=fun hu=>by
   have:=Polynomial.natDegree_eq_zero_of_isUnit hu;omega
  obtain ⟨p,L6,Ilz⟩:=WfDvdMonoid.exists_irreducible_factor Zn hg0
  have kN:Prime p:=UniqueFactorizationMonoid.irreducible_iff_prime.mp L6
  have Eru:0<p.natDegree:=Jpa L6
  have Kj:∃ m:ℕ,1≤m∧p ^ m∣g∧¬ p ^ (m+1)∣g:=by
   have CZN:∃ m:ℕ,¬ p ^ (m+1)∣g:=by
    refine ⟨g.natDegree,fun hd=>?_⟩
    have hle:=Polynomial.natDegree_le_of_dvd hd hg0
    rw[Polynomial.natDegree_pow] at hle;nlinarith only[hle,Eru]
   let m0:=Nat.find CZN
   have Mp:¬ p ^ (m0+1)∣g:=Nat.find_spec CZN
   have Xx:1≤m0:=by
    by_contra h0
    have k6:m0=0:=by omega
    rw[k6,zero_add,pow_one] at Mp;exact Mp Ilz
   have Xv:p ^ m0∣g:=by
    have hlt:=Nat.find_min CZN (show m0-1<m0 by omega)
    push Not at hlt;rwa [show m0-1+1=m0 by omega] at hlt
   exact ⟨m0,Xx,Xv,Mp⟩
  obtain ⟨m,hm1,⟨r,DQW⟩,hnot_succ⟩:=Kj
  have QL:¬ p∣r:=by
   intro ⟨s,hs⟩;apply hnot_succ;refine ⟨s,?_⟩
   rw[DQW,hs,pow_succ];ring
  have hr0:r≠0:=by intro h0;subst h0;rw[mul_zero] at DQW;exact hg0 DQW
  have kv:r.natDegree<g.natDegree:=by
   rw[DQW,Polynomial.natDegree_mul (pow_ne_zero m L6.ne_zero) hr0,Polynomial.natDegree_pow]
   nlinarith only[hm1,Eru]
  by_cases hpd_odd:p.derivative≠0∧m % 2=1
  ·exact ⟨p,r,m/2,L6,hpd_odd.1,by rwa [show 2*(m/2)+1=m by omega],QL⟩
  ·have jt:(p ^ m).derivative=0:=by
    by_cases hpd0:p.derivative=0
    ·rw[Polynomial.derivative_pow,hpd0,mul_zero]
    ·have ks:m % 2≠1:=fun h=>hpd_odd ⟨hpd0,h⟩
     have hev:m=2*(m/2):=by omega
     rw[hev];exact Rsn p (m/2)
   have kC:r.derivative≠0:=by
    intro h0;apply hgd
    rw[DQW,Polynomial.derivative_mul,jt,h0,zero_mul,mul_zero,add_zero]
   obtain ⟨p',r',k',hp'_irr,hp'_d,Fo4,hp'_ndvd⟩:=ih r.natDegree (by omega) r le_rfl kC
   have PL:Prime p':=UniqueFactorizationMonoid.irreducible_iff_prime.mp hp'_irr
   have Up:¬ p'∣p ^ m:=by
    intro hdiv
    have U7:p'∣p:=PL.dvd_of_dvd_pow hdiv
    have EYS:Associated p' p:=hp'_irr.associated_of_dvd L6 U7
    have Ur:p∣r:=(EYS.symm.dvd).trans (by rw[Fo4];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    exact QL Ur
   have TR:¬ p'∣p ^ m*r':=fun h=>
    (PL.dvd_or_dvd h).elim Up hp'_ndvd
   exact ⟨p',p ^ m*r',k',hp'_irr,hp'_d,by rw[DQW,Fo4];ring,TR⟩
lemma u4M (pK:Polynomial (RatFunc F)) (hpK:pK≠0):
  ∃ p:Nd F,p.IsPrimitive∧p≠0∧p.natDegree=pK.natDegree∧
   Associated (p.map (algebraMap (Polynomial F) (RatFunc F))) pK:=by
 classical
 let ι:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have EHw:∀ j:ℕ,∃ (n d:Polynomial F),d≠0∧pK.coeff j*ι d=ι n:=by
  intro j
  obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial F)) (pK.coeff j)
  exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using EHw
 let D:Polynomial F:=∏ j∈Finset.range (pK.natDegree+1),den j
 have EI2:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>hden_ne j
 let q:Nd F:=∑ j∈Finset.range (pK.natDegree+1),
  Polynomial.monomial j (num j*∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l)
 have D1z:q.map ι=C (ι D)*pK:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hj:j<pK.natDegree+1
  ·have Ers:j∈Finset.range (pK.natDegree+1):=Finset.mem_range.mpr hj
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have GU2:D=den j*∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l:=
     (Finset.mul_prod_erase _ _ Ers).symm
    rw[GU2,map_mul,map_prod,← hden_eq j];ring
   ·intro l _ UA;simp[Polynomial.coeff_monomial,UA]
   ·intro hnot;exact absurd Ers hnot
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:pK.natDegree<j),mul_zero]
   dsimp only[q];rw[udi]
   have h0:(∑ x∈Finset.range (pK.natDegree+1),
     (Polynomial.monomial x (num x*∏ l∈(Finset.range (pK.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero;intro x hx
    have:=Finset.mem_range.mp hx
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[h0,map_zero]
 have C7U:q≠0:=by
  intro h0;rw[h0,Polynomial.map_zero] at D1z
  have DeN:ι D≠0:=fun h=>EI2 (hι (by rwa [map_zero]))
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr DeN) hpK) D1z.symm
 let p:Nd F:=q.primPart
 have Cxn:p.IsPrimitive:=q.isPrimitive_primPart
 have Bu4:p≠0:=q.primPart_ne_zero
 have Uh:q.content≠0:=(Polynomial.content_eq_zero_iff).not.mpr C7U
 have MN:ι q.content≠0:=fun h=>Uh (hι (by rwa [map_zero]))
 have SE:ι D≠0:=fun h=>EI2 (hι (by rwa [map_zero]))
 have Ert:p.map ι=C ((ι q.content)⁻¹*ι D)*pK:=by
  have EYV:=congrArg (Polynomial.map ι) q.eq_C_content_mul_primPart
  rw[Polynomial.map_mul,Polynomial.map_C,D1z] at EYV
  have hm:=congrArg (C (ι q.content)⁻¹*·) EYV
  simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ MN,map_one,one_mul] at hm
  rw[← hm,map_mul,mul_assoc]
 have hu:IsUnit (C ((ι q.content)⁻¹*ι D):Polynomial (RatFunc F)):=
  Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero MN) SE))
 obtain ⟨u,hu_eq⟩:=hu
 refine ⟨p,Cxn,Bu4,?_,⟨u⁻¹,?_⟩⟩
 ·have h1:=congrArg Polynomial.natDegree Ert
  rw[Polynomial.natDegree_map_eq_of_injective hι,
   Polynomial.natDegree_C_mul (mul_ne_zero (inv_ne_zero MN) SE)] at h1
  exact h1
 ·rw[Ert,← hu_eq,mul_comm (↑u:Polynomial (RatFunc F)) pK,mul_assoc,Units.mul_inv,mul_one]
lemma Jls {p f:Nd F}
  (Cxn:p.IsPrimitive) (L5:Irreducible (p.map (algebraMap (Polynomial F) (RatFunc F))))
  (K7:p.derivative≠0) (hf0:f≠0) (k5:f.derivative=0)
  (m:ℕ) (r:Nd F) (heq:f=p ^ m*r) (CDI:¬ p∣r):
  m % 2=0:=by
 classical
 let ι:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 by_contra A1z
 have hm1:1≤m:=by omega
 have GcV:((m:ℕ):Polynomial F)=1:=by
  have:m=2*(m/2)+1:=by omega
  rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
   CharTwo.two_eq_zero,zero_mul,zero_add]
 have hd:=congrArg Polynomial.derivative heq
 rw[k5,Polynomial.derivative_mul,Polynomial.derivative_pow] at hd
 have Mr:((m:ℕ):Nd F)=1:=by rw[← map_natCast C,GcV,map_one]
 simp only[Polynomial.C_eq_natCast,Mr,one_mul] at hd
 have T4:p∣p.derivative*r:=by
  have Bu4:p ^ (m-1)≠0:=pow_ne_zero _ Cxn.ne_zero
  have A4x:p ^ m=p ^ (m-1)*p:=by rw[← pow_succ,Nat.sub_add_cancel hm1]
  rw[A4x] at hd
  have jN:p ^ (m-1)*(p.derivative*r+p*r.derivative)=0:=by
   linear_combination -hd
  have hzero:p.derivative*r+p*r.derivative=0:=(mul_eq_zero.mp jN).resolve_left Bu4
  refine ⟨r.derivative,?_⟩
  have:=congrArg (·+p*r.derivative) hzero
  rw[zero_add,add_assoc,CharTwo.add_self_eq_zero,add_zero] at this
  exact this
 have Mx:p.map ι∣(p.derivative).map ι*r.map ι:=by
  rcases T4 with ⟨q,hq⟩
  exact ⟨q.map ι,by rw[← Polynomial.map_mul,hq,Polynomial.map_mul]⟩
 have UE:Prime (p.map ι):=UniqueFactorizationMonoid.irreducible_iff_prime.mp L5
 rcases UE.dvd_or_dvd Mx with hdvd_d | hdvd_r
 ·have GcG:(p.derivative).map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr K7
  have hle:=Polynomial.natDegree_le_of_dvd hdvd_d GcG
  rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι] at hle
  have hlt:=Polynomial.natDegree_derivative_lt (p:=p) (fun h0=>
   K7 (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C]))
  omega
 ·exact CDI (Cxn.dvd_of_fraction_map_dvd_fraction_map hdvd_r)
theorem SNj {XB:Wa F}
  (C9k:ADM XB=0) (AOH:XB.natDegree≤2)
  (A92:XB.coeff 1≠0) (ByE:XB.coeff 2≠0):
  let f1:=XB.coeff 1
  let f2:=XB.coeff 2
  let ι:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
  ∃ (qX:Polynomial F) (ARe h1 h2:Nd F),
   qX≠0∧ARe.IsPrimitive∧ARe≠0∧h1≠0∧h2≠0∧
   f1=C qX*ARe*h1∧
   f2=C qX*ARe*h2∧
   IsRelPrime (h1.map ι) (h2.map ι)∧
   ARe.derivative=0∧
   (C qX*ARe).derivative=0∧
   h2.derivative=0∧
   (C qX*ARe).natDegree=ARe.natDegree∧
   ARe.natDegree % 2=0∧
   ARe∣ubi.ABp ARe*h2:=by
 intro f1 f2 ι
 classical
 change f1≠0 at A92
 change f2≠0 at ByE
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have ⟨GcK,_,Ls,_,_,_⟩:=IB5 C9k AOH
 set f1K:Polynomial (RatFunc F):=f1.map ι
 set f2K:Polynomial (RatFunc F):=f2.map ι
 have kT:f1K≠0:=(Polynomial.map_ne_zero_iff hι).mpr A92
 have Wg:f2K≠0:=(Polynomial.map_ne_zero_iff hι).mpr ByE
 let gK:Polynomial (RatFunc F):=EuclideanDomain.gcd f1K f2K
 have ZT:gK≠0:=fun h0=>Wg (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
 obtain ⟨ARe,EG3,Ciy,hgP_deg,hgP_assoc⟩:=u4M gK ZT
 have Um:ARe∣f1:=
  EG3.dvd_of_fraction_map_dvd_fraction_map (hgP_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left f1K f2K))
 have Un:ARe∣f2:=
  EG3.dvd_of_fraction_map_dvd_fraction_map (hgP_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right f1K f2K))
 rcases Um with ⟨h1_raw,hh1_raw⟩
 rcases Un with ⟨h2_raw,hh2_raw⟩
 have kZ:h1_raw≠0:=fun h0=>A92 (by rw[hh1_raw,h0,mul_zero])
 have Xf:h2_raw≠0:=fun h0=>ByE (by rw[hh2_raw,h0,mul_zero])
 let qX:Polynomial F:=EuclideanDomain.gcd h1_raw.content h2_raw.content
 have Da7:qX≠0:=fun h0=>
  (Polynomial.content_eq_zero_iff.not.mpr Xf) (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
 have Us:C qX∣h1_raw:=
  (_root_.map_dvd C (EuclideanDomain.gcd_dvd_left _ _)).trans h1_raw.C_content_dvd
 have Ut:C qX∣h2_raw:=
  (_root_.map_dvd C (EuclideanDomain.gcd_dvd_right _ _)).trans h2_raw.C_content_dvd
 rcases Us with ⟨h1,mZ⟩
 rcases Ut with ⟨h2,hh2⟩
 have Cil:f1=C qX*ARe*h1:=by rw[hh1_raw,mZ];ring
 have Cco:f2=C qX*ARe*h2:=by rw[hh2_raw,hh2];ring
 have D1y:h1≠0:=fun h0=>A92 (by rw[Cil,h0,mul_zero])
 have C6o:h2≠0:=fun h0=>ByE (by rw[Cco,h0,mul_zero])
 have Clh:IsRelPrime (h1.map ι) (h2.map ι):=by
  intro d hd1 hd2
  have N9:ι qX≠0:=fun h=>Da7 (hι (by rwa [map_zero]))
  have hqU:IsUnit (C (ι qX):Polynomial (RatFunc F)):=Polynomial.isUnit_C.mpr (IsUnit.mk0 _ N9)
  have i8:f1K=C (ι qX)*ARe.map ι*h1.map ι:=by
   dsimp[f1K];rw[Cil,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C]
  have i9:f2K=C (ι qX)*ARe.map ι*h2.map ι:=by
   dsimp[f2K];rw[Cco,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C]
  have Yd:ARe.map ι*d∣gK:=by
   apply EuclideanDomain.dvd_gcd
   ·rw[i8];rcases hd1 with ⟨a,ha⟩;exact ⟨C (ι qX)*a,by rw[ha];ring⟩
   ·rw[i9];rcases hd2 with ⟨b,hb⟩;exact ⟨C (ι qX)*b,by rw[hb];ring⟩
  have Vv:ARe.map ι*d∣ARe.map ι:=Yd.trans hgP_assoc.symm.dvd
  rcases Vv with ⟨w,hw⟩
  have UA:ARe.map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr Ciy
  have hdw:d*w=1:=mul_left_cancel₀ UA (by
   calc
    ARe.map ι*(d*w)=ARe.map ι*d*w:=by ring
    _=ARe.map ι:=hw.symm
    _=ARe.map ι*1:=(mul_one _).symm)
  exact isUnit_iff_exists_inv.mpr ⟨w,hdw⟩
 have EI3:ARe.derivative=0:=by
  by_contra hgd
  have Zk:(ARe.map ι).derivative≠0:=by
   rw[Polynomial.derivative_map];exact (Polynomial.map_ne_zero_iff hι).mpr hgd
  obtain ⟨pK,rK,k,hpK_irr,hpK_d,hgK_fac,hpK_ndvd_r⟩:=
   Mxx (ARe.map ι).natDegree (ARe.map ι) le_rfl Zk
  obtain ⟨p,Cxn,Bu4,hp_deg,hp_assoc⟩:=u4M pK hpK_irr.ne_zero
  have L5:Irreducible (p.map ι):=hp_assoc.irreducible_iff.mpr hpK_irr
  have K7:p.derivative≠0:=by
   intro h0;apply hpK_d
   obtain ⟨u,hu⟩:=hp_assoc
   have NL:(u:Polynomial (RatFunc F)).derivative=0:=by
    have hdu:=Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw[Polynomial.eq_C_of_natDegree_eq_zero hdu,Polynomial.derivative_C]
   rw[← hu,Polynomial.derivative_mul,Polynomial.derivative_map,h0,Polynomial.map_zero,NL]
   simp
  have Kj:∀ (q:Nd F),q≠0→∃ m r,q=p ^ m*r∧¬ p∣r:=by
   intro q hq0
   have Eru:0<p.natDegree:=by rw[hp_deg];exact Jpa hpK_irr
   have CZN:∃ m:ℕ,¬ p ^ (m+1)∣q:=by
    refine ⟨q.natDegree,fun hd=>?_⟩
    have hle:=Polynomial.natDegree_le_of_dvd hd hq0
    rw[Polynomial.natDegree_pow] at hle;nlinarith only[hle,Eru]
   let m:=Nat.find CZN
   have hnot:¬ p ^ (m+1)∣q:=Nat.find_spec CZN
   have AuL:p ^ m∣q:=by
    by_cases hm0:m=0
    ·rw[hm0,pow_zero];exact one_dvd _
    ·have hlt:=Nat.find_min CZN (show m-1<m by omega)
     push Not at hlt;rwa [show m-1+1=m by omega] at hlt
   rcases AuL with ⟨r,hr⟩
   refine ⟨m,r,hr,fun ⟨s,hs⟩=>hnot ⟨s,?_⟩⟩
   rw[hr,hs,pow_succ];ring
  obtain ⟨e2,q2,hf2_p,hp_ndvd_q2⟩:=Kj f2 ByE
  have Z2:e2 % 2=0:=Jls Cxn L5 K7 ByE GcK e2 q2 hf2_p hp_ndvd_q2
  obtain ⟨e1,q1,hf1_p,hp_ndvd_q1⟩:=Kj f1 A92
  have PR:p ^ (2*k+1)∣ARe:=by
   refine (IB2 Cxn (2*k+1)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rw[Polynomial.map_pow,hgK_fac]
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_assoc.dvd _) _
  have Td:¬ p ^ (2*k+2)∣ARe:=by
   intro hd
   have hdK:pK ^ (2*k+2)∣pK ^ (2*k+1)*rK:=by
    rw[← hgK_fac]
    exact (pow_dvd_pow_of_dvd hp_assoc.symm.dvd _).trans (by
     rcases hd with ⟨s,hs⟩;exact ⟨s.map ι,by rw[hs,Polynomial.map_mul,Polynomial.map_pow]⟩)
   have UD:pK∣rK:=by
    rcases hdK with ⟨s,hs⟩
    have h1:pK ^ (2*k+1)*rK=pK ^ (2*k+1)*(pK*s):=by
     rw[hs,pow_succ];ring
    exact ⟨s,mul_left_cancel₀ (pow_ne_zero _ hpK_irr.ne_zero) h1⟩
   exact hpK_ndvd_r UD
  have Xy:2*k+1≤e1∧2*k+1≤e2:=by
   have Rv:∀ (q r:Nd F) (e:ℕ),q=p ^ e*r→¬ p∣r→p ^ (2*k+1)∣q→2*k+1≤e:=by
    intro q r e hqr hnd hd
    by_contra hlt
    have hle:e+1≤2*k+1:=by omega
    have hd1:p ^ (e+1)∣p ^ e*r:=(pow_dvd_pow p hle).trans (hqr ▸ hd)
    rcases hd1 with ⟨s,hs⟩
    have h1:p ^ e*r=p ^ e*(p*s):=by rw[hs,pow_succ];ring
    exact hnd ⟨s,mul_left_cancel₀ (pow_ne_zero _ Bu4) h1⟩
   exact ⟨Rv f1 q1 e1 hf1_p hp_ndvd_q1 (PR.trans (by rw[Cil];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)),
       Rv f2 q2 e2 hf2_p hp_ndvd_q2 (PR.trans (by rw[Cco];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))⟩
  have Yz:e1=2*k+1:=by
   by_contra UA
   have h1:2*k+2≤e1:=by omega
   have h2:2*k+2≤e2:=by omega
   apply Td
   refine (IB2 Cxn (2*k+2)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rw[Polynomial.map_pow]
   refine (EuclideanDomain.dvd_gcd ?_ ?_).trans hgP_assoc.symm.dvd
   ·exact (pow_dvd_pow _ h1).trans (by
     dsimp[f1K];rw[hf1_p,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
   ·exact (pow_dvd_pow _ h2).trans (by
     dsimp[f2K];rw[hf2_p,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
  have Z3:2*k+1≤e2:=Xy.2
  have Te:p ^ e2∣ubi.ABp f2:=by
   rw[hf2_p,ubi.BK1,show e2=2*(e2/2) by omega,Rsr,zero_mul,zero_add]
   exact dvd_mul_right _ _
  have UN:p ^ (2*k+1)∣f1.derivative:=
   (pow_dvd_pow p Z3).trans (Ls.symm ▸ Te)
  have Wf:f1.derivative=p ^ (2*k)*p.derivative*q1+p ^ (2*k+1)*q1.derivative:=by
   rw[hf1_p,Yz,Polynomial.derivative_mul,Polynomial.derivative_pow]
   have GcV:((2*k+1:ℕ):Polynomial F)=1:=by
    rw[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,CharTwo.two_eq_zero,zero_mul,zero_add]
   have Mr:((2*k+1:ℕ):Nd F)=1:=by rw[← map_natCast C,GcV,map_one]
   simp only[Polynomial.C_eq_natCast,Mr,one_mul,show 2*k+1-1=2*k by omega]
  have Tf:p ^ (2*k+1)∣p ^ (2*k)*p.derivative*q1:=by
   rcases UN with ⟨s,hs⟩
   refine ⟨s+q1.derivative,?_⟩
   have h:=congrArg (·+p ^ (2*k+1)*q1.derivative) (hs.symm.trans Wf)
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
   linear_combination -h
  have TT:p∣p.derivative*q1:=by
   rcases Tf with ⟨s,hs⟩
   have h1:p ^ (2*k)*(p.derivative*q1)=p ^ (2*k)*(p*s):=by
    rw[pow_succ] at hs;linear_combination hs
   exact ⟨s,mul_left_cancel₀ (pow_ne_zero _ Bu4) h1⟩
  have Mx:p.map ι∣(p.derivative).map ι*q1.map ι:=by
   rcases TT with ⟨s,hs⟩;exact ⟨s.map ι,by rw[← Polynomial.map_mul,hs,Polynomial.map_mul]⟩
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp L5).dvd_or_dvd Mx with hdvd_d | hdvd_q
  ·have hle:=Polynomial.natDegree_le_of_dvd hdvd_d ((Polynomial.map_ne_zero_iff hι).mpr K7)
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι] at hle
   have hlt:=Polynomial.natDegree_derivative_lt (p:=p) (fun h0=>
    K7 (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C]))
   omega
  ·exact hp_ndvd_q1 (Cxn.dvd_of_fraction_map_dvd_fraction_map hdvd_q)
 have Gpz:(C qX*ARe).derivative=0:=by
  rw[Polynomial.derivative_mul,Polynomial.derivative_C,EI3,zero_mul,mul_zero,add_zero]
 have Fr4:h2.derivative=0:=by
  have hd:=congrArg Polynomial.derivative Cco
  rw[GcK,Polynomial.derivative_mul,Gpz,zero_mul,zero_add] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero (Polynomial.C_ne_zero.mpr Da7) Ciy)
 have FGl:ARe∣ubi.ABp ARe*h2:=by
  have heq:(C qX*ARe)*h1.derivative=
    (C qX.derivative*ARe+C qX*ubi.ABp ARe)*h2+
     (C qX*ARe)*ubi.ABp h2:=by
   have hL:f1.derivative=(C qX*ARe)*h1.derivative:=by
    rw[Cil,Polynomial.derivative_mul,Gpz,zero_mul,zero_add]
   have hR:ubi.ABp f2=
     (C qX.derivative*ARe+C qX*ubi.ABp ARe)*h2+
      (C qX*ARe)*ubi.ABp h2:=by
    rw[Cco,ubi.BK1,ubi.BK1,Oy1]
   rw[← hL,← hR,Ls]
  have Yt:ARe∣C qX*(ubi.ABp ARe*h2):=by
   refine ⟨C qX*h1.derivative+C qX*ubi.ABp h2+C qX.derivative*h2,?_⟩
   have h0:C qX*(ubi.ABp ARe*h2)+
     ARe*(C qX*h1.derivative+C qX*ubi.ABp h2+C qX.derivative*h2)=0:=by
    have AyQ:=congrArg (·+(C qX*ARe)*h1.derivative) heq
    rw[CharTwo.add_self_eq_zero] at AyQ
    have h2z:∀ a:Nd F,a+a=0:=CharTwo.add_self_eq_zero
    linear_combination -AyQ
   have CZN:=congrArg (·+ARe*(C qX*h1.derivative+C qX*ubi.ABp h2+C qX.derivative*h2)) h0
   rw[zero_add,add_assoc,CharTwo.add_self_eq_zero,add_zero] at CZN
   exact CZN
  refine EG3.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
  rcases Yt with ⟨w,hw⟩
  have N9:ι qX≠0:=fun h=>Da7 (hι (h.trans (map_zero ι).symm))
  refine ⟨C (ι qX)⁻¹*w.map ι,?_⟩
  have hm:=congrArg (Polynomial.map ι) hw
  rw[Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C] at hm
  have hm':=congrArg (C (ι qX)⁻¹*·) hm
  simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ N9,map_one,one_mul] at hm'
  change (ubi.ABp ARe*h2).map ι=ARe.map ι*(C (ι qX)⁻¹*w.map ι)
  rw[Polynomial.map_mul,hm',Polynomial.map_mul];ring
 exact ⟨qX,ARe,h1,h2,Da7,EG3,Ciy,D1y,C6o,
  Cil,Cco,Clh,EI3,Gpz,Fr4,Polynomial.natDegree_C_mul Da7,
  GAE EI3,FGl⟩
end
section
lemma Mwb {ARe:Nd F} (hg:ARe≠0)
  (AuL:ARe∣ubi.ABp ARe):ubi.ABp ARe=0:=by
 classical
 rcases AuL with ⟨c,hc⟩
 by_cases hc0:c=0
 ·rw[hc,hc0,mul_zero]
 ·exfalso
  have YZ:c.natDegree=0:=by
   have h1:=ICk ARe
   rw[hc,Polynomial.natDegree_mul hg hc0] at h1;omega
  have T2:c=C (c.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero YZ
  have Lq:c.coeff 0≠0:=fun h=>hc0 (by rw[T2,h,map_zero])
  have D26:ARe.support.Nonempty:=Polynomial.support_nonempty.mpr hg
  obtain ⟨j0,hj0_mem,hj0_max⟩:=Finset.exists_max_image ARe.support (fun j=>(ARe.coeff j).natDegree) D26
  have Rt:ARe.coeff j0≠0:=Polynomial.mem_support_iff.mp hj0_mem
  have A2R:=congrArg (fun p:Nd F=>p.coeff j0) hc
  rw[ubi.ATa,T2,Polynomial.coeff_mul_C] at A2R
  have Tu:(ARe.coeff j0).derivative≠0:=by
   rw[A2R];exact mul_ne_zero Rt Lq
  have hlt:=Polynomial.natDegree_derivative_lt (p:=ARe.coeff j0) (fun h0=>
   Tu (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C]))
  rw[A2R,Polynomial.natDegree_mul Rt Lq] at hlt
  omega
theorem Mpk {ARe h1 h2:Nd F}
  (EG3:ARe.IsPrimitive) (Ciy:ARe≠0) (D1y:h1≠0) (C6o:h2≠0)
  (EI3:ARe.derivative=0) (Fr4:h2.derivative=0)
  (Clh:IsRelPrime (h1.map (algebraMap (Polynomial F) (RatFunc F)))
            (h2.map (algebraMap (Polynomial F) (RatFunc F))))
  (FGl:ARe∣ubi.ABp ARe*h2):
  (h2.natDegree=0→∀ j i,(ARe.coeff j).coeff i≠0→i % 2=0∧j % 2=0)∧
  (ARe.natDegree=6→h2.natDegree=2→
   (∀ j i,(ARe.coeff j).coeff i≠0→i % 2=0∧j % 2=0)∨
   ∃ (uX:Polynomial F) (q g1:Nd F),
    uX≠0∧q.IsPrimitive∧q≠0∧g1≠0∧
    q.natDegree=2∧g1.natDegree=4∧
    q.derivative=0∧g1.derivative=0∧
    h2=C uX*q∧ARe=q*g1∧
    IsRelPrime (h1.map (algebraMap (Polynomial F) (RatFunc F)))
          (q.map (algebraMap (Polynomial F) (RatFunc F)))):=by
 classical
 let ι:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have O0:ubi.ABp ARe=0→
   ∀ j i,(ARe.coeff j).coeff i≠0→i % 2=0∧j % 2=0:=by
  intro hdX0 j i hnz
  constructor
  ·by_contra UA
   exact hnz ((Mwa ARe).mp hdX0 j i (by omega))
  ·by_contra UA
   have hj0:=(u1w ARe).mp EI3 j (by omega)
   rw[hj0,Polynomial.coeff_zero] at hnz;exact hnz rfl
 constructor
 ·intro GcL
  have Sz:h2=C (h2.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero GcL
  have Lq:h2.coeff 0≠0:=fun h=>C6o (by rw[Sz,h,map_zero])
  have U1:ARe∣ubi.ABp ARe:=by
   refine EG3.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rcases FGl with ⟨w,hw⟩
   have DeQ:ι (h2.coeff 0)≠0:=fun h=>Lq (hι (h.trans (map_zero ι).symm))
   refine ⟨C (ι (h2.coeff 0))⁻¹*w.map ι,?_⟩
   have hm:=congrArg (Polynomial.map ι) hw
   rw[Polynomial.map_mul,Polynomial.map_mul,Sz,Polynomial.map_C] at hm
   have hm':=congrArg (·*C (ι (h2.coeff 0))⁻¹) hm
   simp only[mul_assoc,← map_mul,mul_inv_cancel₀ DeQ,map_one,mul_one] at hm'
   change (ubi.ABp ARe).map ι=ARe.map ι*(C (ι (h2.coeff 0))⁻¹*w.map ι)
   rw[hm'];ring
  exact O0 (Mwb Ciy U1)
 ·intro hdg6 hh2_2
  let qK:Polynomial (RatFunc F):=EuclideanDomain.gcd (ARe.map ι) (h2.map ι)
  have S3:qK≠0:=fun h0=>((Polynomial.map_ne_zero_iff hι).mpr Ciy) (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨q,hq_prim,C7U,hq_deg,hq_assoc⟩:=u4M qK S3
  have Pn:q∣ARe:=
   hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))
  have M9:q∣h2:=
   hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
  have N8:q.derivative=0:=by
   by_contra hqd
   have ju:(q.map ι).derivative≠0:=by
    rw[Polynomial.derivative_map];exact (Polynomial.map_ne_zero_iff hι).mpr hqd
   obtain ⟨pK,rK,k,hpK_irr,hpK_d,hqK_fac,hpK_ndvd_r⟩:=
    Mxx (q.map ι).natDegree (q.map ι) le_rfl ju
   obtain ⟨p,Cxn,Bu4,hp_deg,hp_assoc⟩:=u4M pK hpK_irr.ne_zero
   have L5:Irreducible (p.map ι):=hp_assoc.irreducible_iff.mpr hpK_irr
   have K7:p.derivative≠0:=by
    intro h0;apply hpK_d
    obtain ⟨u,hu⟩:=hp_assoc
    have NL:(u:Polynomial (RatFunc F)).derivative=0:=by
     rw[Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit),Polynomial.derivative_C]
    rw[← hu,Polynomial.derivative_mul,Polynomial.derivative_map,h0,Polynomial.map_zero,NL];simp
   have Kj:∀ (f:Nd F),f≠0→∃ m r,f=p ^ m*r∧¬ p∣r:=by
    intro f hf0
    have Eru:0<p.natDegree:=by rw[hp_deg];exact Jpa hpK_irr
    have CZN:∃ m:ℕ,¬ p ^ (m+1)∣f:=⟨f.natDegree,fun hd=>by
     have hle:=Polynomial.natDegree_le_of_dvd hd hf0;rw[Polynomial.natDegree_pow] at hle;nlinarith only[hle,Eru]⟩
    let m:=Nat.find CZN
    have hnot:¬ p ^ (m+1)∣f:=Nat.find_spec CZN
    have AuL:p ^ m∣f:=by
     by_cases hm0:m=0
     ·rw[hm0,pow_zero];exact one_dvd _
     ·have hlt:=Nat.find_min CZN (show m-1<m by omega)
      push Not at hlt;rwa [show m-1+1=m by omega] at hlt
    rcases AuL with ⟨r,hr⟩
    exact ⟨m,r,hr,fun ⟨s,hs⟩=>hnot ⟨s,by rw[hr,hs,pow_succ];ring⟩⟩
   obtain ⟨e1,r1,hgP_p,hp_ndvd1⟩:=Kj ARe Ciy
   obtain ⟨e2,r2,hh2_p,hp_ndvd2⟩:=Kj h2 C6o
   have kf:=Jls Cxn L5 K7 Ciy EI3 e1 r1 hgP_p hp_ndvd1
   have Z2:=Jls Cxn L5 K7 C6o Fr4 e2 r2 hh2_p hp_ndvd2
   have Q1:p ^ (2*k+1)∣q:=
    (IB2 Cxn (2*k+1)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) (by
     rw[Polynomial.map_pow,hqK_fac];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_assoc.dvd _) _)
   have Pjk:2*k+1≤e1:=by
    by_contra hlt
    have hd1:p ^ (e1+1)∣p ^ e1*r1:=(pow_dvd_pow p (by omega)).trans (hgP_p ▸ Q1.trans Pn)
    rcases hd1 with ⟨s,hs⟩
    exact hp_ndvd1 ⟨s,mul_left_cancel₀ (pow_ne_zero _ Bu4) (by rw[hs,pow_succ];ring)⟩
   have Hr1:2*k+1≤e2:=by
    by_contra hlt
    have hd2:p ^ (e2+1)∣p ^ e2*r2:=(pow_dvd_pow p (by omega)).trans (hh2_p ▸ Q1.trans M9)
    rcases hd2 with ⟨s,hs⟩
    exact hp_ndvd2 ⟨s,mul_left_cancel₀ (pow_ne_zero _ Bu4) (by rw[hs,pow_succ];ring)⟩
   have jc:2*k+2≤e1:=by omega
   have je:2*k+2≤e2:=by omega
   have hdK:pK ^ (2*k+2)∣pK ^ (2*k+1)*rK:=by
    rw[← hqK_fac]
    refine (pow_dvd_pow_of_dvd hp_assoc.symm.dvd _).trans ((EuclideanDomain.dvd_gcd ?_ ?_).trans hq_assoc.symm.dvd)
    ·exact (pow_dvd_pow _ jc).trans (by rw[hgP_p,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
    ·exact (pow_dvd_pow _ je).trans (by rw[hh2_p,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
   rcases hdK with ⟨s,hs⟩
   exact hpK_ndvd_r ⟨s,mul_left_cancel₀ (pow_ne_zero _ hpK_irr.ne_zero) (by rw[hs,pow_succ];ring)⟩
  have ku:q.natDegree % 2=0:=GAE N8
  have kg:q.natDegree≤2:=(Polynomial.natDegree_le_of_dvd M9 C6o).trans (le_of_eq hh2_2)
  rcases (show q.natDegree=0∨q.natDegree=2 by omega) with hq0 | hq2
  ·
   left
   have hqU:IsUnit qK:=Polynomial.isUnit_iff_degree_eq_zero.mpr (by
    rw[Polynomial.degree_eq_natDegree S3,← hq_deg,hq0];rfl)
   have BHW:IsCoprime (ARe.map ι) (h2.map ι):=by
    obtain ⟨u,hu⟩:=hqU
    refine ⟨EuclideanDomain.gcdA (ARe.map ι) (h2.map ι)*↑u⁻¹,
        EuclideanDomain.gcdB (ARe.map ι) (h2.map ι)*↑u⁻¹,?_⟩
    have CAi:=EuclideanDomain.gcd_eq_gcd_ab (ARe.map ι) (h2.map ι)
    change qK=_ at CAi;rw[← hu] at CAi
    calc
     EuclideanDomain.gcdA (ARe.map ι) (h2.map ι)*↑u⁻¹*ARe.map ι+
       EuclideanDomain.gcdB (ARe.map ι) (h2.map ι)*↑u⁻¹*h2.map ι
      =(ARe.map ι*EuclideanDomain.gcdA (ARe.map ι) (h2.map ι)+
        h2.map ι*EuclideanDomain.gcdB (ARe.map ι) (h2.map ι))*↑u⁻¹:=by ring
     _=↑u*↑u⁻¹:=by rw[← CAi]
     _=1:=Units.mul_inv u
   have j9:ARe.map ι∣(ubi.ABp ARe).map ι:=by
    refine BHW.dvd_of_dvd_mul_right ?_
    rcases FGl with ⟨w,hw⟩
    exact ⟨w.map ι,by rw[← Polynomial.map_mul,hw,Polynomial.map_mul]⟩
   exact O0 (Mwb Ciy (EG3.dvd_of_fraction_map_dvd_fraction_map j9))
  ·
   right
   rcases Pn with ⟨g1,hg1_eq⟩
   rcases M9 with ⟨uPoly,hu_eq⟩
   have GYV:g1≠0:=fun h0=>Ciy (by rw[hg1_eq,h0,mul_zero])
   have DQX:uPoly≠0:=fun h0=>C6o (by rw[hu_eq,h0,mul_zero])
   have K4:g1.natDegree=4:=by
    have h:=congrArg Polynomial.natDegree hg1_eq
    rw[hdg6,Polynomial.natDegree_mul C7U GYV,hq2] at h;omega
   have i7:uPoly.natDegree=0:=by
    have h:=congrArg Polynomial.natDegree hu_eq
    rw[hh2_2,Polynomial.natDegree_mul C7U DQX,hq2] at h;omega
   have huC:uPoly=C (uPoly.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero i7
   have i6:uPoly.coeff 0≠0:=fun h=>DQX (by rw[huC,h,map_zero])
   have ja:g1.derivative=0:=by
    have hd:=congrArg Polynomial.derivative hg1_eq
    rw[EI3,Polynomial.derivative_mul,N8,zero_mul,zero_add] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left C7U
   have i3:IsRelPrime (h1.map ι) (q.map ι):=by
    intro d hd1 hdq
    exact Clh hd1 (hdq.trans (by rw[hu_eq,Polynomial.map_mul];exact dvd_mul_right _ _))
   exact ⟨uPoly.coeff 0,q,g1,i6,hq_prim,C7U,GYV,hq2,K4,N8,ja,
    by conv_lhs=>rw[hu_eq,huC,mul_comm],hg1_eq,i3⟩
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
open Polynomial  ubi ubw usf
open ubx udo ucq
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
theorem u9F (wY s:ℕ) (hwY:2≤wY):udw wY 0 s=1:=by
 unfold udw
 rw[Finset.sum_eq_single 0]
 ·rw[Finset.sum_eq_single 0]
  ·simp
  ·intro r hr UA
   have hr1:r=1:=by have:=Finset.mem_range.mp hr;omega
   subst hr1;simp only[zero_mul,one_mul,zero_add]
   split_ifs with h1 h2
   ·omega
   ·rfl
   ·rfl
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro k hk UA
  apply Finset.sum_eq_zero;intro r _
  have AGG:0<k*(wY-1)+r*wY:=by
   have:0<k*(wY-1):=Nat.mul_pos (Nat.pos_of_ne_zero UA) (by omega)
   omega
  dsimp only
  split_ifs with h1 h2
  ·omega
  ·rfl
  ·rfl
 ·intro h;exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h
theorem SUB (wY:ℕ) (W_q:ℚ) (s:ℕ) (hwY:0<wY):
  (1:ℚ)≤uqX wY W_q s:=by
 have hwQ:(0:ℚ)<(wY:ℚ):=by exact_mod_cast hwY
 have Q6:∀ k r:ℕ,(0:ℚ)≤
   if k+r≤s then
    let u:=W_q-((k*(wY-1)+r*wY:ℕ):ℚ)
    let u1:=max 0 (u+(wY:ℚ))
    let u0:=max 0 u
    u1*u1/(8*(wY:ℚ))+u0/(2*(wY:ℚ))+1
   else 0:=by
  intro k r
  split_ifs
  ·have h1:(0:ℚ)≤max 0 (W_q-((k*(wY-1)+r*wY:ℕ):ℚ)+(wY:ℚ)):=le_max_left _ _
   have h0:(0:ℚ)≤max 0 (W_q-((k*(wY-1)+r*wY:ℕ):ℚ)):=le_max_left _ _
   positivity
  ·exact le_rfl
 unfold uqX
 have FHp:(0:ℕ)∈Finset.range (s+1):=Finset.mem_range.mpr (Nat.succ_pos s)
 have YD:(0:ℕ)∈Finset.range 2:=Finset.mem_range.mpr (by omega)
 have It6:(1:ℚ)≤∑ r∈Finset.range 2,
   if 0+r≤s then
    let u:=W_q-((0*(wY-1)+r*wY:ℕ):ℚ)
    let u1:=max 0 (u+(wY:ℚ))
    let u0:=max 0 u
    u1*u1/(8*(wY:ℚ))+u0/(2*(wY:ℚ))+1
   else 0:=by
  calc
   (1:ℚ)
    ≤(if 0+0≤s then
      let u:=W_q-((0*(wY-1)+0*wY:ℕ):ℚ)
      let u1:=max 0 (u+(wY:ℚ))
      let u0:=max 0 u
      u1*u1/(8*(wY:ℚ))+u0/(2*(wY:ℚ))+1
     else 0):=by
     simp only[Nat.add_zero,Nat.zero_le,↓reduceIte]
     have h1:(0:ℚ)≤max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ)):=le_max_left _ _
     have h0:(0:ℚ)≤max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ)):=le_max_left _ _
     have hsq:(0:ℚ)≤max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ))*
       max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ))/(8*(wY:ℚ)):=by positivity
     have ASi:(0:ℚ)≤max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ))/(2*(wY:ℚ)):=by positivity
     linarith only[hsq,ASi]
   _≤_:=Finset.single_le_sum (fun r _=>Q6 0 r) YD
 exact It6.trans (Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun r _=>Q6 k r) FHp)
theorem E1w (wY s:ℕ) (hwY:0<wY) {W1 W2:ℕ} (h:W1≤W2):
  udw wY W1 s≤udw wY W2 s:=by
 rw[← u6Q wY W1 s hwY,← u6Q wY W2 s hwY]
 apply Finset.card_le_card
 intro ⟨k,r,b,a⟩ he
 have hm:=(uew wY W1 s hwY k r b a).mp he
 exact (uew wY W2 s hwY k r b a).mpr ⟨hm.1,hm.2.1,hm.2.2.trans h⟩
theorem Jsl (wY W s:ℕ) (hwY:0<wY):
  CLu wY W s≤(udw wY W s-1)*(W/wY):=by
 unfold CLu
 have FHp:(0,0,0,0)∈ulV wY W s:=
  (uew wY W s hwY 0 0 0 0).mpr ⟨by omega,by omega,by simp⟩
 rw[← Finset.add_sum_erase _ _ FHp]
 simp only[Nat.mul_zero,Nat.add_zero,zero_add]
 calc
  ∑ e∈(ulV wY W s).erase (0,0,0,0),(2*e.2.2.1+e.2.1)
   ≤∑ _e∈(ulV wY W s).erase (0,0,0,0),(W/wY):=by
    apply Finset.sum_le_sum;intro ⟨k,r,b,a⟩ he
    have hm:=(uew wY W s hwY k r b a).mp (Finset.mem_of_mem_erase he)
    have hmul:(2*b+r)*wY≤W:=by nlinarith [hm.2.2]
    exact (Nat.le_div_iff_mul_le hwY).mpr hmul
  _=((ulV wY W s).erase (0,0,0,0)).card*(W/wY):=by
    rw[Finset.sum_const,smul_eq_mul]
  _=(udw wY W s-1)*(W/wY):=by
    rw[Finset.card_erase_of_mem FHp,u6Q wY W s hwY]
theorem Jmt {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι→Polynomial F) {dy wY Mg d AXI m s W AWW:ℕ}
  (hwY:2≤wY) (hd:d≤s) (hW:W<Mg) (hDZ:AXI≤AWW)
  (DFf:dy*(W/wY)≤AWW)
  (hy:∀ i,(y i).natDegree≤dy)
  (WZ:UK wY Mg d→Polynomial F)
  (CC3:wYZ dy (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)≤AXI)
  (Bp2:(∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)≠0)
  (ByB:AAE wY (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)=Mg)
  (k:ι→ℕ)
  (Bxx:∀ i,
   let Fi:=∑ e:UK wY Mg d,YS (WZ e)*udF (C (x i)) (y i) e.1
   k i≤m∧(k i<m→AHM Fi (k i)∧∃ p q,p+q=k i∧AVm Fi p q≠0))
  (D0T:
   Fintype.card ι*Qc m s*(AWW+1)+
    dy*(udw wY W s-udw wY (W-Mg) (s-d))*(W/wY)<
   (udw wY W s-udw wY (W-Mg) (s-d))*(AWW+1)+
   (∑ i:ι,Qc (m-k i) (s-d))*(AWW -AXI+1)):
  ∃ G:Wa (Polynomial F),
   G≠0∧ADM G=0∧G.natDegree≤s∧AAE wY G≤W∧
   wYZ dy G≤AWW∧
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree≤AWW)∧
   (¬ ∃ Q':Wa (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))=
    (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q')∧
   (∀ (A:ℕ),W<2*A*m→∀ (z:F) (P:Polynomial F),
    P.natDegree≤wY→
    ∀ (Az:Finset ι),A≤Az.card→
    (∀ i∈Az,P.eval (x i)=(y i).eval z)→
    ABm (ZG (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1) z) P=0→
    ABm (ZG G z) P=0)∧
   (∃ (BCe:UK wY W s→Polynomial F)
     (BIf:∀ i:ι,AAY (m-k i) (s-d)→Polynomial F),
    G=∑ e:UK wY W s,cC (BCe e)*ucS e.1∧
    ∀ i:ι,AHM
     ((∑ e:UK wY W s,YS (BCe e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (BIf i b)*udE b.1)) m):=by
 classical
 have B6k:1≤wY:=by omega
 have AsN:0<wY:=by omega
 let XB:Wa (Polynomial F):=∑ e:UK wY Mg d,cC (WZ e)*ucS e.1
 let alg:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let AV2:Wa (Polynomial F)→+*Wa (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 let Kw (e:UK wY W s):ℕ:=AWW+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have D1x:∀ e:UK wY W s,dy*(2*e.1.2.2.1+e.1.2.1)≤dy*(W/wY):=by
  intro ⟨⟨k',r,b,a⟩,he⟩
  have AEr:=(uew wY W s AsN k' r b a).mp he
  have h1:(2*b+r)*wY≤W:=by nlinarith [AEr.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le AsN).mpr h1)
 let I_G:=Σ e:UK wY W s,Fin (Kw e)
 let I_V:=(Σ i:ι,AAY (m-k i) (s-d)) × Fin (AWW -AXI+1)
 let CyF:=I_G ⊕ I_V
 let D2Z:=ι × AAY m s × Fin (AWW+1)
 let gPoly (u:CyF→F) (e:UK wY W s):Polynomial F:=
  ∑ t:Fin (Kw e),Polynomial.C (u (Sum.inl ⟨e,t⟩))*(Polynomial.X:Polynomial F) ^ t.val
 let vPoly (u:CyF→F) (i:ι) (b:AAY (m-k i) (s-d)):Polynomial F:=
  ∑ t:Fin (AWW -AXI+1),Polynomial.C (u (Sum.inr (⟨i,b⟩,t)))*(Polynomial.X:Polynomial F) ^ t.val
 let L:(CyF→F)→ₗ[F] (D2Z→F):=
  {toFun:=fun u j=>
    let (i,idx,t):=j
    ((∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
     (∑ b:AAY (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (u1+u2) e=gPoly u1 e+gPoly u2 e:=fun e=>by
     dsimp[gPoly];simp[add_mul,Finset.sum_add_distrib]
    have hv:∀ b,vPoly (u1+u2) i b=vPoly u1 i b+vPoly u2 i b:=fun b=>by
     dsimp[vPoly];simp[add_mul,Finset.sum_add_distrib]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (a • u) e=C a*gPoly u e:=fun e=>by
     dsimp[gPoly];simp[Finset.mul_sum,mul_assoc]
    have hv:∀ b,vPoly (a • u) i b=C a*vPoly u i b:=fun b=>by
     dsimp[vPoly];simp[Finset.mul_sum,mul_assoc]
    simp only[hg,hv,mul_assoc,← Finset.mul_sum,← mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply]}
 have AeP:Fintype.card D2Z<Fintype.card CyF:=by
  have FKW:W-Mg=0:=by omega
  rw[FKW,u9F wY (s-d) hwY] at D0T
  have HaJ:1≤udw wY W s:=by
   have:=E1w wY s AsN (Nat.zero_le W)
   rwa [u9F wY s hwY] at this
  have O1b:Fintype.card I_G+dy*CLu wY W s=udw wY W s*(AWW+1):=by
   have h1:Fintype.card I_G=∑ e:UK wY W s,(AWW+1-dy*(2*e.1.2.2.1+e.1.2.1)):=by
    simp only[I_G,Fintype.card_sigma,Fintype.card_fin,Kw]
   have h2:dy*CLu wY W s=∑ e:UK wY W s,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold CLu;rw[Finset.mul_sum]
    symm
    exact Finset.sum_attach (ulV wY W s) (fun e=>dy*(2*e.2.2.1+e.2.1))
   rw[h1,h2,← Finset.sum_add_distrib]
   have Axc:∀ e:UK wY W s,
     (AWW+1-dy*(2*e.1.2.2.1+e.1.2.1))+dy*(2*e.1.2.2.1+e.1.2.1)=AWW+1:=by
    intro e;have:=(D1x e).trans DFf;omega
   simp_rw[Axc,Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W s AsN]
  have O1w:dy*CLu wY W s≤dy*(udw wY W s-1)*(W/wY):=by
   have:=Nat.mul_le_mul_left dy (Jsl wY W s AsN)
   calc
    dy*CLu wY W s≤dy*((udw wY W s-1)*(W/wY)):=this
    _=dy*(udw wY W s-1)*(W/wY):=by ring
  have Ilc:(udw wY W s-1)*(AWW+1)≤
    Fintype.card I_G+dy*(udw wY W s-1)*(W/wY):=by
   have h1:(udw wY W s-1)*(AWW+1)≤udw wY W s*(AWW+1):=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   omega
  simp only[CyF,I_V,D2Z,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  have hJ:Fintype.card ι*(Qc m s*(AWW+1))=Fintype.card ι*Qc m s*(AWW+1):=by ring
  omega
 obtain ⟨u,DQX,hLu⟩:=F9j L AeP
 let G:Wa (Polynomial F):=∑ e:UK wY W s,cC (gPoly u e)*ucS e.1
 have Erq:∀ e:UK wY W s,(gPoly u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)≤AWW:=by
  intro e
  have hle:=(D1x e).trans DFf
  have AOH:(gPoly u e).natDegree≤AWW -dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[gPoly]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=>?_)
   have ht:=t.isLt;dsimp[Kw] at ht
   exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have GTe:=F9W AsN WZ CC3
 have DzZ:∀ i:ι,
   AHM ((∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
    (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)) m:=by
  intro i
  have FFb:∀ idx:AAY m s,
    (∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
    (∑ b:AAY (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)=0:=by
   intro idx
   have CRu:(∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx).natDegree≤AWW:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>natDegree_mul_le.trans ?_)
    have h1:=Erq e
    have h2:=ICm B6k (x i) (y i) (hy i) e idx
    omega
   have B1W:(∑ b:AAY (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx).natDegree≤AWW:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b _=>natDegree_mul_le.trans ?_)
    have hv:(vPoly u i b).natDegree≤AWW -AXI:=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have hnf:=Jpb B6k (x i) (y i) (hy i) WZ GTe b.1 idx
    omega
   have AOH:=(natDegree_sub_le _ _).trans (max_le CRu B1W)
   ext t;rw[coeff_zero]
   by_cases ht:t<AWW+1
   ·exact congrFun hLu (i,idx,⟨t,ht⟩)
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:AHM ((∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
    ∑ idx:AAY m s,YS (∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*
     udE idx.1) m:=by
   have Ahi:(∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
     ∑ idx:AAY m s,YS (∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*
      udE idx.1=
     ∑ e:UK wY W s,YS (gPoly u e)*
      (udF (C (x i)) (y i) e.1 -
       ∑ idx:AAY m s,YS (ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1):=by
    simp_rw[YS,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=AHu (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    have hms:∀ a b c:AHu (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
     eq_sub_of_add_eq (G:=AHu (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=AHu (Polynomial F))])
    rw[hms];apply congrArg (YS (gPoly u e)*udF (C (x i)) (y i) e.1 -·)
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[Ahi];apply upx;intro e _
   have AEr:=(uew wY W s AsN e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
  have h2:AHM ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
    (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1) -
    ∑ idx:AAY m s,YS (∑ b:AAY (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1) m:=by
   have Ahi:(∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
     (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1) -
     ∑ idx:AAY m s,YS (∑ b:AAY (m-k i) (s-d),
      vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1=
     ∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*
      ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*udE b.1 -
       ∑ idx:AAY m s,YS (uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1):=by
    have h2a:(∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)=
      ∑ b:AAY (m-k i) (s-d),
       (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
       (YS (vPoly u i b)*udE b.1):=Finset.mul_sum _ _ _
    have h2b:(∑ idx:AAY m s,YS (∑ b:AAY (m-k i) (s-d),
       vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1)=
      ∑ b:AAY (m-k i) (s-d),∑ idx:AAY m s,
       YS (vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1:=by
     trans ∑ idx:AAY m s,∑ b:AAY (m-k i) (s-d),
       YS (vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1
     ·apply Finset.sum_congr rfl;intro idx _;unfold YS;simp only[map_sum,Finset.sum_mul]
     ·exact Finset.sum_comm
    rw[h2a,h2b,← Finset.sum_sub_distrib (G:=AHu (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    have hms:∀ a b' c:AHu (Polynomial F),a*(b' -c)=a*b' -a*c:=fun a b' c=>
     eq_sub_of_add_eq (G:=AHu (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=AHu (Polynomial F))])
    rw[hms]
    refine congrArg₂ (· -·) (by rw[← mul_assoc,mul_comm _ (YS (vPoly u i b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    unfold YS;simp only[map_mul,mul_assoc]
   rw[Ahi];apply upx;intro b _
   have hb:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
   simpa using ulc (unY _)
    (GAz AsN hd (C (x i)) (y i) WZ b.1 hb)
  have EYQ:(∑ idx:AAY m s,YS (∑ e:UK wY W s,
    gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1)=
    ∑ idx:AAY m s,YS (∑ b:AAY (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1:=by
   apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (FFb idx)]
  have AZ0:=uxQ h1 h2
  rwa [EYQ,sub_sub_sub_cancel_right] at AZ0
 have DIb:G≠0:=by
  intro hG0
  have hg0:∀ e:UK wY W s,gPoly u e=0:=by
   intro ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s AsN k' r b a).mp he).1
   rcases (show r=0∨r=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun P:Wa (Polynomial F)=>((P.coeff k').coeff (2*b)).coeff (2*a)) hG0
    dsimp only[G] at h;rw[uha AsN,coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:Wa (Polynomial F)=>((P.coeff k').coeff (2*b+1)).coeff (2*a)) hG0
    dsimp only[G] at h;rw[uha AsN,coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have hv0:∀ i:ι,∀ b:AAY (m-k i) (s-d),vPoly u i b=0:=by
   intro i
   by_cases hkm:k i<m
   ·have AxE:=DzZ i
    simp only[hg0,YS,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at AxE
    have Aum:AHM ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)) m:=by
     intro p q hpq;have:=AxE p q hpq
     unfold AVm at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact (sub_eq_zero.mp this).symm
    have GcA:AHM (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1) (m-k i):=by
     by_contra hnot
     have Etv:=(Bxx i).2 hkm
     have A01:=G3S Etv.1 Etv.2 hnot
     rw[Nat.add_sub_cancel' (le_of_lt hkm)] at A01
     exact A01 Aum
    exact u4l (m-k i) (s-d) (vPoly u i) GcA
   ·intro b;exfalso
    have hle:=(Bxx i).1
    have h0:m-k i=0:=by omega
    have hlt:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).2.1
    omega
  apply DQX;funext x'
  rcases x' with ⟨e,t⟩ | ⟨⟨i,b⟩,t⟩
  ·have hc:=hg0 e;dsimp only[gPoly] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ UA;have:t'.val≠t.val:=fun h=>UA (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·have hc:=hv0 i b;dsimp only[vPoly] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ UA;have:t'.val≠t.val:=fun h=>UA (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
 have C7O:ADM G=0∧G.natDegree≤s∧AAE wY G≤W:=by
  refine (upr B6k G).mpr ⟨gPoly u,rfl,?_⟩
  intro c' hc';funext ⟨⟨k',r,b,a⟩,he⟩
  have hr:=((uew wY W s AsN k' r b a).mp he).1
  rcases (show r=0∨r=1 by omega) with rfl | rfl
  ·have h:=congrArg (fun P:Wa (Polynomial F)=>((P.coeff k').coeff (2*b)).coeff (2*a)) hc'
   dsimp only[G] at h;rw[uha AsN,uha AsN] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:Wa (Polynomial F)=>((P.coeff k').coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[G] at h;rw[uha AsN,uha AsN] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have hwG:wYZ dy G≤AWW:=u9H AsN (gPoly u) (fun e _=>Erq e)
 refine ⟨G,DIb,C7O.1,C7O.2.1,C7O.2.2,hwG,unG hwG,?_,?_,⟨gPoly u,vPoly u,rfl,DzZ⟩⟩
 ·
  rintro ⟨Q',hQ'0⟩
  have hQ':AV2 G=AV2 XB*Q':=hQ'0
  have hinj:=IsFractionRing.injective (Polynomial F) (RatFunc F)
  have Fl2:AV2 G≠0:=by
   intro h0;apply DIb
   refine Polynomial.ext fun k'=>Polynomial.ext fun j'=>Polynomial.ext fun i'=>?_
   have h:=congrArg (fun P:Wa (RatFunc F)=>((P.coeff k').coeff j').coeff i') h0
   simp only[AV2,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact hinj (by simp only[coeff_zero,map_zero];exact h)
  have EWz:AV2 XB≠0:=by
   intro h0;apply Bp2
   refine Polynomial.ext fun k'=>Polynomial.ext fun j'=>Polynomial.ext fun i'=>?_
   have h:=congrArg (fun P:Wa (RatFunc F)=>((P.coeff k').coeff j').coeff i') h0
   simp only[AV2,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact hinj (by simp only[coeff_zero,map_zero];exact h)
  have Fr1:Q'≠0:=by intro h0;rw[h0,mul_zero] at hQ';exact Fl2 hQ'
  have Osd:AAE wY (AV2 G)≤W:=by
   rw[ug4];intro k' j' i' hnz
   simp only[AV2,coe_mapRingHom,coeff_map] at hnz
   have CZO:((G.coeff k').coeff j').coeff i'≠0:=fun h0=>hnz (by rw[h0,map_zero])
   exact (ug4 wY W G).mp C7O.2.2 k' j' i' CZO
  have Osc:Mg≤AAE wY (AV2 XB):=by
   rw[← ByB,ug4];intro k' j' i' hnz
   have CZO:(((AV2 XB).coeff k').coeff j').coeff i'≠0:=by
    simp only[AV2,coe_mapRingHom,coeff_map];intro h0;exact hnz (hinj (by rw[map_zero];exact h0))
   exact (ug4 wY (AAE wY (AV2 XB)) (AV2 XB)).mp le_rfl k' j' i' CZO
  have hmul:=CCt wY EWz Fr1
  rw[← hQ'] at hmul
  omega
 ·
  intro A' hWlt z P hP Az hAz BSG A1m
  by_contra D2t
  let E:=ABm (ZG G z) P
  have FEj:∀ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m)∣E:=by
   intro i hi
   have GYX:=u9B (DzZ i) z
   have AuL:=G3o (x i) ((y i).eval z) P (BSG i hi) GYX
   have hEv:Boz (x i) ((y i).eval z) P
     (Axa ((∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)) z)=E:=by
    have AQ2:Axa ((∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)) z=
      Axa (∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) z -
      Axa (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1) z*
      Axa (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1) z:=by
     rw[← usr]
     exact eq_sub_of_add_eq (G:=AHu F)
      (by rw[← G2M,sub_add_cancel (G:=AHu (Polynomial F))])
    rw[AQ2,map_sub,map_mul]
    have Gpp:Boz (x i) ((y i).eval z) P
      (Axa (∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) z)=E:=by
     dsimp only[E,G]
     rw[show Axa (∑ e:UK wY W s,_) z=∑ e:UK wY W s,
        Axa (YS (gPoly u e)*udF (C (x i)) (y i) e.1) z
        from by unfold Axa;simp[Polynomial.map_sum],
       show ZG (∑ e:UK wY W s,_) z=∑ e:UK wY W s,
        ZG (cC (gPoly u e)*ucS e.1) z
        from by unfold ZG;simp[Polynomial.map_sum],
       map_sum,u4J]
     apply Finset.sum_congr rfl;intro e _
     rw[usr,uwo,uya,map_mul,uwm,
      u4K,
      show ZG (_*_) z=ZG (cC (gPoly u e)) z*ZG (ucS e.1) z
       from by unfold ZG;simp[Polynomial.map_mul],
      utc,utd,upN,u4I]
    have Gpo:Boz (x i) ((y i).eval z) P
      (Axa (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1) z)=0:=by
     rw[show Axa (∑ e1:UK wY Mg d,_) z=∑ e1:UK wY Mg d,
        Axa (YS (WZ e1)*udF (C (x i)) (y i) e1.1) z
        from by unfold Axa;simp[Polynomial.map_sum],map_sum]
     trans ABm (ZG XB z) P
     ·dsimp only[XB]
      rw[show ZG (∑ e1:UK wY Mg d,_) z=∑ e1:UK wY Mg d,
         ZG (cC (WZ e1)*ucS e1.1) z
         from by unfold ZG;simp[Polynomial.map_sum],u4J]
      apply Finset.sum_congr rfl;intro e1 _
      rw[usr,uwo,uya,map_mul,uwm,
       u4K,
       show ZG (_*_) z=ZG (cC (WZ e1)) z*ZG (ucS e1.1) z
        from by unfold ZG;simp[Polynomial.map_mul],
       utc,utd,upN,u4I]
     ·exact A1m
    rw[Gpp,Gpo,zero_mul,sub_zero]
   rwa [hEv] at AuL
  have Dzo:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   ·intro i _ j _ hij
    apply IsCoprime.pow
    have FKQ:x i≠x j:=fun h=>hij (x.injective h)
    refine ⟨Polynomial.C (x j-x i)⁻¹,-Polynomial.C (x j-x i)⁻¹,?_⟩
    have COk:x j-x i≠0:=sub_ne_zero.mpr FKQ.symm
    calc
     Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x i))+
       -Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x j))
      =Polynomial.C (x j-x i)⁻¹*Polynomial.C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[← map_mul,inv_mul_cancel₀ COk,map_one]
   ·exact FEj
  have FEi:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have FGn:Az.card*(2*m)≤E.natDegree:=by
   rw[← FEi];exact natDegree_le_of_dvd Dzo D2t
  have FHr:E.natDegree≤W:=by
   apply uy6 wY W B6k _ P hP
   rw[ug4];intro k' j' i' hnz
   have AEr:ZG G z=∑ e:UK wY W s,cC ((gPoly u e).eval z)*ucS e.1:=by
    dsimp only[G];unfold ZG;simp only[Polynomial.map_sum,Polynomial.map_mul]
    apply Finset.sum_congr rfl;intro e _
    change ZG (cC (gPoly u e)) z*ZG (ucS e.1) z=_
    rw[utc,utd]
   rw[AEr,uha AsN] at hnz
   by_cases h00:j' % 2=0∧i' % 2=0
   ·simp only[h00,and_self,↓reduceIte] at hnz
    split_ifs at hnz with hm1
    ·have hw:=((uew wY W s AsN _ _ _ _).mp hm1).2.2
     have hj2:2*(j'/2)=j':=by omega
     have hi2:2*(i'/2)=i':=by omega
     nlinarith only[hw,hj2,hi2]
    ·exact absurd rfl hnz
   ·simp only[h00,↓reduceIte] at hnz
    by_cases TD:j' % 2=1∧i' % 2=0
    ·simp only[TD,and_self,↓reduceIte] at hnz
     split_ifs at hnz with hm2
     ·have hw:=((uew wY W s AsN _ _ _ _).mp hm2).2.2
      have hj2:2*(j'/2)+1=j':=by omega
      have hi2:2*(i'/2)=i':=by omega
      nlinarith only[hw,hj2,hi2]
     ·exact absurd rfl hnz
    ·simp only[TD,↓reduceIte] at hnz
     by_cases h01:j' % 2=0∧i' % 2=1∧0<k'
     ·simp only[h01,and_self,↓reduceIte] at hnz
      split_ifs at hnz with hm3
      ·have hw:=((uew wY W s AsN _ _ _ _).mp hm3).2.2
       have hj2:2*(j'/2)=j':=by omega
       have hi2:2*(i'/2)+1=i':=by omega
       have hk1:(k' -1)*(wY-1)+1*wY=k'*(wY-1)+1:=by zify [B6k,h01.2.2];ring
       nlinarith only[hw,hj2,hi2,hk1]
      ·exact absurd rfl hnz
     ·simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
  nlinarith only[hWlt,hAz,FGn,FHr]
end
section
theorem Jms {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι→Polynomial F) {dy wY Mg d AXI m s W AWW:ℕ}
  (hwY:2≤wY) (hd:d≤s) (hDZ:AXI≤AWW)
  (DFf:dy*(W/wY)≤AWW)
  (hy:∀ i,(y i).natDegree≤dy)
  (WZ:UK wY Mg d→Polynomial F)
  (CC3:wYZ dy (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)≤AXI)
  (Bp2:(∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)≠0)
  (Bhf:(∑ e:UK wY Mg d,cC (WZ e)*ucS e.1).natDegree=d)
  (ByB:AAE wY (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)=Mg)
  (k:ι→ℕ)
  (Bxx:∀ i,
   let Fi:=∑ e:UK wY Mg d,YS (WZ e)*udF (C (x i)) (y i) e.1
   k i≤m∧(k i<m→AHM Fi (k i)∧∃ p q,p+q=k i∧AVm Fi p q≠0))
  (D0T:
   Fintype.card ι*Qc m s*(AWW+1)+
    dy*(udw wY W s-udw wY (W-Mg) (s-d))*(W/wY)<
   (udw wY W s-udw wY (W-Mg) (s-d))*(AWW+1)+
   (∑ i:ι,Qc (m-k i) (s-d))*(AWW -AXI+1)):
  ∃ G:Wa (Polynomial F),
   G≠0∧ADM G=0∧G.natDegree≤s∧AAE wY G≤W∧
   wYZ dy G≤AWW∧
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree≤AWW)∧
   (¬ ∃ Q':Wa (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))=
    (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q')∧
   (∀ (A:ℕ),W<2*A*m→∀ (z:F) (P:Polynomial F),
    P.natDegree≤wY→
    ∀ (Az:Finset ι),A≤Az.card→
    (∀ i∈Az,P.eval (x i)=(y i).eval z)→
    ABm (ZG (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1) z) P=0→
    ABm (ZG G z) P=0)∧
   (∃ (BCe:UK wY W s→Polynomial F)
     (BIf:∀ i:ι,AAY (m-k i) (s-d)→Polynomial F),
    G=∑ e:UK wY W s,cC (BCe e)*ucS e.1∧
    ∀ i:ι,AHM
     ((∑ e:UK wY W s,YS (BCe e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (BIf i b)*udE b.1)) m):=by
 by_cases hW:Mg≤W
 ·exact Mxz x y (by omega) hd hW hDZ DFf hy WZ CC3
   Bp2 Bhf ByB k Bxx D0T
 ·exact Jmt x y hwY hd (by omega) hDZ DFf hy WZ CC3
   Bp2 ByB k Bxx D0T
lemma M61 {Mg AIs AGM:ℕ} (Bu3:0<AGM)
  (ByD:(Mg:ℚ)/(wY:ℚ)≤(AIs:ℚ)/(AGM:ℚ)):
  Mg≤CRE (AIs*wY) AGM:=by
 have AsN:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have FHt:(0:ℚ)<(AGM:ℚ):=by exact_mod_cast Bu3
 have IuT:(Mg:ℚ)*(AGM:ℚ)≤(AIs:ℚ)*(wY:ℚ):=by
  have:=(div_le_div_iff₀ AsN FHt).mp ByD
  linarith only[this]
 have kt:Mg*AGM≤AIs*wY:=by exact_mod_cast IuT
 unfold CRE
 have h1:Mg*AGM≤(AIs*wY+AGM-1):=by omega
 have h2:Mg≤(AIs*wY+AGM-1)/AGM:=
  (Nat.le_div_iff_mul_le Bu3).mpr h1
 exact h2
end
end u1P
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace ProximityPrize.SubmissionBinaryLower
namespace uAnm
open ubl
open ubx (A)
open Polynomial  ubi ubw umb
open ucn ukp usf ubx udo
open uke
open u3V ucq u1P ukA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
lemma Jjh {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 xv yv rv:R):
  y0+x0*rv+(yv+y0+(xv+x0)*rv)=yv+xv*rv:=by
 linear_combination (y0+x0*rv)*h2
lemma Jjf {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 xv:R):
  x0 ^ 2+(xv ^ 2+x0 ^ 2)=xv ^ 2:=by
 linear_combination x0 ^ 2*h2
lemma Jjg {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 xv yv rv:R):
  y0 ^ 2+((yv+y0+(xv+x0)*rv) ^ 2+(xv ^ 2+x0 ^ 2)*rv ^ 2)=yv ^ 2:=by
 linear_combination (y0 ^ 2+yv*y0+(yv+y0)*(xv+x0)*rv+(xv ^ 2+xv*x0+x0 ^ 2)*rv ^ 2)*h2
noncomputable def uoz {A:Type*} [CommRing A] (x0 y0:A):
  AHu A→+*Wa A:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)) cR)
   (cY+cC y0+(cX+cC x0)*cR))
  (cX ^ 2+cC (x0 ^ 2))
lemma G2o {A:Type*} [CommRing A] (x0 y0 c:A):
  uoz x0 y0 (YS c)=cC c:=by
 simp[uoz,YS,cC]
lemma Jo4 {A:Type*} [CommRing A] [CharP A 2] (x0 y0:A)
  (e:ℕ × ℕ × ℕ × ℕ):
  uoz x0 y0 (udF x0 y0 e)=ucS e:=by
 have h2C:(2:Wa A)=0:=by
  have h2A:(2:A)=0:=CharTwo.two_eq_zero
  have h1:(2:Wa A)=cC (2:A):=by
   unfold cC;simp[show (2:A)=1+1 by norm_num,show (2:Wa A)=1+1 by norm_num]
  rw[h1,h2A];simp[cC]
 have hR:uoz x0 y0 Afd=cR:=by simp[uoz,Afd]
 have hW:uoz x0 y0 Ahq=cY+cC y0+(cX+cC x0)*cR:=by simp[uoz,Ahq]
 have hT:uoz x0 y0 AkW=cX ^ 2+cC (x0 ^ 2):=by simp[uoz,AkW]
 have hU:uoz x0 y0 localU=
   (cY+cC y0+(cX+cC x0)*cR) ^ 2+(cX ^ 2+cC (x0 ^ 2))*cR ^ 2:=by
  unfold localU;rw[map_add,map_pow,map_mul,map_pow,hW,hT,hR]
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,G2o,hR,hW,hT,hU]
 have hw:cC y0+cC x0*cR+(cY+cC y0+(cX+cC x0)*cR)=cY+cX*cR:=
  Jjh h2C (cC x0) (cC y0) cX cY cR
 have ht:cC (x0 ^ 2)+(cX ^ 2+cC (x0 ^ 2))=cX ^ 2:=by
  have:cC (x0 ^ 2)=cC x0 ^ 2:=by unfold cC;simp[map_pow]
  rw[this];exact Jjf h2C (cC x0) cX
 have hu:cC (y0 ^ 2)+((cY+cC y0+(cX+cC x0)*cR) ^ 2+(cX ^ 2+cC (x0 ^ 2))*cR ^ 2)=cY ^ 2:=by
  have hx:cC (x0 ^ 2)=cC x0 ^ 2:=by unfold cC;simp[map_pow]
  have hy:cC (y0 ^ 2)=cC y0 ^ 2:=by unfold cC;simp[map_pow]
  rw[hx,hy];exact Jjg h2C (cC x0) (cC y0) cX cY cR
 rw[hw,ht,hu]
theorem u4m {A:Type*} [CommRing A] [CharP A 2] {wY W d:ℕ}
  (x0 y0:A) (WZ:UK wY W d→A)
  (Bp2:(∑ e:UK wY W d,cC (WZ e)*ucS e.1)≠0):
  (∑ e:UK wY W d,YS (WZ e)*udF x0 y0 e.1)≠0:=by
 intro h0
 apply Bp2
 have h1:=congrArg (uoz x0 y0) h0
 rw[map_sum,map_zero] at h1
 convert h1 using 1
 apply Finset.sum_congr rfl;intro e _
 rw[map_mul,G2o,Jo4]
noncomputable def C57 {A:Type*} [CommRing A] (L:AHu A):ℕ:=by
 classical
 exact if h:∃ n,∃ p q,p+q=n∧AVm L p q≠0 then Nat.find h else 0
lemma G2Q {A:Type*} [CommRing A] {L:AHu A} (hL:L≠0):
  ∃ n,∃ p q,p+q=n∧AVm L p q≠0:=by
 have hp:∃ p,L.coeff p≠0:=by
  by_contra A3f;push Not at A3f;apply hL;rw[Polynomial.ext_iff];intro p;exact A3f p
 obtain ⟨p,hp⟩:=hp
 have hq:∃ q,(L.coeff p).coeff q≠0:=by
  by_contra A3f;push Not at A3f;apply hp;rw[Polynomial.ext_iff];intro q;exact A3f q
 obtain ⟨q,hq⟩:=hq
 exact ⟨p+q,p,q,rfl,hq⟩
theorem u5r {A:Type*} [CommRing A] {L:AHu A} (hL:L≠0):
  AHM L (C57 L):=by
 classical
 have hex:=G2Q hL
 unfold C57;rw[dif_pos hex]
 intro p q hpq
 by_contra hnz
 exact Nat.find_min hex hpq ⟨p,q,rfl,hnz⟩
theorem uyc {A:Type*} [CommRing A] {L:AHu A} (hL:L≠0):
  ∃ p q,p+q=C57 L∧AVm L p q≠0:=by
 classical
 have hex:=G2Q hL
 unfold C57;rw[dif_pos hex]
 exact Nat.find_spec hex
lemma u1H {F:Type*} [Field F] {wY W d k:ℕ}
  (x0:F) (y0:Polynomial F) (WZ:UK wY W d→Polynomial F) (z:F)
  (h:AHM (∑ e:UK wY W d,YS (WZ e)*udF (C x0) y0 e.1) k):
  AHM (∑ e:UK wY W d,YS ((WZ e).eval z)*udF x0 (y0.eval z) e.1) k:=by
 have hev:=u9B h z
 have ACa:Axa (∑ e:UK wY W d,YS (WZ e)*udF (C x0) y0 e.1) z=
   ∑ e:UK wY W d,YS ((WZ e).eval z)*udF x0 (y0.eval z) e.1:=by
  unfold Axa;simp only[Polynomial.map_sum]
  apply Finset.sum_congr rfl;intro e _
  change Axa (YS (WZ e)*udF (C x0) y0 e.1) z=_
  rw[usr,uwo,uya]
 rwa [ACa] at hev
lemma usp {F:Type*} [Field F] {wY W d:ℕ}
  (WZ:UK wY W d→Polynomial F) (z:F):
  ZG (∑ e:UK wY W d,cC (WZ e)*ucS e.1) z=
   ∑ e:UK wY W d,cC ((WZ e).eval z)*ucS e.1:=by
 unfold ZG;simp only[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 change ZG (cC (WZ e)*ucS e.1) z=_
 rw[show ZG (cC (WZ e)*ucS e.1) z=
   ZG (cC (WZ e)) z*ZG (ucS e.1) z
   from by unfold ZG;simp[Polynomial.map_mul],
  utc,utd]
lemma SjX (df mf dg mg:ℕ):
  utt df mf dg mg≤utt df mf dg (mg+1):=by
 unfold utt
 by_cases hdf:df=0
 ·subst hdf;simp
 by_cases hdg:dg=0
 ·subst hdg;simp only[zero_mul,Nat.zero_eq,beq_self_eq_true,Bool.or_true,↓reduceIte,
   Nat.min_zero,Nat.not_lt_zero,Bool.and_false,Nat.sub_zero,add_zero,zero_add]
  split_ifs<;>nlinarith only[]
 have j7:(df==0)=false:=beq_false_of_ne hdf
 have j8:(dg==0)=false:=beq_false_of_ne hdg
 simp only[j7,j8,Bool.false_eq_true,↓reduceIte]
 set k:=df*dg
 set a2:=dg*min df (mf/2)
 set a1:=if mf % 2==1 && mf/2<df then dg else 0
 set b2:=df*min dg (mg/2)
 set b1:=if mg % 2==1 && mg/2<dg then df else 0
 set b2':=df*min dg ((mg+1)/2)
 set b1':=if (mg+1) % 2==1 && (mg+1)/2<dg then df else 0
 have A96:(b2'=b2∧b1'≤b1+df)∨(b2'=b2+df∧b1=df∧b1'=0):=by
  by_cases hev:mg % 2=0
  ·left
   have hd:(mg+1)/2=mg/2:=by omega
   dsimp only[b2',b2,b1',b1];rw[hd]
   refine ⟨rfl,?_⟩
   split_ifs<;>omega
  ·have A1z:mg % 2=1:=by omega
   have hd:(mg+1)/2=mg/2+1:=by omega
   have Su:(mg+1) % 2=0:=by omega
   by_cases hlt:mg/2<dg
   ·right
    have hm1:min dg (mg/2)=mg/2:=Nat.min_eq_right (by omega)
    have hm2:min dg ((mg+1)/2)=mg/2+1:=by rw[hd];exact Nat.min_eq_right (by omega)
    dsimp only[b2',b2,b1',b1]
    rw[hm1,hm2]
    have h1:((mg % 2==1 && mg/2<dg):Bool)=true:=by simp[A1z,hlt]
    have h2:(((mg+1) % 2==1 && (mg+1)/2<dg):Bool)=false:=by simp[Su]
    rw[if_pos h1,if_neg (by simp[h2])]
    exact ⟨by ring,rfl,rfl⟩
   ·left
    have hm1:min dg (mg/2)=dg:=Nat.min_eq_left (by omega)
    have hm2:min dg ((mg+1)/2)=dg:=by rw[hd];exact Nat.min_eq_left (by omega)
    dsimp only[b2',b2,b1',b1]
    rw[hm1,hm2]
    have h2:(((mg+1) % 2==1 && (mg+1)/2<dg):Bool)=false:=by simp[Su]
    rw[if_neg (by simp[h2])]
    exact ⟨rfl,by omega⟩
 set t2:=min k (a2+b2)
 set t1:=min (k-t2) (a1+b1)
 set t2':=min k (a2+b2')
 set t1':=min (k-t2') (a1+b1')
 have kp:2*t2'+t1'≤2*t2+t1+df:=by
  rcases A96 with ⟨h2eq,h1le⟩ | ⟨h2eq,hb1,hb1'⟩
  ·have ht2:t2'=t2:=by dsimp[t2',t2];rw[h2eq]
   rw[ht2];dsimp only[t1',t1];omega
  ·by_cases C7R:k≤a2+b2
   ·have h1:t2=k:=Nat.min_eq_left C7R
    have h2:t2'=k:=Nat.min_eq_left (by omega)
    have h3:t1=0:=by dsimp[t1];rw[h1];simp
    have h4:t1'=0:=by dsimp[t1'];rw[h2];simp
    omega
   ·have h1:t2=a2+b2:=Nat.min_eq_right (by omega)
    have ki:t2≤t2':=by dsimp[t2',t2];rw[h2eq];omega
    have kj:t2'≤t2+df:=by dsimp[t2',t2];rw[h2eq];omega
    dsimp only[t1',t1]
    rw[hb1,hb1',add_zero]
    omega
 have hmul:df*(mg+1)=df*mg+df:=by ring
 rw[hmul];omega
theorem JrL (df mf dg:ℕ) {mg1 mg2:ℕ} (h:mg1≤mg2):
  utt df mf dg mg1≤utt df mf dg mg2:=by
 induction h with
 | refl=>exact le_rfl
 | step _ ih=>exact ih.trans (SjX df mf dg _)
theorem IDU (df mf dg:ℕ) {mg1 mg2:ℕ} (h:mg1≤mg2):
  ug0 df mf dg mg1≤ug0 df mf dg mg2:=by
 unfold ug0
 split_ifs with h1 h2
 ·exact le_rfl
 ·exact Nat.mul_le_mul_left df h
 ·have A96:∀ a b:ℕ,a≤b→df*a+(df-mf)*(dg-a)≤df*b+(df-mf)*(dg-b):=by
   intro a b hab
   induction hab with
   | refl=>exact le_rfl
   | @step m _ ih=>
     refine ih.trans ?_
     have hle:df-mf≤df:=Nat.sub_le _ _
     by_cases hmd:m<dg
     ·have AQ2:dg-m=(dg-(m+1))+1:=by omega
      rw[Nat.succ_eq_add_one,AQ2,mul_add,mul_one,mul_add,mul_one];omega
     ·have h0:dg-m=0:=by omega
      have h0':dg-(m+1)=0:=by omega
      rw[Nat.succ_eq_add_one,h0,h0',mul_zero,add_zero,add_zero];nlinarith only[hle]
  have:=A96 mg1 mg2 h;omega
lemma MyN {α:Type*} (f g:α→ℕ) (l:List α)
  (hfg:∀ x∈l,f x≤g x) (a b:ℕ) (hab:a≤b):
  (l.map f).foldl Nat.min a≤(l.map g).foldl Nat.min b:=by
 induction l generalizing a b with
 | nil=>exact hab
 | cons x xs ih=>
   simp only[List.map_cons,List.foldl_cons]
   exact ih (fun y hy=>hfg y (List.mem_cons_of_mem _ hy)) _ _
    (min_le_min hab (hfg x List.mem_cons_self))
lemma JnJ {α:Type*} (f:α→ℕ) (l:List α) (init:ℕ) (x:α) (hx:x∈l):
  l.foldl (fun acc y=>Nat.min acc (f y)) init≤f x:=by
 induction l generalizing init with
 | nil=>cases hx
 | cons a t ih=>
   simp only[List.foldl_cons,List.mem_cons] at hx ⊢
   rcases hx with rfl | ht
   ·have hle:∀ (l':List α) (z:ℕ),l'.foldl (fun acc y=>Nat.min acc (f y)) z≤z:=by
     intro l';induction l' with
     | nil=>intro _;exact le_rfl
     | cons b bs ih'=>intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
    exact (hle t _).trans (Nat.min_le_right _ _)
   ·exact ih _ ht
lemma MyM {α:Type*} (f:α→ℕ) (l:List α) (init:ℕ) (x:α) (hx:x∈l):
  (l.map f).foldl Nat.min init≤f x:=by
 have Ahi:∀ (l':List α) (z:ℕ),(l'.map f).foldl Nat.min z=l'.foldl (fun acc y=>Nat.min acc (f y)) z:=by
  intro l';induction l' with
  | nil=>intro _;rfl
  | cons a t ih=>intro z;simp only[List.map_cons,List.foldl_cons];exact ih _
 rw[Ahi];exact JnJ f l init x hx
theorem S1v (mode dg ABL k:ℕ) (IuR:mode≠3) {r1 r2:ℕ} (h:r1≤r2):
  uja mode dg ABL k r1≤uja mode dg ABL k r2:=by
 unfold uja
 have hm3:(mode==3)=false:=beq_false_of_ne IuR
 simp only[hm3,Bool.false_eq_true,↓reduceIte]
 split_ifs
 ·exact le_rfl
 ·apply max_le_max
  ·exact Nat.sub_le_sub_right (JrL ABL (4*k+4) (dg/2) h) _
  ·exact MyN _ _ _
    (fun d0 _=>Nat.add_le_add (IDU d0 (2*k-2) dg h)
     (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
    _ _ (Nat.add_le_add (IDU 0 (2*k-2) dg h)
     (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
 ·exact Nat.sub_le_sub_right (JrL ABL (4*k+4) (dg/2) h) _
theorem S1u (dg ABL k r_true:ℕ):
  uja 3 dg ABL k (min (2*k) r_true)≤uja 3 dg ABL k r_true:=by
 by_cases hle:r_true≤2*k
 ·rw[Nat.min_eq_right hle]
 ·rw[Nat.min_eq_left (le_of_not_ge hle)]
  by_cases hk0:k=0
  ·subst hk0;simp[uja]
  have F1q:(k==0)=false:=beq_false_of_ne hk0
  unfold uja
  simp only[F1q,Bool.false_eq_true,↓reduceIte,beq_self_eq_true]
  let evalRq (tot rq:ℕ):ℕ:=
   let rre:=tot-rq
   let vk:=(2*utt (ABL/2) (2*k+2) (dg/2) rre-2*dg)+ABL*rq
   let vp0:=ug0 0 (2*k-2) dg rre+ABL*(rre-dg)
   let vp:=((List.range (ABL+1)).map (fun d0=>
    ug0 d0 (2*k-2) dg rre+(ABL-d0)*(rre-dg))).foldl Nat.min vp0+ABL*rq
   max vk vp
  have On:∀ rq1 rre1 rq2 rre2,rq1≤rq2→ rre1≤rre2→
    evalRq (rq1+rre1) rq1≤evalRq (rq2+rre2) rq2:=by
   intro rq1 rre1 rq2 rre2 hq hr
   dsimp only[evalRq]
   rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
   apply max_le_max
   ·exact Nat.add_le_add
     (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (JrL _ _ _ hr)) _)
     (Nat.mul_le_mul_left _ hq)
   ·exact Nat.add_le_add
     (MyN _ _ _
      (fun d0 _=>Nat.add_le_add (IDU d0 _ dg hr)
       (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr _)))
      _ _ (Nat.add_le_add (IDU 0 _ dg hr)
       (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr _))))
     (Nat.mul_le_mul_left _ hq)
  have Ul:∀ (l:List ℕ) (init:ℕ),
    (∀ rq2∈l,rq2≤r_true∧(r_true-rq2) % 2=0)→
    ((List.range (2*k+1)).filter (fun rq=>(2*k-rq) % 2==0)).foldl
      (fun acc rq=>Nat.min acc (evalRq (2*k) rq)) (evalRq (2*k) (2*k))≤ init→
    ((List.range (2*k+1)).filter (fun rq=>(2*k-rq) % 2==0)).foldl
      (fun acc rq=>Nat.min acc (evalRq (2*k) rq)) (evalRq (2*k) (2*k))≤
     l.foldl (fun acc rq=>Nat.min acc (evalRq r_true rq)) init:=by
   intro l
   induction l with
   | nil=>intro init _ hinit;exact hinit
   | cons rq2 t ih=>
     intro init hl hinit
     simp only[List.foldl_cons]
     apply ih _ (fun x hx=>hl x (List.mem_cons_of_mem _ hx))
     apply le_min hinit
     have ⟨hq2_le,hpar2⟩:=hl rq2 List.mem_cons_self
     set rre2:=r_true-rq2
     set rre1:=min (2*k) rre2
     set rq1:=2*k-rre1
     have D23:rq1∈(List.range (2*k+1)).filter (fun rq=>(2*k-rq) % 2==0):=by
      rw[List.mem_filter];refine ⟨List.mem_range.mpr (by omega),?_⟩
      simp only[beq_iff_eq]
      have:2*k-rq1=rre1:=by omega
      rw[this];dsimp[rre1];by_cases h2k:2*k≤rre2
      ·rw[Nat.min_eq_left h2k];omega
      ·rw[Nat.min_eq_right (le_of_not_ge h2k)];exact hpar2
     have h1:=JnJ (evalRq (2*k)) _ (evalRq (2*k) (2*k)) rq1 D23
     have h2:evalRq (2*k) rq1≤evalRq r_true rq2:=by
      have FRl:rq1+rre1=2*k:=by omega
      have FRm:rq2+rre2=r_true:=by omega
      rw[← FRl,← FRm]
      exact On rq1 rre1 rq2 rre2 (by dsimp[rq1,rre1,rre2];omega) (Nat.min_le_right _ _)
     exact h1.trans h2
  apply Ul
  ·intro rq2 hrq2
   rw[List.mem_filter,List.mem_range] at hrq2
   simp only[beq_iff_eq] at hrq2
   exact ⟨by omega,hrq2.2⟩
  ·have Uo:((List.range (2*k+1)).filter (fun rq=>(2*k-rq) % 2==0)).foldl
     (fun acc rq=>Nat.min acc (evalRq (2*k) rq)) (evalRq (2*k) (2*k))≤evalRq (2*k) (2*k):=by
    have AEr:2*k∈(List.range (2*k+1)).filter (fun rq=>(2*k-rq) % 2==0):=by
     rw[List.mem_filter];exact ⟨List.mem_range.mpr (by omega),by simp⟩
    exact JnJ (evalRq (2*k)) _ _ (2*k) AEr
   refine Uo.trans ?_
   have h2:=On (2*k) 0 r_true 0 (by omega) le_rfl
   simpa only [add_zero] using h2
lemma u3Q {F:Type*} [Field F] {wY W:ℕ} {XB:Wa F}
  (hW:AAE wY XB≤W) (k:ℕ) (UA:XB.coeff k≠0):
  Arr wY (XB.coeff k)+k*(wY-1)≤W:=by
 have D26:(XB.coeff k).support.Nonempty:=Polynomial.support_nonempty.mpr UA
 have hle:Arr wY (XB.coeff k)≤W-k*(wY-1):=by
  rw[uoe];intro j i hnz
  have:=(ug4 wY W XB).mp hW k j i hnz;omega
 have hkw:k*(wY-1)≤W:=by
  obtain ⟨j,hj⟩:=D26
  have FKP:(XB.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have:=(ug4 wY W XB).mp hW k j _ (Polynomial.leadingCoeff_ne_zero.mpr FKP)
  omega
 omega
lemma GA4 {F:Type*} [Field F] {wY W:ℕ} {XB:Wa F}
  (hW:AAE wY XB≤W) (k:ℕ):
  Arr wY (XB.coeff k)≤W-k*(wY-1):=by
 rw[uoe];intro j i hnz
 have:=(ug4 wY W XB).mp hW k j i hnz;omega
end
section
lemma Jmr {K:Type*} [Field K]
  (pK:Polynomial (RatFunc K)) (hpK:pK≠0):
  ∃ p:Nd K,p.IsPrimitive∧p≠0∧p.natDegree=pK.natDegree∧
   Associated (p.map (algebraMap (Polynomial K) (RatFunc K))) pK:=by
 classical
 let ι:Polynomial K→+*RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have EHw:∀ j:ℕ,∃ (n d:Polynomial K),d≠0∧pK.coeff j*ι d=ι n:=by
  intro j
  obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial K)) (pK.coeff j)
  exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using EHw
 let D:Polynomial K:=∏ j∈Finset.range (pK.natDegree+1),den j
 have EI2:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>hden_ne j
 let q:Nd K:=∑ j∈Finset.range (pK.natDegree+1),
  Polynomial.monomial j (num j*∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l)
 have D1z:q.map ι=C (ι D)*pK:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hj:j<pK.natDegree+1
  ·have Ers:j∈Finset.range (pK.natDegree+1):=Finset.mem_range.mpr hj
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have GU2:D=den j*∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l:=
     (Finset.mul_prod_erase _ _ Ers).symm
    rw[GU2,map_mul,map_prod,← hden_eq j];ring
   ·intro l _ UA;simp[Polynomial.coeff_monomial,UA]
   ·intro hnot;exact absurd Ers hnot
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:pK.natDegree<j),mul_zero]
   dsimp only[q];rw[udi]
   have h0:(∑ x∈Finset.range (pK.natDegree+1),
     (Polynomial.monomial x (num x*∏ l∈(Finset.range (pK.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero;intro x hx
    have:=Finset.mem_range.mp hx
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[h0,map_zero]
 have C7U:q≠0:=by
  intro h0;rw[h0,Polynomial.map_zero] at D1z
  have DeN:ι D≠0:=fun h=>EI2 (hι (by rwa [map_zero]))
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr DeN) hpK) D1z.symm
 let p:Nd K:=q.primPart
 have Cxn:p.IsPrimitive:=q.isPrimitive_primPart
 have Bu4:p≠0:=q.primPart_ne_zero
 have D2y:q.content≠0:=Polynomial.content_eq_zero_iff.not.mpr C7U
 have Iuc:q=C q.content*p:=q.eq_C_content_mul_primPart
 have Ert:p.map ι=C (ι D*(ι q.content)⁻¹)*pK:=by
  have DeQ:ι q.content≠0:=fun h=>D2y (hι (by rwa [map_zero]))
  have hm:=congrArg (Polynomial.map ι) Iuc
  rw[D1z,Polynomial.map_mul,Polynomial.map_C] at hm
  have hm':=congrArg (C (ι q.content)⁻¹*·) hm
  simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ DeQ,map_one,one_mul] at hm'
  rw[← hm',mul_comm (ι D)]
 have hu:IsUnit (C (ι D*(ι q.content)⁻¹):Polynomial (RatFunc K)):=by
  have DeN:ι D≠0:=fun h=>EI2 (hι (by rwa [map_zero]))
  have DeQ:ι q.content≠0:=fun h=>D2y (hι (by rwa [map_zero]))
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero DeN (inv_ne_zero DeQ)))
 obtain ⟨u,hu_eq⟩:=hu
 have EYS:Associated (p.map ι) pK:=
  ⟨u⁻¹,by rw[Ert,← hu_eq,mul_comm (↑u:Polynomial (RatFunc K)) pK,mul_assoc,Units.mul_inv,mul_one]⟩
 have AOH:p.natDegree=pK.natDegree:=by
  rw[← Polynomial.natDegree_map_eq_of_injective hι,Ert]
  exact Polynomial.natDegree_C_mul (by
   have DeN:ι D≠0:=fun h=>EI2 (hι (by rwa [map_zero]))
   have DeQ:ι q.content≠0:=fun h=>D2y (hι (by rwa [map_zero]))
   exact mul_ne_zero DeN (inv_ne_zero DeQ))
 exact ⟨p,Cxn,Bu4,AOH,EYS⟩
theorem G3R {K:Type*} [Field K] {F:Wa K}
  (ADE:Irreducible F) (AOH:1≤F.natDegree):
  let ι:Polynomial K→+*RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
  ∀ p:Polynomial (RatFunc K),(∀ k,p∣(F.coeff k).map ι)→IsUnit p:=by
 classical
 intro ι p hp
 by_contra hnu
 have Bu4:p≠0:=by
  intro h0;subst h0
  have hF0:F=0:=by
   rw[Polynomial.ext_iff];intro k
   have hk:=zero_dvd_iff.mp (hp k)
   exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp hk
  exact ADE.ne_zero hF0
 obtain ⟨q,hq_prim,C7U,hq_deg,hq_assoc⟩:=Jmr p Bu4
 have O1u:0<q.natDegree:=by
  rw[hq_deg]
  by_contra h0
  have hd0:p.natDegree=0:=by omega
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc0:p.coeff 0≠0:=fun h=>Bu4 (by rw[hC,h,map_zero])
  exact hnu (by rw[hC];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0))
 have Il0:∀ k,q∣F.coeff k:=fun k=>
  hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (hp k))
 choose c hc using Il0
 let G:Wa K:=∑ k∈Finset.range (F.natDegree+1),Polynomial.monomial k (c k)
 have CjI:F=Polynomial.C q*G:=by
  rw[Polynomial.ext_iff];intro k
  rw[Polynomial.coeff_C_mul]
  dsimp only[G];rw[udi]
  by_cases hk:k<F.natDegree+1
  ·rw[Finset.sum_eq_single k]
   ·simp[hc k]
   ·intro l _ UA;simp[Polynomial.coeff_monomial,UA]
   ·intro h;exact absurd (Finset.mem_range.mpr hk) h
  ·rw[Finset.sum_eq_zero,mul_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l hl;have:=Finset.mem_range.mp hl;simp[Polynomial.coeff_monomial,show l≠k by omega]
 rcases ADE.isUnit_or_isUnit CjI with huq | huG
 ·have hqU:IsUnit q:=by
   rcases huq with ⟨u,hu⟩
   have h1:=congrArg (fun r:Wa K=>r.coeff 0) u.mul_inv
   rw[hu,Polynomial.coeff_C_mul,Polynomial.coeff_one_zero] at h1
   exact isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹:Wa K).coeff 0,h1⟩
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit hqU
  omega
 ·have hG0:=Polynomial.natDegree_eq_zero_of_isUnit huG
  have hF0:F.natDegree=0:=by
   rw[CjI,Polynomial.natDegree_C_mul C7U,hG0]
  omega
theorem JrO {K:Type*} [Field K]
  (F:Wa K) (ADE:Irreducible F) (AOH:F.natDegree=1)
  (hd1:1≤(F.coeff 1).natDegree):
  F.coeff 0≠0∧F.coeff 1≠0∧
  Polynomial.resultant (F.coeff 0) (F.coeff 1) (F.coeff 0).natDegree (F.coeff 1).natDegree≠0:=by
 classical
 let ι:Polynomial K→+*RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have Bp2:F≠0:=ADE.ne_zero
 have A92:F.coeff 1≠0:=by
  rw[← AOH,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr Bp2
 have Gp6:=G3R ADE (by omega)
 have BHW:IsCoprime ((F.coeff 0).map ι) ((F.coeff 1).map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
  ·rintro ⟨_,h1⟩;exact ((Polynomial.map_ne_zero_iff hι).mpr A92) h1
  ·intro p hp _ hp0 hp1
   apply hp
   apply Gp6 p
   intro k
   rcases (show k=0∨k=1∨2≤k by omega) with rfl | rfl | hk2
   ·exact hp0
   ·exact hp1
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero p
 have B9L:F.coeff 0≠0:=by
  intro h0
  have h1:IsUnit ((F.coeff 1).map ι):=by
   rcases BHW with ⟨a,b,hab⟩
   rw[h0,Polynomial.map_zero,mul_zero,zero_add] at hab
   exact isUnit_iff_exists_inv.mpr ⟨b,by rw[mul_comm];exact hab⟩
  have hd0:=Polynomial.natDegree_eq_zero_of_isUnit h1
  rw[Polynomial.natDegree_map_eq_of_injective hι] at hd0
  omega
 refine ⟨B9L,A92,?_⟩
 intro C7V
 have GcZ:Polynomial.resultant ((F.coeff 0).map ι) ((F.coeff 1).map ι)
   ((F.coeff 0).map ι).natDegree ((F.coeff 1).map ι).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
   Polynomial.resultant_map_map,C7V,map_zero]
 exact Polynomial.resultant_ne_zero _ _ BHW GcZ
theorem u06 (XB:Wa (Polynomial Fld))
  (ADE:Irreducible (AZy XB)) (AOH:XB.natDegree=1)
  (hd1:1≤(XB.coeff 1).natDegree):
  let f0:=XB.coeff 0
  let f1:=XB.coeff 1
  f0≠0∧f1≠0∧
  Polynomial.resultant f0 f1 f0.natDegree f1.natDegree≠0:=by
 intro f0 f1
 let alg:Polynomial Fld→+*RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have F1n:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have C6J:Function.Injective (Polynomial.mapRingHom alg):=Polynomial.map_injective alg F1n
 have GU9:Function.Injective (CLw (F:=Fld)):=
  Polynomial.map_injective _ C6J
 have GU4:(AZy XB).natDegree=1:=by
  rw[AZy,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective GU9,AOH]
 have A2R:∀ k,(AZy XB).coeff k=(XB.coeff k).map (Polynomial.mapRingHom alg):=fun k=>by
  simp only[AZy,CLw,Polynomial.coe_mapRingHom,Polynomial.coeff_map];rfl
 have IiQ:1≤((AZy XB).coeff 1).natDegree:=by
  rw[A2R 1,Polynomial.natDegree_map_eq_of_injective C6J];exact hd1
 have ⟨hf0_rat,GWc,FFi⟩:=JrO (AZy XB) ADE GU4 IiQ
 refine ⟨fun h0=>hf0_rat (by rw[A2R 0,show XB.coeff 0=0 from h0,Polynomial.map_zero]),
  fun h1=>GWc (by rw[A2R 1,show XB.coeff 1=0 from h1,Polynomial.map_zero]),
  fun C7V=>FFi ?_⟩
 rw[A2R 0,A2R 1,Polynomial.natDegree_map_eq_of_injective C6J,
  Polynomial.natDegree_map_eq_of_injective C6J,Polynomial.resultant_map_map,C7V,map_zero]
theorem SCc {K:Type*} [Field K]
  (K6:Fld→+*K) (N1:Function.Injective K6)
  (F:Wa K) (ADE:Irreducible F) (AOH:F.natDegree=2)
  (A92:F.coeff 1≠0) (ByE:F.coeff 2≠0)
  (FHu:(F.coeff 0).natDegree≤25):
  F.coeff 0≠0∧∃ t:Fld,
   let ht:=F.coeff 1+Polynomial.C (Polynomial.C (K6 t))*F.coeff 2
   ht≠0∧Polynomial.resultant (F.coeff 0) ht (F.coeff 0).natDegree ht.natDegree≠0:=by
 classical
 let ι:Polynomial K→+*RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have B9L:F.coeff 0≠0:=by
  intro h0
  have j3:F=Polynomial.X*(Polynomial.C (F.coeff 1)+Polynomial.C (F.coeff 2)*Polynomial.X):=by
   rw[Polynomial.ext_iff];intro k
   cases k with
   | zero=>simp[h0]
   | succ k'=>
     cases k' with
     | zero=>simp
     | succ k''=>
       cases k'' with
       | zero=>simp
       | succ k'''=>
         rw[Polynomial.coeff_X_mul,Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),
          zero_add,Polynomial.coeff_mul_X,Polynomial.coeff_C,if_neg (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  rcases ADE.isUnit_or_isUnit j3 with hX | hQ
  ·have:=Polynomial.natDegree_eq_zero_of_isUnit hX;simp at this
  ·have IuB:(Polynomial.C (F.coeff 1)+Polynomial.C (F.coeff 2)*Polynomial.X).natDegree=0:=
    Polynomial.natDegree_eq_zero_of_isUnit hQ
   have h1:=congrArg (fun p:Wa K=>p.coeff 1)
    (Polynomial.eq_C_of_natDegree_eq_zero IuB)
   simp only[Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero,↓reduceIte,zero_add,
    Polynomial.coeff_mul_X] at h1
   exact ByE h1
 have Gp6:=G3R ADE (by omega)
 let f0L:Polynomial (RatFunc K):=(F.coeff 0).map ι
 let f1L:Polynomial (RatFunc K):=(F.coeff 1).map ι
 let f2L:Polynomial (RatFunc K):=(F.coeff 2).map ι
 have FGm:f0L≠0:=(Polynomial.map_ne_zero_iff hι).mpr B9L
 have kV:f1L≠0:=(Polynomial.map_ne_zero_iff hι).mpr A92
 have Wl:f2L≠0:=(Polynomial.map_ne_zero_iff hι).mpr ByE
 let K2:Fld→+*RatFunc K:=ι.comp (Polynomial.C.comp K6)
 have P7:Function.Injective K2:=
  hι.comp (Polynomial.C_injective.comp N1)
 let ts:Fin 27→Fld:=fun i=>BinaryIRSProfile.domain ⟨i.val,lt_trans i.isLt (by norm_num)⟩
 have Rf:Function.Injective ts:=fun i j hij=>by
  have:=BinaryIRSProfile.domain.injective hij
  exact Fin.ext (by simpa using congrArg Fin.val this)
 let CTm:Finset (Polynomial (RatFunc K)):=(UniqueFactorizationMonoid.normalizedFactors f0L).toFinset
 have Ug:∀ p∈CTm,(Finset.univ.filter fun j:Fin 27=>p∣f1L+Polynomial.C (K2 (ts j))*f2L).card≤1:=by
  intro p hp
  have S0:p∈UniqueFactorizationMonoid.normalizedFactors f0L:=Multiset.mem_toFinset.mp hp
  have L6:Irreducible p:=UniqueFactorizationMonoid.irreducible_of_normalized_factor p S0
  have Xz:p∣f0L:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors S0
  refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2=>?_
  by_contra UA
  have N4:ts j1≠ts j2:=fun h=>UA (Rf h)
  have hd1:p∣f1L+Polynomial.C (K2 (ts j1))*f2L:=(Finset.mem_filter.mp hj1).2
  have hd2:p∣f1L+Polynomial.C (K2 (ts j2))*f2L:=(Finset.mem_filter.mp hj2).2
  have AQ2:p∣Polynomial.C (K2 (ts j1-ts j2))*f2L:=by
   have h:=dvd_sub hd1 hd2
   have heq:(f1L+Polynomial.C (K2 (ts j1))*f2L)-(f1L+Polynomial.C (K2 (ts j2))*f2L)=
     Polynomial.C (K2 (ts j1-ts j2))*f2L:=by
    rw[map_sub,map_sub];ring
   rwa [heq] at h
  have D2y:K2 (ts j1-ts j2)≠0:=fun h0=>sub_ne_zero.mpr N4 (P7 (h0.trans (map_zero K2).symm))
  have Qv:p∣f2L:=by
   rcases AQ2 with ⟨w,hw⟩
   refine ⟨Polynomial.C (K2 (ts j1-ts j2))⁻¹*w,?_⟩
   have h1:=congrArg (Polynomial.C (K2 (ts j1-ts j2))⁻¹*·) hw
   simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ D2y,map_one,one_mul] at h1
   rw[h1];ring
  have Y5:p∣f1L:=by
   have h:=dvd_sub hd1 (dvd_mul_of_dvd_right Qv (Polynomial.C (K2 (ts j1))))
   simpa using h
  apply L6.not_isUnit
  apply Gp6 p
  intro k
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·exact Xz
  ·exact Y5
  ·exact Qv
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero p
 have Tq:(Finset.univ.filter fun j:Fin 27=>f1L+Polynomial.C (K2 (ts j))*f2L=0).card≤1:=by
  refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2=>?_
  by_contra UA
  have N4:ts j1≠ts j2:=fun h=>UA (Rf h)
  have h1:=(Finset.mem_filter.mp hj1).2
  have h2:=(Finset.mem_filter.mp hj2).2
  have CRv:Polynomial.C (K2 (ts j1-ts j2))*f2L=0:=by
   have:=congrArg₂ (· -·) h1 h2
   rw[sub_self] at this
   have heq:(f1L+Polynomial.C (K2 (ts j1))*f2L)-(f1L+Polynomial.C (K2 (ts j2))*f2L)=
     Polynomial.C (K2 (ts j1-ts j2))*f2L:=by rw[map_sub,map_sub];ring
   rwa [heq] at this
  have D2y:K2 (ts j1-ts j2)≠0:=fun h0=>sub_ne_zero.mpr N4 (P7 (h0.trans (map_zero K2).symm))
  exact Wl ((mul_eq_zero.mp CRv).resolve_left (Polynomial.C_ne_zero.mpr D2y))
 have kD:CTm.card≤25:=by
  have h1:CTm.card≤(UniqueFactorizationMonoid.normalizedFactors f0L).card:=Multiset.toFinset_card_le _
  have h2:(UniqueFactorizationMonoid.normalizedFactors f0L).card≤f0L.natDegree:=by
   have BCl:=UniqueFactorizationMonoid.prod_normalizedFactors FGm
   obtain ⟨u,hu⟩:=BCl
   have WC:((UniqueFactorizationMonoid.normalizedFactors f0L).prod).natDegree=f0L.natDegree:=by
    have hu0:(u:Polynomial (RatFunc K)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have I8U:(UniqueFactorizationMonoid.normalizedFactors f0L).prod≠0:=fun h0=>
     FGm (by rw[← hu,h0,zero_mul])
    conv_rhs=>rw[← hu]
    rw[Polynomial.natDegree_mul I8U u.ne_zero,hu0,add_zero]
   have ACa:∀ (m:Multiset (Polynomial (RatFunc K))),
     (∀ p∈m,Irreducible p)→m.card≤m.prod.natDegree:=by
    intro m
    induction m using Multiset.induction_on with
    | empty=>intro _;simp
    | cons a s ih=>
      intro h
      have N0:Irreducible a:=h a (Multiset.mem_cons_self a s)
      have S5:∀ p∈s,Irreducible p:=fun p hp=>h p (Multiset.mem_cons_of_mem hp)
      have HZ8:1≤a.natDegree:=
       Nat.pos_of_ne_zero fun h0=>N0.not_isUnit
        (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree N0.ne_zero,h0];rfl))
      have Iui:s.prod≠0:=Multiset.prod_ne_zero fun h0=>(S5 0 h0).ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul N0.ne_zero Iui]
      have:=ih S5;omega
   exact (ACa _ fun p hp=>UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp).trans (le_of_eq WC)
  have h3:f0L.natDegree=(F.coeff 0).natDegree:=Polynomial.natDegree_map_eq_of_injective hι (F.coeff 0)
  omega
 let Dnn:Finset (Fin 27):=
  (Finset.univ.filter fun j:Fin 27=>f1L+Polynomial.C (K2 (ts j))*f2L=0) ∪
  CTm.biUnion (fun p=>Finset.univ.filter fun j:Fin 27=>p∣f1L+Polynomial.C (K2 (ts j))*f2L)
 have OeZ:Dnn.card<(Finset.univ:Finset (Fin 27)).card:=by
  have h1:Dnn.card≤1+CTm.card:=by
   calc
    Dnn.card
     ≤(Finset.univ.filter fun j:Fin 27=>f1L+Polynomial.C (K2 (ts j))*f2L=0).card+
      (CTm.biUnion (fun p=>Finset.univ.filter fun j:Fin 27=>p∣f1L+Polynomial.C (K2 (ts j))*f2L)).card:=
      Finset.card_union_le _ _
    _≤1+∑ p∈CTm,(Finset.univ.filter fun j:Fin 27=>p∣f1L+Polynomial.C (K2 (ts j))*f2L).card:=
      Nat.add_le_add Tq Finset.card_biUnion_le
    _≤1+∑ _p∈CTm,1:=Nat.add_le_add_left (Finset.sum_le_sum Ug) 1
    _=1+CTm.card:=by simp
  rw[Finset.card_univ,Fintype.card_fin]
  omega
 have jG:∃ j:Fin 27,j ∉ Dnn:=by
  by_contra A3f;push Not at A3f
  have hle:=Finset.card_le_card (show (Finset.univ:Finset (Fin 27)) ⊆ Dnn from fun j _=>A3f j)
  omega
 obtain ⟨j,hj⟩:=jG
 refine ⟨B9L,ts j,?_⟩
 set ht_poly:Nd K:=F.coeff 1+Polynomial.C (Polynomial.C (K6 (ts j)))*F.coeff 2
 have LI:ht_poly.map ι=f1L+Polynomial.C (K2 (ts j))*f2L:=by
  simp[ht_poly,f1L,f2L,K2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
 have IiV:ht_poly.map ι≠0:=by
  rw[LI];intro h0;apply hj
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩)
 have Ilt:ht_poly≠0:=fun h0=>IiV (by rw[h0,Polynomial.map_zero])
 have BHW:IsCoprime f0L (ht_poly.map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd (fun h=>FGm h.1) ?_
  intro p hp Bu4 hp0 hp1
  obtain ⟨p',hp'_irr,hp'_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hp Bu4
  obtain ⟨q,hq_mem,hq_assoc⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd FGm hp'_irr (hp'_dvd.trans hp0)
  have Y7:q∈CTm:=Multiset.mem_toFinset.mpr hq_mem
  have Y6:q∣f1L+Polynomial.C (K2 (ts j))*f2L:=by
   rw[← LI];exact hq_assoc.symm.dvd.trans (hp'_dvd.trans hp1)
  apply hj
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,Y7,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Y6⟩⟩)
 refine ⟨Ilt,?_⟩
 intro C7V
 have GcZ:Polynomial.resultant f0L (ht_poly.map ι) f0L.natDegree (ht_poly.map ι).natDegree=0:=by
  dsimp only[f0L]
  rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
   Polynomial.resultant_map_map,C7V,map_zero]
 exact Polynomial.resultant_ne_zero _ _ BHW GcZ
theorem SCb (XB:Wa (Polynomial Fld))
  (ADE:Irreducible (AZy XB)) (AOH:XB.natDegree=2)
  (A92:XB.coeff 1≠0) (ByE:XB.coeff 2≠0)
  (FHu:(XB.coeff 0).natDegree≤25):
  let f0:=XB.coeff 0
  let f1:=XB.coeff 1
  let f2:=XB.coeff 2
  f0≠0∧∃ t:Fld,
   let ht:=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
   ht≠0∧Polynomial.resultant f0 ht f0.natDegree ht.natDegree≠0:=by
 intro f0 f1 f2
 let alg:Polynomial Fld→+*RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have F1n:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have C6J:Function.Injective (Polynomial.mapRingHom alg):=Polynomial.map_injective alg F1n
 have GU9:Function.Injective (CLw (F:=Fld)):=
  Polynomial.map_injective _ C6J
 have GU4:(AZy XB).natDegree=2:=by
  rw[AZy,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective GU9,AOH]
 have A2R:∀ k,(AZy XB).coeff k=(XB.coeff k).map (Polynomial.mapRingHom alg):=fun k=>by
  simp only[AZy,CLw,Polynomial.coe_mapRingHom,Polynomial.coeff_map];rfl
 let K6:Fld→+*RatFunc Fld:=alg.comp Polynomial.C
 have N1:Function.Injective K6:=F1n.comp Polynomial.C_injective
 have GWc:(AZy XB).coeff 1≠0:=by
  rw[A2R 1];exact (Polynomial.map_ne_zero_iff C6J).mpr A92
 have X3:(AZy XB).coeff 2≠0:=by
  rw[A2R 2];exact (Polynomial.map_ne_zero_iff C6J).mpr ByE
 have Vq:((AZy XB).coeff 0).natDegree≤25:=by
  rw[A2R 0,Polynomial.natDegree_map_eq_of_injective C6J];exact FHu
 obtain ⟨hf0_rat,t,hht_rat,FFi⟩:=
  SCc K6 N1 (AZy XB) ADE GU4 GWc X3 Vq
 refine ⟨fun h0=>hf0_rat (by rw[A2R 0,show XB.coeff 0=0 from h0,Polynomial.map_zero]),t,?_⟩
 set ht:Nd (Polynomial Fld):=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
 have LI:ht.map (Polynomial.mapRingHom alg)=
   (AZy XB).coeff 1+Polynomial.C (Polynomial.C (K6 t))*(AZy XB).coeff 2:=by
  rw[A2R 1,A2R 2]
  simp only[ht,f1,f2,K6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.coe_mapRingHom,RingHom.comp_apply]
 refine ⟨fun h0=>hht_rat (by rw[← LI,h0,Polynomial.map_zero]),fun C7V=>FFi ?_⟩
 rw[A2R 0,← LI,Polynomial.natDegree_map_eq_of_injective C6J,
  Polynomial.natDegree_map_eq_of_injective C6J,Polynomial.resultant_map_map,C7V,map_zero]
