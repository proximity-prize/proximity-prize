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
open ucn ukp udo uke
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
section
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
noncomputable def wdegBiDom (wY:ℕ) (f:Jas A):ℕ :=
 f.support.sup fun j => (f.coeff j).natDegree+j*wY
lemma urH (wY W:ℕ) (f:Jas A) :
  wdegBiDom wY f<=W↔∀ j i,(f.coeff j).coeff i≠0->i+j*wY<=W:=by
 unfold wdegBiDom;rw[Finset.sup_le_iff]
 constructor
 ·intro h j i hnz
  have hj:j∈f.support:=Polynomial.mem_support_iff.mpr fun h0 => hnz (by simp[h0])
  have hi:i<=(f.coeff j).natDegree:=Polynomial.le_natDegree_of_ne_zero hnz
  have:=h j hj;omega
 ·intro h j hj
  have a7:f.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  exact h j _ (Polynomial.leadingCoeff_ne_zero.mpr a7)
lemma kPV (wY:ℕ) (p:Polynomial A):wdegBiDom wY (C p)=p.natDegree:=by
 by_cases hp:p=0
 ·subst hp;simp[wdegBiDom]
 ·unfold wdegBiDom;rw[Polynomial.support_C hp];simp
theorem kPN (wY:ℕ) {p q:Jas A} (hp:p≠0) (hq:q≠0) :
  wdegBiDom wY (p*q)=wdegBiDom wY p+wdegBiDom wY q:=by
 classical
 apply le_antisymm
 ·rw[urH];intro j i hnz
  rw[Polynomial.coeff_mul,udi] at hnz
  obtain ⟨⟨j1,j2⟩,hjmem,hjnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw[Polynomial.coeff_mul] at hjnz
  obtain ⟨⟨i1,i2⟩,himem,hinz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hjnz
  have aK:(p.coeff j1).coeff i1≠0:=left_ne_zero_of_mul hinz
  have hq2:(q.coeff j2).coeff i2≠0:=right_ne_zero_of_mul hinz
  have h1:=(urH wY (wdegBiDom wY p) p).mp le_rfl j1 i1 aK
  have h2:=(urH wY (wdegBiDom wY q) q).mp le_rfl j2 i2 hq2
  have aB:j1+j2=j:=Finset.mem_antidiagonal.mp hjmem
  have aD:i1+i2=i:=Finset.mem_antidiagonal.mp himem
  have:i+j*wY=(i1+j1*wY)+(i2+j2*wY):=by rw[← aD,← aB];ring
  omega
 ·
  have ap:p.support.Nonempty:=Polynomial.support_nonempty.mpr hp
  have aC:q.support.Nonempty:=Polynomial.support_nonempty.mpr hq
  let S1:=p.support.filter fun j => (p.coeff j).natDegree+j*wY=wdegBiDom wY p
  let S2:=q.support.filter fun j => (q.coeff j).natDegree+j*wY=wdegBiDom wY q
  have aF:S1.Nonempty:=by
   obtain ⟨j,hj,aj⟩:=Finset.exists_mem_eq_sup p.support ap (fun j => (p.coeff j).natDegree+j*wY)
   exact ⟨j,Finset.mem_filter.mpr ⟨hj,aj.symm⟩⟩
  have aG:S2.Nonempty:=by
   obtain ⟨j,hj,aj⟩:=Finset.exists_mem_eq_sup q.support aC (fun j => (q.coeff j).natDegree+j*wY)
   exact ⟨j,Finset.mem_filter.mpr ⟨hj,aj.symm⟩⟩
  let j1:=S1.max' aF
  let j2:=S2.max' aG
  have ak:j1∈S1:=Finset.max'_mem S1 aF
  have a8:j2∈S2:=Finset.max'_mem S2 aG
  have av:j1∈p.support:=(Finset.mem_filter.mp ak).1
  have aq:j2∈q.support:=(Finset.mem_filter.mp a8).1
  have a9:(p.coeff j1).natDegree+j1*wY=wdegBiDom wY p:=(Finset.mem_filter.mp ak).2
  have ai:(q.coeff j2).natDegree+j2*wY=wdegBiDom wY q:=(Finset.mem_filter.mp a8).2
  let i1:=(p.coeff j1).natDegree
  let i2:=(q.coeff j2).natDegree
  have a7:((p*q).coeff (j1+j2)).coeff (i1+i2)≠0:=by
   rw[Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   ·rw[Polynomial.coeff_mul,Finset.sum_eq_single (i1,i2)]
    ·exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp av))
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp aq))
    ·intro ⟨a1,a2⟩ ha hne
     have ao:a1+a2=i1+i2:=Finset.mem_antidiagonal.mp ha
     by_cases ha1:i1<a1
     ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt ha1,zero_mul]
     ·have aM:i2<a2:=by
       by_contra aL;apply hne;ext<;>dsimp<;>omega
      rw[Polynomial.coeff_eq_zero_of_natDegree_lt aM,mul_zero]
    ·intro h;simp at h
   ·intro ⟨b1,b2⟩ hb hne
    have ao:b1+b2=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro ⟨a1,a2⟩ ha
    have aA:a1+a2=i1+i2:=Finset.mem_antidiagonal.mp ha
    by_cases hp0:(p.coeff b1).coeff a1=0
    ·rw[hp0,zero_mul]
    ·by_cases hq0:(q.coeff b2).coeff a2=0
     ·rw[hq0,mul_zero]
     ·exfalso
      have hw1:=(urH wY (wdegBiDom wY p) p).mp le_rfl b1 a1 hp0
      have hw2:=(urH wY (wdegBiDom wY q) q).mp le_rfl b2 a2 hq0
      have htot:(a1+b1*wY)+(a2+b2*wY)=wdegBiDom wY p+wdegBiDom wY q:=by
       have:(a1+b1*wY)+(a2+b2*wY)=(i1+j1*wY)+(i2+j2*wY):=by
        have h1:a1+a2=i1+i2:=aA
        have h2:b1+b2=j1+j2:=ao
        calc
         (a1+b1*wY)+(a2+b2*wY)=(a1+a2)+(b1+b2)*wY:=by ring
         _=(i1+i2)+(j1+j2)*wY:=by rw[h1,h2]
         _=(i1+j1*wY)+(i2+j2*wY):=by ring
       rw[this,a9,ai]
      have heq1:a1+b1*wY=wdegBiDom wY p:=by omega
      have heq2:a2+b2*wY=wdegBiDom wY q:=by omega
      have al:b1∈S1:=by
       refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h => hp0 (by simp[h]),?_⟩
       have am:a1<=(p.coeff b1).natDegree:=Polynomial.le_natDegree_of_ne_zero hp0
       have aw:=(urH wY (wdegBiDom wY p) p).mp le_rfl b1 _
        (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp
         (Polynomial.mem_support_iff.mpr fun h => hp0 (by simp[h]))))
       omega
      have ab:b2∈S2:=by
       refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h => hq0 (by simp[h]),?_⟩
       have am:a2<=(q.coeff b2).natDegree:=Polynomial.le_natDegree_of_ne_zero hq0
       have aw:=(urH wY (wdegBiDom wY q) q).mp le_rfl b2 _
        (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp
         (Polynomial.mem_support_iff.mpr fun h => hq0 (by simp[h]))))
       omega
      have hb1_le:b1<=j1:=Finset.le_max' S1 b1 al
      have hb2_le:b2<=j2:=Finset.le_max' S2 b2 ab
      exact hne (by ext<;>dsimp<;>omega)
   ·intro h;simp at h
  have aL:=(urH wY (wdegBiDom wY (p*q)) (p*q)).mp le_rfl (j1+j2) (i1+i2) a7
  have hsum_w:(i1+i2)+(j1+j2)*wY=wdegBiDom wY p+wdegBiDom wY q:=by
   calc
    (i1+i2)+(j1+j2)*wY=(i1+j1*wY)+(i2+j2*wY):=by ring
    _=wdegBiDom wY p+wdegBiDom wY q:=by rw[a9,ai]
  omega
noncomputable def biMult (x0 y0:A) (f:Jas A):ℕ:=by
 classical
 let s:=YKV x0 y0 f
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 exact if h:degs.Nonempty then degs.min' h else 0
lemma uzO (x0 y0:A) (f:Jas A):YKV x0 y0 f=0↔f=0:=by
 constructor
 ·intro h
  have a7:YKV (-x0) (-y0) (YKV x0 y0 f)=f:=by
   unfold YKV
   rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
    Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp]
   have hC:(Polynomial.compRingHom (C (-x0)+X)) (C y0)=C y0:=by
    simp[Polynomial.compRingHom]
   rw[hC,show C (C y0)+(C (C (-y0))+X)=X by rw[← add_assoc,← map_add,← map_add];simp,
    Polynomial.comp_X,Polynomial.map_map]
   have a8:(Polynomial.compRingHom (C (-x0)+X)).comp (Polynomial.compRingHom (C x0+X)) =
     RingHom.id (Polynomial A):=by
    ext
    ·simp[Polynomial.compRingHom]
    ·simp[Polynomial.compRingHom]
   rw[a8,Polynomial.map_id]
  rw[h] at a7
  have h0:YKV (-x0) (-y0) (0:Jas A)=0:=by unfold YKV;simp
  rw[h0] at a7;exact a7.symm
 ·rintro rfl;unfold YKV;simp
lemma um7 (x0 y0:A) (f:Jas A):YL2 x0 y0 f (biMult x0 y0 f):=by
 classical
 intro i j hij
 by_contra hnz
 let s:=YKV x0 y0 f
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 have a7:i+j∈degs:=Finset.mem_biUnion.mpr ⟨j,
  Polynomial.mem_support_iff.mpr fun h0 => hnz (by change (s.coeff j).coeff i=0;rw[h0,Polynomial.coeff_zero]),
  Finset.mem_image.mpr ⟨i,Polynomial.mem_support_iff.mpr hnz,rfl⟩⟩
 have a8:degs.Nonempty:=⟨i+j,a7⟩
 have hbm:biMult x0 y0 f=degs.min' a8:=by unfold biMult;simp only[degs,s,a8,↓reduceDIte]
 have hle:degs.min' a8<=i+j:=Finset.min'_le degs (i+j) a7
 omega
lemma uAF1 (x0 y0:A) {f:Jas A} (hf:f≠0) {m:ℕ}
  (hm:YL2 x0 y0 f m):m<=biMult x0 y0 f:=by
 classical
 let s:=YKV x0 y0 f
 have hs:s≠0:=fun h => hf ((uzO x0 y0 f).mp h)
 obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
 obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 have a7:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
 have a8:biMult x0 y0 f=degs.min' a7:=by unfold biMult;simp only[degs,s,a7,↓reduceDIte]
 rw[a8]
 apply Finset.le_min';intro d hd
 rcases Finset.mem_biUnion.mp hd with ⟨j',hj',hi'⟩
 rcases Finset.mem_image.mp hi' with ⟨i',hi'm,rfl⟩
 by_contra hlt;push Not at hlt
 exact Polynomial.mem_support_iff.mp hi'm (hm i' j' hlt)
lemma uAZ5 (x0 y0:A) (f g:Jas A) (mf mg:ℕ)
  (hf:YL2 x0 y0 f mf) (hg:YL2 x0 y0 g mg) :
  YL2 x0 y0 (f*g) (mf+mg):=by
 intro i j hij
 rw[ukZ,Polynomial.coeff_mul,udi]
 apply Finset.sum_eq_zero;intro ⟨j1,j2⟩ hj
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero;intro ⟨i1,i2⟩ hi
 have hj_eq:j1+j2=j:=Finset.mem_antidiagonal.mp hj
 have hi_eq:i1+i2=i:=Finset.mem_antidiagonal.mp hi
 by_cases h1:i1+j1 < mf
 ·rw[hf i1 j1 h1,zero_mul]
 ·rw[hg i2 j2 (by omega),mul_zero]
end BiPolyAlgebra
end
section
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
theorem biMult_mul (x0 y0:A) {f g:Jas A} (hf:f≠0) (hg:g≠0) :
  biMult x0 y0 (f*g)=biMult x0 y0 f+biMult x0 y0 g:=by
 classical
 apply le_antisymm
 ·
  let sf:=YKV x0 y0 f
  let sg:=YKV x0 y0 g
  have aw:sf≠0:=fun h => hf ((uzO x0 y0 f).mp h)
  have av:sg≠0:=fun h => hg ((uzO x0 y0 g).mp h)
  let mf:=biMult x0 y0 f
  let mg:=biMult x0 y0 g
  have a8:∀ (s:Jas A) (hs:s≠0) (m:ℕ),
    (∀ i j,i+j < m->(s.coeff j).coeff i=0) →
    (∃ i j,i+j=m/\(s.coeff j).coeff i≠0) →
    ∃ j0,j0<=m/\(s.coeff j0).coeff (m-j0)≠0/\
     ∀ j'<j0,(s.coeff j').coeff (m-j')=0:=by
   intro s _ m _ hex
   let Js:=(Finset.range (m+1)).filter fun j => (s.coeff j).coeff (m-j)≠0
   have aC:Js.Nonempty:=by
    obtain ⟨i,j,hij,aD⟩:=hex
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [show m-j=i by omega]⟩⟩
   let j0:=Js.min' aC
   have ap:=Finset.mem_filter.mp (Finset.min'_mem Js aC)
   refine ⟨j0,by have:=Finset.mem_range.mp ap.1;omega,ap.2,fun j' hj' => ?_⟩
   by_contra aD
   have a9:j'∈Js:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=Finset.mem_range.mp ap.1;omega),aD⟩
   have:=Finset.min'_le Js j' a9;omega
  have ao:∃ i j,i+j=mf/\(sf.coeff j).coeff i≠0:=by
   let degs:=sf.support.biUnion fun j => (sf.coeff j).support.image fun i => i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr aw
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have a7:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have aq:mf=degs.min' a7:=by dsimp[mf];unfold biMult;simp only[degs,sf,a7,↓reduceDIte]
   have a9:degs.min' a7∈degs:=Finset.min'_mem degs a7
   rcases Finset.mem_biUnion.mp a9 with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans aq.symm,Polynomial.mem_support_iff.mp hi'm⟩
  have am:∃ i j,i+j=mg/\(sg.coeff j).coeff i≠0:=by
   let degs:=sg.support.biUnion fun j => (sg.coeff j).support.image fun i => i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr av
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have a7:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have aq:mg=degs.min' a7:=by dsimp[mg];unfold biMult;simp only[degs,sg,a7,↓reduceDIte]
   have a9:degs.min' a7∈degs:=Finset.min'_mem degs a7
   rcases Finset.mem_biUnion.mp a9 with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans aq.symm,Polynomial.mem_support_iff.mp hi'm⟩
  obtain ⟨j1,hj1_le,al,ai⟩:=a8 sf aw mf (um7 x0 y0 f) ao
  obtain ⟨j2,hj2_le,ak,ab⟩:=a8 sg av mg (um7 x0 y0 g) am
  have aj:((YKV x0 y0 (f*g)).coeff (j1+j2)).coeff ((mf-j1)+(mg-j2))≠0:=by
   rw[ukZ,Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   ·rw[Polynomial.coeff_mul,Finset.sum_eq_single (mf-j1,mg-j2)]
    ·exact mul_ne_zero al ak
    ·intro ⟨i1,i2⟩ hi a7
     have aA:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
     by_cases h1:i1+j1 < mf
     ·rw[um7 x0 y0 f i1 j1 h1,zero_mul]
     ·have h2:i2+j2 < mg:=by by_contra hge;apply a7;ext<;>dsimp<;>omega
      rw[um7 x0 y0 g i2 j2 h2,mul_zero]
    ·intro h;simp at h
   ·intro ⟨b1,b2⟩ hb a7
    have aA:b1+b2=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro ⟨i1,i2⟩ hi
    have hisum:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
    by_cases h1:i1+b1 < mf
    ·rw[um7 x0 y0 f i1 b1 h1,zero_mul]
    ·by_cases h2:i2+b2 < mg
     ·rw[um7 x0 y0 g i2 b2 h2,mul_zero]
     ·have aB:i1=mf-b1:=by omega
      have aF:i2=mg-b2:=by omega
      by_cases hb1:b1<j1
      ·rw[aB,ai b1 hb1,zero_mul]
      ·have aI:b2<j2:=by by_contra hge;apply a7;ext<;>dsimp<;>omega
       rw[aF,ab b2 aI,mul_zero]
   ·intro h;simp at h
  by_contra hgt;push Not at hgt
  exact aj (um7 x0 y0 (f*g) ((mf-j1)+(mg-j2)) (j1+j2) (by omega))
 ·exact uAF1 x0 y0 (mul_ne_zero hf hg)
   (uAZ5 x0 y0 f g _ _ (um7 x0 y0 f) (um7 x0 y0 g))
lemma uAZ6 [CharP A 2] (x0 y0:A) (g:Jas A)
  (av:∀ j i,(g.coeff j).coeff i≠0->i % 2=0/\j % 2=0) :
  biMult x0 y0 g % 2=0:=by
 classical
 have a9:∀ j i,((YKV x0 y0 g).coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  have ak:∀ u v:Polynomial A,(u+v) ^ 2=u ^ 2+v ^ 2:=by
   intro u v
   have h2:(2:Polynomial A)=0:=CharTwo.two_eq_zero
   calc
    (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
    _=u ^ 2+v ^ 2:=by rw[h2];ring
  have al:∀ u v:Jas A,(u+v) ^ 2=u ^ 2+v ^ 2:=by
   intro u v
   have h2:(2:Jas A)=0:=CharTwo.two_eq_zero
   calc
    (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
    _=u ^ 2+v ^ 2:=by rw[h2];ring
  have a7:∀ (c:A) (a b:ℕ) (j i:ℕ),
    ((YKV x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff j).coeff i≠0 →
    i % 2=0/\j % 2=0:=by
   intro c a b j i hnz
   unfold YKV at hnz
   rw[Polynomial.map_monomial,Polynomial.coe_compRingHom] at hnz
   dsimp only at hnz
   rw[Polynomial.monomial_comp,Polynomial.monomial_comp] at hnz
   have aG:(C x0+X:Polynomial A) ^ (2*a)=(C (x0 ^ 2)+X ^ 2) ^ a:=by
    rw[pow_mul,ak,map_pow]
   have aF:(C (C y0)+X:Jas A) ^ (2*b)=(C (C (y0 ^ 2))+X ^ 2) ^ b:=by
    rw[pow_mul,al,map_pow,map_pow]
   rw[aG,aF,add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,
    udi,udi] at hnz
   obtain ⟨l,_,aA⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   by_contra hnot
   have a8:∀ (u:Polynomial A) (k m:ℕ),
     (∀ r,u.coeff r≠0->r % 2=0) →
     (((C u*((C (C (y0 ^ 2)) ^ k*(X ^ 2) ^ m)*(Nat.choose b k:Jas A))).coeff j).coeff i=0):=by
    intro u k m hu
    have h1:C u*((C (C (y0 ^ 2)) ^ k*(X ^ 2) ^ m)*(Nat.choose b k:Jas A)) =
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
   have aq:∀ r,(C c * ∑ m∈Finset.range (a+1),C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0 →
     r % 2=0:=by
    intro r hr
    rw[Polynomial.coeff_C_mul,udi] at hr
    have ab : ∑ m∈Finset.range (a+1),(C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0:=
     right_ne_zero_of_mul hr
    obtain ⟨m,_,hm⟩:=Finset.exists_ne_zero_of_sum_ne_zero ab
    have hm':C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A) =
      C ((x0 ^ 2) ^ m*(Nat.choose a m:A))*X ^ (2*(a-m)):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul];ring
    rw[hm',Polynomial.coeff_C_mul_X_pow] at hm
    split_ifs at hm with hrm
    ·omega
    ·exact absurd rfl hm
   have aj:=a8 _ l (b-l) aq
   rw[Finset.mul_sum] at aj
   exact aA aj
  intro j i hnz
  have am:g = ∑ b∈g.support,∑ a∈(g.coeff b).support,
    Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a)):=by
   conv_lhs => rw[g.as_sum_support]
   apply Finset.sum_congr rfl;intro b _
   conv_lhs => rw[(g.coeff b).as_sum_support]
   rw[map_sum]
  have ai:YKV x0 y0 g = ∑ b∈g.support,∑ a∈(g.coeff b).support,
    YKV x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a))):=by
   conv_lhs => rw[am]
   unfold YKV;simp only[Polynomial.map_sum,Polynomial.sum_comp]
  rw[ai,udi,udi] at hnz
  obtain ⟨b,hb,ap⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw[udi,udi] at ap
  obtain ⟨a,ha,ao⟩:=Finset.exists_ne_zero_of_sum_ne_zero ap
  have aC:=av b a (Polynomial.mem_support_iff.mp ha)
  have aD:b=2*(b/2):=by omega
  have aI:a=2*(a/2):=by omega
  rw[aD,aI] at ao
  exact a7 _ (a/2) (b/2) j i ao
 by_cases hg:g=0
 ·subst hg;simp[biMult,YKV]
 ·let s:=YKV x0 y0 g
  have hs:s≠0:=fun h => hg ((uzO x0 y0 g).mp h)
  let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
  obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
  obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
  have aw:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
  have aH:biMult x0 y0 g=degs.min' aw:=by unfold biMult;simp only[degs,s,aw,↓reduceDIte]
  rw[aH]
  have aB:=Finset.min'_mem degs aw
  rcases Finset.mem_biUnion.mp aB with ⟨j',_,hi'⟩
  rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
  have aC:=a9 j' i' (Polynomial.mem_support_iff.mp hi'm)
  omega
end BiPolyAlgebra
section KerDResultants
theorem kPQ {R:Type*} [CommRing R] [IsDomain R]
  (f g q:R[X]) (df dg:ℕ)
  (hf:f.natDegree<=df) (aB:(f+q*g).natDegree<=df) (hg:g.natDegree=dg) :
  Polynomial.resultant (f+q*g) g df dg=Polynomial.resultant f g df dg:=by
 by_cases hg0:g=0
 ·subst hg0;simp
 let K:=FractionRing R
 have aw:Function.Injective (algebraMap R K):=IsFractionRing.injective R K
 let gK:K[X]:=g.map (algebraMap R K)
 let L:=gK.SplittingField
 have aA:Function.Injective (algebraMap K L):=(algebraMap K L).injective
 let φ:R →+* L:=(algebraMap K L).comp (algebraMap R K)
 have hφ:Function.Injective φ:=aA.comp aw
 apply hφ
 rw[← Polynomial.resultant_map_map,← Polynomial.resultant_map_map]
 have a9:(f+q*g).map φ=f.map φ+q.map φ*g.map φ:=by
  rw[Polynomial.map_add,Polynomial.map_mul]
 rw[a9]
 have ak:g.map φ≠0:=(Polynomial.map_ne_zero_iff hφ).mpr hg0
 have aj:(g.map φ).natDegree=dg:=by rw[Polynomial.natDegree_map_eq_of_injective hφ,hg]
 have ab:(g.map φ).Splits:=by
  have av:g.map φ=gK.map (algebraMap K L):=by simp[φ,gK,Polynomial.map_map]
  rw[av];exact Polynomial.SplittingField.splits gK
 have aq:g.map φ=C (g.map φ).leadingCoeff*((g.map φ).roots.map fun r => X-C r).prod:=
  ab.eq_prod_roots
 have a7:(g.map φ).roots.card=dg:=by
  rw[← aj];exact ab.natDegree_eq_card_roots.symm
 have a8:∀ (p:L[X]),p.natDegree<=df →
   Polynomial.resultant p (g.map φ) df dg =
    (g.map φ).leadingCoeff ^ df*(((-1:L) ^ df) ^ dg*((g.map φ).roots.map fun r => p.eval r).prod):=by
  intro p hp
  have ai:∀ (S:Multiset L),
    Polynomial.resultant p (S.map fun r => X-C r).prod df S.card =
     ((-1:L) ^ df) ^ S.card*(S.map fun r => p.eval r).prod:=by
   intro S
   induction S using Multiset.induction_on with
   | empty => simp[Polynomial.resultant_one_right]
   | cons r T ih =>
     rw[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons]
     have am:(T.map fun a => X-C a).prod.natDegree=T.card:=by
      rw[Polynomial.natDegree_multiset_prod]
      ·simp
      ·intro h0;rcases Multiset.mem_map.mp h0 with ⟨a,_,ha⟩;exact Polynomial.X_sub_C_ne_zero a ha
     have al:(X-C r:L[X]).natDegree=1:=Polynomial.natDegree_X_sub_C r
     rw[show T.card+1=(X-C r:L[X]).natDegree+(T.map fun a => X-C a).prod.natDegree by omega,
      Polynomial.resultant_mul_right p (X-C r) _ df hp,al,am,
      Polynomial.resultant_X_sub_C_right p df r hp,ih,pow_add,pow_one]
     ring
  conv_lhs => rw[aq]
  have hprod_deg:((g.map φ).roots.map fun r => X-C r).prod.natDegree=dg:=by
   rw[Polynomial.natDegree_multiset_prod,← a7]
   ·simp
   ·intro h0;rcases Multiset.mem_map.mp h0 with ⟨a,_,ha⟩;exact Polynomial.X_sub_C_ne_zero a ha
  rw[Polynomial.resultant_C_mul_right,
   ← a7,ai (g.map φ).roots]
 rw[a8 (f.map φ+q.map φ*g.map φ) (by rw[← a9];exact Polynomial.natDegree_map_le.trans aB),
  a8 (f.map φ) (Polynomial.natDegree_map_le.trans hf)]
 congr 1;congr 1;congr 1
 apply Multiset.map_congr rfl;intro r hr
 have ao:(g.map φ).eval r=0:=(Polynomial.mem_roots ak).mp hr
 simp[Polynomial.eval_add,Polynomial.eval_mul,ao]
theorem u8Z {F:Type*} [Field F]
  (f g:Jas F) (hfnz:f≠0) (hgnz:g≠0)
  (hcop:IsRelPrime (f.map (algebraMap (Polynomial F) (RatFunc F)))
   (g.map (algebraMap (Polynomial F) (RatFunc F)))) :
  Polynomial.resultant f g f.natDegree g.natDegree≠0:=by
 classical
 let ψ:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hψ:Function.Injective ψ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 intro h0
 have a8:Polynomial.resultant (f.map ψ) (g.map ψ) (f.map ψ).natDegree (g.map ψ).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective hψ,Polynomial.natDegree_map_eq_of_injective hψ,
   Polynomial.resultant_map_map,h0,map_zero]
 have hcop':IsCoprime (f.map ψ) (g.map ψ):=by
  obtain ⟨u,hu⟩:=hcop (EuclideanDomain.gcd_dvd_left (f.map ψ) (g.map ψ))
   (EuclideanDomain.gcd_dvd_right (f.map ψ) (g.map ψ))
  refine ⟨EuclideanDomain.gcdA (f.map ψ) (g.map ψ) * ↑u⁻¹,
      EuclideanDomain.gcdB (f.map ψ) (g.map ψ) * ↑u⁻¹,?_⟩
  have a7:=EuclideanDomain.gcd_eq_gcd_ab (f.map ψ) (g.map ψ)
  rw[← hu] at a7
  calc
   EuclideanDomain.gcdA (f.map ψ) (g.map ψ) * ↑u⁻¹*f.map ψ +
     EuclideanDomain.gcdB (f.map ψ) (g.map ψ) * ↑u⁻¹*g.map ψ
    = (f.map ψ*EuclideanDomain.gcdA (f.map ψ) (g.map ψ) +
      g.map ψ*EuclideanDomain.gcdB (f.map ψ) (g.map ψ)) * ↑u⁻¹:=by ring
   _=↑u * ↑u⁻¹:=by rw[← a7]
   _=1:=Units.mul_inv u
 exact Polynomial.resultant_ne_zero (f.map ψ) (g.map ψ) hcop' a8
lemma jQ {R:Type*} [CommRing R] (f:R[X])
  (a8:∀ j,j % 2=1->f.coeff j=0) :
  ∃ g:R[X],f=Polynomial.expand R 2 g/\2*g.natDegree<=f.natDegree/\
   (∀ j,g.coeff j=f.coeff (2*j)):=by
 let g:R[X]:= ∑ j∈Finset.range (f.natDegree/2+1),Polynomial.monomial j (f.coeff (2*j))
 have a7:∀ j,g.coeff j=f.coeff (2*j):=by
  intro j
  dsimp[g];rw[udi]
  by_cases hj:j<f.natDegree/2+1
  ·rw[Finset.sum_eq_single j]
   ·simp
   ·intro k _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd (Finset.mem_range.mpr hj) h
  ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro k hk;have:=Finset.mem_range.mp hk;simp[Polynomial.coeff_monomial,show k≠j by omega]
 have a9:f=Polynomial.expand R 2 g:=by
  ext n
  rw[Polynomial.coeff_expand (by norm_num:0<2)]
  by_cases h2:2∣n
  ·rw[if_pos h2,a7,show 2*(n/2)=n by omega]
  ·rw[if_neg h2];exact a8 n (by omega)
 have hdeg:2*g.natDegree<=f.natDegree:=by
  have:g.natDegree<=f.natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   rw[a7];exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  omega
 exact ⟨g,a9,hdeg,a7⟩
lemma jR {F:Type*} [Field F] [CharP F 2] (x0 y0:F) (g0:Jas F) :
  YKV x0 y0 (Polynomial.expand (Polynomial F) 2 g0) =
   Polynomial.expand (Polynomial F) 2
    ((g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)):=by
 unfold YKV
 have h2:(C (C y0)+X:Jas F) ^ 2=C (C (y0 ^ 2))+X ^ 2:=by
  have a7:(2:Jas F)=0:=CharTwo.two_eq_zero
  calc
   (C (C y0)+X:Jas F) ^ 2=C (C y0) ^ 2+2*C (C y0)*X+X ^ 2:=by ring
   _=C (C (y0 ^ 2))+X ^ 2:=by rw[a7,map_pow,map_pow];ring
 induction g0 using Polynomial.induction_on' with
 | add a b ha hb => rw[map_add,Polynomial.map_add,Polynomial.add_comp,ha,hb,Polynomial.map_add,Polynomial.add_comp,map_add]
 | monomial n c =>
   rw[Polynomial.expand_monomial,Polynomial.map_monomial,Polynomial.map_monomial,
    Polynomial.monomial_comp,Polynomial.monomial_comp,
    map_mul,map_pow,Polynomial.expand_C,map_add,Polynomial.expand_C,Polynomial.expand_X,
    mul_comm n 2,pow_mul,h2]
lemma jS {F:Type*} [Field F] (y0:F) (p:Jas F) (n:ℕ)
  (hpn:p.natDegree<=n):(p.comp (C (C y0)+X)).coeff n=p.coeff n:=by
 conv_lhs => rw[p.as_sum_range' (n+1) (by omega)]
 rw[Polynomial.sum_comp,udi,Finset.sum_eq_single n]
 ·rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul,add_comm,add_pow,
   udi,Finset.sum_eq_single n]
  ·simp[Polynomial.coeff_X_pow]
  ·intro l _ hne
   have:X ^ l*(C (C y0):Jas F) ^ (n-l)*(Nat.choose n l:Jas F) =
     C (C (y0 ^ (n-l)*(Nat.choose n l:F)))*X ^ l:=by
    simp only[map_mul,map_pow,map_natCast];ring
   rw[this,Polynomial.coeff_C_mul_X_pow,if_neg hne.symm]
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro m hm hne
  have hlt:m<n:=by have:=Finset.mem_range.mp hm;omega
  rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul]
  have hdeg:((C (C y0)+X:Jas F) ^ m).natDegree<=m:=
   Polynomial.natDegree_pow_le.trans (by
    have:(C (C y0)+X:Jas F).natDegree<=1:=
     (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith only[this])
  rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=(C (C y0)+X:Jas F) ^ m) (by omega),mul_zero]
 ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
theorem kQf {F:Type*} [Field F] [CharP F 2] {wY W_F k:ℕ} (aJ:0<wY)
  (x0 y0:F) (f_coord:Jsx wY W_F 1->F)
  (hvan:JsG (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF x0 y0 e.1) k) :
  let Fpoly:Jf9 F:= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  let d0:=(Fpoly.coeff 0).natDegree
  let d1:=(Fpoly.coeff 1).natDegree
  let dp:=max d0 (d1+1)
  2<=d1 →
  (X-C x0) ^ utu d0 d1 k ∣
   (Fpoly.coeff 1).leadingCoeff ^ (dp-d0) *
    Polynomial.resultant (Fpoly.coeff 0) (Fpoly.coeff 1) d0 d1:=by
 intro Fpoly d0 d1 dp hd1
 by_cases hk0:k=0
 ·subst hk0;simp[utu]
 have aP:(k == 0)=false:=beq_false_of_ne hk0
 have aM:(d1/2 == 0)=false:=beq_false_of_ne (by omega)
 unfold utu
 simp only[aP,aM,Bool.false_eq_true,↓reduceIte,kLw]
 have aq:∀ (a b:ℕ) (R:Polynomial F),
   (X-C x0) ^ a∣R->(X-C x0) ^ b∣R->(X-C x0) ^ max a b∣R:=by
  intro a b R ha hb;rcases le_total a b with h|h
  ·rwa [Nat.max_eq_right h]
  ·rwa [Nat.max_eq_left h]
 apply aq
 ·
  obtain ⟨_,ap⟩:=YMZ aJ x0 y0 f_coord hvan
  obtain ⟨Pe,Po,aC,hPe_d,hPo_d,_,_,aH⟩:=K4b aJ x0 y0 f_coord hvan
  have am:∀ j,j % 2=1->(YKV x0 y0 (Fpoly.coeff 1)).coeff j=0:=by
   have aR:∀ j,j % 2=1->(Fpoly.coeff 1).coeff j=0:=by
    intro j hj
    dsimp[Fpoly];rw[udi,udi]
    apply Finset.sum_eq_zero;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
    have hm:=(uew wY W_F 1 aJ k1 r1 b1 a1).mp he
    unfold ucS cC cR cY cX;dsimp only
    rcases (show (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1) by omega) with
     ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    ·rw[pow_zero,pow_zero,one_mul,one_mul,
      show C (C (C (f_coord ⟨(0,0,b1,a1),he⟩)))*((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
       C (C (C (f_coord ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
       simp only[map_mul,map_pow];ring,
      Polynomial.coeff_C,if_neg (by omega),Polynomial.coeff_zero]
    ·rw[pow_one,pow_zero,mul_one,
      show C (C (C (f_coord ⟨(1,0,b1,a1),he⟩)))*(X*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
       C (C (C (f_coord ⟨(1,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)*X by
       simp only[map_mul,map_pow];ring,
      Polynomial.coeff_C_mul_X,if_pos rfl,
      show C (C (f_coord ⟨(1,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1 =
       C (C (f_coord ⟨(1,0,b1,a1),he⟩)*(X ^ 2) ^ a1)*X ^ (2*b1) by
       simp only[map_mul,map_pow,pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
    ·rw[pow_zero,pow_one,one_mul,
      show C (C (C (f_coord ⟨(0,1,b1,a1),he⟩)))*((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
       C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) +
       C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)*X by
       simp only[map_mul,map_pow,map_add];ring,
      Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
      Polynomial.coeff_C_mul_X,if_pos rfl,
      show C (C (f_coord ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1 =
       C (C (f_coord ⟨(0,1,b1,a1),he⟩)*X*(X ^ 2) ^ a1)*X ^ (2*b1) by
       simp only[map_mul,map_pow,pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   obtain ⟨g0,aN,_,_⟩:=jQ (Fpoly.coeff 1) aR
   have aF:YKV x0 y0 (Fpoly.coeff 1) =
     Polynomial.expand (Polynomial F) 2
      ((g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)):=by
    rw[aN,jR]
   intro j hj
   rw[aF,Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
  have hd1_even:d1 % 2=0:=by
   have al:Fpoly.coeff 1≠0:=by intro h0;simp[d1,h0] at hd1
   have aD:(YKV x0 y0 (Fpoly.coeff 1)).natDegree=d1:=by
    unfold YKV
    have b7:((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree=d1:=by
     apply Polynomial.natDegree_map_eq_of_injective
     intro p q hpq
     have:=congrArg (fun r => r.comp (X-C x0)) hpq
     simpa [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
    have ak:∀ (p:Jas F) (c:Polynomial F),(p.comp (C c+X)).natDegree=p.natDegree:=by
     intro p c
     apply le_antisymm
     ·refine Polynomial.natDegree_comp_le.trans ?_
      have h1:(C c+X:Jas F).natDegree<=1:=
       (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith only[h1]
     ·have aS:((p.comp (C c+X)).comp (C (-c)+X)).natDegree=p.natDegree:=by
       rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
        show C c+(C (-c)+X)=X by rw[← add_assoc,← map_add,add_neg_cancel,map_zero,zero_add],
        Polynomial.comp_X]
      rw[← aS]
      refine Polynomial.natDegree_comp_le.trans ?_
      have h1:(C (-c)+X:Jas F).natDegree<=1:=
       (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith only[h1]
    rw[ak,b7]
   by_contra hodd
   have b9:(YKV x0 y0 (Fpoly.coeff 1)).coeff d1≠0:=by
    rw[← aD];exact Polynomial.leadingCoeff_ne_zero.mpr
     (fun h => al ((uzO x0 y0 _).mp h))
   exact b9 (am d1 (by omega))
  obtain ⟨g1,ao,_,aQ⟩:=jQ (YKV x0 y0 (Fpoly.coeff 1)) am
  have a7:(YKV x0 y0 (Fpoly.coeff 1)).natDegree=d1:=by
   have al:Fpoly.coeff 1≠0:=by intro h0;simp[d1,h0] at hd1
   unfold YKV
   have aY:Function.Injective (Polynomial.compRingHom (C x0+X):Polynomial F →+* Polynomial F):=by
    intro p q hpq;have:=congrArg (fun r => r.comp (X-C x0)) hpq
    simpa [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
   have h1:((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree=d1:=
    Polynomial.natDegree_map_eq_of_injective aY _
   have ak:∀ (p:Jas F) (c:Polynomial F),(p.comp (C c+X)).natDegree=p.natDegree:=by
    intro p c;apply le_antisymm
    ·refine Polynomial.natDegree_comp_le.trans ?_
     have h2:(C c+X:Jas F).natDegree<=1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[h2]
    ·have hb:((p.comp (C c+X)).comp (C (-c)+X)).natDegree=p.natDegree:=by
      rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
       show C c+(C (-c)+X)=X by rw[← add_assoc,← map_add,add_neg_cancel,map_zero,zero_add],
       Polynomial.comp_X]
     rw[← hb];refine Polynomial.natDegree_comp_le.trans ?_
     have h2:(C (-c)+X:Jas F).natDegree<=1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[h2]
   rw[ak,h1]
  have ai:g1.natDegree=d1/2:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← ao,a7] at h2;omega
  have aG:upY 2 (2*k-1) g1:=by
   intro j;rw[aQ j]
   simpa only [one_mul] using (u6K x0 y0 (Fpoly.coeff 1) (2*k-1)).mp ap (2*j)
  have aO:2*Pe.natDegree<=dp:=by dsimp[dp,d0,d1,Fpoly] at *;omega
  have aV:2*Po.natDegree+1<=dp:=by dsimp[dp,d0,d1,Fpoly] at *;omega
  have av:Polynomial.resultant (YKV x0 y0 (Fpoly.coeff 0)*C X+YKV x0 y0 (Fpoly.coeff 1)*X)
    (YKV x0 y0 (Fpoly.coeff 1)) dp d1 =
    Polynomial.resultant (Pe ^ 2+X*Po ^ 2) g1 dp (d1/2):=by
   conv_lhs => rw[aC,ao,show d1=2*(d1/2) by omega]
   exact K49 Pe Po g1 dp (d1/2) aO aV ai
  have a9:(YKV x0 y0 (Fpoly.coeff 0)).natDegree<=d0:=by
   unfold YKV;refine Polynomial.natDegree_comp_le.trans ?_
   have hm:((Fpoly.coeff 0).map (Polynomial.compRingHom (C x0+X))).natDegree<=d0:=Polynomial.natDegree_map_le
   have hX:(C (C y0)+X:Jas F).natDegree<=1:=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   nlinarith only[hm,hX]
  have aw:Polynomial.resultant (YKV x0 y0 (Fpoly.coeff 0)*C X+YKV x0 y0 (Fpoly.coeff 1)*X)
    (YKV x0 y0 (Fpoly.coeff 1)) dp d1 =
    X ^ d1*(YKV x0 y0 (Fpoly.coeff 1)).leadingCoeff ^ (dp-d0) *
     Polynomial.resultant (YKV x0 y0 (Fpoly.coeff 0)) (YKV x0 y0 (Fpoly.coeff 1)) d0 d1:=by
   have a8:(YKV x0 y0 (Fpoly.coeff 0)*C X).natDegree<=dp:=by
    refine Polynomial.natDegree_mul_le.trans ?_;simp only[Polynomial.natDegree_C,add_zero]
    exact a9.trans (le_max_left _ _)
   have aA:(YKV x0 y0 (Fpoly.coeff 0)*C X+X*YKV x0 y0 (Fpoly.coeff 1)).natDegree<=dp:=by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le a8 ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have:(X:Jas F).natDegree=1:=Polynomial.natDegree_X
    rw[this,a7];dsimp[dp];omega
   have aT:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs =>
    rw[mul_comm (YKV x0 y0 (Fpoly.coeff 1)) X,
     kPQ _ _ X dp d1 a8 aA a7,
     mul_comm (YKV x0 y0 (Fpoly.coeff 0)) (C X),
     Polynomial.resultant_C_mul_left,
     show dp=d0+(dp-d0) by dsimp[dp];omega,
     Polynomial.resultant_add_left_deg _ _ d0 d1 (dp-d0) a9,
     show (YKV x0 y0 (Fpoly.coeff 1)).coeff d1=(YKV x0 y0 (Fpoly.coeff 1)).leadingCoeff by
      rw[Polynomial.leadingCoeff,a7],
     aT,one_pow,one_mul]
   ring
  have ab:X ^ uk7 dp (4*k+2) (d1/2) (2*k-1) 2 ∣
    Polynomial.resultant (Pe ^ 2+X*Po ^ 2) g1 dp (d1/2):=by
   apply YN1 X (Pe ^ 2+X*Po ^ 2) g1 dp (4*k+2) (d1/2) (2*k-1) 2
   ·refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·exact Polynomial.natDegree_pow_le.trans aO
    ·refine Polynomial.natDegree_mul_le.trans ?_
     rw[Polynomial.natDegree_X]
     have:=Polynomial.natDegree_pow_le (p:=Po) (n:=2)
     omega
   ·exact le_of_eq ai
   ·exact aH
   ·exact aG
  rw[← av,aw] at ab
  have aj:X ^ (uk7 dp (4*k+2) (d1/2) (2*k-1) 2-2*(d1/2)) ∣
    (YKV x0 y0 (Fpoly.coeff 1)).leadingCoeff ^ (dp-d0) *
     Polynomial.resultant (YKV x0 y0 (Fpoly.coeff 0)) (YKV x0 y0 (Fpoly.coeff 1)) d0 d1:=by
   have aL:2*(d1/2)=d1:=by omega
   rw[aL]
   by_cases hle:d1<=uk7 dp (4*k+2) (d1/2) (2*k-1) 2
   ·have aI:(X:Polynomial F) ^ uk7 dp (4*k+2) (d1/2) (2*k-1) 2 =
      (X:Polynomial F) ^ d1*(X:Polynomial F) ^ (uk7 dp (4*k+2) (d1/2) (2*k-1) 2-d1):=by
     rw[← pow_add,Nat.add_sub_of_le hle]
    rw[aI,mul_assoc] at ab
    exact (mul_dvd_mul_iff_left (pow_ne_zero d1 Polynomial.X_ne_zero)).mp ab
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge hle),pow_zero];exact one_dvd _
  have aK:(YKV x0 y0 (Fpoly.coeff 1)).leadingCoeff =
    (Fpoly.coeff 1).leadingCoeff.comp (C x0+X):=by
   rw[Polynomial.leadingCoeff,a7]
   unfold YKV
   have aB:((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree<=d1:=
    Polynomial.natDegree_map_le
   rw[jS y0 _ d1 aB,Polynomial.coeff_map,Polynomial.leadingCoeff];rfl
  rw[aK,u8a x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) d0 d1 le_rfl le_rfl,
   ← Polynomial.pow_comp,← Polynomial.mul_comp] at aj
  exact kGI x0 _ _ aj
 ·
  obtain ⟨aW,ap⟩:=YMZ aJ x0 y0 f_coord hvan
  have h1:=u8C x0 y0 (Fpoly.coeff 1) d1 (2*k-1) rfl ap
  have ba:(X-C x0) ^ ((dp-d0)*(2*k-1-d1))∣(Fpoly.coeff 1).leadingCoeff ^ (dp-d0):=by
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h1 (dp-d0)
  have aX:=YMY x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) d0 (2*k-1) d1 (2*k-1)
   aW ap le_rfl le_rfl
  rw[u8a x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) d0 d1 le_rfl le_rfl] at aX
  have h2:=kGI x0 _ _ aX
  rw[add_comm,pow_add]
  exact mul_dvd_mul ba h2
end KerDResultants
end
section
section KerDResultants
theorem kQg {F:Type*} [Field F] [CharP F 2] {wY W_F k:ℕ} (aZ:0<wY)
  (x0 y0:F) (f_coord:Jsx wY W_F 2->F)
  (hvan:JsG (∑ e:Jsx wY W_F 2,JQF (f_coord e)*udF x0 y0 e.1) k)
  (g:Jas F) (hg_ne:g≠0) (aH:∀ j,j % 2=1->g.coeff j=0)
  (aM:g∣(∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1)
  (aI:g∣(∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2)
  (dStar:ℕ)
  (ab:max ((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).natDegree
    (max (((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).natDegree+2)
     (((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).natDegree+1))<=dStar) :
  let Fpoly:Jf9 F:= ∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1
  let d0:=(Fpoly.coeff 0).natDegree
  let dg:=g.natDegree
  let r:=biMult x0 y0 g
  (X-C x0) ^ (uk7 dStar (4*k+4) (dg/2) r 2-2*dg) ∣
   g.leadingCoeff ^ (dStar-d0)*Polynomial.resultant (Fpoly.coeff 0) g d0 dg/\
  (X-C x0) ^ (ug0 d0 (2*k-2) dg r+(dStar-d0)*(r-dg)) ∣
   g.leadingCoeff ^ (dStar-d0)*Polynomial.resultant (Fpoly.coeff 0) g d0 dg:=by
 intro Fpoly d0 dg r
 have hd0_le:d0<=dStar:=le_trans (le_max_left _ _) ab
 have hd1_le:(Fpoly.coeff 1).natDegree+1<=dStar:=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ab
 have hd2_le:(Fpoly.coeff 2).natDegree+2<=dStar:=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ab
 obtain ⟨aQ,_,_,Pe,Po,aq,hPe_d,hPo_d,_,_,aA⟩:=K48 aZ x0 y0 f_coord hvan
 have ap:YL2 x0 y0 g r:=um7 x0 y0 g
 constructor
 ·
  obtain ⟨g0,aD,_,_⟩:=jQ g aH
  have a8:YKV x0 y0 g =
    Polynomial.expand (Polynomial F) 2
     ((g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)):=by
   rw[aD,jR]
  set g1:Jas F:=(g0.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)
  have a7:(YKV x0 y0 g).natDegree=dg:=by
   unfold YKV
   have aS:Function.Injective (Polynomial.compRingHom (C x0+X):Polynomial F →+* Polynomial F):=by
    intro p q hpq;have:=congrArg (fun r => r.comp (X-C x0)) hpq
    simpa [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
   have h1:(g.map (Polynomial.compRingHom (C x0+X))).natDegree=dg:=
    Polynomial.natDegree_map_eq_of_injective aS _
   have aJ:∀ (p:Jas F) (c:Polynomial F),(p.comp (C c+X)).natDegree=p.natDegree:=by
    intro p c;apply le_antisymm
    ·refine Polynomial.natDegree_comp_le.trans ?_
     have h2:(C c+X:Jas F).natDegree<=1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[h2]
    ·have hb:((p.comp (C c+X)).comp (C (-c)+X)).natDegree=p.natDegree:=by
      rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
       show C c+(C (-c)+X)=X by rw[← add_assoc,← map_add,add_neg_cancel,map_zero,zero_add],
       Polynomial.comp_X]
     rw[← hb];refine Polynomial.natDegree_comp_le.trans ?_
     have h2:(C (-c)+X:Jas F).natDegree<=1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[h2]
   rw[aJ,h1]
  have hdg_ev:dg % 2=0:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← a8,a7] at h2;omega
  have ai:g1.natDegree=dg/2:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← a8,a7] at h2;omega
  have aw:upY 2 r g1:=by
   intro j
   have hc:(YKV x0 y0 g).coeff (2*j)=g1.coeff j:=by
    rw[a8,Polynomial.coeff_expand (by norm_num:0<2),if_pos ⟨j,rfl⟩,
     Nat.mul_div_cancel_left j (by norm_num)]
   rw[← hc]
   simpa only [one_mul] using (u6K x0 y0 g r).mp ap (2*j)
  have aG:2*Pe.natDegree<=dStar:=by omega
  have aP:2*Po.natDegree+1<=dStar:=by omega
  have ak:Polynomial.resultant
    (YKV x0 y0 (Fpoly.coeff 0)*C (X ^ 2) +
     YKV x0 y0 (Fpoly.coeff 1)*(C X*X) +
     YKV x0 y0 (Fpoly.coeff 2)*X ^ 2)
    (YKV x0 y0 g) dStar dg =
    Polynomial.resultant (Pe ^ 2+X*Po ^ 2) g1 dStar (dg/2):=by
   conv_lhs => rw[aq,a8,show dg=2*(dg/2) by omega]
   exact K49 Pe Po g1 dStar (dg/2) aG aP ai
  rcases aM with ⟨h1,hh1⟩
  rcases aI with ⟨h2,hh2⟩
  have am:(YKV x0 y0 (Fpoly.coeff 0)).natDegree<=d0:=by
   unfold YKV;refine Polynomial.natDegree_comp_le.trans ?_
   have hm:((Fpoly.coeff 0).map (Polynomial.compRingHom (C x0+X))).natDegree<=d0:=Polynomial.natDegree_map_le
   have hX:(C (C y0)+X:Jas F).natDegree<=1:=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   nlinarith only[hm,hX]
  have hsh1_deg:(YKV x0 y0 (Fpoly.coeff 1)).natDegree<=(Fpoly.coeff 1).natDegree:=by
   unfold YKV;refine Polynomial.natDegree_comp_le.trans ?_
   have hm:((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0+X))).natDegree<=(Fpoly.coeff 1).natDegree:=Polynomial.natDegree_map_le
   have hX:(C (C y0)+X:Jas F).natDegree<=1:=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   nlinarith only[hm,hX]
  have hsh2_deg:(YKV x0 y0 (Fpoly.coeff 2)).natDegree<=(Fpoly.coeff 2).natDegree:=by
   unfold YKV;refine Polynomial.natDegree_comp_le.trans ?_
   have hm:((Fpoly.coeff 2).map (Polynomial.compRingHom (C x0+X))).natDegree<=(Fpoly.coeff 2).natDegree:=Polynomial.natDegree_map_le
   have hX:(C (C y0)+X:Jas F).natDegree<=1:=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
   nlinarith only[hm,hX]
  have al:Polynomial.resultant
    (YKV x0 y0 (Fpoly.coeff 0)*C (X ^ 2) +
     YKV x0 y0 (Fpoly.coeff 1)*(C X*X) +
     YKV x0 y0 (Fpoly.coeff 2)*X ^ 2)
    (YKV x0 y0 g) dStar dg =
    X ^ (2*dg)*(YKV x0 y0 g).leadingCoeff ^ (dStar-d0) *
     Polynomial.resultant (YKV x0 y0 (Fpoly.coeff 0)) (YKV x0 y0 g) d0 dg:=by
   set qmul:Jas F:=YKV x0 y0 h1*(C X*X)+YKV x0 y0 h2*X ^ 2
   have aF:YKV x0 y0 (Fpoly.coeff 0)*C (X ^ 2) +
     YKV x0 y0 (Fpoly.coeff 1)*(C X*X) +
     YKV x0 y0 (Fpoly.coeff 2)*X ^ 2 =
     YKV x0 y0 (Fpoly.coeff 0)*C (X ^ 2)+qmul*YKV x0 y0 g:=by
    dsimp[qmul];rw[hh1,hh2,ukZ,ukZ];ring
   have av:(YKV x0 y0 (Fpoly.coeff 0)*C (X ^ 2)).natDegree<=dStar:=by
    refine Polynomial.natDegree_mul_le.trans ?_;simp only[Polynomial.natDegree_C,add_zero];omega
   have aK:(YKV x0 y0 (Fpoly.coeff 0)*C (X ^ 2)+qmul*YKV x0 y0 g).natDegree<=dStar:=by
    rw[← aF]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le av ?_)) ?_)
    ·refine Polynomial.natDegree_mul_le.trans ?_
     have hCX:(C X*X:Jas F).natDegree<=1:=
      Polynomial.natDegree_mul_le.trans (by simp[Polynomial.natDegree_X])
     omega
    ·refine Polynomial.natDegree_mul_le.trans ?_
     have hX2:(X ^ 2:Jas F).natDegree<=2:=
      Polynomial.natDegree_pow_le.trans (by simp[Polynomial.natDegree_X])
     omega
   have aL:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs =>
    rw[aF,kPQ _ _ qmul dStar dg av aK a7,
     mul_comm (YKV x0 y0 (Fpoly.coeff 0)) (C (X ^ 2)),
     Polynomial.resultant_C_mul_left,
     ← pow_mul,show dStar=d0+(dStar-d0) by omega,
     Polynomial.resultant_add_left_deg _ _ d0 dg (dStar-d0) am,
     show (YKV x0 y0 g).coeff dg=(YKV x0 y0 g).leadingCoeff by rw[Polynomial.leadingCoeff,a7],
     aL,one_pow,one_mul]
   ring
  have a9:X ^ uk7 dStar (4*k+4) (dg/2) r 2 ∣
    Polynomial.resultant (Pe ^ 2+X*Po ^ 2) g1 dStar (dg/2):=by
   apply YN1 X (Pe ^ 2+X*Po ^ 2) g1 dStar (4*k+4) (dg/2) r 2
   ·refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·exact Polynomial.natDegree_pow_le.trans aG
    ·refine Polynomial.natDegree_mul_le.trans ?_
     rw[Polynomial.natDegree_X]
     have:=Polynomial.natDegree_pow_le (p:=Po) (n:=2)
     omega
   ·exact le_of_eq ai
   ·exact aA
   ·exact aw
  rw[← ak,al] at a9
  have aj:X ^ (uk7 dStar (4*k+4) (dg/2) r 2-2*dg) ∣
    (YKV x0 y0 g).leadingCoeff ^ (dStar-d0) *
     Polynomial.resultant (YKV x0 y0 (Fpoly.coeff 0)) (YKV x0 y0 g) d0 dg:=by
   by_cases hle:2*dg<=uk7 dStar (4*k+4) (dg/2) r 2
   ·have aB:(X:Polynomial F) ^ uk7 dStar (4*k+4) (dg/2) r 2 =
      (X:Polynomial F) ^ (2*dg)*(X:Polynomial F) ^ (uk7 dStar (4*k+4) (dg/2) r 2-2*dg):=by
     rw[← pow_add,Nat.add_sub_of_le hle]
    rw[aB,mul_assoc] at a9
    exact (mul_dvd_mul_iff_left (pow_ne_zero (2*dg) Polynomial.X_ne_zero)).mp a9
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge hle),pow_zero];exact one_dvd _
  have aC:(YKV x0 y0 g).leadingCoeff=g.leadingCoeff.comp (C x0+X):=by
   rw[Polynomial.leadingCoeff,a7];unfold YKV
   have ao:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=dg:=Polynomial.natDegree_map_le
   rw[jS y0 _ dg ao,Polynomial.coeff_map,Polynomial.leadingCoeff];rfl
  rw[aC,u8a x0 y0 (Fpoly.coeff 0) g d0 dg le_rfl le_rfl,
   ← Polynomial.pow_comp,← Polynomial.mul_comp] at aj
  exact kGI x0 _ _ aj
 ·
  have h1:=u8C x0 y0 g dg r rfl ap
  have b7:(X-C x0) ^ ((dStar-d0)*(r-dg))∣g.leadingCoeff ^ (dStar-d0):=by
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h1 (dStar-d0)
  have aR:=YMY x0 y0 (Fpoly.coeff 0) g d0 (2*k-2) dg r aQ ap le_rfl le_rfl
  rw[u8a x0 y0 (Fpoly.coeff 0) g d0 dg le_rfl le_rfl] at aR
  have h2:=kGI x0 _ _ aR
  rw[add_comm,pow_add]
  exact mul_dvd_mul b7 h2
noncomputable def dXBi {F:Type*} [CommRing F] (p:Jas F):Jas F:=
 ∑ j∈p.support,Polynomial.monomial j (p.coeff j).derivative
lemma coeff_dXBi {F:Type*} [CommRing F] (p:Jas F) (j:ℕ) :
  (dXBi p).coeff j=(p.coeff j).derivative:=by
 unfold dXBi;rw[udi]
 by_cases hj:j∈p.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro k _ hne;simp[Polynomial.coeff_monomial,hne]
  ·intro h;exact absurd hj h
 ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp hj,map_zero]
  intro k hk;simp[Polynomial.coeff_monomial,show k≠j by intro heq;subst heq;exact hj hk]
lemma dXBi_mul {F:Type*} [CommRing F] (p q:Jas F) :
  dXBi (p*q)=dXBi p*q+p*dXBi q:=by
 rw[Polynomial.ext_iff];intro j
 rw[coeff_dXBi,Polynomial.coeff_add,Polynomial.coeff_mul,Polynomial.coeff_mul,Polynomial.coeff_mul,
  map_sum,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
 rw[Polynomial.derivative_mul,coeff_dXBi,coeff_dXBi]
lemma jC {F:Type*} [CommRing F] [CharP F 2] (p:Jas F)
  (a7:∀ j i,i % 2=1->(p.coeff j).coeff i=0):dXBi p=0:=by
 ext j i
 rw[coeff_dXBi,Polynomial.coeff_derivative,Polynomial.coeff_zero,Polynomial.coeff_zero]
 by_cases hi:(i+1) % 2=1
 ·rw[a7 j (i+1) hi,zero_mul]
 ·have h2:((i:F)+1)=0:=by
   have hdiv:i+1=2*((i+1)/2):=by omega
   have a8:(2:F)=0:=CharTwo.two_eq_zero
   calc
    (i:F)+1=((i+1:ℕ):F):=by push_cast;rfl
    _=((2*((i+1)/2):ℕ):F):=congrArg Nat.cast hdiv
    _=(2:F)*(((i+1)/2:ℕ):F):=by push_cast;rfl
    _=0:=by rw[a8,zero_mul]
  rw[h2,mul_zero]
lemma kv {F:Type*} [CommRing F] (p:Jas F) :
  (dXBi p).natDegree<=p.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
 rw[coeff_dXBi,Polynomial.coeff_eq_zero_of_natDegree_lt hj,map_zero]
noncomputable def jA {F:Type*} [Semiring F] (p:Polynomial F):Polynomial F:=
 ∑ i∈Finset.range (p.natDegree/2+1),Polynomial.monomial (2*i) (p.coeff (2*i))
lemma jB {F:Type*} [Semiring F] (p:Polynomial F) (n:ℕ) :
  (jA p).coeff n=if n % 2=0 then p.coeff n else 0:=by
 unfold jA;rw[udi]
 split_ifs with hn
 ·by_cases hlt:n/2<p.natDegree/2+1
  ·rw[Finset.sum_eq_single (n/2)]
   ·simp[Polynomial.coeff_monomial,show 2*(n/2)=n by omega]
   ·intro k _ hne;simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
   ·intro h;exact absurd (Finset.mem_range.mpr hlt) h
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   apply Finset.sum_eq_zero;intro k hk
   have:=Finset.mem_range.mp hk;simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
 ·apply Finset.sum_eq_zero;intro k _
  simp[Polynomial.coeff_monomial,show 2*k≠n by omega]
lemma ky {F:Type*} [CommRing F] (p q:Polynomial F)
  (hp:∀ i,i % 2=1->p.coeff i=0) :
  jA (p*q)=p*jA q:=by
 ext n
 rw[jB,Polynomial.coeff_mul]
 split_ifs with hn
 ·rw[Polynomial.coeff_mul]
  apply Finset.sum_congr rfl;intro ⟨a,b⟩ hab
  have a7:a+b=n:=Finset.mem_antidiagonal.mp hab
  rw[jB]
  by_cases hb:b % 2=0
  ·rw[if_pos hb]
  ·rw[if_neg hb,hp a (by omega),zero_mul,zero_mul]
 ·symm;rw[Polynomial.coeff_mul];apply Finset.sum_eq_zero;intro ⟨a,b⟩ hab
  have a7:a+b=n:=Finset.mem_antidiagonal.mp hab
  rw[jB]
  by_cases hb:b % 2=0
  ·rw[hp a (by omega),zero_mul]
  ·rw[if_neg hb,mul_zero]
lemma jE {F:Type*} [Field F] [CharP F 2] (x0 y0:F) (p:Jas F)
  (hp:∀ j i,(p.coeff j).coeff i≠0->i % 2=0/\j % 2=0) :
  ∀ j i,((YKV x0 y0 p).coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
 intro j i hnz
 have ak:∀ u v:Polynomial F,(u+v) ^ 2=u ^ 2+v ^ 2:=by
  intro u v
  have h2:(2:Polynomial F)=0:=CharTwo.two_eq_zero
  calc
   (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
   _=u ^ 2+v ^ 2:=by rw[h2];ring
 have ai:∀ u v:Jas F,(u+v) ^ 2=u ^ 2+v ^ 2:=by
  intro u v
  have h2:(2:Jas F)=0:=CharTwo.two_eq_zero
  calc
   (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
   _=u ^ 2+v ^ 2:=by rw[h2];ring
 have a8:∀ (c:F) (a b:ℕ) (j' i':ℕ),
   ((YKV x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff j').coeff i'≠0 →
   i' % 2=0/\j' % 2=0:=by
  intro c a b j' i' hnz'
  have aq:Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c) =
    C (C c)*C (X ^ 2) ^ a*(X ^ 2) ^ b:=by
   rw[← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
    pow_mul,pow_mul,map_mul,map_pow]
  rw[aq,ukZ,ukZ,YMv,uoE,YMv,uoE,uoE,YMy] at hnz'
  simp only[Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,← map_pow] at hnz'
  rw[ak (C x0) X,ai (C (C y0)) X,
   add_pow (C x0 ^ 2) (X ^ 2) a,add_pow (C (C y0) ^ 2) (X ^ 2) b] at hnz'
  have ap:C (C c)*C (∑ l∈Finset.range (a+1),(C x0 ^ 2) ^ l*(X ^ 2) ^ (a-l)*((a.choose l:ℕ):Polynomial F)) *
    (∑ m∈Finset.range (b+1),(C (C y0) ^ 2) ^ m*(X ^ 2) ^ (b-m)*((b.choose m:ℕ):Jas F)) =
    ∑ m∈Finset.range (b+1),
     C (∑ l∈Finset.range (a+1),
      C (c*(x0 ^ 2) ^ l*(a.choose l:F)*((y0 ^ 2) ^ m*(b.choose m:F)))*X ^ (2*(a-l))) *
      X ^ (2*(b-m)):=by
   rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
   have ao:(C (C y0) ^ 2:Jas F) ^ m*(X ^ 2) ^ (b-m)*((b.choose m:ℕ):Jas F) =
     C (C ((y0 ^ 2) ^ m*(b.choose m:F)))*X ^ (2*(b-m)):=by
    simp only[map_mul,map_pow,map_natCast,← pow_mul];ring
   rw[ao,← mul_assoc,← map_mul,← map_mul,Finset.mul_sum,Finset.sum_mul]
   congr 1;congr 1
   apply Finset.sum_congr rfl;intro l _
   simp only[map_mul,map_pow,map_natCast,← pow_mul];ring
  rw[ap,udi,udi] at hnz'
  obtain ⟨m,_,a7⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz'
  rw[Polynomial.coeff_C_mul_X_pow] at a7
  split_ifs at a7 with hjm
  ·rw[udi] at a7
   obtain ⟨l,_,a9⟩:=Finset.exists_ne_zero_of_sum_ne_zero a7
   rw[Polynomial.coeff_C_mul_X_pow] at a9
   split_ifs at a9 with hil
   ·omega
   ·exact absurd rfl a9
  ·simp at a7
 have aj:p = ∑ b∈p.support,∑ a∈(p.coeff b).support,
   Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a)):=by
  conv_lhs => rw[p.as_sum_support]
  apply Finset.sum_congr rfl;intro b _
  conv_lhs => rw[(p.coeff b).as_sum_support]
  rw[map_sum]
 rw[aj] at hnz
 have ab:YKV x0 y0 (∑ b∈p.support,∑ a∈(p.coeff b).support,
   Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a))) =
   ∑ b∈p.support,∑ a∈(p.coeff b).support,
    YKV x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a))):=by
  unfold YKV;simp only[Polynomial.map_sum,Polynomial.sum_comp]
 rw[ab,udi,udi] at hnz
 obtain ⟨b,_,am⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
 rw[udi,udi] at am
 obtain ⟨a,ha,al⟩:=Finset.exists_ne_zero_of_sum_ne_zero am
 have hpar:=hp b a (Polynomial.mem_support_iff.mp ha)
 have aw:b=2*(b/2):=by omega
 have av:a=2*(a/2):=by omega
 rw[aw,av] at al
 exact a8 _ (a/2) (b/2) j i al
lemma jF {F:Type*} [Field F] (p:Jas F) :
  YKV (0:F) 0 p=p:=by
 unfold YKV
 have a7:Polynomial.compRingHom (C (0:F)+X)=RingHom.id (Polynomial F):=by
  ext<;>simp[Polynomial.compRingHom]
 rw[a7,Polynomial.map_id,map_zero,map_zero,zero_add,Polynomial.comp_X]
theorem kQh {F:Type*} [Field F] [CharP F 2] {wY W_F k:ℕ} (dQ:0<wY)
  (x0 y0:F) (f_coord:Jsx wY W_F 2->F)
  (hvan:JsG (∑ e:Jsx wY W_F 2,JQF (f_coord e)*udF x0 y0 e.1) k)
  (qX:Polynomial F) (gPrim A0:Jas F)
  (bq:qX≠0) (bo:gPrim≠0)
  (aB:∀ j i,(gPrim.coeff j).coeff i≠0->i % 2=0/\j % 2=0)
  (bW:∀ j,A0.coeff j=((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).coeff (2*j))
  (dK:gPrim∣(∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1)
  (dD:gPrim∣(∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2)
  (dStarEff:ℕ) (hds_ev:dStarEff % 2=0)
  (hA0_d:2*A0.natDegree<=dStarEff)
  (dL:((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).natDegree<=dStarEff)
  (hf2_d:((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).natDegree+2<=dStarEff) :
  let g:Jas F:=C qX*gPrim
  let dg:=g.natDegree
  let dA:=(Polynomial.expand (Polynomial F) 2 A0).natDegree
  (X-C x0) ^ uja 3 dg dStarEff k (biMult x0 y0 g) ∣
   g.leadingCoeff ^ (dStarEff-dA) *
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg:=by
 intro g dg dA
 by_cases hk0:k=0
 ·subst hk0;simp[uja]
 set Fpoly:Jf9 F:= ∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1
 set rr:ℕ:=biMult x0 y0 g
 set rq:ℕ:=biMult x0 y0 (C qX)
 set rre:ℕ:=biMult x0 y0 gPrim
 have hrr_eq:rr=rq+rre:=biMult_mul x0 y0 (Polynomial.C_ne_zero.mpr bq) bo
 have bK:rre % 2=0:=uAZ6 x0 y0 gPrim aB
 have aG:dg=gPrim.natDegree:=by
  dsimp[dg,g];rw[Polynomial.natDegree_C_mul bq]
 have hdA_eq:dA=2*A0.natDegree:=by
  dsimp[dA];rw[Polynomial.natDegree_expand,mul_comm]
 have ap:∀ (l:List ℕ) (f:ℕ -> ℕ) (init x:ℕ),x∈l →
   l.foldl (fun acc y => Nat.min acc (f y)) init<=f x:=by
  intro l f;induction l with
  | nil => intro _ _ hx;cases hx
  | cons a t ih =>
    intro init x hx;simp only[List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl|ht
    ·have bC:∀ (l':List ℕ) (z:ℕ),l'.foldl (fun acc y => Nat.min acc (f y)) z<=z:=by
      intro l';induction l' with
      | nil => intro _;exact le_rfl
      | cons b bs ih' => intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
     exact (bC t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x ht
 have bO:rq∈(List.range (rr+1)).filter (fun q => (rr-q) % 2 == 0):=by
  rw[List.mem_filter];refine ⟨List.mem_range.mpr (by omega),?_⟩
  simp only[beq_iff_eq,show rr-rq=rre by omega];exact bK
 have dN:(k == 0)=false:=beq_false_of_ne hk0
 have a_:uja 3 dg dStarEff k rr<=
   max ((2*uk7 (dStarEff/2) (2*k+2) (dg/2) rre 2-2*dg)+dStarEff*rq)
    (((List.range (dStarEff+1)).map (fun d0 =>
     ug0 d0 (2*k-2) dg rre+(dStarEff-d0)*(rre-dg))).foldl Nat.min
      (ug0 0 (2*k-2) dg rre+dStarEff*(rre-dg))+dStarEff*rq):=by
  unfold uja;simp only[dN,Bool.false_eq_true,↓reduceIte,beq_self_eq_true,kLw]
  let evalRqFn:ℕ -> ℕ:=fun q =>
   max ((2*uk7 (dStarEff/2) (2*k+2) (dg/2) (rr-q) 2-2*dg)+dStarEff*q)
    (((List.range (dStarEff+1)).map (fun d0 =>
     ug0 d0 (2*k-2) dg (rr-q)+(dStarEff-d0)*((rr-q)-dg))).foldl Nat.min
      (ug0 0 (2*k-2) dg (rr-q)+dStarEff*((rr-q)-dg))+dStarEff*q)
  have h:=ap ((List.range (rr+1)).filter (fun q => (rr-q) % 2 == 0))
   evalRqFn (evalRqFn rr) rq bO
  simpa only [evalRqFn,show rr-rq=rre by omega] using h
 refine (pow_dvd_pow (X-C x0) a_).trans ?_
 have dk:g.leadingCoeff ^ (dStarEff-dA) *
   Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg =
   qX ^ dStarEff*(gPrim.leadingCoeff ^ (dStarEff-dA) *
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg):=by
  have dC:g.leadingCoeff=qX*gPrim.leadingCoeff:=by
   dsimp[g];rw[Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C]
  have cO:Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg =
    qX ^ dA*Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg:=by
   dsimp[g];rw[Polynomial.resultant_C_mul_right]
  rw[dC,mul_pow,cO]
  have di:(dStarEff-dA)+dA=dStarEff:=by omega
  calc
   qX ^ (dStarEff-dA)*gPrim.leadingCoeff ^ (dStarEff-dA) *
     (qX ^ dA*Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg)
    = (qX ^ (dStarEff-dA)*qX ^ dA)*(gPrim.leadingCoeff ^ (dStarEff-dA) *
      Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg):=by ring
   _=_:=by rw[← pow_add,di]
 rw[dk]
 have b7:(X-C x0) ^ (dStarEff*rq)∣qX ^ dStarEff:=by
  have h1:=u8C x0 y0 (C qX) 0 rq (Polynomial.natDegree_C qX) (um7 x0 y0 (C qX))
  simp only[Nat.sub_zero,Polynomial.leadingCoeff_C] at h1
  rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h1 dStarEff
 have a9 :
   (Fpoly.coeff 0 = ∑ e:Jsx wY W_F 2,
    if e.1.1=0/\e.1.2.1=0 then C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (f_coord e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0)/\
   (Fpoly.coeff 1 = ∑ e:Jsx wY W_F 2,
    if e.1.1=1/\e.1.2.1=0 then C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (f_coord e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=1/\e.1.2.1=1 then C (C (f_coord e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0)/\
   (Fpoly.coeff 2 = ∑ e:Jsx wY W_F 2,
    if e.1.1=2/\e.1.2.1=0 then C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=1/\e.1.2.1=1 then C (C (f_coord e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0):=by
  refine ⟨?_,?_,?_⟩ <;>
  ·dsimp[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY W_F 2 dQ k1 r1 b1 a1).mp he
   rcases (show (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=2/\r1=0)\/(k1=0/\r1=1)\/(k1=1/\r1=1) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   ·simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
     show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,show (0:ℕ)≠2 by omega,show (1:ℕ)≠2 by omega,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    first
    | (rw[pow_zero,pow_zero,one_mul,one_mul,
        show C (C (C (f_coord ⟨(0,0,b1,a1),he⟩)))*((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
          C (C (C (f_coord ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by simp only[map_mul,map_pow];ring,
        Polynomial.coeff_C];simp)
    | (rw[pow_one,pow_zero,mul_one,
        show C (C (C (f_coord ⟨(1,0,b1,a1),he⟩)))*(X*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
          X*C (C (C (f_coord ⟨(1,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by simp only[map_mul,map_pow];ring];
        first|exact Polynomial.coeff_X_mul_zero _|(rw[Polynomial.coeff_X_mul,Polynomial.coeff_C];simp))
    | (rw[pow_zero,mul_one,sq,
        show C (C (C (f_coord ⟨(2,0,b1,a1),he⟩)))*(X*X*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
          X*(X*C (C (C (f_coord ⟨(2,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)) by simp only[map_mul,map_pow];ring];
        first|exact Polynomial.coeff_X_mul_zero _
              | (rw[Polynomial.coeff_X_mul,Polynomial.coeff_X_mul_zero])
              | (rw[Polynomial.coeff_X_mul,Polynomial.coeff_X_mul,Polynomial.coeff_C];simp))
    | (rw[pow_zero,pow_one,one_mul,
        show C (C (C (f_coord ⟨(0,1,b1,a1),he⟩)))*((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
          C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) +
          X*C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by simp only[map_mul,map_pow,map_add];ring,
        Polynomial.coeff_add,Polynomial.coeff_C];
        simp only[Polynomial.coeff_X_mul_zero,Polynomial.coeff_X_mul,Polynomial.coeff_C,
          one_ne_zero,zero_ne_one,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceIte,
          add_zero,zero_add])
    | (rw[pow_one,pow_one,
        show C (C (C (f_coord ⟨(1,1,b1,a1),he⟩)))*(X*(C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
          X*C (C (C (f_coord ⟨(1,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) +
          X*(X*C (C (C (f_coord ⟨(1,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)) by simp only[map_mul,map_pow,map_add];ring,
        Polynomial.coeff_add];
        simp only[Polynomial.coeff_X_mul_zero,Polynomial.coeff_X_mul,Polynomial.coeff_C,
          one_ne_zero,zero_ne_one,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceIte,
          add_zero,zero_add])
 set C0_exp:Jas F:=dXBi (Fpoly.coeff 1)
 have aH:C0_exp = ∑ e:Jsx wY W_F 2,
   if e.1.1=0/\e.1.2.1=1 then C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0:=by
  have ai:∀ (c:F) (a1 b1:ℕ),dXBi (C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)=0:=by
   intro c a1 b1;apply jC;intro j i hi
   rw[show C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=C (C c*X ^ (2*a1))*X ^ (2*b1) by
    simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow]
   split_ifs
   ·rw[Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·simp
  have be:∀ (c:F) (a1 b1:ℕ),dXBi (C (C c)*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)=0:=by
   intro c a1 b1;apply jC;intro j i hi
   rw[show C (C c)*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=C (C c*X ^ (2*a1))*X ^ (2*b1+1) by
    simp only[map_mul,map_pow,← pow_mul,pow_succ];ring,Polynomial.coeff_C_mul_X_pow]
   split_ifs
   ·rw[Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·simp
  have av:∀ (c:F) (a1 b1:ℕ),
    dXBi (C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) =
     C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1:=by
   intro c a1 b1
   rw[show C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=C X*(C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by ring,
    dXBi_mul,ai,mul_zero,add_zero]
   have bP:dXBi (C X:Jas F)=1:=by
    rw[Polynomial.ext_iff];intro j;rw[coeff_dXBi,Polynomial.coeff_C,Polynomial.coeff_one];split_ifs<;>simp
   rw[bP,one_mul]
  rw[Polynomial.ext_iff];intro j;rw[coeff_dXBi,a9.2.1,udi,map_sum,udi]
  apply Finset.sum_congr rfl;intro e _
  by_cases h1:e.1.1=1/\e.1.2.1=0
  ·rw[if_pos h1,if_neg (by omega),← coeff_dXBi,ai,Polynomial.coeff_zero]
  ·rw[if_neg h1]
   by_cases h2:e.1.1=0/\e.1.2.1=1
   ·rw[if_pos h2,if_pos h2,← coeff_dXBi,av]
   ·rw[if_neg h2,if_neg h2]
    by_cases h3:e.1.1=1/\e.1.2.1=1
    ·rw[if_pos h3,← coeff_dXBi,be,Polynomial.coeff_zero]
    ·rw[if_neg h3,Polynomial.coeff_zero,Polynomial.derivative_zero]
 have aS:Fpoly.coeff 0=Polynomial.expand (Polynomial F) 2 A0+X*C0_exp:=by
  have c9:Polynomial.expand (Polynomial F) 2 A0 = ∑ e:Jsx wY W_F 2,
    if e.1.1=0/\e.1.2.1=0 then C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0:=by
   rw[Polynomial.ext_iff];intro j;rw[Polynomial.coeff_expand (by norm_num:0<2)]
   split_ifs with hj
   ·rw[bW,show 2*(j/2)=j by omega,a9.1,udi,udi]
    apply Finset.sum_congr rfl;intro e _
    by_cases he1:e.1.1=0/\e.1.2.1=0
    ·rw[if_pos he1,if_pos he1]
    ·rw[if_neg he1,if_neg he1]
     by_cases he2:e.1.1=0/\e.1.2.1=1
     ·rw[if_pos he2,
       show C (C (f_coord e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
        C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1+1) by
        simp only[map_mul,map_pow,← pow_mul,pow_succ];ring,
       Polynomial.coeff_C_mul_X_pow,if_neg (by omega),Polynomial.coeff_zero]
     ·rw[if_neg he2]
   ·symm;rw[udi];apply Finset.sum_eq_zero;intro e _
    split_ifs
    ·rw[show C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
       C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
       simp only[map_mul,map_pow,← pow_mul],
      Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
    ·simp
  rw[a9.1,c9,aH,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro e _
  by_cases h1:e.1.1=0/\e.1.2.1=0
  ·rw[if_pos h1,if_pos h1,if_neg (by omega),mul_zero,add_zero]
  ·rw[if_neg h1,if_neg h1,zero_add]
   by_cases h2:e.1.1=0/\e.1.2.1=1
   ·rw[if_pos h2,if_pos h2];ring
   ·rw[if_neg h2,if_neg h2,mul_zero]
 have cq:gPrim∣C0_exp:=by
  rcases dK with ⟨q1,hq1⟩
  refine ⟨dXBi q1,?_⟩
  dsimp[C0_exp];rw[hq1,dXBi_mul,jC gPrim (fun j i hi => by
   by_contra hnz;have:=aB j i hnz;omega),zero_mul,zero_add]
 have cm:C0_exp.natDegree<=dStarEff:=(kv (Fpoly.coeff 1)).trans dL
 have bB:∀ j i,((Polynomial.expand (Polynomial F) 2 A0).coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  intro j i hnz
  rw[Polynomial.coeff_expand (by norm_num:0<2)] at hnz
  split_ifs at hnz with hj
  ·rw[bW,a9.1,udi,udi] at hnz
   obtain ⟨e,_,a7⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   split_ifs at a7
   ·rw[show C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
      C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
      simp only[map_mul,map_pow,← pow_mul],
     Polynomial.coeff_C_mul_X_pow] at a7
    split_ifs at a7
    ·rw[Polynomial.coeff_C_mul_X_pow] at a7;split_ifs at a7<;>[omega;exact absurd rfl a7]
    ·simp at a7
   ·rw[show C (C (f_coord e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
      C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1+1) by
      simp only[map_mul,map_pow,← pow_mul,pow_succ];ring,
     Polynomial.coeff_C_mul_X_pow,if_neg (by omega)] at a7;simp at a7
   ·simp at a7
  ·simp at hnz
 have al:∀ j i,(C0_exp.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  intro j i hnz
  rw[aH,udi,udi] at hnz
  obtain ⟨e,_,a7⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at a7
  ·rw[show C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
     C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
     simp only[map_mul,map_pow,← pow_mul],
    Polynomial.coeff_C_mul_X_pow] at a7
   split_ifs at a7
   ·rw[Polynomial.coeff_C_mul_X_pow] at a7;split_ifs at a7<;>[omega;exact absurd rfl a7]
   ·simp at a7
  ·simp at a7
 set A0_sh_eff:Jas F:=
  YKV x0 y0 (Polynomial.expand (Polynomial F) 2 A0)+C (C y0)*YKV x0 y0 C0_exp
 have aC:YKV x0 y0 (Fpoly.coeff 0)=A0_sh_eff+X*YKV x0 y0 C0_exp:=by
  dsimp[A0_sh_eff];rw[aS,uwC,ukZ,YMy];ring
 have aD:∀ j i,(A0_sh_eff.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  intro j i hnz
  dsimp[A0_sh_eff] at hnz
  rw[Polynomial.coeff_C_mul,Polynomial.coeff_C_mul] at hnz
  by_cases h1:((YKV x0 y0 (Polynomial.expand (Polynomial F) 2 A0)).coeff j).coeff i≠0
  ·exact jE x0 y0 _ bB j i h1
  ·push Not at h1;rw[h1,zero_add] at hnz
   exact jE x0 y0 _ al j i (right_ne_zero_of_mul hnz)
 have ab:∀ p:Jas F,(YKV x0 y0 p).natDegree<=p.natDegree:=by
  intro p;unfold YKV;refine Polynomial.natDegree_comp_le.trans ?_
  have hm:(p.map (Polynomial.compRingHom (C x0+X))).natDegree<=p.natDegree:=Polynomial.natDegree_map_le
  have hX:(C (C y0)+X:Jas F).natDegree<=1:=
   (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  nlinarith only[hm,hX]
 have a8:(YKV x0 y0 gPrim).natDegree=dg:=by
  rw[aG];unfold YKV
  have dP:Function.Injective (Polynomial.compRingHom (C x0+X):Polynomial F →+* Polynomial F):=by
   intro p q hpq;have:=congrArg (fun r => r.comp (X-C x0)) hpq
   simpa [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.comp_X] using this
  have h1:(gPrim.map (Polynomial.compRingHom (C x0+X))).natDegree=gPrim.natDegree:=
   Polynomial.natDegree_map_eq_of_injective dP _
  have dH:∀ (p:Jas F) (c:Polynomial F),(p.comp (C c+X)).natDegree=p.natDegree:=by
   intro p c;apply le_antisymm
   ·refine Polynomial.natDegree_comp_le.trans ?_
    have h2:(C c+X:Jas F).natDegree<=1:=
     (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith only[h2]
   ·have hb:((p.comp (C c+X)).comp (C (-c)+X)).natDegree=p.natDegree:=by
     rw[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
      show C c+(C (-c)+X)=X by rw[← add_assoc,← map_add,add_neg_cancel,map_zero,zero_add],
      Polynomial.comp_X]
    rw[← hb];refine Polynomial.natDegree_comp_le.trans ?_
    have h2:(C (-c)+X:Jas F).natDegree<=1:=
     (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith only[h2]
  rw[dH,h1]
 have dj:(YKV x0 y0 gPrim).leadingCoeff=gPrim.leadingCoeff.comp (C x0+X):=by
  rw[Polynomial.leadingCoeff,a8];unfold YKV
  have bG:(gPrim.map (Polynomial.compRingHom (C x0+X))).natDegree<=dg:=by
   rw[aG];exact Polynomial.natDegree_map_le
  rw[jS y0 _ dg bG,Polynomial.coeff_map,Polynomial.leadingCoeff,aG];rfl
 have hA0sh_deg:A0_sh_eff.natDegree<=dStarEff:=by
  dsimp[A0_sh_eff]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·exact (ab _).trans (by omega)
  ·exact (Polynomial.natDegree_C_mul_le _ _).trans ((ab _).trans cm)
 have aO:Polynomial.resultant A0_sh_eff (YKV x0 y0 gPrim) dStarEff dg =
   (gPrim.leadingCoeff ^ (dStarEff-dA) *
    Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg).comp (C x0+X):=by
  rcases cq with ⟨qC,hqC⟩
  have aT:A0_sh_eff=YKV x0 y0 (Polynomial.expand (Polynomial F) 2 A0) +
    (C (C y0)*YKV x0 y0 qC)*YKV x0 y0 gPrim:=by
   dsimp[A0_sh_eff];rw[hqC,ukZ];ring
  have bt:(YKV x0 y0 (Polynomial.expand (Polynomial F) 2 A0)).natDegree<=dStarEff:=
   (ab _).trans (by omega)
  have bl:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
  conv_lhs => rw[aT,
   kPQ _ _ _ dStarEff dg bt (by rwa [← aT]) a8,
   show dStarEff=dA+(dStarEff-dA) by omega,
   Polynomial.resultant_add_left_deg _ _ dA dg (dStarEff-dA) (ab _),
   show (YKV x0 y0 gPrim).coeff dg=(YKV x0 y0 gPrim).leadingCoeff by rw[Polynomial.leadingCoeff,a8],
   dj,u8a x0 y0 (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg le_rfl (le_of_eq aG.symm),
   bl,one_pow,one_mul,← Polynomial.pow_comp,← Polynomial.mul_comp]
 have bH:∀ (a b:ℕ) (R:Polynomial F),
   (X-C x0) ^ a∣R->(X-C x0) ^ b∣R->(X-C x0) ^ max a b∣R:=by
  intro a b R ha hb;rcases le_total a b with h|h
  ·rwa [Nat.max_eq_right h]
  ·rwa [Nat.max_eq_left h]
 obtain ⟨dW,_,_,Pe,Po,bZ,_,_,bJ,_,_⟩:=K48 dQ x0 y0 f_coord hvan
 apply bH
 ·
  rw[add_comm,pow_add];apply mul_dvd_mul b7
  apply kGI x0 _ _
  rw[← aO]
  obtain ⟨ao,aR,hA0_loc_deg,bm⟩:=
   jQ A0_sh_eff (fun j hj => by ext i;by_contra hnz;have:=aD j i hnz;omega)
  have aj:=jE x0 y0 gPrim aB
  obtain ⟨g1,aF,_,bI⟩:=
   jQ (YKV x0 y0 gPrim) (fun j hj => by ext i;by_contra hnz;have:=aj j i hnz;omega)
  have hdg_ev:dg % 2=0:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← aF,a8] at h2;omega
  have aJ:g1.natDegree=dg/2:=by
   have h2:=Polynomial.natDegree_expand (R:=Polynomial F) 2 g1
   rw[← aF,a8] at h2;omega
  have cy:upY 2 rre g1:=by
   intro j;rw[bI j]
   simpa only [one_mul] using (u6K x0 y0 gPrim rre).mp (um7 x0 y0 gPrim) (2*j)
  have bM:∀ j,j % 2=1->(Fpoly.coeff 2).coeff j=0:=by
   intro j hj;rw[a9.2.2,udi]
   apply Finset.sum_eq_zero;intro e _;split_ifs
   ·rw[show C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
      C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
      simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·rw[show C (C (f_coord e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
      C (C (f_coord e)*X*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
      simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
   ·simp
  have aI:∀ j,j % 2=1->(YKV x0 y0 (Fpoly.coeff 2)).coeff j=0:=by
   obtain ⟨eg,bN,_,_⟩:=jQ (Fpoly.coeff 2) bM
   have ch:YKV x0 y0 (Fpoly.coeff 2) =
     Polynomial.expand (Polynomial F) 2
      ((eg.map (Polynomial.compRingHom (C x0+X))).comp (C (C (y0 ^ 2))+X)):=by
    rw[bN,jR]
   intro j hj;rw[ch,Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
  obtain ⟨am,ba,_,aK⟩:=jQ (YKV x0 y0 (Fpoly.coeff 2)) aI
  set A2_loc:Jas F:= ∑ j∈am.support,Polynomial.monomial j (jA (am.coeff j))
  have aw:∀ j,A2_loc.coeff j=jA (am.coeff j):=by
   intro j;dsimp[A2_loc];rw[udi]
   by_cases hj:j∈am.support
   ·rw[Finset.sum_eq_single j]
    ·simp
    ·intro k _ hne;simp[Polynomial.coeff_monomial,hne]
    ·intro h;exact absurd hj h
   ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp hj]
    ·ext n;rw[jB];split_ifs<;>simp
    ·intro k hk;simp[Polynomial.coeff_monomial,show k≠j by intro bA;subst bA;exact hj hk]
  have aW:g1∣A2_loc:=by
   rcases dD with ⟨h2,hh2⟩
   have aZ:YKV x0 y0 (Fpoly.coeff 2)=YKV x0 y0 gPrim*YKV x0 y0 h2:=by
    rw[hh2,ukZ]
   have bD:∀ j,j % 2=1->(YKV x0 y0 h2).coeff j=0:=by
    by_contra hne;push Not at hne
    let oddS:=(YKV x0 y0 h2).support.filter fun j => j % 2=1
    have b9:oddS.Nonempty:=by
     obtain ⟨j,e8,ee⟩:=hne
     exact ⟨j,Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr ee,e8⟩⟩
    let jm:=oddS.max' b9
    have cg:=Finset.mem_filter.mp (Finset.max'_mem oddS b9)
    have cN:(YKV x0 y0 h2).coeff jm≠0:=Polynomial.mem_support_iff.mp cg.1
    have hjm_odd:jm % 2=1:=cg.2
    have aQ:(YKV x0 y0 gPrim*YKV x0 y0 h2).coeff (dg+jm)≠0:=by
     rw[Polynomial.coeff_mul,Finset.sum_eq_single (dg,jm)]
     have e9:(YKV x0 y0 gPrim).coeff dg≠0:=by
      rw[← a8];exact Polynomial.leadingCoeff_ne_zero.mpr
       (fun h => bo ((uzO x0 y0 gPrim).mp h))
     exact mul_ne_zero e9 cN
     ·intro ⟨a,b⟩ hab hneq
      have hsum:a+b=dg+jm:=Finset.mem_antidiagonal.mp hab
      by_cases ha:dg<a
      ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
      ·by_cases ha_odd:a % 2=1
       ·have:(YKV x0 y0 gPrim).coeff a=0:=by
         ext i;by_contra hnz;have:=aj a i hnz;omega
        rw[this,zero_mul]
       ·have hb_gt:jm<b:=by by_contra bC;apply hneq;ext<;>dsimp<;>omega
        have cZ:b % 2=1:=by omega
        have dM:(YKV x0 y0 h2).coeff b=0:=by
         by_contra hbnz
         have eo:b∈oddS:=Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hbnz,cZ⟩
         have:=Finset.le_max' oddS b eo;omega
        rw[dM,mul_zero]
     ·intro h;simp at h
    rw[← aZ] at aQ
    exact aQ (aI (dg+jm) (by omega))
   obtain ⟨aA,aU,_,_⟩:=jQ (YKV x0 y0 h2) bD
   have cs:am=g1*aA:=by
    have h1:Polynomial.expand (Polynomial F) 2 am=Polynomial.expand (Polynomial F) 2 (g1*aA):=by
     rw[map_mul,← ba,← aF,← aU,aZ]
    rw[Polynomial.ext_iff];intro j
    have:=congrArg (fun p:Jas F => p.coeff (2*j)) h1
    simp only[Polynomial.coeff_expand (by norm_num:0<2),dvd_mul_right,↓reduceIte,
     Nat.mul_div_cancel_left _ (by norm_num:0<2)] at this
    exact this
   refine ⟨∑ j∈aA.support,Polynomial.monomial j (jA (aA.coeff j)),?_⟩
   rw[Polynomial.ext_iff];intro j
   rw[aw,cs,Polynomial.coeff_mul,Polynomial.coeff_mul]
   have hlin:∀ (S:Finset (ℕ × ℕ)) (fn:ℕ × ℕ ->Polynomial F),
     jA (∑ x∈S,fn x) = ∑ x∈S,jA (fn x):=by
    intro S fn;ext n;rw[jB,udi,udi]
    split_ifs with hn
    ·apply Finset.sum_congr rfl;intro x _;rw[jB,if_pos hn]
    ·symm;apply Finset.sum_eq_zero;intro x _;rw[jB,if_neg hn]
   rw[hlin]
   apply Finset.sum_congr rfl;intro ⟨a,b⟩ _
   have cj:∀ i,i % 2=1->(g1.coeff a).coeff i=0:=fun i hi => by
    rw[bI a];by_contra hnz;have:=aj (2*a) i hnz;omega
   rw[ky _ _ cj]
   congr 1;rw[udi]
   by_cases hb:b∈aA.support
   ·rw[Finset.sum_eq_single b]
    ·simp
    ·intro k _ hne;simp[Polynomial.coeff_monomial,hne]
    ·intro h;exact absurd hb h
   ·rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp hb]
    ·ext n;rw[jB];split_ifs<;>simp
    ·intro k hk;simp[Polynomial.coeff_monomial,show k≠b by intro bA;subst bA;exact hb hk]
  have aL:Pe=C (X ^ 2)*ao+X*A2_loc:=by
   set C1_exp:Jas F:=dXBi (Fpoly.coeff 2)
   have aN:C1_exp = ∑ e:Jsx wY W_F 2,
     if e.1.1=1/\e.1.2.1=1 then C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0:=by
    have ai:∀ (c:F) (a1 b1:ℕ),dXBi (C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)=0:=by
     intro c a1 b1;apply jC;intro j i hi
     rw[show C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=C (C c*X ^ (2*a1))*X ^ (2*b1) by
      simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow]
     split_ifs;· rw[Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
     ·simp
    have av:∀ (c:F) (a1 b1:ℕ),
      dXBi (C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) =
       C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1:=by
     intro c a1 b1
     rw[show C (C c)*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1=C X*(C (C c)*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by ring,
      dXBi_mul,ai,mul_zero,add_zero]
     have bP:dXBi (C X:Jas F)=1:=by
      rw[Polynomial.ext_iff];intro j;rw[coeff_dXBi,Polynomial.coeff_C,Polynomial.coeff_one];split_ifs<;>simp
     rw[bP,one_mul]
    rw[Polynomial.ext_iff];intro j;rw[coeff_dXBi,a9.2.2,udi,map_sum,udi]
    apply Finset.sum_congr rfl;intro e _
    by_cases h1:e.1.1=2/\e.1.2.1=0
    ·rw[if_pos h1,if_neg (by omega),← coeff_dXBi,ai,Polynomial.coeff_zero]
    ·rw[if_neg h1]
     by_cases h2:e.1.1=1/\e.1.2.1=1
     ·rw[if_pos h2,if_pos h2,← coeff_dXBi,av]
     ·rw[if_neg h2,if_neg h2,Polynomial.coeff_zero,Polynomial.derivative_zero]
   have bE:∀ j i,(C1_exp.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
    intro j i hnz
    rw[aN,udi,udi] at hnz
    obtain ⟨e,_,a7⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
    split_ifs at a7
    ·rw[show C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
       C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
       simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow] at a7
     split_ifs at a7
     ·rw[Polynomial.coeff_C_mul_X_pow] at a7;split_ifs at a7<;>[omega;exact absurd rfl a7]
     ·simp at a7
    ·simp at a7
   have ak:=jE x0 y0 C1_exp bE
   have aM:∀ j i,((YKV x0 y0 (Fpoly.coeff 1)).coeff (2*j+1)).coeff i =
     ((YKV x0 y0 C1_exp).coeff (2*j)).coeff i:=by
    intro j i
    set A1_sum:Jas F:= ∑ e:Jsx wY W_F 2,
     if e.1.1=1/\e.1.2.1=0 then C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0
    have cF:Fpoly.coeff 1=A1_sum+C X*C0_exp+X*C1_exp:=by
     rw[a9.2.1,aH,aN,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     by_cases h1:e.1.1=1/\e.1.2.1=0
     ·rw[if_pos h1,if_pos h1,if_neg (by omega),if_neg (by omega),mul_zero,mul_zero,add_zero,add_zero]
     ·rw[if_neg h1,if_neg h1,zero_add]
      by_cases h2:e.1.1=0/\e.1.2.1=1
      ·rw[if_pos h2,if_pos h2,if_neg (by omega),mul_zero,add_zero];ring
      ·rw[if_neg h2,if_neg h2,mul_zero,zero_add]
       by_cases h3:e.1.1=1/\e.1.2.1=1
       ·rw[if_pos h3,if_pos h3];ring
       ·rw[if_neg h3,if_neg h3,mul_zero]
    have bu:∀ j' i',(A1_sum.coeff j').coeff i'≠0->i' % 2=0/\j' % 2=0:=by
     intro j' i' hnz
     rw[udi,udi] at hnz
     obtain ⟨e,_,a7⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
     split_ifs at a7
     ·rw[show C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
        C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
        simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow] at a7
      split_ifs at a7
      ·rw[Polynomial.coeff_C_mul_X_pow] at a7;split_ifs at a7<;>[omega;exact absurd rfl a7]
      ·simp at a7
     ·simp at a7
    rw[cF,uwC,uwC,ukZ,ukZ,YMv,Polynomial.X_comp,YMy,
     add_mul (C (C y0))]
    have cx:(YKV x0 y0 A1_sum).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=jE x0 y0 A1_sum bu (2*j+1) i' hnz;omega
    have bV:(YKV x0 y0 C0_exp).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=jE x0 y0 C0_exp al (2*j+1) i' hnz;omega
    have ef:(YKV x0 y0 C1_exp).coeff (2*j+1)=0:=by
     ext i';by_contra hnz;have:=ak (2*j+1) i' hnz;omega
    simp only[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,
     cx,bV,ef,mul_zero,zero_add,Polynomial.coeff_zero]
   have bj:∀ j i,((YKV x0 y0 (Fpoly.coeff 2)).coeff (2*j)).coeff (2*i+1) =
     ((YKV x0 y0 C1_exp).coeff (2*j)).coeff (2*i):=by
    intro j i
    set A2_sum:Jas F:= ∑ e:Jsx wY W_F 2,
     if e.1.1=2/\e.1.2.1=0 then C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 else 0
    have cQ:Fpoly.coeff 2=A2_sum+C X*C1_exp:=by
     rw[a9.2.2,aN,Finset.mul_sum,← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     by_cases h1:e.1.1=2/\e.1.2.1=0
     ·rw[if_pos h1,if_pos h1,if_neg (by omega),mul_zero,add_zero]
     ·rw[if_neg h1,if_neg h1,zero_add]
      by_cases h2:e.1.1=1/\e.1.2.1=1
      ·rw[if_pos h2,if_pos h2];ring
      ·rw[if_neg h2,if_neg h2,mul_zero]
    have bx:∀ j' i',(A2_sum.coeff j').coeff i'≠0->i' % 2=0/\j' % 2=0:=by
     intro j' i' hnz
     rw[udi,udi] at hnz
     obtain ⟨e,_,a7⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
     split_ifs at a7
     ·rw[show C (C (f_coord e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1 =
        C (C (f_coord e)*X ^ (2*e.1.2.2.2))*X ^ (2*e.1.2.2.1) by
        simp only[map_mul,map_pow,← pow_mul],Polynomial.coeff_C_mul_X_pow] at a7
      split_ifs at a7
      ·rw[Polynomial.coeff_C_mul_X_pow] at a7;split_ifs at a7<;>[omega;exact absurd rfl a7]
      ·simp at a7
     ·simp at a7
    rw[cQ,uwC,ukZ,YMv,Polynomial.X_comp,Polynomial.coeff_add,
     Polynomial.coeff_C_mul,add_mul,Polynomial.coeff_add,Polynomial.coeff_add,
     Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
    have cx:((YKV x0 y0 A2_sum).coeff (2*j)).coeff (2*i+1)=0:=by
     by_contra hnz;have:=jE x0 y0 A2_sum bx (2*j) (2*i+1) hnz;omega
    have bV:((YKV x0 y0 C1_exp).coeff (2*j)).coeff (2*i+1)=0:=by
     by_contra hnz;have:=ak (2*j) (2*i+1) hnz;omega
    rw[cx,bV,mul_zero,zero_add,zero_add]
   ext j i
   have hc:=congrArg (fun p:Jas F => (p.coeff (2*j)).coeff i) bZ
   have cv:((Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po).coeff (2*j)).coeff i =
     (Pe.coeff j).coeff i:=by
    rw[Polynomial.coeff_add,Polynomial.coeff_expand (by norm_num:0<2),if_pos ⟨j,rfl⟩,
     Nat.mul_div_cancel_left j (by norm_num)]
    have dV:(X*Polynomial.expand (Polynomial F) 2 Po).coeff (2*j)=0:=by
     cases j with
     | zero => rw[Polynomial.coeff_X_mul_zero]
     | succ j' => rw[show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_X_mul,
       Polynomial.coeff_expand (by norm_num:0<2),if_neg (by omega)]
    rw[dV,add_zero]
   rw[cv] at hc
   rw[← hc]
   have el:((YKV x0 y0 (Fpoly.coeff 0)*C (X ^ 2)).coeff (2*j)).coeff i =
     ((C (X ^ 2)*ao).coeff j).coeff i:=by
    rw[Polynomial.coeff_mul_C,Polynomial.coeff_C_mul,mul_comm _ (X ^ 2),Polynomial.coeff_X_pow_mul',
     Polynomial.coeff_X_pow_mul']
    split_ifs with hi2
    ·rw[aC,Polynomial.coeff_add,bm j]
     have bQ:(X*YKV x0 y0 C0_exp).coeff (2*j)=0:=by
      cases j with
      | zero => rw[Polynomial.coeff_X_mul_zero]
      | succ j' =>
        rw[show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_X_mul]
        ext i';by_contra hnz;have:=jE x0 y0 C0_exp al (2*j'+1) i' hnz;omega
     rw[bQ,add_zero]
    ·rfl
   rw[Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add,
    Polynomial.coeff_add,Polynomial.coeff_add,el]
   cases j with
   | zero =>
     have cx:((YKV x0 y0 (Fpoly.coeff 1)*(C X*X)).coeff 0)=0:=by
      rw[← mul_assoc,Polynomial.coeff_mul_X_zero]
     have bV:((YKV x0 y0 (Fpoly.coeff 2)*X ^ 2).coeff 0)=0:=by
      rw[mul_comm,Polynomial.coeff_X_pow_mul'];simp
     rw[mul_zero,cx,bV,Polynomial.coeff_X_mul_zero,Polynomial.coeff_zero,add_zero,add_zero]
   | succ j' =>
     have h1:((YKV x0 y0 (Fpoly.coeff 1)*(C X*X)).coeff (2*(j'+1))).coeff i =
       if i=0 then 0 else ((YKV x0 y0 (Fpoly.coeff 1)).coeff (2*j'+1)).coeff (i-1):=by
      rw[← mul_assoc,show 2*(j'+1)=(2*j'+1)+1 by omega,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C]
      cases i with
      | zero => rw[Polynomial.coeff_mul_X_zero];rfl
      | succ i' => rw[Polynomial.coeff_mul_X];simp
     have h2:((YKV x0 y0 (Fpoly.coeff 2)*X ^ 2).coeff (2*(j'+1))).coeff i =
       ((YKV x0 y0 (Fpoly.coeff 2)).coeff (2*j')).coeff i:=by
      rw[mul_comm,Polynomial.coeff_X_pow_mul',if_pos (by omega),show 2*(j'+1)-2=2*j' by omega]
     rw[h1,h2,Polynomial.coeff_X_mul,aw,aK,jB]
     by_cases hi:i % 2=0
     ·rw[if_pos hi]
      have dJ:(if i=0 then 0 else ((YKV x0 y0 (Fpoly.coeff 1)).coeff (2*j'+1)).coeff (i-1))=0:=by
       split_ifs with hi0
       ·rfl
       ·rw[aM];by_contra hnz;have:=ak (2*j') (i-1) hnz;omega
      rw[dJ,add_zero]
     ·rw[if_neg hi,add_zero,if_neg (by omega),aM]
      set m:=i/2
      have ci:i=2*m+1:=by omega
      have cU:i-1=2*m:=by omega
      conv_lhs => rw[cU,ci,bj]
      rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,← ci]
  rcases aW with ⟨q2_loc,hq2_loc⟩
  have aY:Pe=C (X ^ 2)*ao+(X*q2_loc)*g1:=by
   rw[aL,hq2_loc];ring
  have aq:ao.natDegree<=dStarEff/2:=by omega
  have hA2_loc_d:A2_loc.natDegree<=(Fpoly.coeff 2).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   rw[aw,aK]
   have bC:=ab (Fpoly.coeff 2)
   rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   ext n;rw[jB];split_ifs<;>simp
  have dB:Pe.natDegree<=dStarEff/2:=by
   rw[aL]
   refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
   ·exact (Polynomial.natDegree_C_mul_le _ _).trans aq
   ·refine Polynomial.natDegree_mul_le.trans ?_;rw[Polynomial.natDegree_X];omega
  have cT:Polynomial.resultant Pe g1 (dStarEff/2) (dg/2) =
    X ^ dg*Polynomial.resultant ao g1 (dStarEff/2) (dg/2):=by
   rw[aY,
    kPQ _ _ _ (dStarEff/2) (dg/2)
     ((Polynomial.natDegree_C_mul_le _ _).trans aq) (by rwa [← aY]) aJ,
    Polynomial.resultant_C_mul_left,
    ← pow_mul,show 2*(dg/2)=dg by omega]
  have cP:X ^ uk7 (dStarEff/2) (2*k+2) (dg/2) rre 2 ∣
    Polynomial.resultant Pe g1 (dStarEff/2) (dg/2):=
   YN1 X Pe g1 (dStarEff/2) (2*k+2) (dg/2) rre 2
    dB (le_of_eq aJ) bJ cy
  have aX:X ^ (2*uk7 (dStarEff/2) (2*k+2) (dg/2) rre 2) ∣
    X ^ (2*dg)*Polynomial.resultant A0_sh_eff (YKV x0 y0 gPrim) dStarEff dg:=by
   have hsq:=pow_dvd_pow_of_dvd cP 2
   rw[← pow_mul,mul_comm _ 2,cT,mul_pow,← pow_mul,mul_comm dg 2] at hsq
   have cB:=K4a ao g1 (dStarEff/2) (dg/2) aq aJ
   rw[← aR,← aF,show 2*(dStarEff/2)=dStarEff by omega,
    show 2*(dg/2)=dg by omega] at cB
   rwa [← cB] at hsq
  by_cases bC:2*dg<=2*uk7 (dStarEff/2) (2*k+2) (dg/2) rre 2
  ·have cW:(X:Polynomial F) ^ (2*uk7 (dStarEff/2) (2*k+2) (dg/2) rre 2) =
     (X:Polynomial F) ^ (2*dg)*(X:Polynomial F) ^ (2*uk7 (dStarEff/2) (2*k+2) (dg/2) rre 2-2*dg):=by
    rw[← pow_add,Nat.add_sub_of_le bC]
   rw[cW] at aX
   exact (mul_dvd_mul_iff_left (pow_ne_zero (2*dg) Polynomial.X_ne_zero)).mp aX
  ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge bC),pow_zero];exact one_dvd _
 ·
  rw[add_comm,pow_add];apply mul_dvd_mul b7
  apply kGI x0 _ _
  rw[← aO]
  set d0':ℕ:=A0_sh_eff.natDegree
  have hd0'_mem:d0'∈List.range (dStarEff+1):=List.mem_range.mpr (by omega)
  have cw:((List.range (dStarEff+1)).map (fun d0 =>
    ug0 d0 (2*k-2) dg rre+(dStarEff-d0)*(rre-dg))).foldl Nat.min
     (ug0 0 (2*k-2) dg rre+dStarEff*(rre-dg))<=
    ug0 d0' (2*k-2) dg rre+(dStarEff-d0')*(rre-dg):=by
   have bf:∀ (l:List ℕ) (f:ℕ -> ℕ) (init:ℕ),
     (l.map f).foldl Nat.min init=l.foldl (fun acc y => Nat.min acc (f y)) init:=by
    intro l f;induction l with
    | nil => intro _;rfl
    | cons a t ih => intro init;simp only[List.map_cons,List.foldl_cons];exact ih _
   rw[bf]
   exact ap (List.range (dStarEff+1)) _ _ d0' hd0'_mem
  refine (pow_dvd_pow X cw).trans ?_
  have bF:YL2 (0:F) 0 A0_sh_eff (2*k-2):=by
   intro i j hij;rw[jF]
   by_cases hj:j % 2=0
   ·have bA:=congrArg (fun p:Jas F => (p.coeff j).coeff i) aC
    have bQ:(X*YKV x0 y0 C0_exp).coeff j=0:=by
     cases j with
     | zero => rw[Polynomial.coeff_X_mul_zero]
     | succ j' =>
       rw[Polynomial.coeff_X_mul]
       ext i';by_contra hnz;have:=jE x0 y0 C0_exp al j' i' hnz;omega
    rw[Polynomial.coeff_add,bQ,add_zero] at bA
    rw[← bA];exact dW i j hij
   ·by_contra hnz;have:=aD j i hnz;omega
  have aP:YL2 (0:F) 0 (YKV x0 y0 gPrim) rre:=by
   intro i j hij;rw[jF];exact um7 x0 y0 gPrim i j hij
  have aV:Polynomial.resultant A0_sh_eff (YKV x0 y0 gPrim) dStarEff dg =
    (YKV x0 y0 gPrim).leadingCoeff ^ (dStarEff-d0') *
     Polynomial.resultant A0_sh_eff (YKV x0 y0 gPrim) d0' dg:=by
   have bl:(-1:Polynomial F)=1:=CharTwo.neg_eq 1
   conv_lhs =>
    rw[show dStarEff=d0'+(dStarEff-d0') by omega,
     Polynomial.resultant_add_left_deg _ _ d0' dg (dStarEff-d0') le_rfl,
     show (YKV x0 y0 gPrim).coeff dg=(YKV x0 y0 gPrim).leadingCoeff by
      rw[Polynomial.leadingCoeff,a8],
     bl,one_pow,one_mul]
  rw[aV,add_comm,pow_add]
  apply mul_dvd_mul
  ·have bL:X ^ (rre-dg)∣(YKV x0 y0 gPrim).leadingCoeff:=by
    have h1:=u8C (0:F) 0 (YKV x0 y0 gPrim) dg rre a8 aP
    simpa using h1
   rw[mul_comm,pow_mul];exact pow_dvd_pow_of_dvd bL (dStarEff-d0')
  ·have h2:=YMY (0:F) 0 A0_sh_eff (YKV x0 y0 gPrim) d0' (2*k-2) dg rre
    bF aP le_rfl (le_of_eq a8)
   rwa [jF,jF] at h2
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
 ·intro h j hj
  have h0:=congrArg (fun q:Polynomial A => q.coeff (j-1)) h
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,← Nat.cast_succ,Nat.succ_eq_add_one,
   show j-1+1=j by omega] at h0
  have hodd:((j:ℕ):A)=1:=by
   have:j=2*(j/2)+1:=by omega
   rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    CharTwo.two_eq_zero,zero_mul,zero_add]
  rwa [hodd,mul_one] at h0
 ·intro h;ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,← Nat.cast_succ]
  by_cases hn:(n+1) % 2=1
  ·rw[h (n+1) hn,zero_mul]
  ·have a7:((n+1:ℕ):A)=0:=by
    have:n+1=2*((n+1)/2):=by omega
    rw[this,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
   rw[a7,mul_zero]
lemma uABJ {A:Type*} [CommRing A] [CharP A 2] {p:Polynomial A}
  (hp:p.derivative=0):p.natDegree % 2=0:=by
 by_cases h0:p=0
 ·simp[h0]
 ·by_contra hne
  have hodd:p.natDegree % 2=1:=by omega
  have hz:=(u1w p).mp hp p.natDegree hodd
  exact Polynomial.leadingCoeff_ne_zero.mpr h0 hz
lemma kPZ (g:Jas F) :
  ubi.dXBi g=0↔∀ j i,i % 2=1->(g.coeff j).coeff i=0:=by
 constructor
 ·intro h j i hi
  have hj:(g.coeff j).derivative=0:=by
   have:=congrArg (fun p:Jas F => p.coeff j) h
   rwa [ubi.coeff_dXBi,Polynomial.coeff_zero] at this
  exact (u1w (g.coeff j)).mp hj i hi
 ·intro h;rw[Polynomial.ext_iff];intro j
  rw[ubi.coeff_dXBi,Polynomial.coeff_zero]
  exact (u1w (g.coeff j)).mpr (h j)
lemma jH (g:Jas F):ubi.dXBi (g ^ 2)=0:=by
 rw[sq,ubi.dXBi_mul,mul_comm g (ubi.dXBi g),CharTwo.add_self_eq_zero]
lemma kA (g:Jas F) (k:ℕ):ubi.dXBi (g ^ (2*k))=0:=by
 rw[mul_comm,pow_mul];exact jH (g ^ k)
lemma jT (p:Polynomial F):ubi.dXBi (C p)=C p.derivative:=by
 rw[Polynomial.ext_iff];intro j
 rw[ubi.coeff_dXBi,Polynomial.coeff_C,Polynomial.coeff_C]
 split_ifs<;>simp
lemma uAVY (g:Jas F):(ubi.dXBi g).natDegree<=g.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
 rw[ubi.coeff_dXBi,Polynomial.coeff_eq_zero_of_natDegree_lt hj,Polynomial.derivative_zero]
lemma kB {A:Type*} [CommRing A] [CharP A 2] (p:Polynomial A) (k:ℕ) :
  (p ^ (2*k)).derivative=0:=by
 rw[mul_comm,pow_mul,sq,Polynomial.derivative_mul,mul_comm (p ^ k) _,CharTwo.add_self_eq_zero]
lemma uABK (f g:Jas F) (h:f.derivative=ubi.dXBi g) :
  f.natDegree<=g.natDegree+1\/f.natDegree % 2=0:=by
 by_cases hev:f.natDegree % 2=0
 ·exact Or.inr hev
 ·left
  have a8:f≠0:=by intro h0;simp[h0] at hev
  have hodd:f.natDegree % 2=1:=by omega
  have hpos:1<=f.natDegree:=by omega
  have a7:(f.derivative).coeff (f.natDegree-1)≠0:=by
   rw[Polynomial.coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,
    show f.natDegree-1+1=f.natDegree by omega]
   have a9:((f.natDegree:ℕ):Polynomial F)=1:=by
    have:f.natDegree=2*(f.natDegree/2)+1:=by omega
    rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
     CharTwo.two_eq_zero,zero_mul,zero_add]
   rw[a9,mul_one]
   exact Polynomial.leadingCoeff_ne_zero.mpr a8
  have hle1:f.natDegree-1<=(f.derivative).natDegree:=Polynomial.le_natDegree_of_ne_zero a7
  have hle2:(f.derivative).natDegree<=g.natDegree:=by rw[h];exact uAVY g
  omega
theorem kQi {Fpoly:Jf9 F} (a8:JfU Fpoly=0) (hdeg:Fpoly.natDegree<=1) :
  (Fpoly.coeff 1).derivative=0/\
  (Fpoly.coeff 1).natDegree % 2=0/\
  (Fpoly.coeff 0).derivative=ubi.dXBi (Fpoly.coeff 1)/\
  ((Fpoly.coeff 0).natDegree<=(Fpoly.coeff 1).natDegree+1\/(Fpoly.coeff 0).natDegree % 2=0):=by
 have a7:=congrArg (fun Q:Jf9 F => Q.coeff 2) a8
 rw[uhv,Polynomial.coeff_zero,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Fpoly.natDegree<2)] at a7
 have ai:ubi.dXBi (0:Jas F)=0:=by
  rw[Polynomial.ext_iff];intro j;simp[ubi.coeff_dXBi]
 rw[ai,zero_add] at a7
 simp only[show (2:ℕ)≠0 by omega,↓reduceIte,show 2-1=1 by rfl] at a7
 have ab:=congrArg (fun Q:Jf9 F => Q.coeff 1) a8
 rw[uhv,Polynomial.coeff_zero] at ab
 simp only[one_ne_zero,↓reduceIte,Nat.sub_self] at ab
 have a9:(Fpoly.coeff 0).derivative=ubi.dXBi (Fpoly.coeff 1):=by
  have h:=congrArg (·+ubi.dXBi (Fpoly.coeff 1)) ab
  rw[zero_add,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact ⟨a7,uABJ a7,a9,
  uABK _ _ a9⟩
theorem uAUY {Fpoly:Jf9 F} (a7:JfU Fpoly=0) (hdeg:Fpoly.natDegree<=2) :
  (Fpoly.coeff 2).derivative=0/\
  (Fpoly.coeff 2).natDegree % 2=0/\
  (Fpoly.coeff 1).derivative=ubi.dXBi (Fpoly.coeff 2)/\
  ((Fpoly.coeff 1).natDegree<=(Fpoly.coeff 2).natDegree+1\/(Fpoly.coeff 1).natDegree % 2=0)/\
  (Fpoly.coeff 0).derivative=ubi.dXBi (Fpoly.coeff 1)/\
  ((Fpoly.coeff 0).natDegree<=(Fpoly.coeff 1).natDegree+1\/(Fpoly.coeff 0).natDegree % 2=0):=by
 have ak:ubi.dXBi (0:Jas F)=0:=by
  rw[Polynomial.ext_iff];intro j;simp[ubi.coeff_dXBi]
 have a8:=congrArg (fun Q:Jf9 F => Q.coeff 3) a7
 rw[uhv,Polynomial.coeff_zero,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Fpoly.natDegree<3),ak,zero_add] at a8
 simp only[show (3:ℕ)≠0 by omega,↓reduceIte,show 3-1=2 by rfl] at a8
 have aj:=congrArg (fun Q:Jf9 F => Q.coeff 2) a7
 rw[uhv,Polynomial.coeff_zero] at aj
 simp only[show (2:ℕ)≠0 by omega,↓reduceIte,show 2-1=1 by rfl] at aj
 have a9:(Fpoly.coeff 1).derivative=ubi.dXBi (Fpoly.coeff 2):=by
  have h:=congrArg (·+ubi.dXBi (Fpoly.coeff 2)) aj
  rw[zero_add,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 have ai:=congrArg (fun Q:Jf9 F => Q.coeff 1) a7
 rw[uhv,Polynomial.coeff_zero] at ai
 simp only[one_ne_zero,↓reduceIte,Nat.sub_self] at ai
 have ab:(Fpoly.coeff 0).derivative=ubi.dXBi (Fpoly.coeff 1):=by
  have h:=congrArg (·+ubi.dXBi (Fpoly.coeff 1)) ai
  rw[zero_add,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact ⟨a8,uABJ a8,a9,
  uABK _ _ a9,ab,
  uABK _ _ ab⟩
lemma jV {K:Type*} [Field K] {p:K[X]} (hp:Irreducible p) :
  0<p.natDegree:=
 Nat.pos_of_ne_zero fun h0 => hp.not_isUnit
  (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree hp.ne_zero,h0];rfl))
open scoped Classical in
lemma jJ {p:Jas F} (hp:p.IsPrimitive) :
  ∀ n:ℕ,(p ^ n).IsPrimitive
 | 0 => by rw[pow_zero];exact Polynomial.isPrimitive_one
 | n+1 => by rw[pow_succ];exact (jJ hp n).mul hp
lemma jZ {K:Type*} [Field K] [CharP K 2] :
  ∀ n:ℕ,∀ g:K[X],g.natDegree<=n->g.derivative≠0 →
   ∃ (p r:K[X]) (k:ℕ),Irreducible p/\p.derivative≠0/\g=p ^ (2*k+1)*r/\¬ p∣r:=by
 classical
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
  intro g hgn hgd
  have aB:g≠0:=by intro h0;subst h0;simp at hgd
  have hgpos:0<g.natDegree:=by
   by_contra h0
   have hC:=Polynomial.eq_C_of_natDegree_eq_zero (p:=g) (by omega)
   rw[hC,Polynomial.derivative_C] at hgd;exact hgd rfl
  have aw:¬ IsUnit g:=fun hu => by
   have:=Polynomial.natDegree_eq_zero_of_isUnit hu;omega
  obtain ⟨p,a7,aq⟩:=WfDvdMonoid.exists_irreducible_factor aw aB
  have hp_prime:Prime p:=UniqueFactorizationMonoid.irreducible_iff_prime.mp a7
  have hp_pos:0<p.natDegree:=jV a7
  have al:∃ m:ℕ,1<=m/\p ^ m∣g/\¬ p ^ (m+1)∣g:=by
   have am:∃ m:ℕ,¬ p ^ (m+1)∣g:=by
    refine ⟨g.natDegree,fun hd => ?_⟩
    have aJ:=Polynomial.natDegree_le_of_dvd hd aB
    rw[Polynomial.natDegree_pow] at aJ;nlinarith
   let m0:=Nat.find am
   have a9:¬ p ^ (m0+1)∣g:=Nat.find_spec am
   have ao:1<=m0:=by
    by_contra h0
    have aD:m0=0:=by omega
    rw[aD,zero_add,pow_one] at a9;exact a9 aq
   have ap:p ^ m0∣g:=by
    have aF:=Nat.find_min am (show m0-1 < m0 by omega)
    push Not at aF;rwa [show m0-1+1=m0 by omega] at aF
   exact ⟨m0,ao,ap,a9⟩
  obtain ⟨m,hm1,⟨r,a8⟩,hnot_succ⟩:=al
  have ai:¬ p∣r:=by
   intro ⟨s,hs⟩;apply hnot_succ;refine ⟨s,?_⟩
   rw[a8,hs,pow_succ];ring
  have aL:r≠0:=by intro h0;subst h0;rw[mul_zero] at a8;exact aB a8
  have hr_lt:r.natDegree<g.natDegree:=by
   rw[a8,Polynomial.natDegree_mul (pow_ne_zero m a7.ne_zero) aL,Polynomial.natDegree_pow]
   nlinarith
  by_cases hpd_odd:p.derivative≠0/\m % 2=1
  ·exact ⟨p,r,m/2,a7,hpd_odd.1,by rwa [show 2*(m/2)+1=m by omega],ai⟩
  ·have aA:(p ^ m).derivative=0:=by
    by_cases hpd0:p.derivative=0
    ·rw[Polynomial.derivative_pow,hpd0,mul_zero]
    ·have hm_ev:m % 2≠1:=fun h => hpd_odd ⟨hpd0,h⟩
     have aK:m=2*(m/2):=by omega
     rw[aK];exact kB p (m/2)
   have hrd:r.derivative≠0:=by
    intro h0;apply hgd
    rw[a8,Polynomial.derivative_mul,aA,h0,zero_mul,mul_zero,add_zero]
   obtain ⟨p',r',k',hp'_irr,hp'_d,hr'_eq,hp'_ndvd⟩:=ih r.natDegree (by omega) r le_rfl hrd
   have hp'_prime:Prime p':=UniqueFactorizationMonoid.irreducible_iff_prime.mp hp'_irr
   have aj:¬ p'∣p ^ m:=by
    intro hdiv
    have hp'_dvd_p:p'∣p:=hp'_prime.dvd_of_dvd_pow hdiv
    have av:Associated p' p:=hp'_irr.associated_of_dvd a7 hp'_dvd_p
    have ak:p∣r:=(av.symm.dvd).trans (by rw[hr'_eq];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    exact ai ak
   have ab:¬ p'∣p ^ m*r':=fun h =>
    (hp'_prime.dvd_or_dvd h).elim aj hp'_ndvd
   exact ⟨p',p ^ m*r',k',hp'_irr,hp'_d,by rw[a8,hr'_eq];ring,ab⟩
lemma u4M (pK:Polynomial (RatFunc F)) (av:pK≠0) :
  ∃ p:Jas F,p.IsPrimitive/\p≠0/\p.natDegree=pK.natDegree/\
   Associated (p.map (algebraMap (Polynomial F) (RatFunc F))) pK:=by
 classical
 let ι:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have am:∀ j:ℕ,∃ (n d:Polynomial F),d≠0/\pK.coeff j*ι d=ι n:=by
  intro j
  obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial F)) (pK.coeff j)
  exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using am
 let D:Polynomial F:= ∏ j∈Finset.range (pK.natDegree+1),den j
 have ak:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
 let q:Jas F:= ∑ j∈Finset.range (pK.natDegree+1),
  Polynomial.monomial j (num j * ∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l)
 have a7:q.map ι=C (ι D)*pK:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hj:j<pK.natDegree+1
  ·have a8:j∈Finset.range (pK.natDegree+1):=Finset.mem_range.mpr hj
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have ai:D=den j * ∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l:=
     (Finset.mul_prod_erase _ _ a8).symm
    rw[ai,map_mul,map_prod,← hden_eq j];ring
   ·intro l _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro hnot;exact absurd a8 hnot
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:pK.natDegree<j),mul_zero]
   dsimp only[q];rw[udi]
   have h0:(∑ x∈Finset.range (pK.natDegree+1),
     (Polynomial.monomial x (num x * ∏ l∈(Finset.range (pK.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero;intro x hx
    have:=Finset.mem_range.mp hx
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[h0,map_zero]
 have ap:q≠0:=by
  intro h0;rw[h0,Polynomial.map_zero] at a7
  have hDι:ι D≠0:=fun h => ak (hι (by rwa [map_zero]))
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hDι) av) a7.symm
 let p:Jas F:=q.primPart
 have al:p.IsPrimitive:=q.isPrimitive_primPart
 have ao:p≠0:=q.primPart_ne_zero
 have aj:q.content≠0:=(Polynomial.content_eq_zero_iff).not.mpr ap
 have hcont_ι:ι q.content≠0:=fun h => aj (hι (by rwa [map_zero]))
 have hD_ι:ι D≠0:=fun h => ak (hι (by rwa [map_zero]))
 have a9:p.map ι=C ((ι q.content)⁻¹*ι D)*pK:=by
  have ab:=congrArg (Polynomial.map ι) q.eq_C_content_mul_primPart
  rw[Polynomial.map_mul,Polynomial.map_C,a7] at ab
  have hm:=congrArg (C (ι q.content)⁻¹ * ·) ab
  simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ hcont_ι,map_one,one_mul] at hm
  rw[← hm,map_mul,mul_assoc]
 have hu:IsUnit (C ((ι q.content)⁻¹*ι D):Polynomial (RatFunc F)):=
  Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero hcont_ι) hD_ι))
 obtain ⟨u,aq⟩:=hu
 refine ⟨p,al,ao,?_,⟨u⁻¹,?_⟩⟩
 ·have h1:=congrArg Polynomial.natDegree a9
  rw[Polynomial.natDegree_map_eq_of_injective hι,
   Polynomial.natDegree_C_mul (mul_ne_zero (inv_ne_zero hcont_ι) hD_ι)] at h1
  exact h1
 ·rw[a9,← aq,mul_comm (↑u:Polynomial (RatFunc F)) pK,mul_assoc,Units.mul_inv,mul_one]
lemma jW {p f:Jas F}
  (a8:p.IsPrimitive) (aj:Irreducible (p.map (algebraMap (Polynomial F) (RatFunc F))))
  (al:p.derivative≠0) (hf0:f≠0) (aw:f.derivative=0)
  (m:ℕ) (r:Jas F) (aA:f=p ^ m*r) (ao:¬ p∣r) :
  m % 2=0:=by
 classical
 let ι:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 by_contra hodd
 have aC:1<=m:=by omega
 have hodd':((m:ℕ):Polynomial F)=1:=by
  have:m=2*(m/2)+1:=by omega
  rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
   CharTwo.two_eq_zero,zero_mul,zero_add]
 have hd:=congrArg Polynomial.derivative aA
 rw[aw,Polynomial.derivative_mul,Polynomial.derivative_pow] at hd
 have ai:((m:ℕ):Jas F)=1:=by rw[← map_natCast C,hodd',map_one]
 simp only[Polynomial.C_eq_natCast,ai,one_mul] at hd
 have a7:p∣p.derivative*r:=by
  have am:p ^ (m-1)≠0:=pow_ne_zero _ a8.ne_zero
  have ak:p ^ m=p ^ (m-1)*p:=by rw[← pow_succ,Nat.sub_add_cancel aC]
  rw[ak] at hd
  have aq:p ^ (m-1)*(p.derivative*r+p*r.derivative)=0:=by
   linear_combination -hd
  have ap:p.derivative*r+p*r.derivative=0:=(mul_eq_zero.mp aq).resolve_left am
  refine ⟨r.derivative,?_⟩
  have:=congrArg (·+p*r.derivative) ap
  rw[zero_add,add_assoc,CharTwo.add_self_eq_zero,add_zero] at this
  exact this
 have ab:p.map ι∣(p.derivative).map ι*r.map ι:=by
  rcases a7 with ⟨q,hq⟩
  exact ⟨q.map ι,by rw[← Polynomial.map_mul,hq,Polynomial.map_mul]⟩
 have a9:Prime (p.map ι):=UniqueFactorizationMonoid.irreducible_iff_prime.mp aj
 rcases a9.dvd_or_dvd ab with hdvd_d|hdvd_r
 ·have av:(p.derivative).map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr al
  have aB:=Polynomial.natDegree_le_of_dvd hdvd_d av
  rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι] at aB
  have hlt:=Polynomial.natDegree_derivative_lt (p:=p) (fun h0 =>
   al (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C]))
  omega
 ·exact ao (a8.dvd_of_fraction_map_dvd_fraction_map hdvd_r)
theorem kQj {Fpoly:Jf9 F}
  (bJ:JfU Fpoly=0) (hdeg:Fpoly.natDegree<=2)
  (al:Fpoly.coeff 1≠0) (ai:Fpoly.coeff 2≠0) :
  let f1:=Fpoly.coeff 1
  let f2:=Fpoly.coeff 2
  let ι:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
  ∃ (qX:Polynomial F) (gPrim h1 h2:Jas F),
   qX≠0/\gPrim.IsPrimitive/\gPrim≠0/\h1≠0/\h2≠0/\
   f1=C qX*gPrim*h1/\
   f2=C qX*gPrim*h2/\
   IsRelPrime (h1.map ι) (h2.map ι)/\
   gPrim.derivative=0/\
   (C qX*gPrim).derivative=0/\
   h2.derivative=0/\
   (C qX*gPrim).natDegree=gPrim.natDegree/\
   gPrim.natDegree % 2=0/\
   gPrim∣ubi.dXBi gPrim*h2:=by
 intro f1 f2 ι
 classical
 change f1≠0 at al
 change f2≠0 at ai
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have ⟨hf2_d,_,hf1_d,_,_,_⟩:=uAUY bJ hdeg
 set f1K:Polynomial (RatFunc F):=f1.map ι
 set f2K:Polynomial (RatFunc F):=f2.map ι
 have hf1K_ne:f1K≠0:=(Polynomial.map_ne_zero_iff hι).mpr al
 have be:f2K≠0:=(Polynomial.map_ne_zero_iff hι).mpr ai
 let gK:Polynomial (RatFunc F):=EuclideanDomain.gcd f1K f2K
 have bB:gK≠0:=fun h0 => be (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
 obtain ⟨gPrim,aj,aB,hgP_deg,a8⟩:=u4M gK bB
 have aQ:gPrim∣f1:=
  aj.dvd_of_fraction_map_dvd_fraction_map (a8.dvd.trans (EuclideanDomain.gcd_dvd_left f1K f2K))
 have aS:gPrim∣f2:=
  aj.dvd_of_fraction_map_dvd_fraction_map (a8.dvd.trans (EuclideanDomain.gcd_dvd_right f1K f2K))
 rcases aQ with ⟨h1_raw,hh1_raw⟩
 rcases aS with ⟨h2_raw,hh2_raw⟩
 have hh1r_ne:h1_raw≠0:=fun h0 => al (by rw[hh1_raw,h0,mul_zero])
 have aV:h2_raw≠0:=fun h0 => ai (by rw[hh2_raw,h0,mul_zero])
 let qX:Polynomial F:=EuclideanDomain.gcd h1_raw.content h2_raw.content
 have ao:qX≠0:=fun h0 =>
  (Polynomial.content_eq_zero_iff.not.mpr aV) (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
 have aR:C qX∣h1_raw:=
  (_root_.map_dvd C (EuclideanDomain.gcd_dvd_left _ _)).trans h1_raw.C_content_dvd
 have aT:C qX∣h2_raw:=
  (_root_.map_dvd C (EuclideanDomain.gcd_dvd_right _ _)).trans h2_raw.C_content_dvd
 rcases aR with ⟨h1,hh1⟩
 rcases aT with ⟨h2,hh2⟩
 have a9:f1=C qX*gPrim*h1:=by rw[hh1_raw,hh1];ring
 have a7:f2=C qX*gPrim*h2:=by rw[hh2_raw,hh2];ring
 have bq:h1≠0:=fun h0 => al (by rw[a9,h0,mul_zero])
 have bu:h2≠0:=fun h0 => ai (by rw[a7,h0,mul_zero])
 have bI:IsRelPrime (h1.map ι) (h2.map ι):=by
  intro d bC hd2
  have hqι:ι qX≠0:=fun h => ao (hι (by rwa [map_zero]))
  have hqU:IsUnit (C (ι qX):Polynomial (RatFunc F)):=Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hqι)
  have bF:f1K=C (ι qX)*gPrim.map ι*h1.map ι:=by
   dsimp[f1K];rw[a9,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C]
  have bD:f2K=C (ι qX)*gPrim.map ι*h2.map ι:=by
   dsimp[f2K];rw[a7,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C]
  have bl:gPrim.map ι*d∣gK:=by
   apply EuclideanDomain.dvd_gcd
   ·rw[bF];rcases bC with ⟨a,ha⟩;exact ⟨C (ι qX)*a,by rw[ha];ring⟩
   ·rw[bD];rcases hd2 with ⟨b,hb⟩;exact ⟨C (ι qX)*b,by rw[hb];ring⟩
  have aW:gPrim.map ι*d∣gPrim.map ι:=bl.trans a8.symm.dvd
  rcases aW with ⟨w,hw⟩
  have bN:gPrim.map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr aB
  have cg:d*w=1:=mul_left_cancel₀ bN (by
   calc
    gPrim.map ι*(d*w)=gPrim.map ι*d*w:=by ring
    _=gPrim.map ι:=hw.symm
    _=gPrim.map ι*1:=(mul_one _).symm)
  exact isUnit_iff_exists_inv.mpr ⟨w,cg⟩
 have aM:gPrim.derivative=0:=by
  by_contra hgd
  have bA:(gPrim.map ι).derivative≠0:=by
   rw[Polynomial.derivative_map];exact (Polynomial.map_ne_zero_iff hι).mpr hgd
  obtain ⟨pK,rK,k,am,bG,aF,aG⟩:=
   jZ (gPrim.map ι).natDegree (gPrim.map ι) le_rfl bA
  obtain ⟨p,ak,aZ,bt,ab⟩:=u4M pK am.ne_zero
  have aJ:Irreducible (p.map ι):=ab.irreducible_iff.mpr am
  have ba:p.derivative≠0:=by
   intro h0;apply bG
   obtain ⟨u,hu⟩:=ab
   have bM:(u:Polynomial (RatFunc F)).derivative=0:=by
    have c9:=Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw[Polynomial.eq_C_of_natDegree_eq_zero c9,Polynomial.derivative_C]
   rw[← hu,Polynomial.derivative_mul,Polynomial.derivative_map,h0,Polynomial.map_zero,bM]
   simp
  have aH:∀ (q:Jas F),q≠0-> ∃ m r,q=p ^ m*r/\¬ p∣r:=by
   intro q hq0
   have hp_pos:0<p.natDegree:=by rw[bt];exact jV am
   have aw:∃ m:ℕ,¬ p ^ (m+1)∣q:=by
    refine ⟨q.natDegree,fun hd => ?_⟩
    have a_:=Polynomial.natDegree_le_of_dvd hd hq0
    rw[Polynomial.natDegree_pow] at a_;nlinarith
   let m:=Nat.find aw
   have bO:¬ p ^ (m+1)∣q:=Nat.find_spec aw
   have bK:p ^ m∣q:=by
    by_cases hm0:m=0
    ·rw[hm0,pow_zero];exact one_dvd _
    ·have bm:=Nat.find_min aw (show m-1 < m by omega)
     push Not at bm;rwa [show m-1+1=m by omega] at bm
   rcases bK with ⟨r,hr⟩
   refine ⟨m,r,hr,fun ⟨s,hs⟩ => bO ⟨s,?_⟩⟩
   rw[hr,hs,pow_succ];ring
  obtain ⟨e2,q2,aA,ap⟩:=aH f2 ai
  have he2_ev:e2 % 2=0:=jW ak aJ ba ai hf2_d e2 q2 aA ap
  obtain ⟨e1,q1,aL,aq⟩:=aH f1 al
  have av:p ^ (2*k+1)∣gPrim:=by
   refine (jJ ak (2*k+1)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rw[Polynomial.map_pow,aF]
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ab.dvd _) _
  have aD:¬ p ^ (2*k+2)∣gPrim:=by
   intro hd
   have bZ:pK ^ (2*k+2)∣pK ^ (2*k+1)*rK:=by
    rw[← aF]
    exact (pow_dvd_pow_of_dvd ab.symm.dvd _).trans (by
     rcases hd with ⟨s,hs⟩;exact ⟨s.map ι,by rw[hs,Polynomial.map_mul,Polynomial.map_pow]⟩)
   have aN:pK∣rK:=by
    rcases bZ with ⟨s,hs⟩
    have h1:pK ^ (2*k+1)*rK=pK ^ (2*k+1)*(pK*s):=by
     rw[hs,pow_succ];ring
    exact ⟨s,mul_left_cancel₀ (pow_ne_zero _ am.ne_zero) h1⟩
   exact aG aN
  have b9:2*k+1<=e1/\2*k+1<=e2:=by
   have aP:∀ (q r:Jas F) (e:ℕ),q=p ^ e*r-> ¬ p∣r->p ^ (2*k+1)∣q->2*k+1<=e:=by
    intro q r e hqr hnd hd
    by_contra bm
    have a_:e+1<=2*k+1:=by omega
    have bC:p ^ (e+1)∣p ^ e*r:=(pow_dvd_pow p a_).trans (hqr ▸ hd)
    rcases bC with ⟨s,hs⟩
    have h1:p ^ e*r=p ^ e*(p*s):=by rw[hs,pow_succ];ring
    exact hnd ⟨s,mul_left_cancel₀ (pow_ne_zero _ aZ) h1⟩
   exact ⟨aP f1 q1 e1 aL aq (av.trans (by rw[a9];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)),
       aP f2 q2 e2 aA ap (av.trans (by rw[a7];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))⟩
  have bx:e1=2*k+1:=by
   by_contra bN
   have h1:2*k+2<=e1:=by omega
   have h2:2*k+2<=e2:=by omega
   apply aD
   refine (jJ ak (2*k+2)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rw[Polynomial.map_pow]
   refine (EuclideanDomain.dvd_gcd ?_ ?_).trans a8.symm.dvd
   ·exact (pow_dvd_pow _ h1).trans (by
     dsimp[f1K];rw[aL,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
   ·exact (pow_dvd_pow _ h2).trans (by
     dsimp[f2K];rw[aA,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
  have bo:2*k+1<=e2:=b9.2
  have aI:p ^ e2∣ubi.dXBi f2:=by
   rw[aA,ubi.dXBi_mul,show e2=2*(e2/2) by omega,kA,zero_mul,zero_add]
   exact dvd_mul_right _ _
  have aO:p ^ (2*k+1)∣f1.derivative:=
   (pow_dvd_pow p bo).trans (hf1_d.symm ▸ aI)
  have aY:f1.derivative=p ^ (2*k)*p.derivative*q1+p ^ (2*k+1)*q1.derivative:=by
   rw[aL,bx,Polynomial.derivative_mul,Polynomial.derivative_pow]
   have hodd':((2*k+1:ℕ):Polynomial F)=1:=by
    rw[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,CharTwo.two_eq_zero,zero_mul,zero_add]
   have b7:((2*k+1:ℕ):Jas F)=1:=by rw[← map_natCast C,hodd',map_one]
   simp only[Polynomial.C_eq_natCast,b7,one_mul,show 2*k+1-1=2*k by omega]
  have aC:p ^ (2*k+1)∣p ^ (2*k)*p.derivative*q1:=by
   rcases aO with ⟨s,hs⟩
   refine ⟨s+q1.derivative,?_⟩
   have h:=congrArg (·+p ^ (2*k+1)*q1.derivative) (hs.symm.trans aY)
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
   linear_combination -h
  have aK:p∣p.derivative*q1:=by
   rcases aC with ⟨s,hs⟩
   have h1:p ^ (2*k)*(p.derivative*q1)=p ^ (2*k)*(p*s):=by
    rw[pow_succ] at hs;linear_combination hs
   exact ⟨s,mul_left_cancel₀ (pow_ne_zero _ aZ) h1⟩
  have aU:p.map ι∣(p.derivative).map ι*q1.map ι:=by
   rcases aK with ⟨s,hs⟩;exact ⟨s.map ι,by rw[← Polynomial.map_mul,hs,Polynomial.map_mul]⟩
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp aJ).dvd_or_dvd aU with hdvd_d|hdvd_q
  ·have a_:=Polynomial.natDegree_le_of_dvd hdvd_d ((Polynomial.map_ne_zero_iff hι).mpr ba)
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι] at a_
   have bm:=Polynomial.natDegree_derivative_lt (p:=p) (fun h0 =>
    ba (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C]))
   omega
  ·exact aq (ak.dvd_of_fraction_map_dvd_fraction_map hdvd_q)
 have bf:(C qX*gPrim).derivative=0:=by
  rw[Polynomial.derivative_mul,Polynomial.derivative_C,aM,zero_mul,mul_zero,add_zero]
 have bE:h2.derivative=0:=by
  have hd:=congrArg Polynomial.derivative a7
  rw[hf2_d,Polynomial.derivative_mul,bf,zero_mul,zero_add] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero (Polynomial.C_ne_zero.mpr ao) aB)
 have aX:gPrim∣ubi.dXBi gPrim*h2:=by
  have bW:(C qX*gPrim)*h1.derivative =
    (C qX.derivative*gPrim+C qX*ubi.dXBi gPrim)*h2 +
     (C qX*gPrim)*ubi.dXBi h2:=by
   have hL:f1.derivative=(C qX*gPrim)*h1.derivative:=by
    rw[a9,Polynomial.derivative_mul,bf,zero_mul,zero_add]
   have hR:ubi.dXBi f2 =
     (C qX.derivative*gPrim+C qX*ubi.dXBi gPrim)*h2 +
      (C qX*gPrim)*ubi.dXBi h2:=by
    rw[a7,ubi.dXBi_mul,ubi.dXBi_mul,jT]
   rw[← hL,← hR,hf1_d]
  have bj:gPrim∣C qX*(ubi.dXBi gPrim*h2):=by
   refine ⟨C qX*h1.derivative+C qX*ubi.dXBi h2+C qX.derivative*h2,?_⟩
   have h0:C qX*(ubi.dXBi gPrim*h2) +
     gPrim*(C qX*h1.derivative+C qX*ubi.dXBi h2+C qX.derivative*h2)=0:=by
    have hadd:=congrArg (·+(C qX*gPrim)*h1.derivative) bW
    rw[CharTwo.add_self_eq_zero] at hadd
    have h2z:∀ a:Jas F,a+a=0:=CharTwo.add_self_eq_zero
    linear_combination -hadd
   have aw:=congrArg (·+gPrim*(C qX*h1.derivative+C qX*ubi.dXBi h2+C qX.derivative*h2)) h0
   rw[zero_add,add_assoc,CharTwo.add_self_eq_zero,add_zero] at aw
   exact aw
  refine aj.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
  rcases bj with ⟨w,hw⟩
  have hqι:ι qX≠0:=fun h => ao (hι (h.trans (map_zero ι).symm))
  refine ⟨C (ι qX)⁻¹*w.map ι,?_⟩
  have hm:=congrArg (Polynomial.map ι) hw
  rw[Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C] at hm
  have hm':=congrArg (C (ι qX)⁻¹ * ·) hm
  simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ hqι,map_one,one_mul] at hm'
  change (ubi.dXBi gPrim*h2).map ι=gPrim.map ι*(C (ι qX)⁻¹*w.map ι)
  rw[Polynomial.map_mul,hm',Polynomial.map_mul];ring
 exact ⟨qX,gPrim,h1,h2,ao,aj,aB,bq,bu,
  a9,a7,bI,aM,bf,bE,Polynomial.natDegree_C_mul ao,
  uABJ aM,aX⟩
end
section
lemma j_ {gPrim:Jas F} (hg:gPrim≠0)
  (am:gPrim∣ubi.dXBi gPrim):ubi.dXBi gPrim=0:=by
 classical
 rcases am with ⟨c,hc⟩
 by_cases hc0:c=0
 ·rw[hc,hc0,mul_zero]
 ·exfalso
  have aj:c.natDegree=0:=by
   have h1:=uAVY gPrim
   rw[hc,Polynomial.natDegree_mul hg hc0] at h1;omega
  have al:c=C (c.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero aj
  have ab:c.coeff 0≠0:=fun h => hc0 (by rw[al,h,map_zero])
  have ak:gPrim.support.Nonempty:=Polynomial.support_nonempty.mpr hg
  obtain ⟨j0,ai,hj0_max⟩:=Finset.exists_max_image gPrim.support (fun j => (gPrim.coeff j).natDegree) ak
  have a9:gPrim.coeff j0≠0:=Polynomial.mem_support_iff.mp ai
  have a7:=congrArg (fun p:Jas F => p.coeff j0) hc
  rw[ubi.coeff_dXBi,al,Polynomial.coeff_mul_C] at a7
  have a8:(gPrim.coeff j0).derivative≠0:=by
   rw[a7];exact mul_ne_zero a9 ab
  have ap:=Polynomial.natDegree_derivative_lt (p:=gPrim.coeff j0) (fun h0 =>
   a8 (by rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C]))
  rw[a7,Polynomial.natDegree_mul a9 ab] at ap
  omega
theorem kQa {gPrim h1 h2:Jas F}
  (aw:gPrim.IsPrimitive) (a7:gPrim≠0) (hh1_ne:h1≠0) (ab:h2≠0)
  (aH:gPrim.derivative=0) (bf:h2.derivative=0)
  (bx:IsRelPrime (h1.map (algebraMap (Polynomial F) (RatFunc F)))
            (h2.map (algebraMap (Polynomial F) (RatFunc F))))
  (aB:gPrim∣ubi.dXBi gPrim*h2) :
  (h2.natDegree=0-> ∀ j i,(gPrim.coeff j).coeff i≠0->i % 2=0/\j % 2=0)/\
  (gPrim.natDegree=6->h2.natDegree=2 →
   (∀ j i,(gPrim.coeff j).coeff i≠0->i % 2=0/\j % 2=0)\/
   ∃ (uX:Polynomial F) (q g1:Jas F),
    uX≠0/\q.IsPrimitive/\q≠0/\g1≠0/\
    q.natDegree=2/\g1.natDegree=4/\
    q.derivative=0/\g1.derivative=0/\
    h2=C uX*q/\gPrim=q*g1/\
    IsRelPrime (h1.map (algebraMap (Polynomial F) (RatFunc F)))
          (q.map (algebraMap (Polynomial F) (RatFunc F)))):=by
 classical
 let ι:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 have ak:ubi.dXBi gPrim=0 →
   ∀ j i,(gPrim.coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  intro hdX0 j i hnz
  constructor
  ·by_contra hne
   exact hnz ((kPZ gPrim).mp hdX0 j i (by omega))
  ·by_contra hne
   have bJ:=(u1w gPrim).mp aH j (by omega)
   rw[bJ,Polynomial.coeff_zero] at hnz;exact hnz rfl
 constructor
 ·intro hh2_0
  have b7:h2=C (h2.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero hh2_0
  have aX:h2.coeff 0≠0:=fun h => ab (by rw[b7,h,map_zero])
  have aI:gPrim∣ubi.dXBi gPrim:=by
   refine aw.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) ?_
   rcases aB with ⟨w,hw⟩
   have hcι:ι (h2.coeff 0)≠0:=fun h => aX (hι (h.trans (map_zero ι).symm))
   refine ⟨C (ι (h2.coeff 0))⁻¹*w.map ι,?_⟩
   have hm:=congrArg (Polynomial.map ι) hw
   rw[Polynomial.map_mul,Polynomial.map_mul,b7,Polynomial.map_C] at hm
   have hm':=congrArg (· * C (ι (h2.coeff 0))⁻¹) hm
   simp only[mul_assoc,← map_mul,mul_inv_cancel₀ hcι,map_one,mul_one] at hm'
   change (ubi.dXBi gPrim).map ι=gPrim.map ι*(C (ι (h2.coeff 0))⁻¹*w.map ι)
   rw[hm'];ring
  exact ak (j_ a7 aI)
 ·intro hdg6 hh2_2
  let qK:Polynomial (RatFunc F):=EuclideanDomain.gcd (gPrim.map ι) (h2.map ι)
  have aM:qK≠0:=fun h0 => ((Polynomial.map_ne_zero_iff hι).mpr a7) (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨q,ao,aA,aU,aj⟩:=u4M qK aM
  have al:q∣gPrim:=
   ao.dvd_of_fraction_map_dvd_fraction_map (aj.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))
  have a9:q∣h2:=
   ao.dvd_of_fraction_map_dvd_fraction_map (aj.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
  have aR:q.derivative=0:=by
   by_contra hqd
   have bm:(q.map ι).derivative≠0:=by
    rw[Polynomial.derivative_map];exact (Polynomial.map_ne_zero_iff hι).mpr hqd
   obtain ⟨pK,rK,k,ai,bl,aF,aC⟩:=
    jZ (q.map ι).natDegree (q.map ι) le_rfl bm
   obtain ⟨p,am,aQ,aT,a8⟩:=u4M pK ai.ne_zero
   have aG:Irreducible (p.map ι):=a8.irreducible_iff.mpr ai
   have a_:p.derivative≠0:=by
    intro h0;apply bl
    obtain ⟨u,hu⟩:=a8
    have bu:(u:Polynomial (RatFunc F)).derivative=0:=by
     rw[Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit),Polynomial.derivative_C]
    rw[← hu,Polynomial.derivative_mul,Polynomial.derivative_map,h0,Polynomial.map_zero,bu];simp
   have aD:∀ (f:Jas F),f≠0-> ∃ m r,f=p ^ m*r/\¬ p∣r:=by
    intro f hf0
    have hp_pos:0<p.natDegree:=by rw[aT];exact jV ai
    have aS:∃ m:ℕ,¬ p ^ (m+1)∣f:=⟨f.natDegree,fun hd => by
     have bI:=Polynomial.natDegree_le_of_dvd hd hf0;rw[Polynomial.natDegree_pow] at bI;nlinarith⟩
    let m:=Nat.find aS
    have bA:¬ p ^ (m+1)∣f:=Nat.find_spec aS
    have bt:p ^ m∣f:=by
     by_cases hm0:m=0
     ·rw[hm0,pow_zero];exact one_dvd _
     ·have aV:=Nat.find_min aS (show m-1 < m by omega)
      push Not at aV;rwa [show m-1+1=m by omega] at aV
    rcases bt with ⟨r,hr⟩
    exact ⟨m,r,hr,fun ⟨s,hs⟩ => bA ⟨s,by rw[hr,hs,pow_succ];ring⟩⟩
   obtain ⟨e1,r1,aK,aq⟩:=aD gPrim a7
   obtain ⟨e2,r2,aJ,ap⟩:=aD h2 ab
   have he1_ev:=jW am aG a_ a7 aH e1 r1 aK aq
   have he2_ev:=jW am aG a_ ab bf e2 r2 aJ ap
   have av:p ^ (2*k+1)∣q:=
    (jJ am (2*k+1)).dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F) (by
     rw[Polynomial.map_pow,aF];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd a8.dvd _) _)
   have ba:2*k+1<=e1:=by
    by_contra aV
    have be:p ^ (e1+1)∣p ^ e1*r1:=(pow_dvd_pow p (by omega)).trans (aK ▸ av.trans al)
    rcases be with ⟨s,hs⟩
    exact aq ⟨s,mul_left_cancel₀ (pow_ne_zero _ aQ) (by rw[hs,pow_succ];ring)⟩
   have b9:2*k+1<=e2:=by
    by_contra aV
    have bK:p ^ (e2+1)∣p ^ e2*r2:=(pow_dvd_pow p (by omega)).trans (aJ ▸ av.trans a9)
    rcases bK with ⟨s,hs⟩
    exact ap ⟨s,mul_left_cancel₀ (pow_ne_zero _ aQ) (by rw[hs,pow_succ];ring)⟩
   have ba':2*k+2<=e1:=by omega
   have b9':2*k+2<=e2:=by omega
   have bG:pK ^ (2*k+2)∣pK ^ (2*k+1)*rK:=by
    rw[← aF]
    refine (pow_dvd_pow_of_dvd a8.symm.dvd _).trans ((EuclideanDomain.dvd_gcd ?_ ?_).trans aj.symm.dvd)
    ·exact (pow_dvd_pow _ ba').trans (by rw[aK,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
    ·exact (pow_dvd_pow _ b9').trans (by rw[aJ,Polynomial.map_mul,Polynomial.map_pow];exact dvd_mul_right _ _)
   rcases bG with ⟨s,hs⟩
   exact aC ⟨s,mul_left_cancel₀ (pow_ne_zero _ ai.ne_zero) (by rw[hs,pow_succ];ring)⟩
  have hq_ev:q.natDegree % 2=0:=uABJ aR
  have hq_le2:q.natDegree<=2:=(Polynomial.natDegree_le_of_dvd a9 ab).trans (le_of_eq hh2_2)
  rcases (show q.natDegree=0\/q.natDegree=2 by omega) with hq0|hq2
  ·
   left
   have bH:IsUnit qK:=Polynomial.isUnit_iff_degree_eq_zero.mpr (by
    rw[Polynomial.degree_eq_natDegree aM,← aU,hq0];rfl)
   have hcop:IsCoprime (gPrim.map ι) (h2.map ι):=by
    obtain ⟨u,hu⟩:=bH
    refine ⟨EuclideanDomain.gcdA (gPrim.map ι) (h2.map ι) * ↑u⁻¹,
        EuclideanDomain.gcdB (gPrim.map ι) (h2.map ι) * ↑u⁻¹,?_⟩
    have aP:=EuclideanDomain.gcd_eq_gcd_ab (gPrim.map ι) (h2.map ι)
    change qK=_ at aP;rw[← hu] at aP
    calc
     EuclideanDomain.gcdA (gPrim.map ι) (h2.map ι) * ↑u⁻¹*gPrim.map ι +
       EuclideanDomain.gcdB (gPrim.map ι) (h2.map ι) * ↑u⁻¹*h2.map ι
      = (gPrim.map ι*EuclideanDomain.gcdA (gPrim.map ι) (h2.map ι) +
        h2.map ι*EuclideanDomain.gcdB (gPrim.map ι) (h2.map ι)) * ↑u⁻¹:=by ring
     _=↑u * ↑u⁻¹:=by rw[← aP]
     _=1:=Units.mul_inv u
   have bo:gPrim.map ι∣(ubi.dXBi gPrim).map ι:=by
    refine hcop.dvd_of_dvd_mul_right ?_
    rcases aB with ⟨w,hw⟩
    exact ⟨w.map ι,by rw[← Polynomial.map_mul,hw,Polynomial.map_mul]⟩
   exact ak (j_ a7 (aw.dvd_of_fraction_map_dvd_fraction_map bo))
  ·
   right
   rcases al with ⟨g1,hg1_eq⟩
   rcases a9 with ⟨uPoly,hu_eq⟩
   have aL:g1≠0:=fun h0 => a7 (by rw[hg1_eq,h0,mul_zero])
   have aN:uPoly≠0:=fun h0 => ab (by rw[hu_eq,h0,mul_zero])
   have aO:g1.natDegree=4:=by
    have h:=congrArg Polynomial.natDegree hg1_eq
    rw[hdg6,Polynomial.natDegree_mul aA aL,hq2] at h;omega
   have aY:uPoly.natDegree=0:=by
    have h:=congrArg Polynomial.natDegree hu_eq
    rw[hh2_2,Polynomial.natDegree_mul aA aN,hq2] at h;omega
   have bq:uPoly=C (uPoly.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero aY
   have aW:uPoly.coeff 0≠0:=fun h => aN (by rw[bq,h,map_zero])
   have bj:g1.derivative=0:=by
    have hd:=congrArg Polynomial.derivative hg1_eq
    rw[aH,Polynomial.derivative_mul,aR,zero_mul,zero_add] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left aA
   have aZ:IsRelPrime (h1.map ι) (q.map ι):=by
    intro d be hdq
    exact bx be (hdq.trans (by rw[hu_eq,Polynomial.map_mul];exact dvd_mul_right _ _))
   exact ⟨uPoly.coeff 0,q,g1,aW,ao,aA,aL,hq2,aO,aR,bj,
    by conv_lhs => rw[hu_eq,bq,mul_comm],hg1_eq,aZ⟩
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
open ubx udo ucq
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
theorem u9F (wY s:ℕ) (hwY:2<=wY):udw wY 0 s=1:=by
 unfold udw
 rw[Finset.sum_eq_single 0]
 ·rw[Finset.sum_eq_single 0]
  ·simp
  ·intro r hr hne
   have a7:r=1:=by have:=Finset.mem_range.mp hr;omega
   subst a7;simp only[zero_mul,one_mul,zero_add]
   split_ifs with h1 h2
   ·omega
   ·rfl
   ·rfl
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro k hk hne
  apply Finset.sum_eq_zero;intro r _
  have hpos:0<k*(wY-1)+r*wY:=by
   have:0<k*(wY-1):=Nat.mul_pos (Nat.pos_of_ne_zero hne) (by omega)
   omega
  dsimp only
  split_ifs with h1 h2
  ·omega
  ·rfl
  ·rfl
 ·intro h;exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h
theorem kQk (wY:ℕ) (W_q:ℚ) (s:ℕ) (ai:0<wY) :
  (1:ℚ)<=uqX wY W_q s:=by
 have hwQ:(0:ℚ)<(wY:ℚ):=by exact_mod_cast ai
 have a7:∀ k r:ℕ,(0:ℚ)<=
   if k+r<=s then
    let u:=W_q-((k*(wY-1)+r*wY:ℕ):ℚ)
    let u1:=max 0 (u+(wY:ℚ))
    let u0:=max 0 u
    u1*u1/(8*(wY:ℚ))+u0/(2*(wY:ℚ))+1
   else 0:=by
  intro k r
  split_ifs
  ·have h1:(0:ℚ)<=max 0 (W_q-((k*(wY-1)+r*wY:ℕ):ℚ)+(wY:ℚ)):=le_max_left _ _
   have h0:(0:ℚ)<=max 0 (W_q-((k*(wY-1)+r*wY:ℕ):ℚ)):=le_max_left _ _
   positivity
  ·exact le_rfl
 unfold uqX
 have a9:(0:ℕ)∈Finset.range (s+1):=Finset.mem_range.mpr (Nat.succ_pos s)
 have a8:(0:ℕ)∈Finset.range 2:=Finset.mem_range.mpr (by omega)
 have ab:(1:ℚ)<= ∑ r∈Finset.range 2,
   if 0+r<=s then
    let u:=W_q-((0*(wY-1)+r*wY:ℕ):ℚ)
    let u1:=max 0 (u+(wY:ℚ))
    let u0:=max 0 u
    u1*u1/(8*(wY:ℚ))+u0/(2*(wY:ℚ))+1
   else 0:=by
  calc
   (1:ℚ)
    <=(if 0+0<=s then
      let u:=W_q-((0*(wY-1)+0*wY:ℕ):ℚ)
      let u1:=max 0 (u+(wY:ℚ))
      let u0:=max 0 u
      u1*u1/(8*(wY:ℚ))+u0/(2*(wY:ℚ))+1
     else 0):=by
     simp only[Nat.add_zero,Nat.zero_le,↓reduceIte]
     have h1:(0:ℚ)<=max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ)):=le_max_left _ _
     have h0:(0:ℚ)<=max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ)):=le_max_left _ _
     have hsq:(0:ℚ)<=max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ)) *
       max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ)+(wY:ℚ))/(8*(wY:ℚ)):=by positivity
     have hlin:(0:ℚ)<=max 0 (W_q-((0*(wY-1)+0*wY:ℕ):ℚ))/(2*(wY:ℚ)):=by positivity
     linarith
   _<=_:=Finset.single_le_sum (fun r _ => a7 0 r) a8
 exact ab.trans (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun r _ => a7 k r) a9)
theorem uACd (wY s:ℕ) (a7:0<wY) {W1 W2:ℕ} (h:W1<=W2) :
  udw wY W1 s<=udw wY W2 s:=by
 rw[← u6Q wY W1 s a7,← u6Q wY W2 s a7]
 apply Finset.card_le_card
 intro ⟨k,r,b,a⟩ he
 have hm:=(uew wY W1 s a7 k r b a).mp he
 exact (uew wY W2 s a7 k r b a).mpr ⟨hm.1,hm.2.1,hm.2.2.trans h⟩
theorem uAna (wY W s:ℕ) (a8:0<wY) :
  JR0 wY W s<=(udw wY W s-1)*(W/wY):=by
 unfold JR0
 have a7:(0,0,0,0)∈ulV wY W s:=
  (uew wY W s a8 0 0 0 0).mpr ⟨by omega,by omega,by simp⟩
 rw[← Finset.add_sum_erase _ _ a7]
 simp only[Nat.mul_zero,Nat.add_zero,zero_add]
 calc
  ∑ e∈(ulV wY W s).erase (0,0,0,0),(2*e.2.2.1+e.2.1)
   <= ∑ _e∈(ulV wY W s).erase (0,0,0,0),(W/wY):=by
    apply Finset.sum_le_sum;intro ⟨k,r,b,a⟩ he
    have hm:=(uew wY W s a8 k r b a).mp (Finset.mem_of_mem_erase he)
    have hmul:(2*b+r)*wY<=W:=by nlinarith [hm.2.2]
    exact (Nat.le_div_iff_mul_le a8).mpr hmul
  _=((ulV wY W s).erase (0,0,0,0)).card*(W/wY):=by
    rw[Finset.sum_const,smul_eq_mul]
  _=(udw wY W s-1)*(W/wY):=by
    rw[Finset.card_erase_of_mem a7,u6Q wY W s a8]
theorem uAeC {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι ->Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (ba:2<=wY) (hd:d<=s) (hW:W<W_F) (hDZ:D_ZF<=D_Z')
  (aI:dy*(W/wY)<=D_Z')
  (hy:∀ i,(y i).natDegree<=dy)
  (f_coord:Jsx wY W_F d->Polynomial F)
  (aN:wYZ dy (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)<=D_ZF)
  (b7:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)≠0)
  (aP:wdeg wY (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (k:ι -> ℕ)
  (ab:∀ i,
   let Fi:= ∑ e:Jsx wY W_F d,JQF (f_coord e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->JsG Fi (k i)/\∃ p q,p+q=k i/\JQK Fi p q≠0))
  (aw :
   Fintype.card ι*Jcl m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,Jcl (m-k i) (s-d))*(D_Z' - D_ZF+1)) :
  ∃ G:Jf9 (Polynomial F),
   G≠0/\JfU G=0/\G.natDegree<=s/\wdeg wY G<=W/\
   wYZ dy G<=D_Z'/\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=D_Z')/\
   (¬ ∃ Q':Jf9 (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q')/\
   (∀ (A:ℕ),W<2*A*m-> ∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY →
    ∀ (Az:Finset ι),A<=Az.card →
    (∀ i∈Az,P.eval (x i)=(y i).eval z) →
    Jsy (ubu (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1) z) P=0 →
    Jsy (ubu G z) P=0)/\
   (∃ (g_coord:Jsx wY W s->Polynomial F)
     (v_coord:∀ i:ι,Jsr (m-k i) (s-d)->Polynomial F),
    G = ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1/\
    ∀ i:ι,JsG
     ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (v_coord i b)*udE b.1)) m):=by
 classical
 have aj:1<=wY:=by omega
 have a7:0<wY:=by omega
 let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1
 let alg:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let liftC:Jf9 (Polynomial F) →+* Jf9 (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 let cap (e:Jsx wY W s):ℕ:=D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have ap:∀ e:Jsx wY W s,dy*(2*e.1.2.2.1+e.1.2.1)<=dy*(W/wY):=by
  intro ⟨⟨k',r,b,a⟩,he⟩
  have a9:=(uew wY W s a7 k' r b a).mp he
  have h1:(2*b+r)*wY<=W:=by nlinarith [a9.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le a7).mpr h1)
 let I_G:=Σ e:Jsx wY W s,Fin (cap e)
 let I_V:=(Σ i:ι,Jsr (m-k i) (s-d)) × Fin (D_Z' - D_ZF+1)
 let I_all:=I_G ⊕ I_V
 let J_all:=ι × Jsr m s × Fin (D_Z'+1)
 let gPoly (u:I_all->F) (e:Jsx wY W s):Polynomial F:=
  ∑ t:Fin (cap e),Polynomial.C (u (Sum.inl ⟨e,t⟩))*(Polynomial.X:Polynomial F) ^ t.val
 let vPoly (u:I_all->F) (i:ι) (b:Jsr (m-k i) (s-d)):Polynomial F:=
  ∑ t:Fin (D_Z' - D_ZF+1),Polynomial.C (u (Sum.inr (⟨i,b⟩,t)))*(Polynomial.X:Polynomial F) ^ t.val
 let L:(I_all->F) →ₗ[F] (J_all->F):=
  {toFun:=fun u j =>
    let (i,idx,t):=j
    ((∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
     (∑ b:Jsr (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (u1+u2) e=gPoly u1 e+gPoly u2 e:=fun e => by
     dsimp[gPoly];simp[add_mul,Finset.sum_add_distrib]
    have hv:∀ b,vPoly (u1+u2) i b=vPoly u1 i b+vPoly u2 i b:=fun b => by
     dsimp[vPoly];simp[add_mul,Finset.sum_add_distrib]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (a • u) e=C a*gPoly u e:=fun e => by
     dsimp[gPoly];simp[Finset.mul_sum,mul_assoc]
    have hv:∀ b,vPoly (a • u) i b=C a*vPoly u i b:=fun b => by
     dsimp[vPoly];simp[Finset.mul_sum,mul_assoc]
    simp only[hg,hv,mul_assoc,← Finset.mul_sum,← mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply] }
 have aT:Fintype.card J_all<Fintype.card I_all:=by
  have a_:W-W_F=0:=by omega
  rw[a_,u9F wY (s-d) ba] at aw
  have hv_ge1:1<=udw wY W s:=by
   have:=uACd wY s a7 (Nat.zero_le W)
   rwa [u9F wY s ba] at this
  have hIG_eq:Fintype.card I_G+dy*JR0 wY W s=udw wY W s*(D_Z'+1):=by
   have h1:Fintype.card I_G = ∑ e:Jsx wY W s,(D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)):=by
    simp only[I_G,Fintype.card_sigma,Fintype.card_fin,cap]
   have h2:dy*JR0 wY W s = ∑ e:Jsx wY W s,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold JR0;rw[Finset.mul_sum]
    symm
    exact Finset.sum_attach (ulV wY W s) (fun e => dy*(2*e.2.2.1+e.2.1))
   rw[h1,h2,← Finset.sum_add_distrib]
   have aX:∀ e:Jsx wY W s,
     (D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1))+dy*(2*e.1.2.2.1+e.1.2.1)=D_Z'+1:=by
    intro e;have:=(ap e).trans aI;omega
   simp_rw[aX,Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W s a7]
  have hyw_le:dy*JR0 wY W s<=dy*(udw wY W s-1)*(W/wY):=by
   have:=Nat.mul_le_mul_left dy (uAna wY W s a7)
   calc
    dy*JR0 wY W s<=dy*((udw wY W s-1)*(W/wY)):=this
    _=dy*(udw wY W s-1)*(W/wY):=by ring
  have hIG_ge:(udw wY W s-1)*(D_Z'+1)<=
    Fintype.card I_G+dy*(udw wY W s-1)*(W/wY):=by
   have h1:(udw wY W s-1)*(D_Z'+1)<=udw wY W s*(D_Z'+1):=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   omega
  simp only[I_all,I_V,J_all,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  have hJ:Fintype.card ι*(Jcl m s*(D_Z'+1))=Fintype.card ι*Jcl m s*(D_Z'+1):=by ring
  omega
 obtain ⟨u,aU,bG⟩:=JXR L aT
 let G:Jf9 (Polynomial F):= ∑ e:Jsx wY W s,cC (gPoly u e)*ucS e.1
 have aq:∀ e:Jsx wY W s,(gPoly u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_Z':=by
  intro e
  have bD:=(ap e).trans aI
  have hdeg:(gPoly u e).natDegree<=D_Z' - dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[gPoly]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
   have ht:=t.isLt;dsimp[cap] at ht
   exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have al:=JXU a7 f_coord aN
 have a8:∀ i:ι,
   JsG ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) m:=by
  intro i
  have aA:∀ idx:Jsr m s,
    (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
    (∑ b:Jsr (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)=0:=by
   intro idx
   have aV:(∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx).natDegree<=D_Z':=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => natDegree_mul_le.trans ?_)
    have h1:=aq e
    have h2:=J_1 aj (x i) (y i) (hy i) e idx
    omega
   have hdeg2:(∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx).natDegree<=D_Z':=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b _ => natDegree_mul_le.trans ?_)
    have hv:(vPoly u i b).natDegree<=D_Z' - D_ZF:=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have hnf:=yIt aj (x i) (y i) (hy i) f_coord al b.1 idx
    omega
   have hdeg:=(natDegree_sub_le _ _).trans (max_le aV hdeg2)
   ext t;rw[coeff_zero]
   by_cases ht:t<D_Z'+1
   ·exact congrFun bG (i,idx,⟨t,ht⟩)
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:JsG ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
    ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) *
     udE idx.1) m:=by
   have aC:(∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
     ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) *
      udE idx.1 =
     ∑ e:Jsx wY W s,JQF (gPoly u e) *
      (udF (C (x i)) (y i) e.1 -
       ∑ idx:Jsr m s,JQF (ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1):=by
    simp_rw[JQF,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=JsD (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    have aW:∀ a b c:JsD (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c =>
     eq_sub_of_add_eq (G:=JsD (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[aW];congr 1
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[aC];apply upx;intro e _
   have a9:=(uew wY W s a7 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 a9.1 a9.2.1)
  have h2:JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) -
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1) m:=by
   have aC:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
     (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) -
     ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
      vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1 =
     ∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b) *
      ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1)*udE b.1 -
       ∑ idx:Jsr m s,JQF (uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1):=by
    have bC:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) =
      ∑ b:Jsr (m-k i) (s-d),
       (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
       (JQF (vPoly u i b)*udE b.1):=Finset.mul_sum _ _ _
    have bE:(∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
       vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1) =
      ∑ b:Jsr (m-k i) (s-d),∑ idx:Jsr m s,
       JQF (vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1:=by
     trans ∑ idx:Jsr m s,∑ b:Jsr (m-k i) (s-d),
       JQF (vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1
     ·apply Finset.sum_congr rfl;intro idx _;unfold JQF;simp only[map_sum,Finset.sum_mul]
     ·exact Finset.sum_comm
    rw[bC,bE,← Finset.sum_sub_distrib (G:=JsD (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    have aW:∀ a b' c:JsD (Polynomial F),a*(b' - c)=a*b' - a*c:=fun a b' c =>
     eq_sub_of_add_eq (G:=JsD (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[aW]
    refine congrArg₂ (· - ·) (by rw[← mul_assoc,mul_comm _ (JQF (vPoly u i b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    unfold JQF;simp only[map_mul,mul_assoc]
   rw[aC];apply upx;intro b _
   have hb:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
   simpa using ulc (unY _)
    (JXS a7 hd (C (x i)) (y i) f_coord b.1 hb)
  have aL:(∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,
    gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1) =
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1:=by
   apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (aA idx)]
  have aS:=uxQ h1 h2
  rwa [aL,sub_sub_sub_cancel_right] at aS
 have aR:G≠0:=by
  intro hG0
  have be:∀ e:Jsx wY W s,gPoly u e=0:=by
   intro ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s a7 k' r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl|rfl
   ·have h:=congrArg (fun P:Jf9 (Polynomial F) => ((P.coeff k').coeff (2*b)).coeff (2*a)) hG0
    dsimp only[G] at h;rw[uha a7,coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:Jf9 (Polynomial F) => ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hG0
    dsimp only[G] at h;rw[uha a7,coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have bA:∀ i:ι,∀ b:Jsr (m-k i) (s-d),vPoly u i b=0:=by
   intro i
   by_cases hkm:k i < m
   ·have aQ:=a8 i
    simp only[be,JQF,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at aQ
    have hneg:JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) m:=by
     intro p q hpq;have:=aQ p q hpq
     unfold JQK at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact (sub_eq_zero.mp this).symm
    have aZ:JsG (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) (m-k i):=by
     by_contra hnot
     have aF:=(ab i).2 hkm
     have aK:=JXX aF.1 aF.2 hnot
     rw[Nat.add_sub_cancel' (le_of_lt hkm)] at aK
     exact aK hneg
    exact u4l (m-k i) (s-d) (vPoly u i) aZ
   ·intro b;exfalso
    have bD:=(ab i).1
    have h0:m-k i=0:=by omega
    have hlt:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).2.1
    omega
  apply aU;funext x'
  rcases x' with ⟨e,t⟩|⟨⟨i,b⟩,t⟩
  ·have hc:=be e;dsimp only[gPoly] at hc
   have ht:=congrArg (fun p:Polynomial F => p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ hne;have:t'.val≠t.val:=fun h => hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·have hc:=bA i b;dsimp only[vPoly] at hc
   have ht:=congrArg (fun p:Polynomial F => p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ hne;have:t'.val≠t.val:=fun h => hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
 have ai:JfU G=0/\G.natDegree<=s/\wdeg wY G<=W:=by
  refine (upr aj G).mpr ⟨gPoly u,rfl,?_⟩
  intro c' hc';funext ⟨⟨k',r,b,a⟩,he⟩
  have hr:=((uew wY W s a7 k' r b a).mp he).1
  rcases (show r=0\/r=1 by omega) with rfl|rfl
  ·have h:=congrArg (fun P:Jf9 (Polynomial F) => ((P.coeff k').coeff (2*b)).coeff (2*a)) hc'
   dsimp only[G] at h;rw[uha a7,uha a7] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:Jf9 (Polynomial F) => ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[G] at h;rw[uha a7,uha a7] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have bf:wYZ dy G<=D_Z':=u9H a7 (gPoly u) (fun e _ => aq e)
 refine ⟨G,aR,ai.1,ai.2.1,ai.2.2,bf,unG bf,?_,?_,⟨gPoly u,vPoly u,rfl,a8⟩⟩
 ·
  rintro ⟨Q',hQ'0⟩
  have hQ':liftC G=liftC Fpoly*Q':=hQ'0
  have aJ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
  have av:liftC G≠0:=by
   intro h0;apply aR
   refine Polynomial.ext fun k' => Polynomial.ext fun j' => Polynomial.ext fun i' => ?_
   have h:=congrArg (fun P:Jf9 (RatFunc F) => ((P.coeff k').coeff j').coeff i') h0
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact aJ (by simp only[coeff_zero,map_zero];exact h)
  have aB:liftC Fpoly≠0:=by
   intro h0;apply b7
   refine Polynomial.ext fun k' => Polynomial.ext fun j' => Polynomial.ext fun i' => ?_
   have h:=congrArg (fun P:Jf9 (RatFunc F) => ((P.coeff k').coeff j').coeff i') h0
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact aJ (by simp only[coeff_zero,map_zero];exact h)
  have hQ'ne:Q'≠0:=by intro h0;rw[h0,mul_zero] at hQ';exact av hQ'
  have hGw_rat:wdeg wY (liftC G)<=W:=by
   rw[ug4];intro k' j' i' hnz
   simp only[liftC,coe_mapRingHom,coeff_map] at hnz
   have hnz':((G.coeff k').coeff j').coeff i'≠0:=fun h0 => hnz (by rw[h0,map_zero])
   exact (ug4 wY W G).mp ai.2.2 k' j' i' hnz'
  have hFw_rat:W_F<=wdeg wY (liftC Fpoly):=by
   rw[← aP,ug4];intro k' j' i' hnz
   have hnz':(((liftC Fpoly).coeff k').coeff j').coeff i'≠0:=by
    simp only[liftC,coe_mapRingHom,coeff_map];intro h0;exact hnz (aJ (by rw[map_zero];exact h0))
   exact (ug4 wY (wdeg wY (liftC Fpoly)) (liftC Fpoly)).mp le_rfl k' j' i' hnz'
  have hmul:=wdeg_mul wY aB hQ'ne
  rw[← hQ'] at hmul
  omega
 ·
  intro A' hWlt z P hP Az hAz hagree hFvan
  by_contra hGvan
  let E:=Jsy (ubu G z) P
  have am:∀ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m)∣E:=by
   intro i hi
   have aM:=u9B (a8 i) z
   have bl:=JY1 (x i) ((y i).eval z) P (hagree i hi) aM
   have bB:JQW (x i) ((y i).eval z) P
     (JQN ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) z)=E:=by
    have hsub:JQN ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) z =
      JQN (∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z -
      JQN (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z *
      JQN (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) z:=by
     rw[← usr]
     exact eq_sub_of_add_eq (G:=JsD F)
      (by rw[← JY2,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[hsub,map_sub,map_mul]
    have b9:JQW (x i) ((y i).eval z) P
      (JQN (∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z)=E:=by
     dsimp only[E,G]
     rw[show JQN (∑ e:Jsx wY W s,_) z = ∑ e:Jsx wY W s,
        JQN (JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z
        from by unfold JQN;simp[Polynomial.map_sum],
       show ubu (∑ e:Jsx wY W s,_) z = ∑ e:Jsx wY W s,
        ubu (cC (gPoly u e)*ucS e.1) z
        from by unfold ubu;simp[Polynomial.map_sum],
       map_sum,u4J]
     apply Finset.sum_congr rfl;intro e _
     rw[usr,uwo,uya,map_mul,uwm,
      u4K,
      show ubu (_*_) z=ubu (cC (gPoly u e)) z*ubu (ucS e.1) z
       from by unfold ubu;simp[Polynomial.map_mul],
      utc,utd,upN,u4I]
    have bm:JQW (x i) ((y i).eval z) P
      (JQN (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z)=0:=by
     rw[show JQN (∑ e1:Jsx wY W_F d,_) z = ∑ e1:Jsx wY W_F d,
        JQN (JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z
        from by unfold JQN;simp[Polynomial.map_sum],map_sum]
     trans Jsy (ubu Fpoly z) P
     ·dsimp only[Fpoly]
      rw[show ubu (∑ e1:Jsx wY W_F d,_) z = ∑ e1:Jsx wY W_F d,
         ubu (cC (f_coord e1)*ucS e1.1) z
         from by unfold ubu;simp[Polynomial.map_sum],u4J]
      apply Finset.sum_congr rfl;intro e1 _
      rw[usr,uwo,uya,map_mul,uwm,
       u4K,
       show ubu (_*_) z=ubu (cC (f_coord e1)) z*ubu (ucS e1.1) z
        from by unfold ubu;simp[Polynomial.map_mul],
       utc,utd,upN,u4I]
     ·exact hFvan
    rw[b9,bm,zero_mul,sub_zero]
   rwa [bB] at bl
  have ak:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   ·intro i _ j _ hij
    apply IsCoprime.pow
    have aY:x i≠x j:=fun h => hij (x.injective h)
    refine ⟨Polynomial.C (x j-x i)⁻¹,-Polynomial.C (x j-x i)⁻¹,?_⟩
    have hne':x j-x i≠0:=sub_ne_zero.mpr aY.symm
    calc
     Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x i)) +
       -Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x j))
      = Polynomial.C (x j-x i)⁻¹*Polynomial.C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[← map_mul,inv_mul_cancel₀ hne',map_one]
   ·exact am
  have ao:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have aH:Az.card*(2*m)<=E.natDegree:=by
   rw[← ao];exact natDegree_le_of_dvd ak hGvan
  have aO:E.natDegree<=W:=by
   apply uy6 wY W aj _ P hP
   rw[ug4];intro k' j' i' hnz
   have a9:ubu G z = ∑ e:Jsx wY W s,cC ((gPoly u e).eval z)*ucS e.1:=by
    dsimp only[G];unfold ubu;simp only[Polynomial.map_sum,Polynomial.map_mul]
    apply Finset.sum_congr rfl;intro e _
    change ubu (cC (gPoly u e)) z*ubu (ucS e.1) z=_
    rw[utc,utd]
   rw[a9,uha a7] at hnz
   by_cases h00:j' % 2=0/\i' % 2=0
   ·simp only[h00,and_self,↓reduceIte] at hnz
    split_ifs at hnz with hm1
    ·have hw:=((uew wY W s a7 _ _ _ _).mp hm1).2.2
     have aG:2*(j'/2)=j':=by omega
     have aD:2*(i'/2)=i':=by omega
     nlinarith only[hw,aG,aD]
    ·exact absurd rfl hnz
   ·simp only[h00,↓reduceIte] at hnz
    by_cases h10:j' % 2=1/\i' % 2=0
    ·simp only[h10,and_self,↓reduceIte] at hnz
     split_ifs at hnz with hm2
     ·have hw:=((uew wY W s a7 _ _ _ _).mp hm2).2.2
      have aG:2*(j'/2)+1=j':=by omega
      have aD:2*(i'/2)=i':=by omega
      nlinarith only[hw,aG,aD]
     ·exact absurd rfl hnz
    ·simp only[h10,↓reduceIte] at hnz
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     ·simp only[h01,and_self,↓reduceIte] at hnz
      split_ifs at hnz with hm3
      ·have hw:=((uew wY W s a7 _ _ _ _).mp hm3).2.2
       have aG:2*(j'/2)=j':=by omega
       have aD:2*(i'/2)+1=i':=by omega
       have bF:(k' - 1)*(wY-1)+1*wY=k'*(wY-1)+1:=by zify [aj,h01.2.2];ring
       nlinarith only[hw,aG,aD,bF]
      ·exact absurd rfl hnz
     ·simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
  nlinarith only[hWlt,hAz,aH,aO]
end
section
theorem uAeB {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι ->Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (am:2<=wY) (hd:d<=s) (al:D_ZF<=D_Z')
  (ai:dy*(W/wY)<=D_Z')
  (hy:∀ i,(y i).natDegree<=dy)
  (f_coord:Jsx wY W_F d->Polynomial F)
  (ab:wYZ dy (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)<=D_ZF)
  (aj:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)≠0)
  (ak:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).natDegree=d)
  (a9:wdeg wY (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (k:ι -> ℕ)
  (a7:∀ i,
   let Fi:= ∑ e:Jsx wY W_F d,JQF (f_coord e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->JsG Fi (k i)/\∃ p q,p+q=k i/\JQK Fi p q≠0))
  (a8 :
   Fintype.card ι*Jcl m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,Jcl (m-k i) (s-d))*(D_Z' - D_ZF+1)) :
  ∃ G:Jf9 (Polynomial F),
   G≠0/\JfU G=0/\G.natDegree<=s/\wdeg wY G<=W/\
   wYZ dy G<=D_Z'/\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=D_Z')/\
   (¬ ∃ Q':Jf9 (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q')/\
   (∀ (A:ℕ),W<2*A*m-> ∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY →
    ∀ (Az:Finset ι),A<=Az.card →
    (∀ i∈Az,P.eval (x i)=(y i).eval z) →
    Jsy (ubu (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1) z) P=0 →
    Jsy (ubu G z) P=0)/\
   (∃ (g_coord:Jsx wY W s->Polynomial F)
     (v_coord:∀ i:ι,Jsr (m-k i) (s-d)->Polynomial F),
    G = ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1/\
    ∀ i:ι,JsG
     ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (v_coord i b)*udE b.1)) m):=by
 by_cases hW:W_F<=W
 ·exact yQp x y (by omega) hd hW al ai hy f_coord ab
   aj ak a9 k a7 a8
 ·exact uAeC x y am hd (by omega) al ai hy f_coord ab
   aj a9 k a7 a8
lemma kQb {W_F cHiNum cHiDen:ℕ} (a7:0<cHiDen)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ)) :
  W_F<=kgJ (cHiNum*wY) cHiDen:=by
 have a9:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have a8:(0:ℚ)<(cHiDen:ℚ):=by exact_mod_cast a7
 have ab:(W_F:ℚ)*(cHiDen:ℚ)<=(cHiNum:ℚ)*(wY:ℚ):=by
  have:=(div_le_div_iff₀ a9 a8).mp hWF_hi
  linarith
 have hmulN:W_F*cHiDen<=cHiNum*wY:=by exact_mod_cast ab
 unfold kgJ
 have h1:W_F*cHiDen<=(cHiNum*wY+cHiDen-1):=by omega
 have h2:W_F<=(cHiNum*wY+cHiDen-1)/cHiDen:=
  (Nat.le_div_iff_mul_le a7).mpr h1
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
open Polynomial ubi ubw umb
open ucn ukp usf ubx udo
open uke
open u3V ucq u1P ukA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
lemma uAaY {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 xv yv rv:R) :
  y0+x0*rv+(yv+y0+(xv+x0)*rv)=yv+xv*rv:=by
 linear_combination (y0+x0*rv)*h2
lemma uAaW {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 xv:R) :
  x0 ^ 2+(xv ^ 2+x0 ^ 2)=xv ^ 2:=by
 linear_combination x0 ^ 2*h2
lemma uAaX {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 xv yv rv:R) :
  y0 ^ 2+((yv+y0+(xv+x0)*rv) ^ 2+(xv ^ 2+x0 ^ 2)*rv ^ 2)=yv ^ 2:=by
 linear_combination (y0 ^ 2+yv*y0+(yv+y0)*(xv+x0)*rv+(xv ^ 2+xv*x0+x0 ^ 2)*rv ^ 2)*h2
noncomputable def uoz {A:Type*} [CommRing A] (x0 y0:A) :
  JsD A →+* Jf9 A:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)) cR)
   (cY+cC y0+(cX+cC x0)*cR))
  (cX ^ 2+cC (x0 ^ 2))
lemma uAFv {A:Type*} [CommRing A] (x0 y0 c:A) :
  uoz x0 y0 (JQF c)=cC c:=by
 simp[uoz,JQF,cC]
lemma uAhY {A:Type*} [CommRing A] [CharP A 2] (x0 y0:A)
  (e:ℕ × ℕ × ℕ × ℕ) :
  uoz x0 y0 (udF x0 y0 e)=ucS e:=by
 have a7:(2:Jf9 A)=0:=by
  have a8:(2:A)=0:=CharTwo.two_eq_zero
  have h1:(2:Jf9 A)=cC (2:A):=by
   unfold cC;simp[show (2:A)=1+1 by norm_num,show (2:Jf9 A)=1+1 by norm_num]
  rw[h1,a8];simp[cC]
 have hR:uoz x0 y0 JQX=cR:=by simp[uoz,JQX]
 have hW:uoz x0 y0 JQY=cY+cC y0+(cX+cC x0)*cR:=by simp[uoz,JQY]
 have hT:uoz x0 y0 JQZ=cX ^ 2+cC (x0 ^ 2):=by simp[uoz,JQZ]
 have hU:uoz x0 y0 JQT =
   (cY+cC y0+(cX+cC x0)*cR) ^ 2+(cX ^ 2+cC (x0 ^ 2))*cR ^ 2:=by
  unfold JQT;rw[map_add,map_pow,map_mul,map_pow,hW,hT,hR]
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,uAFv,hR,hW,hT,hU]
 have hw:cC y0+cC x0*cR+(cY+cC y0+(cX+cC x0)*cR)=cY+cX*cR:=
  uAaY a7 (cC x0) (cC y0) cX cY cR
 have ht:cC (x0 ^ 2)+(cX ^ 2+cC (x0 ^ 2))=cX ^ 2:=by
  have:cC (x0 ^ 2)=cC x0 ^ 2:=by unfold cC;simp[map_pow]
  rw[this];exact uAaW a7 (cC x0) cX
 have hu:cC (y0 ^ 2)+((cY+cC y0+(cX+cC x0)*cR) ^ 2+(cX ^ 2+cC (x0 ^ 2))*cR ^ 2)=cY ^ 2:=by
  have hx:cC (x0 ^ 2)=cC x0 ^ 2:=by unfold cC;simp[map_pow]
  have hy:cC (y0 ^ 2)=cC y0 ^ 2:=by unfold cC;simp[map_pow]
  rw[hx,hy];exact uAaX a7 (cC x0) (cC y0) cX cY cR
 rw[hw,ht,hu]
theorem u4m {A:Type*} [CommRing A] [CharP A 2] {wY W d:ℕ}
  (x0 y0:A) (f_coord:Jsx wY W d->A)
  (a7:(∑ e:Jsx wY W d,cC (f_coord e)*ucS e.1)≠0) :
  (∑ e:Jsx wY W d,JQF (f_coord e)*udF x0 y0 e.1)≠0:=by
 intro h0
 apply a7
 have h1:=congrArg (uoz x0 y0) h0
 rw[map_sum,map_zero] at h1
 convert h1 using 1
 apply Finset.sum_congr rfl;intro e _
 rw[map_mul,uAFv,uAhY]
noncomputable def exactTwOrd {A:Type*} [CommRing A] (L:JsD A):ℕ:=by
 classical
 exact if h:∃ n,∃ p q,p+q=n/\JQK L p q≠0 then Nat.find h else 0
lemma uAEw {A:Type*} [CommRing A] {L:JsD A} (hL:L≠0) :
  ∃ n,∃ p q,p+q=n/\JQK L p q≠0:=by
 have hp:∃ p,L.coeff p≠0:=by
  by_contra hall;push Not at hall;apply hL;rw[Polynomial.ext_iff];intro p;exact hall p
 obtain ⟨p,hp⟩:=hp
 have hq:∃ q,(L.coeff p).coeff q≠0:=by
  by_contra hall;push Not at hall;apply hp;rw[Polynomial.ext_iff];intro q;exact hall q
 obtain ⟨q,hq⟩:=hq
 exact ⟨p+q,p,q,rfl,hq⟩
theorem u5r {A:Type*} [CommRing A] {L:JsD A} (hL:L≠0) :
  JsG L (exactTwOrd L):=by
 classical
 have hex:=uAEw hL
 unfold exactTwOrd;rw[dif_pos hex]
 intro p q hpq
 by_contra hnz
 exact Nat.find_min hex hpq ⟨p,q,rfl,hnz⟩
theorem uyc {A:Type*} [CommRing A] {L:JsD A} (hL:L≠0) :
  ∃ p q,p+q=exactTwOrd L/\JQK L p q≠0:=by
 classical
 have hex:=uAEw hL
 unfold exactTwOrd;rw[dif_pos hex]
 exact Nat.find_spec hex
lemma u1H {F:Type*} [Field F] {wY W d k:ℕ}
  (x0:F) (y0:Polynomial F) (f_coord:Jsx wY W d->Polynomial F) (z:F)
  (h:JsG (∑ e:Jsx wY W d,JQF (f_coord e)*udF (C x0) y0 e.1) k) :
  JsG (∑ e:Jsx wY W d,JQF ((f_coord e).eval z)*udF x0 (y0.eval z) e.1) k:=by
 have a8:=u9B h z
 have a7:JQN (∑ e:Jsx wY W d,JQF (f_coord e)*udF (C x0) y0 e.1) z =
   ∑ e:Jsx wY W d,JQF ((f_coord e).eval z)*udF x0 (y0.eval z) e.1:=by
  unfold JQN;simp only[Polynomial.map_sum]
  apply Finset.sum_congr rfl;intro e _
  change JQN (JQF (f_coord e)*udF (C x0) y0 e.1) z=_
  rw[usr,uwo,uya]
 rwa [a7] at a8
lemma usp {F:Type*} [Field F] {wY W d:ℕ}
  (f_coord:Jsx wY W d->Polynomial F) (z:F) :
  ubu (∑ e:Jsx wY W d,cC (f_coord e)*ucS e.1) z =
   ∑ e:Jsx wY W d,cC ((f_coord e).eval z)*ucS e.1:=by
 unfold ubu;simp only[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 change ubu (cC (f_coord e)*ucS e.1) z=_
 rw[show ubu (cC (f_coord e)*ucS e.1) z =
   ubu (cC (f_coord e)) z*ubu (ucS e.1) z
   from by unfold ubu;simp[Polynomial.map_mul],
  utc,utd]
lemma kD (df mf dg mg:ℕ) :
  utt df mf dg mg<=utt df mf dg (mg+1):=by
 unfold utt
 by_cases hdf:df=0
 ·subst hdf;simp
 by_cases hdg:dg=0
 ·subst hdg;simp only[zero_mul,Nat.zero_eq,beq_self_eq_true,Bool.or_true,↓reduceIte,
   Nat.min_zero,Nat.not_lt_zero,Bool.and_false,Nat.sub_zero,add_zero,zero_add]
  split_ifs<;>nlinarith
 have ai:(df == 0)=false:=beq_false_of_ne hdf
 have a8:(dg == 0)=false:=beq_false_of_ne hdg
 simp only[ai,a8,Bool.false_eq_true,↓reduceIte]
 set k:=df*dg
 set a2:=dg*min df (mf/2)
 set a1:=if mf % 2 == 1 && mf/2<df then dg else 0
 set b2:=df*min dg (mg/2)
 set b1:=if mg % 2 == 1 && mg/2<dg then df else 0
 set b2':=df*min dg ((mg+1)/2)
 set b1':=if (mg+1) % 2 == 1 && (mg+1)/2<dg then df else 0
 have ab:(b2'=b2/\b1'<=b1+df)\/(b2'=b2+df/\b1=df/\b1'=0):=by
  by_cases hev:mg % 2=0
  ·left
   have hd:(mg+1)/2=mg/2:=by omega
   dsimp only[b2',b2,b1',b1];rw[hd]
   refine ⟨rfl,?_⟩
   split_ifs<;>omega
  ·have hodd:mg % 2=1:=by omega
   have hd:(mg+1)/2=mg/2+1:=by omega
   have a7:(mg+1) % 2=0:=by omega
   by_cases hlt:mg/2<dg
   ·right
    have aj:min dg (mg/2)=mg/2:=Nat.min_eq_right (by omega)
    have a9:min dg ((mg+1)/2)=mg/2+1:=by rw[hd];exact Nat.min_eq_right (by omega)
    dsimp only[b2',b2,b1',b1]
    rw[aj,a9]
    have h1:((mg % 2 == 1 && mg/2<dg):Bool)=true:=by simp[hodd,hlt]
    have h2:(((mg+1) % 2 == 1 && (mg+1)/2<dg):Bool)=false:=by simp[a7]
    rw[if_pos h1,if_neg (by simp[h2])]
    exact ⟨by ring,rfl,rfl⟩
   ·left
    have aj:min dg (mg/2)=dg:=Nat.min_eq_left (by omega)
    have a9:min dg ((mg+1)/2)=dg:=by rw[hd];exact Nat.min_eq_left (by omega)
    dsimp only[b2',b2,b1',b1]
    rw[aj,a9]
    have h2:(((mg+1) % 2 == 1 && (mg+1)/2<dg):Bool)=false:=by simp[a7]
    rw[if_neg (by simp[h2])]
    exact ⟨rfl,by omega⟩
 set t2:=min k (a2+b2)
 set t1:=min (k-t2) (a1+b1)
 set t2':=min k (a2+b2')
 set t1':=min (k-t2') (a1+b1')
 have hgain:2*t2'+t1'<=2*t2+t1+df:=by
  rcases ab with ⟨h2eq,h1le⟩|⟨h2eq,hb1,hb1'⟩
  ·have ao:t2'=t2:=by dsimp[t2',t2];rw[h2eq]
   rw[ao];dsimp only[t1',t1];omega
  ·by_cases hfull:k<=a2+b2
   ·have h1:t2=k:=Nat.min_eq_left hfull
    have h2:t2'=k:=Nat.min_eq_left (by omega)
    have h3:t1=0:=by dsimp[t1];rw[h1];simp
    have h4:t1'=0:=by dsimp[t1'];rw[h2];simp
    omega
   ·have h1:t2=a2+b2:=Nat.min_eq_right (by omega)
    have ht2_ge:t2<=t2':=by dsimp[t2',t2];rw[h2eq];omega
    have ht2_le:t2'<=t2+df:=by dsimp[t2',t2];rw[h2eq];omega
    dsimp only[t1',t1]
    rw[hb1,hb1',add_zero]
    omega
 have hmul:df*(mg+1)=df*mg+df:=by ring
 rw[hmul];omega
theorem jX (df mf dg:ℕ) {mg1 mg2:ℕ} (h:mg1<=mg2) :
  utt df mf dg mg1<=utt df mf dg mg2:=by
 induction h with
 | refl => exact le_rfl
 | step _ ih => exact ih.trans (kD df mf dg _)
theorem jO (df mf dg:ℕ) {mg1 mg2:ℕ} (h:mg1<=mg2) :
  ug0 df mf dg mg1<=ug0 df mf dg mg2:=by
 unfold ug0
 split_ifs with h1 h2
 ·exact le_rfl
 ·exact Nat.mul_le_mul_left df h
 ·have a7:∀ a b:ℕ,a<=b->df*a+(df-mf)*(dg-a)<=df*b+(df-mf)*(dg-b):=by
   intro a b hab
   induction hab with
   | refl => exact le_rfl
   | @step m _ ih =>
     refine ih.trans ?_
     have hle:df-mf<=df:=Nat.sub_le _ _
     by_cases hmd:m<dg
     ·have hsub:dg-m=(dg-(m+1))+1:=by omega
      rw[Nat.succ_eq_add_one,hsub,mul_add,mul_one,mul_add,mul_one];omega
     ·have h0:dg-m=0:=by omega
      have h0':dg-(m+1)=0:=by omega
      rw[Nat.succ_eq_add_one,h0,h0',mul_zero,add_zero,add_zero];nlinarith
  have:=a7 mg1 mg2 h;omega
lemma kf {α:Type*} (f g:α -> ℕ) (l:List α)
  (a7:∀ x∈l,f x<=g x) (a b:ℕ) (a8:a<=b) :
  (l.map f).foldl Nat.min a<=(l.map g).foldl Nat.min b:=by
 induction l generalizing a b with
 | nil => exact a8
 | cons x xs ih =>
   simp only[List.map_cons,List.foldl_cons]
   exact ih (fun y hy => a7 y (List.mem_cons_of_mem _ hy)) _ _
    (min_le_min a8 (a7 x List.mem_cons_self))
lemma jY {α:Type*} (f:α -> ℕ) (l:List α) (init:ℕ) (x:α) (hx:x∈l) :
  l.foldl (fun acc y => Nat.min acc (f y)) init<=f x:=by
 induction l generalizing init with
 | nil => cases hx
 | cons a t ih =>
   simp only[List.foldl_cons,List.mem_cons] at hx ⊢
   rcases hx with rfl|ht
   ·have a7:∀ (l':List α) (z:ℕ),l'.foldl (fun acc y => Nat.min acc (f y)) z<=z:=by
     intro l';induction l' with
     | nil => intro _;exact le_rfl
     | cons b bs ih' => intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
    exact (a7 t _).trans (Nat.min_le_right _ _)
   ·exact ih _ ht
lemma kQe {α:Type*} (f:α -> ℕ) (l:List α) (init:ℕ) (x:α) (hx:x∈l) :
  (l.map f).foldl Nat.min init<=f x:=by
 have a7:∀ (l':List α) (z:ℕ),(l'.map f).foldl Nat.min z=l'.foldl (fun acc y => Nat.min acc (f y)) z:=by
  intro l';induction l' with
  | nil => intro _;rfl
  | cons a t ih => intro z;simp only[List.map_cons,List.foldl_cons];exact ih _
 rw[a7];exact jY f l init x hx
theorem kQl (mode dg dStarEff k:ℕ) (a7:mode≠3) {r1 r2:ℕ} (h:r1<=r2) :
  uja mode dg dStarEff k r1<=uja mode dg dStarEff k r2:=by
 unfold uja
 have a8:(mode == 3)=false:=beq_false_of_ne a7
 simp only[a8,Bool.false_eq_true,↓reduceIte]
 split_ifs
 ·exact le_rfl
 ·apply max_le_max
  ·exact Nat.sub_le_sub_right (jX dStarEff (4*k+4) (dg/2) h) _
  ·exact kf _ _ _
    (fun d0 _ => Nat.add_le_add (jO d0 (2*k-2) dg h)
     (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
    _ _ (Nat.add_le_add (jO 0 (2*k-2) dg h)
     (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
 ·exact Nat.sub_le_sub_right (jX dStarEff (4*k+4) (dg/2) h) _
theorem kQm (dg dStarEff k r_true:ℕ) :
  uja 3 dg dStarEff k (min (2*k) r_true)<=uja 3 dg dStarEff k r_true:=by
 by_cases hle:r_true<=2*k
 ·rw[Nat.min_eq_right hle]
 ·rw[Nat.min_eq_left (le_of_not_ge hle)]
  by_cases hk0:k=0
  ·subst hk0;simp[uja]
  have ak:(k == 0)=false:=beq_false_of_ne hk0
  unfold uja
  simp only[ak,Bool.false_eq_true,↓reduceIte,beq_self_eq_true]
  let evalRq (tot rq:ℕ):ℕ :=
   let rre:=tot-rq
   let vk:=(2*utt (dStarEff/2) (2*k+2) (dg/2) rre-2*dg)+dStarEff*rq
   let vp0:=ug0 0 (2*k-2) dg rre+dStarEff*(rre-dg)
   let vp:=((List.range (dStarEff+1)).map (fun d0 =>
    ug0 d0 (2*k-2) dg rre+(dStarEff-d0)*(rre-dg))).foldl Nat.min vp0+dStarEff*rq
   max vk vp
  have a7:∀ rq1 rre1 rq2 rre2,rq1<=rq2->rre1<=rre2 →
    evalRq (rq1+rre1) rq1<=evalRq (rq2+rre2) rq2:=by
   intro rq1 rre1 rq2 rre2 hq hr
   dsimp only[evalRq]
   rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
   apply max_le_max
   ·exact Nat.add_le_add
     (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (jX _ _ _ hr)) _)
     (Nat.mul_le_mul_left _ hq)
   ·exact Nat.add_le_add
     (kf _ _ _
      (fun d0 _ => Nat.add_le_add (jO d0 _ dg hr)
       (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr _)))
      _ _ (Nat.add_le_add (jO 0 _ dg hr)
       (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr _))))
     (Nat.mul_le_mul_left _ hq)
  have a9:∀ (l:List ℕ) (init:ℕ),
    (∀ rq2∈l,rq2<=r_true/\(r_true-rq2) % 2=0) →
    ((List.range (2*k+1)).filter (fun rq => (2*k-rq) % 2 == 0)).foldl
      (fun acc rq => Nat.min acc (evalRq (2*k) rq)) (evalRq (2*k) (2*k))<=init →
    ((List.range (2*k+1)).filter (fun rq => (2*k-rq) % 2 == 0)).foldl
      (fun acc rq => Nat.min acc (evalRq (2*k) rq)) (evalRq (2*k) (2*k))<=
     l.foldl (fun acc rq => Nat.min acc (evalRq r_true rq)) init:=by
   intro l
   induction l with
   | nil => intro init _ hinit;exact hinit
   | cons rq2 t ih =>
     intro init hl hinit
     simp only[List.foldl_cons]
     apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
     apply le_min hinit
     have ⟨hq2_le,hpar2⟩:=hl rq2 List.mem_cons_self
     set rre2:=r_true-rq2
     set rre1:=min (2*k) rre2
     set rq1:=2*k-rre1
     have ab:rq1∈(List.range (2*k+1)).filter (fun rq => (2*k-rq) % 2 == 0):=by
      rw[List.mem_filter];refine ⟨List.mem_range.mpr (by omega),?_⟩
      simp only[beq_iff_eq]
      have:2*k-rq1=rre1:=by omega
      rw[this];dsimp[rre1];by_cases h2k:2*k<=rre2
      ·rw[Nat.min_eq_left h2k];omega
      ·rw[Nat.min_eq_right (le_of_not_ge h2k)];exact hpar2
     have h1:=jY (evalRq (2*k)) _ (evalRq (2*k) (2*k)) rq1 ab
     have h2:evalRq (2*k) rq1<=evalRq r_true rq2:=by
      have ai:rq1+rre1=2*k:=by omega
      have al:rq2+rre2=r_true:=by omega
      rw[← ai,← al]
      exact a7 rq1 rre1 rq2 rre2 (by dsimp[rq1,rre1,rre2];omega) (Nat.min_le_right _ _)
     exact h1.trans h2
  apply a9
  ·intro rq2 hrq2
   rw[List.mem_filter,List.mem_range] at hrq2
   simp only[beq_iff_eq] at hrq2
   exact ⟨by omega,hrq2.2⟩
  ·have a8:((List.range (2*k+1)).filter (fun rq => (2*k-rq) % 2 == 0)).foldl
     (fun acc rq => Nat.min acc (evalRq (2*k) rq)) (evalRq (2*k) (2*k))<=evalRq (2*k) (2*k):=by
    have aj:2*k∈(List.range (2*k+1)).filter (fun rq => (2*k-rq) % 2 == 0):=by
     rw[List.mem_filter];exact ⟨List.mem_range.mpr (by omega),by simp⟩
    exact jY (evalRq (2*k)) _ _ (2*k) aj
   refine a8.trans ?_
   have h2:=a7 (2*k) 0 r_true 0 (by omega) le_rfl
   simpa only [add_zero] using h2
lemma u3Q {F:Type*} [Field F] {wY W:ℕ} {Fpoly:Jf9 F}
  (hW:wdeg wY Fpoly<=W) (k:ℕ) (a9:Fpoly.coeff k≠0) :
  wdegBi wY (Fpoly.coeff k)+k*(wY-1)<=W:=by
 have a8:(Fpoly.coeff k).support.Nonempty:=Polynomial.support_nonempty.mpr a9
 have hle:wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
  rw[uoe];intro j i hnz
  have:=(ug4 wY W Fpoly).mp hW k j i hnz;omega
 have hkw:k*(wY-1)<=W:=by
  obtain ⟨j,hj⟩:=a8
  have a7:(Fpoly.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have:=(ug4 wY W Fpoly).mp hW k j _ (Polynomial.leadingCoeff_ne_zero.mpr a7)
  omega
 omega
lemma uACg {F:Type*} [Field F] {wY W:ℕ} {Fpoly:Jf9 F}
  (hW:wdeg wY Fpoly<=W) (k:ℕ) :
  wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
 rw[uoe];intro j i hnz
 have:=(ug4 wY W Fpoly).mp hW k j i hnz;omega
end
section
lemma uAeA {K:Type*} [Field K]
  (pK:Polynomial (RatFunc K)) (aw:pK≠0) :
  ∃ p:Jas K,p.IsPrimitive/\p≠0/\p.natDegree=pK.natDegree/\
   Associated (p.map (algebraMap (Polynomial K) (RatFunc K))) pK:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have am:∀ j:ℕ,∃ (n d:Polynomial K),d≠0/\pK.coeff j*ι d=ι n:=by
  intro j
  obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial K)) (pK.coeff j)
  exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using am
 let D:Polynomial K:= ∏ j∈Finset.range (pK.natDegree+1),den j
 have a8:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
 let q:Jas K:= ∑ j∈Finset.range (pK.natDegree+1),
  Polynomial.monomial j (num j * ∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l)
 have a7:q.map ι=C (ι D)*pK:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hj:j<pK.natDegree+1
  ·have ab:j∈Finset.range (pK.natDegree+1):=Finset.mem_range.mpr hj
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have aj:D=den j * ∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l:=
     (Finset.mul_prod_erase _ _ ab).symm
    rw[aj,map_mul,map_prod,← hden_eq j];ring
   ·intro l _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro hnot;exact absurd ab hnot
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:pK.natDegree<j),mul_zero]
   dsimp only[q];rw[udi]
   have h0:(∑ x∈Finset.range (pK.natDegree+1),
     (Polynomial.monomial x (num x * ∏ l∈(Finset.range (pK.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero;intro x hx
    have:=Finset.mem_range.mp hx
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[h0,map_zero]
 have ap:q≠0:=by
  intro h0;rw[h0,Polynomial.map_zero] at a7
  have hDι:ι D≠0:=fun h => a8 (hι (by rwa [map_zero]))
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hDι) aw) a7.symm
 let p:Jas K:=q.primPart
 have ak:p.IsPrimitive:=q.isPrimitive_primPart
 have ao:p≠0:=q.primPart_ne_zero
 have a9:q.content≠0:=Polynomial.content_eq_zero_iff.not.mpr ap
 have aq:q=C q.content*p:=q.eq_C_content_mul_primPart
 have ai:p.map ι=C (ι D*(ι q.content)⁻¹)*pK:=by
  have hcι:ι q.content≠0:=fun h => a9 (hι (by rwa [map_zero]))
  have hm:=congrArg (Polynomial.map ι) aq
  rw[a7,Polynomial.map_mul,Polynomial.map_C] at hm
  have hm':=congrArg (C (ι q.content)⁻¹ * ·) hm
  simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ hcι,map_one,one_mul] at hm'
  rw[← hm',mul_comm (ι D)]
 have hu:IsUnit (C (ι D*(ι q.content)⁻¹):Polynomial (RatFunc K)):=by
  have hDι:ι D≠0:=fun h => a8 (hι (by rwa [map_zero]))
  have hcι:ι q.content≠0:=fun h => a9 (hι (by rwa [map_zero]))
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero hDι (inv_ne_zero hcι)))
 obtain ⟨u,av⟩:=hu
 have al:Associated (p.map ι) pK:=
  ⟨u⁻¹,by rw[ai,← av,mul_comm (↑u:Polynomial (RatFunc K)) pK,mul_assoc,Units.mul_inv,mul_one]⟩
 have hdeg:p.natDegree=pK.natDegree:=by
  rw[← Polynomial.natDegree_map_eq_of_injective hι,ai]
  exact Polynomial.natDegree_C_mul (by
   have hDι:ι D≠0:=fun h => a8 (hι (by rwa [map_zero]))
   have hcι:ι q.content≠0:=fun h => a9 (hι (by rwa [map_zero]))
   exact mul_ne_zero hDι (inv_ne_zero hcι))
 exact ⟨p,ak,ao,hdeg,al⟩
theorem uAGr {K:Type*} [Field K] {F:Jf9 K}
  (ak:Irreducible F) (hdeg:1<=F.natDegree) :
  let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
  ∀ p:Polynomial (RatFunc K),(∀ k,p∣(F.coeff k).map ι)->IsUnit p:=by
 classical
 intro ι p hp
 by_contra hnu
 have a8:p≠0:=by
  intro h0;subst h0
  have am:F=0:=by
   rw[Polynomial.ext_iff];intro k
   have hk:=zero_dvd_iff.mp (hp k)
   exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp hk
  exact ak.ne_zero am
 obtain ⟨q,a9,al,aj,a7⟩:=uAeA p a8
 have hq_pos:0<q.natDegree:=by
  rw[aj]
  by_contra h0
  have aq:p.natDegree=0:=by omega
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero aq
  have ap:p.coeff 0≠0:=fun h => a8 (by rw[hC,h,map_zero])
  exact hnu (by rw[hC];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ap))
 have ai:∀ k,q∣F.coeff k:=fun k =>
  a9.dvd_of_fraction_map_dvd_fraction_map (a7.dvd.trans (hp k))
 choose c hc using ai
 let G:Jf9 K:= ∑ k∈Finset.range (F.natDegree+1),Polynomial.monomial k (c k)
 have ab:F=Polynomial.C q*G:=by
  rw[Polynomial.ext_iff];intro k
  rw[Polynomial.coeff_C_mul]
  dsimp only[G];rw[udi]
  by_cases hk:k<F.natDegree+1
  ·rw[Finset.sum_eq_single k]
   ·simp[hc k]
   ·intro l _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd (Finset.mem_range.mpr hk) h
  ·rw[Finset.sum_eq_zero,mul_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l hl;have:=Finset.mem_range.mp hl;simp[Polynomial.coeff_monomial,show l≠k by omega]
 rcases ak.isUnit_or_isUnit ab with huq|huG
 ·have aw:IsUnit q:=by
   rcases huq with ⟨u,hu⟩
   have h1:=congrArg (fun r:Jf9 K => r.coeff 0) u.mul_inv
   rw[hu,Polynomial.coeff_C_mul,Polynomial.coeff_one_zero] at h1
   exact isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹:Jf9 K).coeff 0,h1⟩
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit aw
  omega
 ·have av:=Polynomial.natDegree_eq_zero_of_isUnit huG
  have am:F.natDegree=0:=by
   rw[ab,Polynomial.natDegree_C_mul al,av]
  omega
theorem uAlH {K:Type*} [Field K]
  (F:Jf9 K) (a9:Irreducible F) (hdeg:F.natDegree=1)
  (hd1:1<=(F.coeff 1).natDegree) :
  F.coeff 0≠0/\F.coeff 1≠0/\
  Polynomial.resultant (F.coeff 0) (F.coeff 1) (F.coeff 0).natDegree (F.coeff 1).natDegree≠0:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have aj:F≠0:=a9.ne_zero
 have a7:F.coeff 1≠0:=by
  rw[← hdeg,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr aj
 have ai:=uAGr a9 (by omega)
 have hcop:IsCoprime ((F.coeff 0).map ι) ((F.coeff 1).map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
  ·rintro ⟨_,h1⟩;exact ((Polynomial.map_ne_zero_iff hι).mpr a7) h1
  ·intro p hp _ hp0 hp1
   apply hp
   apply ai p
   intro k
   rcases (show k=0\/k=1\/2<=k by omega) with rfl|rfl|hk2
   ·exact hp0
   ·exact hp1
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero p
 have a8:F.coeff 0≠0:=by
  intro h0
  have h1:IsUnit ((F.coeff 1).map ι):=by
   rcases hcop with ⟨a,b,hab⟩
   rw[h0,Polynomial.map_zero,mul_zero,zero_add] at hab
   exact isUnit_iff_exists_inv.mpr ⟨b,by rw[mul_comm];exact hab⟩
  have ak:=Polynomial.natDegree_eq_zero_of_isUnit h1
  rw[Polynomial.natDegree_map_eq_of_injective hι] at ak
  omega
 refine ⟨a8,a7,?_⟩
 intro hres0
 have ab:Polynomial.resultant ((F.coeff 0).map ι) ((F.coeff 1).map ι)
   ((F.coeff 0).map ι).natDegree ((F.coeff 1).map ι).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
   Polynomial.resultant_map_map,hres0,map_zero]
 exact Polynomial.resultant_ne_zero _ _ hcop ab
theorem u06 (Fpoly:Jf9 (Polynomial Fld))
  (aj:Irreducible (kd2 Fpoly)) (hdeg:Fpoly.natDegree=1)
  (al:1<=(Fpoly.coeff 1).natDegree) :
  let f0:=Fpoly.coeff 0
  let f1:=Fpoly.coeff 1
  f0≠0/\f1≠0/\
  Polynomial.resultant f0 f1 f0.natDegree f1.natDegree≠0:=by
 intro f0 f1
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have ak:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have a7:Function.Injective (Polynomial.mapRingHom alg):=Polynomial.map_injective alg ak
 have ab:Function.Injective (kd3 (F:=Fld)):=
  Polynomial.map_injective _ a7
 have a9:(kd2 Fpoly).natDegree=1:=by
  rw[kd2,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective ab,hdeg]
 have a8:∀ k,(kd2 Fpoly).coeff k=(Fpoly.coeff k).map (Polynomial.mapRingHom alg):=fun k => by
  simp only[kd2,kd3,Polynomial.coe_mapRingHom,Polynomial.coeff_map];rfl
 have ai:1<=((kd2 Fpoly).coeff 1).natDegree:=by
  rw[a8 1,Polynomial.natDegree_map_eq_of_injective a7];exact al
 have ⟨hf0_rat,hf1_rat,hres_rat⟩:=uAlH (kd2 Fpoly) aj a9 ai
 refine ⟨fun h0 => hf0_rat (by rw[a8 0,show Fpoly.coeff 0=0 from h0,Polynomial.map_zero]),
  fun h1 => hf1_rat (by rw[a8 1,show Fpoly.coeff 1=0 from h1,Polynomial.map_zero]),
  fun hres0 => hres_rat ?_⟩
 rw[a8 0,a8 1,Polynomial.natDegree_map_eq_of_injective a7,
  Polynomial.natDegree_map_eq_of_injective a7,Polynomial.resultant_map_map,hres0,map_zero]
theorem kF {K:Type*} [Field K]
  (aj:Fld →+* K) (aO:Function.Injective aj)
  (F:Jf9 K) (aU:Irreducible F) (hdeg:F.natDegree=2)
  (aP:F.coeff 1≠0) (aB:F.coeff 2≠0)
  (hd0_le:(F.coeff 0).natDegree<=25) :
  F.coeff 0≠0/\∃ t:Fld,
   let ht:=F.coeff 1+Polynomial.C (Polynomial.C (aj t))*F.coeff 2
   ht≠0/\Polynomial.resultant (F.coeff 0) ht (F.coeff 0).natDegree ht.natDegree≠0:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have aC:F.coeff 0≠0:=by
  intro h0
  have aZ:F=Polynomial.X*(Polynomial.C (F.coeff 1)+Polynomial.C (F.coeff 2)*Polynomial.X):=by
   rw[Polynomial.ext_iff];intro k
   cases k with
   | zero => simp[h0]
   | succ k' =>
     cases k' with
     | zero => simp
     | succ k'' =>
       cases k'' with
       | zero => simp
       | succ k''' =>
         rw[Polynomial.coeff_X_mul,Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),
          zero_add,Polynomial.coeff_mul_X,Polynomial.coeff_C,if_neg (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  rcases aU.isUnit_or_isUnit aZ with hX|hQ
  ·have:=Polynomial.natDegree_eq_zero_of_isUnit hX;simp at this
  ·have b9:(Polynomial.C (F.coeff 1)+Polynomial.C (F.coeff 2)*Polynomial.X).natDegree=0:=
    Polynomial.natDegree_eq_zero_of_isUnit hQ
   have h1:=congrArg (fun p:Jf9 K => p.coeff 1)
    (Polynomial.eq_C_of_natDegree_eq_zero b9)
   simp only[Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero,↓reduceIte,zero_add,
    Polynomial.coeff_mul_X] at h1
   exact aB h1
 have bl:=uAGr aU (by omega)
 let a9:Polynomial (RatFunc K):=(F.coeff 0).map ι
 let a8:Polynomial (RatFunc K):=(F.coeff 1).map ι
 let a7:Polynomial (RatFunc K):=(F.coeff 2).map ι
 have ab:a9≠0:=(Polynomial.map_ne_zero_iff hι).mpr aC
 have hf1L_ne:a8≠0:=(Polynomial.map_ne_zero_iff hι).mpr aP
 have aM:a7≠0:=(Polynomial.map_ne_zero_iff hι).mpr aB
 let cEmb:Fld →+* RatFunc K:=ι.comp (Polynomial.C.comp aj)
 have ai:Function.Injective cEmb:=
  hι.comp (Polynomial.C_injective.comp aO)
 let ts:Fin 27->Fld:=fun i => BinaryIRSProfile.domain ⟨i.val,lt_trans i.isLt (by norm_num)⟩
 have al:Function.Injective ts:=fun i j hij => by
  have:=BinaryIRSProfile.domain.injective hij
  exact Fin.ext (by simpa using congrArg Fin.val this)
 let facs:Finset (Polynomial (RatFunc K)):=(UniqueFactorizationMonoid.normalizedFactors a9).toFinset
 have aF:∀ p∈facs,(Finset.univ.filter fun j:Fin 27 => p∣a8+Polynomial.C (cEmb (ts j))*a7).card<=1:=by
  intro p hp
  have aA:p∈UniqueFactorizationMonoid.normalizedFactors a9:=Multiset.mem_toFinset.mp hp
  have aN:Irreducible p:=UniqueFactorizationMonoid.irreducible_of_normalized_factor p aA
  have aH:p∣a9:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors aA
  refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
  by_contra hne
  have ap:ts j1≠ts j2:=fun h => hne (al h)
  have ba:p∣a8+Polynomial.C (cEmb (ts j1))*a7:=(Finset.mem_filter.mp hj1).2
  have bt:p∣a8+Polynomial.C (cEmb (ts j2))*a7:=(Finset.mem_filter.mp hj2).2
  have hsub:p∣Polynomial.C (cEmb (ts j1-ts j2))*a7:=by
   have h:=dvd_sub ba bt
   have aW:(a8+Polynomial.C (cEmb (ts j1))*a7)-(a8+Polynomial.C (cEmb (ts j2))*a7) =
     Polynomial.C (cEmb (ts j1-ts j2))*a7:=by
    rw[map_sub,map_sub];ring
   rwa [aW] at h
  have aq:cEmb (ts j1-ts j2)≠0:=fun h0 => sub_ne_zero.mpr ap (ai (h0.trans (map_zero cEmb).symm))
  have am:p∣a7:=by
   rcases hsub with ⟨w,hw⟩
   refine ⟨Polynomial.C (cEmb (ts j1-ts j2))⁻¹*w,?_⟩
   have h1:=congrArg (Polynomial.C (cEmb (ts j1-ts j2))⁻¹ * ·) hw
   simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ aq,map_one,one_mul] at h1
   rw[h1];ring
  have aJ:p∣a8:=by
   have h:=dvd_sub ba (dvd_mul_of_dvd_right am (Polynomial.C (cEmb (ts j1))))
   simpa using h
  apply aN.not_isUnit
  apply bl p
  intro k
  rcases (show k=0\/k=1\/k=2\/3<=k by omega) with rfl|rfl|rfl|hk3
  ·exact aH
  ·exact aJ
  ·exact am
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero p
 have av:(Finset.univ.filter fun j:Fin 27 => a8+Polynomial.C (cEmb (ts j))*a7=0).card<=1:=by
  refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
  by_contra hne
  have ap:ts j1≠ts j2:=fun h => hne (al h)
  have h1:=(Finset.mem_filter.mp hj1).2
  have h2:=(Finset.mem_filter.mp hj2).2
  have b7:Polynomial.C (cEmb (ts j1-ts j2))*a7=0:=by
   have:=congrArg₂ (· - ·) h1 h2
   rw[sub_self] at this
   have aW:(a8+Polynomial.C (cEmb (ts j1))*a7)-(a8+Polynomial.C (cEmb (ts j2))*a7) =
     Polynomial.C (cEmb (ts j1-ts j2))*a7:=by rw[map_sub,map_sub];ring
   rwa [aW] at this
  have aq:cEmb (ts j1-ts j2)≠0:=fun h0 => sub_ne_zero.mpr ap (ai (h0.trans (map_zero cEmb).symm))
  exact aM ((mul_eq_zero.mp b7).resolve_left (Polynomial.C_ne_zero.mpr aq))
 have hfacs_card:facs.card<=25:=by
  have h1:facs.card<=(UniqueFactorizationMonoid.normalizedFactors a9).card:=Multiset.toFinset_card_le _
  have h2:(UniqueFactorizationMonoid.normalizedFactors a9).card<=a9.natDegree:=by
   have aY:=UniqueFactorizationMonoid.prod_normalizedFactors ab
   obtain ⟨u,hu⟩:=aY
   have aL:((UniqueFactorizationMonoid.normalizedFactors a9).prod).natDegree=a9.natDegree:=by
    have bq:(u:Polynomial (RatFunc K)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have bf:(UniqueFactorizationMonoid.normalizedFactors a9).prod≠0:=fun h0 =>
     ab (by rw[← hu,h0,zero_mul])
    conv_rhs => rw[← hu]
    rw[Polynomial.natDegree_mul bf u.ne_zero,bq,add_zero]
   have bj:∀ (m:Multiset (Polynomial (RatFunc K))),
     (∀ p∈m,Irreducible p)->m.card<=m.prod.natDegree:=by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _;simp
    | cons a s ih =>
      intro h
      have ak:Irreducible a:=h a (Multiset.mem_cons_self a s)
      have aw:∀ p∈s,Irreducible p:=fun p hp => h p (Multiset.mem_cons_of_mem hp)
      have ha_pos:1<=a.natDegree:=
       Nat.pos_of_ne_zero fun h0 => ak.not_isUnit
        (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree ak.ne_zero,h0];rfl))
      have a_:s.prod≠0:=Multiset.prod_ne_zero fun h0 => (aw 0 h0).ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul ak.ne_zero a_]
      have:=ih aw;omega
   exact (bj _ fun p hp => UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp).trans (le_of_eq aL)
  have h3:a9.natDegree=(F.coeff 0).natDegree:=Polynomial.natDegree_map_eq_of_injective hι (F.coeff 0)
  omega
 let allBad:Finset (Fin 27):=
  (Finset.univ.filter fun j:Fin 27 => a8+Polynomial.C (cEmb (ts j))*a7=0) ∪
  facs.biUnion (fun p => Finset.univ.filter fun j:Fin 27 => p∣a8+Polynomial.C (cEmb (ts j))*a7)
 have hallBad_lt:allBad.card<(Finset.univ:Finset (Fin 27)).card:=by
  have h1:allBad.card<=1+facs.card:=by
   calc
    allBad.card
     <=(Finset.univ.filter fun j:Fin 27 => a8+Polynomial.C (cEmb (ts j))*a7=0).card +
      (facs.biUnion (fun p => Finset.univ.filter fun j:Fin 27 => p∣a8+Polynomial.C (cEmb (ts j))*a7)).card:=
      Finset.card_union_le _ _
    _<=1 + ∑ p∈facs,(Finset.univ.filter fun j:Fin 27 => p∣a8+Polynomial.C (cEmb (ts j))*a7).card:=
      Nat.add_le_add av Finset.card_biUnion_le
    _<=1 + ∑ _p∈facs,1:=Nat.add_le_add_left (Finset.sum_le_sum aF) 1
    _=1+facs.card:=by simp
  rw[Finset.card_univ,Fintype.card_fin]
  omega
 have aX:∃ j:Fin 27,j ∉ allBad:=by
  by_contra hall;push Not at hall
  have hle:=Finset.card_le_card (show (Finset.univ:Finset (Fin 27)) ⊆ allBad from fun j _ => hall j)
  omega
 obtain ⟨j,hj⟩:=aX
 refine ⟨aC,ts j,?_⟩
 set ht_poly:Jas K:=F.coeff 1+Polynomial.C (Polynomial.C (aj (ts j)))*F.coeff 2
 have ao:ht_poly.map ι=a8+Polynomial.C (cEmb (ts j))*a7:=by
  simp[ht_poly,a8,a7,cEmb,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
 have aK:ht_poly.map ι≠0:=by
  rw[ao];intro h0;apply hj
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩)
 have aR:ht_poly≠0:=fun h0 => aK (by rw[h0,Polynomial.map_zero])
 have hcop:IsCoprime a9 (ht_poly.map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd (fun h => ab h.1) ?_
  intro p hp hp_ne hp0 hp1
  obtain ⟨p',hp'_irr,hp'_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hp hp_ne
  obtain ⟨q,aQ,aD⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd ab hp'_irr (hp'_dvd.trans hp0)
  have aI:q∈facs:=Multiset.mem_toFinset.mpr aQ
  have aG:q∣a8+Polynomial.C (cEmb (ts j))*a7:=by
   rw[← ao];exact aD.symm.dvd.trans (hp'_dvd.trans hp1)
  apply hj
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,aI,Finset.mem_filter.mpr ⟨Finset.mem_univ _,aG⟩⟩)
 refine ⟨aR,?_⟩
 intro hres0
 have aV:Polynomial.resultant a9 (ht_poly.map ι) a9.natDegree (ht_poly.map ι).natDegree=0:=by
  dsimp only[a9]
  rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
   Polynomial.resultant_map_map,hres0,map_zero]
 exact Polynomial.resultant_ne_zero _ _ hcop aV
theorem kQn (Fpoly:Jf9 (Polynomial Fld))
  (aD:Irreducible (kd2 Fpoly)) (hdeg:Fpoly.natDegree=2)
  (aA:Fpoly.coeff 1≠0) (aw:Fpoly.coeff 2≠0)
  (aB:(Fpoly.coeff 0).natDegree<=25) :
  let f0:=Fpoly.coeff 0
  let f1:=Fpoly.coeff 1
  let f2:=Fpoly.coeff 2
  f0≠0/\∃ t:Fld,
   let ht:=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
   ht≠0/\Polynomial.resultant f0 ht f0.natDegree ht.natDegree≠0:=by
 intro f0 f1 f2
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have aC:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have a7:Function.Injective (Polynomial.mapRingHom alg):=Polynomial.map_injective alg aC
 have ak:Function.Injective (kd3 (F:=Fld)):=
  Polynomial.map_injective _ a7
 have ai:(kd2 Fpoly).natDegree=2:=by
  rw[kd2,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective ak,hdeg]
 have a8:∀ k,(kd2 Fpoly).coeff k=(Fpoly.coeff k).map (Polynomial.mapRingHom alg):=fun k => by
  simp only[kd2,kd3,Polynomial.coe_mapRingHom,Polynomial.coeff_map];rfl
 let a9:Fld →+* RatFunc Fld:=alg.comp Polynomial.C
 have av:Function.Injective a9:=aC.comp Polynomial.C_injective
 have ao:(kd2 Fpoly).coeff 1≠0:=by
  rw[a8 1];exact (Polynomial.map_ne_zero_iff a7).mpr aA
 have am:(kd2 Fpoly).coeff 2≠0:=by
  rw[a8 2];exact (Polynomial.map_ne_zero_iff a7).mpr aw
 have aq:((kd2 Fpoly).coeff 0).natDegree<=25:=by
  rw[a8 0,Polynomial.natDegree_map_eq_of_injective a7];exact aB
 obtain ⟨ap,t,al,aj⟩:=
  kF a9 av (kd2 Fpoly) aD ai ao am aq
 refine ⟨fun h0 => ap (by rw[a8 0,show Fpoly.coeff 0=0 from h0,Polynomial.map_zero]),t,?_⟩
 set ht:Jas (Polynomial Fld):=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
 have ab:ht.map (Polynomial.mapRingHom alg) =
   (kd2 Fpoly).coeff 1+Polynomial.C (Polynomial.C (a9 t))*(kd2 Fpoly).coeff 2:=by
  rw[a8 1,a8 2]
  simp only[ht,f1,f2,a9,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.coe_mapRingHom,RingHom.comp_apply]
 refine ⟨fun h0 => al (by rw[← ab,h0,Polynomial.map_zero]),fun hres0 => aj ?_⟩
 rw[a8 0,← ab,Polynomial.natDegree_map_eq_of_injective a7,
  Polynomial.natDegree_map_eq_of_injective a7,Polynomial.resultant_map_map,hres0,map_zero]
