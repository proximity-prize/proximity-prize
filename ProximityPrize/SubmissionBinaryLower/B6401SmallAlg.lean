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
open ucn ukp
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
def bY {α:Type*} (lo hi:α -> ℕ × ℕ) (endN endD:ℕ):ℕ -> ℕ ->List α ->Bool
 | curN,curD,[] => decide (endN*curD<=curN*endD)
 | curN,curD,c :: cs =>
   (lo c).2 != 0 && (hi c).2 != 0 &&
   decide ((lo c).1*curD<=curN*(lo c).2) &&
   bY lo hi endN endD (hi c).1 (hi c).2 cs
def checkCover {α:Type*} (lo hi:α -> ℕ × ℕ) (startN startD endN endD:ℕ):List α ->Bool
 | [] => false
 | c :: cs =>
   (lo c).2 != 0 && (hi c).2 != 0 &&
   decide ((lo c).1*startD<=startN*(lo c).2) &&
   bY lo hi endN endD (hi c).1 (hi c).2 cs
private lemma a7 {a b c d:ℕ} (hb:0<b) (hd:0<d) (h:a*d<=c*b) :
  (a:ℚ)/(b:ℚ)<=(c:ℚ)/(d:ℚ):=by
 have ai:(0:ℚ)<b:=by exact_mod_cast hb
 have ab:(0:ℚ)<d:=by exact_mod_cast hd
 rw[div_le_div_iff₀ ai ab]
 exact_mod_cast h
private lemma a9 {α:Type*} (lo hi:α -> ℕ × ℕ) (endN endD:ℕ) (ai:0<endD) :
  ∀ (L:List α) (curN curD:ℕ) (_:0<curD),
   bY lo hi endN endD curN curD L=true →
   ∀ x:ℚ,(curN:ℚ)/(curD:ℚ)<x->x<=(endN:ℚ)/(endD:ℚ) →
   ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)<=x/\x<=((hi c).1:ℚ)/((hi c).2:ℚ):=by
 intro L
 induction L with
 | nil =>
   intro curN curD hcurD hchk x hlt hle
   have h1:endN*curD<=curN*endD:=decide_eq_true_eq.mp hchk
   have h2:=a7 ai hcurD h1
   linarith
 | cons c cs ih =>
   intro curN curD hcurD hchk x hlt hle
   unfold bY at hchk
   simp only[Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at hchk
   rcases hchk with ⟨⟨⟨hloD0,hhiD0⟩,hcross⟩,hrest⟩
   have ak:0<(lo c).2:=Nat.pos_of_ne_zero hloD0
   have aj:0<(hi c).2:=Nat.pos_of_ne_zero hhiD0
   have ab:((lo c).1:ℚ)/((lo c).2:ℚ)<=x:=
    (a7 ak hcurD hcross).trans hlt.le
   rcases le_or_gt x (((hi c).1:ℚ)/((hi c).2:ℚ)) with hx_le|hx_gt
   ·exact ⟨c,by simp,ab,hx_le⟩
   ·obtain ⟨c',hc',h1,h2⟩:=ih (hi c).1 (hi c).2 aj hrest x hx_gt hle
    exact ⟨c',by simp[hc'],h1,h2⟩
theorem uAuc {α:Type*} (lo hi:α -> ℕ × ℕ)
  (startN startD endN endD:ℕ) (ai:0<startD) (ak:0<endD)
  (L:List α) (ab:checkCover lo hi startN startD endN endD L=true)
  (x:ℚ) (ao:(startN:ℚ)/(startD:ℚ)<=x) (ap:x<=(endN:ℚ)/(endD:ℚ)) :
  ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)<=x/\x<=((hi c).1:ℚ)/((hi c).2:ℚ):=by
 cases L with
 | nil => simp[checkCover] at ab
 | cons c cs =>
   unfold checkCover at ab
   simp only[Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at ab
   rcases ab with ⟨⟨⟨hloD0,hhiD0⟩,hcross⟩,hrest⟩
   have al:0<(lo c).2:=Nat.pos_of_ne_zero hloD0
   have am:0<(hi c).2:=Nat.pos_of_ne_zero hhiD0
   have aj:((lo c).1:ℚ)/((lo c).2:ℚ)<=x:=
    (a7 al ai hcross).trans ao
   rcases le_or_gt x (((hi c).1:ℚ)/((hi c).2:ℚ)) with hx_le|hx_gt
   ·exact ⟨c,by simp,aj,hx_le⟩
   ·obtain ⟨c',hc',h1,h2⟩:=a9 lo hi endN endD ak cs (hi c).1 (hi c).2 am hrest x hx_gt ap
    exact ⟨c',by simp[hc'],h1,h2⟩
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
  have ab:f.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  exact h j _ (Polynomial.leadingCoeff_ne_zero.mpr ab)
noncomputable def biMult (x0 y0:A) (f:Jas A):ℕ:=by
 classical
 let s:=YKV x0 y0 f
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 exact if h:degs.Nonempty then degs.min' h else 0
private lemma a8 (x0 y0:A) (f:Jas A):YKV x0 y0 f=0↔f=0:=by
 constructor
 ·intro h
  have ab:YKV (-x0) (-y0) (YKV x0 y0 f)=f:=by
   unfold YKV
   rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
    Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp]
   have hC:(Polynomial.compRingHom (C (-x0)+X)) (C y0)=C y0:=by
    simp[Polynomial.compRingHom]
   rw[hC,show C (C y0)+(C (C (-y0))+X)=X by rw[← add_assoc,← map_add,← map_add];simp,
    Polynomial.comp_X,Polynomial.map_map]
   have ai:(Polynomial.compRingHom (C (-x0)+X)).comp (Polynomial.compRingHom (C x0+X)) =
     RingHom.id (Polynomial A):=by
    ext
    ·simp[Polynomial.compRingHom]
    ·simp[Polynomial.compRingHom]
   rw[ai,Polynomial.map_id]
  rw[h] at ab
  have h0:YKV (-x0) (-y0) (0:Jas A)=0:=by unfold YKV;simp
  rw[h0] at ab;exact ab.symm
 ·rintro rfl;unfold YKV;simp
lemma um7 (x0 y0:A) (f:Jas A):YL2 x0 y0 f (biMult x0 y0 f):=by
 classical
 intro i j hij
 by_contra hnz
 let s:=YKV x0 y0 f
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 have ab:i+j∈degs:=Finset.mem_biUnion.mpr ⟨j,
  Polynomial.mem_support_iff.mpr fun h0 => hnz (by change (s.coeff j).coeff i=0;rw[h0,Polynomial.coeff_zero]),
  Finset.mem_image.mpr ⟨i,Polynomial.mem_support_iff.mpr hnz,rfl⟩⟩
 have ai:degs.Nonempty:=⟨i+j,ab⟩
 have hbm:biMult x0 y0 f=degs.min' ai:=by unfold biMult;simp only[degs,s,ai,↓reduceDIte]
 have hle:degs.min' ai<=i+j:=Finset.min'_le degs (i+j) ab
 omega
lemma uAF1 (x0 y0:A) {f:Jas A} (hf:f≠0) {m:ℕ}
  (hm:YL2 x0 y0 f m):m<=biMult x0 y0 f:=by
 classical
 let s:=YKV x0 y0 f
 have hs:s≠0:=fun h => hf ((a8 x0 y0 f).mp h)
 obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
 obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 have ab:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
 have ai:biMult x0 y0 f=degs.min' ab:=by unfold biMult;simp only[degs,s,ab,↓reduceDIte]
 rw[ai]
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
theorem biMult_mul (x0 y0:A) {f g:Jas A} (hf:f≠0) (hg:g≠0) :
  biMult x0 y0 (f*g)=biMult x0 y0 f+biMult x0 y0 g:=by
 classical
 apply le_antisymm
 ·
  let sf:=YKV x0 y0 f
  let sg:=YKV x0 y0 g
  have aC:sf≠0:=fun h => hf ((a8 x0 y0 f).mp h)
  have aB:sg≠0:=fun h => hg ((a8 x0 y0 g).mp h)
  let mf:=biMult x0 y0 f
  let mg:=biMult x0 y0 g
  have ai:∀ (s:Jas A) (hs:s≠0) (m:ℕ),
    (∀ i j,i+j < m->(s.coeff j).coeff i=0) →
    (∃ i j,i+j=m/\(s.coeff j).coeff i≠0) →
    ∃ j0,j0<=m/\(s.coeff j0).coeff (m-j0)≠0/\
     ∀ j'<j0,(s.coeff j').coeff (m-j')=0:=by
   intro s _ m _ hex
   let Js:=(Finset.range (m+1)).filter fun j => (s.coeff j).coeff (m-j)≠0
   have aG:Js.Nonempty:=by
    obtain ⟨i,j,hij,aH⟩:=hex
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [show m-j=i by omega]⟩⟩
   let j0:=Js.min' aG
   have aw:=Finset.mem_filter.mp (Finset.min'_mem Js aG)
   refine ⟨j0,by have:=Finset.mem_range.mp aw.1;omega,aw.2,fun j' hj' => ?_⟩
   by_contra aH
   have aj:j'∈Js:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=Finset.mem_range.mp aw.1;omega),aH⟩
   have:=Finset.min'_le Js j' aj;omega
  have av:∃ i j,i+j=mf/\(sf.coeff j).coeff i≠0:=by
   let degs:=sf.support.biUnion fun j => (sf.coeff j).support.image fun i => i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr aC
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have ab:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have aA:mf=degs.min' ab:=by dsimp[mf];unfold biMult;simp only[degs,sf,ab,↓reduceDIte]
   have aj:degs.min' ab∈degs:=Finset.min'_mem degs ab
   rcases Finset.mem_biUnion.mp aj with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans aA.symm,Polynomial.mem_support_iff.mp hi'm⟩
  have aq:∃ i j,i+j=mg/\(sg.coeff j).coeff i≠0:=by
   let degs:=sg.support.biUnion fun j => (sg.coeff j).support.image fun i => i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr aB
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have ab:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have aA:mg=degs.min' ab:=by dsimp[mg];unfold biMult;simp only[degs,sg,ab,↓reduceDIte]
   have aj:degs.min' ab∈degs:=Finset.min'_mem degs ab
   rcases Finset.mem_biUnion.mp aj with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans aA.symm,Polynomial.mem_support_iff.mp hi'm⟩
  obtain ⟨j1,hj1_le,ap,al⟩:=ai sf aC mf (um7 x0 y0 f) av
  obtain ⟨j2,hj2_le,ao,ak⟩:=ai sg aB mg (um7 x0 y0 g) aq
  have am:((YKV x0 y0 (f*g)).coeff (j1+j2)).coeff ((mf-j1)+(mg-j2))≠0:=by
   rw[ukZ,Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   ·rw[Polynomial.coeff_mul,Finset.sum_eq_single (mf-j1,mg-j2)]
    ·exact mul_ne_zero ap ao
    ·intro ⟨i1,i2⟩ hi ab
     have aD:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
     by_cases h1:i1+j1 < mf
     ·rw[um7 x0 y0 f i1 j1 h1,zero_mul]
     ·have h2:i2+j2 < mg:=by by_contra hge;apply ab;ext<;>dsimp<;>omega
      rw[um7 x0 y0 g i2 j2 h2,mul_zero]
    ·intro h;simp at h
   ·intro ⟨b1,b2⟩ hb ab
    have aD:b1+b2=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro ⟨i1,i2⟩ hi
    have hisum:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
    by_cases h1:i1+b1 < mf
    ·rw[um7 x0 y0 f i1 b1 h1,zero_mul]
    ·by_cases h2:i2+b2 < mg
     ·rw[um7 x0 y0 g i2 b2 h2,mul_zero]
     ·have aF:i1=mf-b1:=by omega
      have aI:i2=mg-b2:=by omega
      by_cases hb1:b1<j1
      ·rw[aF,al b1 hb1,zero_mul]
      ·have aL:b2<j2:=by by_contra hge;apply ab;ext<;>dsimp<;>omega
       rw[aI,ak b2 aL,mul_zero]
   ·intro h;simp at h
  by_contra hgt;push Not at hgt
  exact am (um7 x0 y0 (f*g) ((mf-j1)+(mg-j2)) (j1+j2) (by omega))
 ·exact uAF1 x0 y0 (mul_ne_zero hf hg)
   (uAZ5 x0 y0 f g _ _ (um7 x0 y0 f) (um7 x0 y0 g))
lemma uAZ6 [CharP A 2] (x0 y0:A) (g:Jas A)
  (aB:∀ j i,(g.coeff j).coeff i≠0->i % 2=0/\j % 2=0) :
  biMult x0 y0 g % 2=0:=by
 classical
 have aj:∀ j i,((YKV x0 y0 g).coeff j).coeff i≠0->i % 2=0/\j % 2=0:=by
  have ao:∀ u v:Polynomial A,(u+v) ^ 2=u ^ 2+v ^ 2:=by
   intro u v
   have h2:(2:Polynomial A)=0:=CharTwo.two_eq_zero
   calc
    (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
    _=u ^ 2+v ^ 2:=by rw[h2];ring
  have ap:∀ u v:Jas A,(u+v) ^ 2=u ^ 2+v ^ 2:=by
   intro u v
   have h2:(2:Jas A)=0:=CharTwo.two_eq_zero
   calc
    (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
    _=u ^ 2+v ^ 2:=by rw[h2];ring
  have ab:∀ (c:A) (a b:ℕ) (j i:ℕ),
    ((YKV x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff j).coeff i≠0 →
    i % 2=0/\j % 2=0:=by
   intro c a b j i hnz
   unfold YKV at hnz
   rw[Polynomial.map_monomial,Polynomial.coe_compRingHom] at hnz
   dsimp only at hnz
   rw[Polynomial.monomial_comp,Polynomial.monomial_comp] at hnz
   have aJ:(C x0+X:Polynomial A) ^ (2*a)=(C (x0 ^ 2)+X ^ 2) ^ a:=by
    rw[pow_mul,ao,map_pow]
   have aI:(C (C y0)+X:Jas A) ^ (2*b)=(C (C (y0 ^ 2))+X ^ 2) ^ b:=by
    rw[pow_mul,ap,map_pow,map_pow]
   rw[aJ,aI,add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,
    udi,udi] at hnz
   obtain ⟨l,_,aD⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   by_contra hnot
   have ai:∀ (u:Polynomial A) (k m:ℕ),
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
   have aA:∀ r,(C c * ∑ m∈Finset.range (a+1),C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0 →
     r % 2=0:=by
    intro r hr
    rw[Polynomial.coeff_C_mul,udi] at hr
    have ak : ∑ m∈Finset.range (a+1),(C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0:=
     right_ne_zero_of_mul hr
    obtain ⟨m,_,hm⟩:=Finset.exists_ne_zero_of_sum_ne_zero ak
    have hm':C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A) =
      C ((x0 ^ 2) ^ m*(Nat.choose a m:A))*X ^ (2*(a-m)):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul];ring
    rw[hm',Polynomial.coeff_C_mul_X_pow] at hm
    split_ifs at hm with hrm
    ·omega
    ·exact absurd rfl hm
   have am:=ai _ l (b-l) aA
   rw[Finset.mul_sum] at am
   exact aD am
  intro j i hnz
  have aq:g = ∑ b∈g.support,∑ a∈(g.coeff b).support,
    Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a)):=by
   conv_lhs => rw[g.as_sum_support]
   apply Finset.sum_congr rfl;intro b _
   conv_lhs => rw[(g.coeff b).as_sum_support]
   rw[map_sum]
  have al:YKV x0 y0 g = ∑ b∈g.support,∑ a∈(g.coeff b).support,
    YKV x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a))):=by
   conv_lhs => rw[aq]
   unfold YKV;simp only[Polynomial.map_sum,Polynomial.sum_comp]
  rw[al,udi,udi] at hnz
  obtain ⟨b,hb,aw⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw[udi,udi] at aw
  obtain ⟨a,ha,av⟩:=Finset.exists_ne_zero_of_sum_ne_zero aw
  have aG:=aB b a (Polynomial.mem_support_iff.mp ha)
  have aH:b=2*(b/2):=by omega
  have aL:a=2*(a/2):=by omega
  rw[aH,aL] at av
  exact ab _ (a/2) (b/2) j i av
 by_cases hg:g=0
 ·subst hg;simp[biMult,YKV]
 ·let s:=YKV x0 y0 g
  have hs:s≠0:=fun h => hg ((a8 x0 y0 g).mp h)
  let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
  obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
  obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
  have aC:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
  have aK:biMult x0 y0 g=degs.min' aC:=by unfold biMult;simp only[degs,s,aC,↓reduceDIte]
  rw[aK]
  have aF:=Finset.min'_mem degs aC
  rcases Finset.mem_biUnion.mp aF with ⟨j',_,hi'⟩
  rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
  have aG:=aj j' i' (Polynomial.mem_support_iff.mp hi'm)
  omega
end BiPolyAlgebra
section KerDResultants
end KerDResultants
section KerD2UFD
variable {F:Type*} [Field F] [CharP F 2]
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
  ·have ab:((n+1:ℕ):A)=0:=by
    have:n+1=2*((n+1)/2):=by omega
    rw[this,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
   rw[ab,mul_zero]
lemma uABJ {A:Type*} [CommRing A] [CharP A 2] {p:Polynomial A}
  (hp:p.derivative=0):p.natDegree % 2=0:=by
 by_cases h0:p=0
 ·simp[h0]
 ·by_contra hne
  have hodd:p.natDegree % 2=1:=by omega
  have hz:=(u1w p).mp hp p.natDegree hodd
  exact Polynomial.leadingCoeff_ne_zero.mpr h0 hz
lemma uAVY (g:Jas F):(ubi.dXBi g).natDegree<=g.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
 rw[ubi.coeff_dXBi,Polynomial.coeff_eq_zero_of_natDegree_lt hj,Polynomial.derivative_zero]
lemma uABK (f g:Jas F) (h:f.derivative=ubi.dXBi g) :
  f.natDegree<=g.natDegree+1\/f.natDegree % 2=0:=by
 by_cases hev:f.natDegree % 2=0
 ·exact Or.inr hev
 ·left
  have ai:f≠0:=by intro h0;simp[h0] at hev
  have hodd:f.natDegree % 2=1:=by omega
  have hpos:1<=f.natDegree:=by omega
  have ab:(f.derivative).coeff (f.natDegree-1)≠0:=by
   rw[Polynomial.coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,
    show f.natDegree-1+1=f.natDegree by omega]
   have aj:((f.natDegree:ℕ):Polynomial F)=1:=by
    have:f.natDegree=2*(f.natDegree/2)+1:=by omega
    rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
     CharTwo.two_eq_zero,zero_mul,zero_add]
   rw[aj,mul_one]
   exact Polynomial.leadingCoeff_ne_zero.mpr ai
  have hle1:f.natDegree-1<=(f.derivative).natDegree:=Polynomial.le_natDegree_of_ne_zero ab
  have hle2:(f.derivative).natDegree<=g.natDegree:=by rw[h];exact uAVY g
  omega
theorem uAUY {Fpoly:Jf9 F} (ab:JfU Fpoly=0) (hdeg:Fpoly.natDegree<=2) :
  (Fpoly.coeff 2).derivative=0/\
  (Fpoly.coeff 2).natDegree % 2=0/\
  (Fpoly.coeff 1).derivative=ubi.dXBi (Fpoly.coeff 2)/\
  ((Fpoly.coeff 1).natDegree<=(Fpoly.coeff 2).natDegree+1\/(Fpoly.coeff 1).natDegree % 2=0)/\
  (Fpoly.coeff 0).derivative=ubi.dXBi (Fpoly.coeff 1)/\
  ((Fpoly.coeff 0).natDegree<=(Fpoly.coeff 1).natDegree+1\/(Fpoly.coeff 0).natDegree % 2=0):=by
 have ao:ubi.dXBi (0:Jas F)=0:=by
  rw[Polynomial.ext_iff];intro j;simp[ubi.coeff_dXBi]
 have ai:=congrArg (fun Q:Jf9 F => Q.coeff 3) ab
 rw[uhv,Polynomial.coeff_zero,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Fpoly.natDegree<3),ao,zero_add] at ai
 simp only[show (3:ℕ)≠0 by omega,↓reduceIte,show 3-1=2 by rfl] at ai
 have am:=congrArg (fun Q:Jf9 F => Q.coeff 2) ab
 rw[uhv,Polynomial.coeff_zero] at am
 simp only[show (2:ℕ)≠0 by omega,↓reduceIte,show 2-1=1 by rfl] at am
 have aj:(Fpoly.coeff 1).derivative=ubi.dXBi (Fpoly.coeff 2):=by
  have h:=congrArg (·+ubi.dXBi (Fpoly.coeff 2)) am
  rw[zero_add,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 have al:=congrArg (fun Q:Jf9 F => Q.coeff 1) ab
 rw[uhv,Polynomial.coeff_zero] at al
 simp only[one_ne_zero,↓reduceIte,Nat.sub_self] at al
 have ak:(Fpoly.coeff 0).derivative=ubi.dXBi (Fpoly.coeff 1):=by
  have h:=congrArg (·+ubi.dXBi (Fpoly.coeff 1)) al
  rw[zero_add,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact ⟨ai,uABJ ai,aj,
  uABK _ _ aj,ak,
  uABK _ _ ak⟩
