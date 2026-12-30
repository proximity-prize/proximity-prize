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
local notation (priority := high) "X" => Polynomial.X
def IAt {α:Type*} (lo hi:α ->ℕ × ℕ) (CfA CIx:ℕ):ℕ ->ℕ ->List α ->Bool
 | K3,K2,[]=>decide (CfA*K2<=K3*CIx)
 | K3,K2,c::cs=>
   (lo c).2 !=0 && (hi c).2 !=0 &&
   decide ((lo c).1*K2<=K3*(lo c).2) &&
   IAt lo hi CfA CIx (hi c).1 (hi c).2 cs
def GSs {α:Type*} (lo hi:α ->ℕ × ℕ) (DoC DFF CfA CIx:ℕ):List α ->Bool
 | []=>false
 | c::cs=>
   (lo c).2 !=0 && (hi c).2 !=0 &&
   decide ((lo c).1*DFF<=DoC*(lo c).2) &&
   IAt lo hi CfA CIx (hi c).1 (hi c).2 cs
private lemma K7 {a b c d:ℕ} (hb:0<b) (hd:0<d) (h:a*d<=c*b):
  (a:ℚ)/(b:ℚ)<=(c:ℚ)/(d:ℚ):=by
 have hbQ:(0:ℚ)<b:=by exact_mod_cast hb
 have hdQ:(0:ℚ)<d:=by exact_mod_cast hd
 rw[div_le_div_iff₀ hbQ hdQ]
 exact_mod_cast h
private lemma K8 {α:Type*} (lo hi:α ->ℕ × ℕ) (CfA CIx:ℕ) (Fr3:0<CIx):
  ∀ (L:List α) (K3 K2:ℕ) (_:0<K2),
   IAt lo hi CfA CIx K3 K2 L=true ->
   ∀ x:ℚ,(K3:ℚ)/(K2:ℚ)<x ->x<=(CfA:ℚ)/(CIx:ℚ) ->
   ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)<=x/\x<=((hi c).1:ℚ)/((hi c).2:ℚ):=by
 intro L
 induction L with
 | nil=>
   intro K3 K2 hcurD AM9 x hlt hle
   have h1:CfA*K2<=K3*CIx:=decide_eq_true_eq.mp AM9
   have h2:=K7 Fr3 hcurD h1
   linarith
 | cons c cs ih=>
   intro K3 K2 hcurD AM9 x hlt hle
   unfold IAt at AM9
   simp only[Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at AM9
   rcases AM9 with ⟨⟨⟨hloD0,hhiD0⟩,hcross⟩,CMk⟩
   have K6:0<(lo c).2:=Nat.pos_of_ne_zero hloD0
   have K5:0<(hi c).2:=Nat.pos_of_ne_zero hhiD0
   have K4:((lo c).1:ℚ)/((lo c).2:ℚ)<=x:=
    (K7 K6 hcurD hcross).trans hlt.le
   rcases le_or_gt x (((hi c).1:ℚ)/((hi c).2:ℚ)) with hx_le | hx_gt
   .exact ⟨c,by simp,K4,hx_le⟩
   .obtain ⟨c',hc',h1,h2⟩:=ih (hi c).1 (hi c).2 K5 CMk x hx_gt hle
    exact ⟨c',by simp[hc'],h1,h2⟩
theorem Mxv {α:Type*} (lo hi:α ->ℕ × ℕ)
  (DoC DFF CfA CIx:ℕ) (HXC:0<DFF) (Fr3:0<CIx)
  (L:List α) (AM9:GSs lo hi DoC DFF CfA CIx L=true)
  (x:ℚ) (hlo:(DoC:ℚ)/(DFF:ℚ)<=x) (hhi:x<=(CfA:ℚ)/(CIx:ℚ)):
  ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)<=x/\x<=((hi c).1:ℚ)/((hi c).2:ℚ):=by
 cases L with
 | nil=>simp[GSs] at AM9
 | cons c cs=>
   unfold GSs at AM9
   simp only[Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at AM9
   rcases AM9 with ⟨⟨⟨hloD0,hhiD0⟩,hcross⟩,CMk⟩
   have K6:0<(lo c).2:=Nat.pos_of_ne_zero hloD0
   have K5:0<(hi c).2:=Nat.pos_of_ne_zero hhiD0
   have K4:((lo c).1:ℚ)/((lo c).2:ℚ)<=x:=
    (K7 K6 HXC hcross).trans hlo
   rcases le_or_gt x (((hi c).1:ℚ)/((hi c).2:ℚ)) with hx_le | hx_gt
   .exact ⟨c,by simp,K4,hx_le⟩
   .obtain ⟨c',hc',h1,h2⟩:=K8 lo hi CfA CIx Fr3 cs (hi c).1 (hi c).2 K5 CMk x hx_gt hhi
    exact ⟨c',by simp[hc'],h1,h2⟩
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
noncomputable def AiB (wY:ℕ) (f:Nd A):ℕ:=
 f.support.sup fun j=>(f.coeff j).natDegree+j*wY
lemma urH (wY W:ℕ) (f:Nd A):
  AiB wY f<=W↔∀ j i,(f.coeff j).coeff i≠0 ->i+j*wY<=W:=by
 unfold AiB;rw[Finset.sup_le_iff]
 constructor
 .intro h j i hnz
  have hj:j∈f.support:=Polynomial.mem_support_iff.mpr fun h0=>hnz (by simp[h0])
  have hi:i<=(f.coeff j).natDegree:=Polynomial.le_natDegree_of_ne_zero hnz
  have:=h j hj;omega
 .intro h j hj
  have UA:f.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  exact h j _ (Polynomial.leadingCoeff_ne_zero.mpr UA)
noncomputable def BIh (x0 y0:A) (f:Nd A):ℕ:=by
 classical
 let s:=VZ x0 y0 f
 let A09:=s.support.biUnion fun j=>(s.coeff j).support.image fun i=>i+j
 exact if h:A09.Nonempty then A09.min' h else 0
private lemma uzO (x0 y0:A) (f:Nd A):VZ x0 y0 f=0↔f=0:=by
 constructor
 .intro h
  have hinv:VZ (-x0) (-y0) (VZ x0 y0 f)=f:=by
   unfold VZ
   rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
    Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp]
   have hC:(Polynomial.compRingHom (C (-x0)+X)) (C y0)=C y0:=by
    simp[Polynomial.compRingHom]
   rw[hC,show C (C y0)+(C (C (-y0))+X)=X by rw[<-add_assoc,<-map_add,<-map_add];simp,
    Polynomial.comp_X,Polynomial.map_map]
   have hcomp:(Polynomial.compRingHom (C (-x0)+X)).comp (Polynomial.compRingHom (C x0+X))=
     RingHom.id (Polynomial A):=by
    ext
    .simp[Polynomial.compRingHom]
    .simp[Polynomial.compRingHom]
   rw[hcomp,Polynomial.map_id]
  rw[h] at hinv
  have h0:VZ (-x0) (-y0) (0:Nd A)=0:=by unfold VZ;simp
  rw[h0] at hinv;exact hinv.symm
 .rintro rfl;unfold VZ;simp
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
 have hle:A09.min' UA<=i+j:=Finset.min'_le A09 (i+j) AEr
 omega
lemma G2U (x0 y0:A) {f:Nd A} (hf:f≠0) {m:ℕ}
  (hm:BR8 x0 y0 f m):m<=BIh x0 y0 f:=by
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
 .rw[hf i1 j1 h1,zero_mul]
 .rw[hg i2 j2 (by omega),mul_zero]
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
    (∀ i j,i+j<m ->(s.coeff j).coeff i=0) ->
    (∃ i j,i+j=m/\(s.coeff j).coeff i≠0) ->
    ∃ j0,j0<=m/\(s.coeff j0).coeff (m-j0)≠0/\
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
  have IuG:∃ i j,i+j=mf/\(sf.coeff j).coeff i≠0:=by
   let A09:=sf.support.biUnion fun j=>(sf.coeff j).support.image fun i=>i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hsf
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have UA:A09.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have hbm:mf=A09.min' UA:=by dsimp[mf];unfold BIh;simp only[A09,sf,UA,↓reduceDIte]
   have AEr:A09.min' UA∈A09:=Finset.min'_mem A09 UA
   rcases Finset.mem_biUnion.mp AEr with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans hbm.symm,Polynomial.mem_support_iff.mp hi'm⟩
  have IuH:∃ i j,i+j=mg/\(sg.coeff j).coeff i≠0:=by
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
   .rw[Polynomial.coeff_mul,Finset.sum_eq_single (mf-j1,mg-j2)]
    .exact mul_ne_zero hj1_nz hj2_nz
    .intro ⟨i1,i2⟩ hi UA
     have ACa:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
     by_cases h1:i1+j1<mf
     .rw[um7 x0 y0 f i1 j1 h1,zero_mul]
     .have h2:i2+j2<mg:=by by_contra hge;apply UA;ext<;>dsimp<;>omega
      rw[um7 x0 y0 g i2 j2 h2,mul_zero]
    .intro h;simp at h
   .intro ⟨b1,b2⟩ hb UA
    have ACa:b1+b2=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero;intro ⟨i1,i2⟩ hi
    have O9Q:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
    by_cases h1:i1+b1<mf
    .rw[um7 x0 y0 f i1 b1 h1,zero_mul]
    .by_cases h2:i2+b2<mg
     .rw[um7 x0 y0 g i2 b2 h2,mul_zero]
     .have FRl:i1=mf-b1:=by omega
      have FRm:i2=mg-b2:=by omega
      by_cases hb1:b1<j1
      .rw[FRl,hj1_min b1 hb1,zero_mul]
      .have hb2:b2<j2:=by by_contra hge;apply UA;ext<;>dsimp<;>omega
       rw[FRm,hj2_min b2 hb2,mul_zero]
   .intro h;simp at h
  by_contra hgt;push Not at hgt
  exact Ilv (um7 x0 y0 (f*g) ((mf-j1)+(mg-j2)) (j1+j2) (by omega))
 .exact G2U x0 y0 (mul_ne_zero hf hg)
   (JiX x0 y0 f g _ _ (um7 x0 y0 f) (um7 x0 y0 g))
lemma JiY [CharP A 2] (x0 y0:A) (g:Nd A)
  (Dbn:∀ j i,(g.coeff j).coeff i≠0 ->i % 2=0/\j % 2=0):
  BIh x0 y0 g % 2=0:=by
 classical
 have Ie3:∀ j i,((VZ x0 y0 g).coeff j).coeff i≠0 ->i % 2=0/\j % 2=0:=by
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
    ((VZ x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff j).coeff i≠0 ->
    i % 2=0/\j % 2=0:=by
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
     (∀ r,u.coeff r≠0 ->r % 2=0) ->
     (((C u*((C (C (y0 ^ 2)) ^ k*(X ^ 2) ^ m)*(Nat.choose b k:Nd A))).coeff j).coeff i=0):=by
    intro u k m hu
    have h1:C u*((C (C (y0 ^ 2)) ^ k*(X ^ 2) ^ m)*(Nat.choose b k:Nd A))=
      C (u*C (y0 ^ 2) ^ k*(Nat.choose b k:Polynomial A))*X ^ (2*m):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul];ring
    rw[h1,Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjm
    .rw[mul_assoc,<-map_pow C,<-map_natCast C,<-map_mul C,Polynomial.coeff_mul_C]
     by_cases hi_ev:i % 2=0
     .exfalso;exact hnot ⟨hi_ev,by omega⟩
     .have:u.coeff i=0:=by by_contra h;exact hi_ev (hu i h)
      rw[this,zero_mul]
    .simp
   have Iun:∀ r,(C c*∑ m∈Finset.range (a+1),C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0 ->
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
    .omega
    .exact absurd rfl hm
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
 .subst hg;simp[BIh,VZ]
 .let s:=VZ x0 y0 g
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
end KerDResultants
section KerD2UFD
variable {F:Type*} [Field F] [CharP F 2]
lemma u1w {A:Type*} [CommRing A] [CharP A 2] (p:Polynomial A):
  p.derivative=0↔∀ j,j % 2=1 ->p.coeff j=0:=by
 constructor
 .intro h j hj
  have h0:=congrArg (fun q:Polynomial A=>q.coeff (j-1)) h
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,<-Nat.cast_succ,Nat.succ_eq_add_one,
   show j-1+1=j by omega] at h0
  have A1z:((j:ℕ):A)=1:=by
   have:j=2*(j/2)+1:=by omega
   rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    CharTwo.two_eq_zero,zero_mul,zero_add]
  rwa [A1z,mul_one] at h0
 .intro h;ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,<-Nat.cast_succ]
  by_cases hn:(n+1) % 2=1
  .rw[h (n+1) hn,zero_mul]
  .have hev:((n+1:ℕ):A)=0:=by
    have:n+1=2*((n+1)/2):=by omega
    rw[this,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
   rw[hev,mul_zero]
lemma GAE {A:Type*} [CommRing A] [CharP A 2] {p:Polynomial A}
  (hp:p.derivative=0):p.natDegree % 2=0:=by
 by_cases h0:p=0
 .simp[h0]
 .by_contra UA
  have A1z:p.natDegree % 2=1:=by omega
  have hz:=(u1w p).mp hp p.natDegree A1z
  exact Polynomial.leadingCoeff_ne_zero.mpr h0 hz
lemma ICk (g:Nd F):(ubi.ABp g).natDegree<=g.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
 rw[ubi.ATa,Polynomial.coeff_eq_zero_of_natDegree_lt hj,Polynomial.derivative_zero]
lemma GAF (f g:Nd F) (h:f.derivative=ubi.ABp g):
  f.natDegree<=g.natDegree+1\/f.natDegree % 2=0:=by
 by_cases hev:f.natDegree % 2=0
 .exact Or.inr hev
 .left
  have hf0:f≠0:=by intro h0;simp[h0] at hev
  have A1z:f.natDegree % 2=1:=by omega
  have AGG:1<=f.natDegree:=by omega
  have A2R:(f.derivative).coeff (f.natDegree-1)≠0:=by
   rw[Polynomial.coeff_derivative,<-Nat.cast_succ,Nat.succ_eq_add_one,
    show f.natDegree-1+1=f.natDegree by omega]
   have hc1:((f.natDegree:ℕ):Polynomial F)=1:=by
    have:f.natDegree=2*(f.natDegree/2)+1:=by omega
    rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
     CharTwo.two_eq_zero,zero_mul,zero_add]
   rw[hc1,mul_one]
   exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have B6h:f.natDegree-1<=(f.derivative).natDegree:=Polynomial.le_natDegree_of_ne_zero A2R
  have CfE:(f.derivative).natDegree<=g.natDegree:=by rw[h];exact ICk g
  omega
theorem IB5 {XB:Wa F} (C9k:ADM XB=0) (AOH:XB.natDegree<=2):
  (XB.coeff 2).derivative=0/\
  (XB.coeff 2).natDegree % 2=0/\
  (XB.coeff 1).derivative=ubi.ABp (XB.coeff 2)/\
  ((XB.coeff 1).natDegree<=(XB.coeff 2).natDegree+1\/(XB.coeff 1).natDegree % 2=0)/\
  (XB.coeff 0).derivative=ubi.ABp (XB.coeff 1)/\
  ((XB.coeff 0).natDegree<=(XB.coeff 1).natDegree+1\/(XB.coeff 0).natDegree % 2=0):=by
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
  rw[zero_add,add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 have hc1:=congrArg (fun Q:Wa F=>Q.coeff 1) C9k
 rw[uhv,Polynomial.coeff_zero] at hc1
 simp only[one_ne_zero,↓reduceIte,Nat.sub_self] at hc1
 have EzZ:(XB.coeff 0).derivative=ubi.ABp (XB.coeff 1):=by
  have h:=congrArg (·+ubi.ABp (XB.coeff 1)) hc1
  rw[zero_add,add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact ⟨hc3,GAE hc3,Gpx,
  GAF _ _ Gpx,EzZ,
  GAF _ _ EzZ⟩
