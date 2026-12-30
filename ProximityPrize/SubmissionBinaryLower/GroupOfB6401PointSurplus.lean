import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
import ProximityPrize.SubmissionBinaryLower.ProtocolBridge6410
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
set_option Elab.async false
set_option linter.all false
section _Merged_B6401SmallAlg
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace ProximityPrize.SubmissionBinaryLower
namespace utP
open Polynomial ubl ubi ubw umb
open ucn ukp
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
def uASX {α:Type*} (lo hi:α -> ℕ × ℕ) (endN endD:ℕ):ℕ -> ℕ -> List α -> Bool
 | curN,curD,[] => decide (endN*curD <= curN*endD)
 | curN,curD,c :: cs =>
   (lo c).2 != 0 && (hi c).2 != 0 &&
   decide ((lo c).1*curD <= curN*(lo c).2) &&
   uASX lo hi endN endD (hi c).1 (hi c).2 cs
def checkCover {α:Type*} (lo hi:α -> ℕ × ℕ) (startN startD endN endD:ℕ):List α -> Bool
 | [] => false
 | c :: cs =>
   (lo c).2 != 0 && (hi c).2 != 0 &&
   decide ((lo c).1*startD <= startN*(lo c).2) &&
   uASX lo hi endN endD (hi c).1 (hi c).2 cs
private lemma uAky {a b c d:ℕ} (hb:0<b) (hd:0<d) (h:a*d <= c*b) :
  (a:ℚ)/(b:ℚ)<=(c:ℚ)/(d:ℚ):=by
 have hbQ:(0:ℚ)<b:=by exact_mod_cast hb
 have hdQ:(0:ℚ)<d:=by exact_mod_cast hd
 rw[div_le_div_iff₀ hbQ hdQ]
 exact_mod_cast h
private lemma uBcr {α:Type*} (lo hi:α -> ℕ × ℕ) (endN endD:ℕ) (hendD:0<endD) :
  ∀ (L:List α) (curN curD:ℕ) (_:0<curD),
   uASX lo hi endN endD curN curD L=true ->
   ∀ x:ℚ,(curN:ℚ)/(curD:ℚ)<x -> x<=(endN:ℚ)/(endD:ℚ) ->
   ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)<=x/\x<=((hi c).1:ℚ)/((hi c).2:ℚ):=by
 intro L
 induction L with
 | nil =>
   intro curN curD hcurD hchk x hlt hle
   have h1:endN*curD <= curN*endD:=decide_eq_true_eq.mp hchk
   have h2:=uAky hendD hcurD h1
   linarith
 | cons c cs ih =>
   intro curN curD hcurD hchk x hlt hle
   unfold uASX at hchk
   simp only[Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at hchk
   rcases hchk with ⟨⟨⟨hloD0,hhiD0⟩,hcross⟩,hrest⟩
   have hloD:0<(lo c).2:=Nat.pos_of_ne_zero hloD0
   have hhiD:0<(hi c).2:=Nat.pos_of_ne_zero hhiD0
   have hlo_le:((lo c).1:ℚ)/((lo c).2:ℚ)<=x :=
    (uAky hloD hcurD hcross).trans hlt.le
   rcases le_or_gt x (((hi c).1:ℚ)/((hi c).2:ℚ)) with hx_le | hx_gt
   .exact ⟨c,by simp,hlo_le,hx_le⟩
   .obtain ⟨c',hc',h1,h2⟩:=ih (hi c).1 (hi c).2 hhiD hrest x hx_gt hle
    exact ⟨c',by simp[hc'],h1,h2⟩
theorem uAuc {α:Type*} (lo hi:α -> ℕ × ℕ)
  (startN startD endN endD:ℕ) (hstartD:0<startD) (hendD:0<endD)
  (L:List α) (hchk:checkCover lo hi startN startD endN endD L=true)
  (x:ℚ) (hlo:(startN:ℚ)/(startD:ℚ)<=x) (hhi:x<=(endN:ℚ)/(endD:ℚ)) :
  ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)<=x/\x<=((hi c).1:ℚ)/((hi c).2:ℚ):=by
 cases L with
 | nil => simp[checkCover] at hchk
 | cons c cs =>
   unfold checkCover at hchk
   simp only[Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at hchk
   rcases hchk with ⟨⟨⟨hloD0,hhiD0⟩,hcross⟩,hrest⟩
   have hloD:0<(lo c).2:=Nat.pos_of_ne_zero hloD0
   have hhiD:0<(hi c).2:=Nat.pos_of_ne_zero hhiD0
   have hlo_le:((lo c).1:ℚ)/((lo c).2:ℚ)<=x :=
    (uAky hloD hstartD hcross).trans hlo
   rcases le_or_gt x (((hi c).1:ℚ)/((hi c).2:ℚ)) with hx_le | hx_gt
   .exact ⟨c,by simp,hlo_le,hx_le⟩
   .obtain ⟨c',hc',h1,h2⟩:=uBcr lo hi endN endD hendD cs (hi c).1 (hi c).2 hhiD hrest x hx_gt hhi
    exact ⟨c',by simp[hc'],h1,h2⟩
section BiPolyAlgebra
variable {A:Type*} [CommRing A] [IsDomain A]
noncomputable def wdegBiDom (wY:ℕ) (f:BiPoly A):ℕ :=
 f.support.sup fun j => (f.coeff j).natDegree+j*wY
lemma urH (wY W:ℕ) (f:BiPoly A) :
  wdegBiDom wY f<=W↔∀ j i,(f.coeff j).coeff i≠0 -> i+j*wY<=W:=by
 unfold wdegBiDom; rw[Finset.sup_le_iff]
 constructor
 .intro h j i hnz
  have hj:j∈f.support:=Polynomial.mem_support_iff.mpr fun h0 => hnz (by simp[h0])
  have hi:i<=(f.coeff j).natDegree:=Polynomial.le_natDegree_of_ne_zero hnz
  have:=h j hj; omega
 .intro h j hj
  have hne:f.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  exact h j _ (Polynomial.leadingCoeff_ne_zero.mpr hne)
noncomputable def biMult (x0 y0:A) (f:BiPoly A):ℕ:=by
 classical
 let s:=shiftBi x0 y0 f
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 exact if h:degs.Nonempty then degs.min' h else 0
private lemma uzO (x0 y0:A) (f:BiPoly A):shiftBi x0 y0 f=0↔f=0:=by
 constructor
 .intro h
  have hinv:shiftBi (-x0) (-y0) (shiftBi x0 y0 f)=f:=by
   unfold shiftBi
   rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
    Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp]
   have hC:(Polynomial.compRingHom (C (-x0)+X)) (C y0)=C y0:=by
    simp[Polynomial.compRingHom]
   rw[hC,show C (C y0)+(C (C (-y0))+X)=X by rw[<- add_assoc,<- map_add,<- map_add]; simp,
    Polynomial.comp_X,Polynomial.map_map]
   have hcomp:(Polynomial.compRingHom (C (-x0)+X)).comp (Polynomial.compRingHom (C x0+X)) =
     RingHom.id (Polynomial A):=by
    ext
    .simp[Polynomial.compRingHom]
    .simp[Polynomial.compRingHom]
   rw[hcomp,Polynomial.map_id]
  rw[h] at hinv
  have h0:shiftBi (-x0) (-y0) (0:BiPoly A)=0:=by unfold shiftBi; simp
  rw[h0] at hinv; exact hinv.symm
 .rintro rfl; unfold shiftBi; simp
lemma um7 (x0 y0:A) (f:BiPoly A):biMultGE x0 y0 f (biMult x0 y0 f):=by
 classical
 intro i j hij
 by_contra hnz
 let s:=shiftBi x0 y0 f
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 have hmem:i+j∈degs:=Finset.mem_biUnion.mpr ⟨j,
  Polynomial.mem_support_iff.mpr fun h0 => hnz (by change (s.coeff j).coeff i=0; rw[h0,Polynomial.coeff_zero]),
  Finset.mem_image.mpr ⟨i,Polynomial.mem_support_iff.mpr hnz,rfl⟩⟩
 have hne:degs.Nonempty:=⟨i+j,hmem⟩
 have hbm:biMult x0 y0 f=degs.min' hne:=by unfold biMult; simp only[degs,s,hne, ↓reduceDIte]
 have hle:degs.min' hne <= i+j:=Finset.min'_le degs (i+j) hmem
 omega
lemma uAF1 (x0 y0:A) {f:BiPoly A} (hf:f≠0) {m:ℕ}
  (hm:biMultGE x0 y0 f m):m<=biMult x0 y0 f:=by
 classical
 let s:=shiftBi x0 y0 f
 have hs:s≠0:=fun h => hf ((uzO x0 y0 f).mp h)
 obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
 obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
 let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
 have hne:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
 have hbm:biMult x0 y0 f=degs.min' hne:=by unfold biMult; simp only[degs,s,hne, ↓reduceDIte]
 rw[hbm]
 apply Finset.le_min'; intro d hd
 rcases Finset.mem_biUnion.mp hd with ⟨j',hj',hi'⟩
 rcases Finset.mem_image.mp hi' with ⟨i',hi'm,rfl⟩
 by_contra hlt; push Not at hlt
 exact Polynomial.mem_support_iff.mp hi'm (hm i' j' hlt)
lemma uAZ5 (x0 y0:A) (f g:BiPoly A) (mf mg:ℕ)
  (hf:biMultGE x0 y0 f mf) (hg:biMultGE x0 y0 g mg) :
  biMultGE x0 y0 (f*g) (mf+mg):=by
 intro i j hij
 rw[ukZ,Polynomial.coeff_mul,udi]
 apply Finset.sum_eq_zero; intro ⟨j1,j2⟩ hj
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero; intro ⟨i1,i2⟩ hi
 have hj_eq:j1+j2=j:=Finset.mem_antidiagonal.mp hj
 have hi_eq:i1+i2=i:=Finset.mem_antidiagonal.mp hi
 by_cases h1:i1+j1 < mf
 .rw[hf i1 j1 h1,zero_mul]
 .rw[hg i2 j2 (by omega),mul_zero]
theorem biMult_mul (x0 y0:A) {f g:BiPoly A} (hf:f≠0) (hg:g≠0) :
  biMult x0 y0 (f*g)=biMult x0 y0 f+biMult x0 y0 g:=by
 classical
 apply le_antisymm
 ·
  let sf:=shiftBi x0 y0 f
  let sg:=shiftBi x0 y0 g
  have hsf:sf≠0:=fun h => hf ((uzO x0 y0 f).mp h)
  have hsg:sg≠0:=fun h => hg ((uzO x0 y0 g).mp h)
  let mf:=biMult x0 y0 f
  let mg:=biMult x0 y0 g
  have hmin_pair:∀ (s:BiPoly A) (hs:s≠0) (m:ℕ),
    (∀ i j,i+j < m -> (s.coeff j).coeff i=0) ->
    (∃ i j,i+j=m/\(s.coeff j).coeff i≠0) ->
    ∃ j0,j0 <= m/\(s.coeff j0).coeff (m-j0)≠0 /\
     ∀ j'<j0,(s.coeff j').coeff (m-j')=0:=by
   intro s _ m _ hex
   let Js:=(Finset.range (m+1)).filter fun j => (s.coeff j).coeff (m-j)≠0
   have hJs:Js.Nonempty:=by
    obtain ⟨i,j,hij,hnz⟩:=hex
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [show m-j=i by omega]⟩⟩
   let j0:=Js.min' hJs
   have hj0:=Finset.mem_filter.mp (Finset.min'_mem Js hJs)
   refine ⟨j0,by have:=Finset.mem_range.mp hj0.1; omega,hj0.2,fun j' hj' => ?_⟩
   by_contra hnz
   have hmem:j'∈Js:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=Finset.mem_range.mp hj0.1; omega),hnz⟩
   have:=Finset.min'_le Js j' hmem; omega
  have hex_f:∃ i j,i+j=mf/\(sf.coeff j).coeff i≠0:=by
   let degs:=sf.support.biUnion fun j => (sf.coeff j).support.image fun i => i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hsf
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have hne:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have hbm:mf=degs.min' hne:=by dsimp[mf]; unfold biMult; simp only[degs,sf,hne, ↓reduceDIte]
   have hmem:degs.min' hne∈degs:=Finset.min'_mem degs hne
   rcases Finset.mem_biUnion.mp hmem with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans hbm.symm,Polynomial.mem_support_iff.mp hi'm⟩
  have hex_g:∃ i j,i+j=mg/\(sg.coeff j).coeff i≠0:=by
   let degs:=sg.support.biUnion fun j => (sg.coeff j).support.image fun i => i+j
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hsg
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
   have hne:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
   have hbm:mg=degs.min' hne:=by dsimp[mg]; unfold biMult; simp only[degs,sg,hne, ↓reduceDIte]
   have hmem:degs.min' hne∈degs:=Finset.min'_mem degs hne
   rcases Finset.mem_biUnion.mp hmem with ⟨j',_,hi'⟩
   rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
   exact ⟨i',j',heq.trans hbm.symm,Polynomial.mem_support_iff.mp hi'm⟩
  obtain ⟨j1,hj1_le,hj1_nz,hj1_min⟩:=hmin_pair sf hsf mf (um7 x0 y0 f) hex_f
  obtain ⟨j2,hj2_le,hj2_nz,hj2_min⟩:=hmin_pair sg hsg mg (um7 x0 y0 g) hex_g
  have hnz_fg:((shiftBi x0 y0 (f*g)).coeff (j1+j2)).coeff ((mf-j1)+(mg-j2))≠0:=by
   rw[ukZ,Polynomial.coeff_mul,udi]
   rw[Finset.sum_eq_single (j1,j2)]
   .rw[Polynomial.coeff_mul,Finset.sum_eq_single (mf-j1,mg-j2)]
    .exact mul_ne_zero hj1_nz hj2_nz
    .intro ⟨i1,i2⟩ hi hne
     have hsum:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
     by_cases h1:i1+j1 < mf
     .rw[um7 x0 y0 f i1 j1 h1,zero_mul]
     .have h2:i2+j2 < mg:=by by_contra hge; apply hne; ext<;>dsimp<;>omega
      rw[um7 x0 y0 g i2 j2 h2,mul_zero]
    .intro h; simp at h
   .intro ⟨b1,b2⟩ hb hne
    have hsum:b1+b2=j1+j2:=Finset.mem_antidiagonal.mp hb
    rw[Polynomial.coeff_mul]
    apply Finset.sum_eq_zero; intro ⟨i1,i2⟩ hi
    have hisum:i1+i2=(mf-j1)+(mg-j2):=Finset.mem_antidiagonal.mp hi
    by_cases h1:i1+b1 < mf
    .rw[um7 x0 y0 f i1 b1 h1,zero_mul]
    .by_cases h2:i2+b2 < mg
     .rw[um7 x0 y0 g i2 b2 h2,mul_zero]
     .have heq1:i1=mf-b1:=by omega
      have heq2:i2=mg-b2:=by omega
      by_cases hb1:b1<j1
      .rw[heq1,hj1_min b1 hb1,zero_mul]
      .have hb2:b2<j2:=by by_contra hge; apply hne; ext<;>dsimp<;>omega
       rw[heq2,hj2_min b2 hb2,mul_zero]
   .intro h; simp at h
  by_contra hgt; push Not at hgt
  exact hnz_fg (um7 x0 y0 (f*g) ((mf-j1)+(mg-j2)) (j1+j2) (by omega))
 .exact uAF1 x0 y0 (mul_ne_zero hf hg)
   (uAZ5 x0 y0 f g _ _ (um7 x0 y0 f) (um7 x0 y0 g))
lemma uAZ6 [CharP A 2] (x0 y0:A) (g:BiPoly A)
  (heven:∀ j i,(g.coeff j).coeff i≠0 -> i % 2=0/\j % 2=0) :
  biMult x0 y0 g % 2=0:=by
 classical
 have hsh_even:∀ j i,((shiftBi x0 y0 g).coeff j).coeff i≠0 -> i % 2=0/\j % 2=0:=by
  have hpow2X:∀ u v:Polynomial A,(u+v) ^ 2=u ^ 2+v ^ 2:=by
   intro u v
   have h2:(2:Polynomial A)=0:=CharTwo.two_eq_zero
   calc
    (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
    _=u ^ 2+v ^ 2:=by rw[h2]; ring
  have hpow2Y:∀ u v:BiPoly A,(u+v) ^ 2=u ^ 2+v ^ 2:=by
   intro u v
   have h2:(2:BiPoly A)=0:=CharTwo.two_eq_zero
   calc
    (u+v) ^ 2=u ^ 2+2*u*v+v ^ 2:=by ring
    _=u ^ 2+v ^ 2:=by rw[h2]; ring
  have hsh_monom:∀ (c:A) (a b:ℕ) (j i:ℕ),
    ((shiftBi x0 y0 (Polynomial.monomial (2*b) (Polynomial.monomial (2*a) c))).coeff j).coeff i≠0 ->
    i % 2=0/\j % 2=0:=by
   intro c a b j i hnz
   unfold shiftBi at hnz
   rw[Polynomial.map_monomial,Polynomial.coe_compRingHom] at hnz
   dsimp only at hnz
   rw[Polynomial.monomial_comp,Polynomial.monomial_comp] at hnz
   have hX2:(C x0+X:Polynomial A) ^ (2*a)=(C (x0 ^ 2)+X ^ 2) ^ a:=by
    rw[pow_mul,hpow2X,map_pow]
   have hY2:(C (C y0)+X:BiPoly A) ^ (2*b)=(C (C (y0 ^ 2))+X ^ 2) ^ b:=by
    rw[pow_mul,hpow2Y,map_pow,map_pow]
   rw[hX2,hY2,add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,
    udi,udi] at hnz
   obtain ⟨l,_,hlnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   by_contra hnot
   have hcoeff_ev:∀ (u:Polynomial A) (k m:ℕ),
     (∀ r,u.coeff r≠0 -> r % 2=0) ->
     (((C u*((C (C (y0 ^ 2)) ^ k*(X ^ 2) ^ m)*(Nat.choose b k:BiPoly A))).coeff j).coeff i=0):=by
    intro u k m hu
    have h1:C u*((C (C (y0 ^ 2)) ^ k*(X ^ 2) ^ m)*(Nat.choose b k:BiPoly A)) =
      C (u*C (y0 ^ 2) ^ k*(Nat.choose b k:Polynomial A))*X ^ (2*m):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul]; ring
    rw[h1,Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjm
    .rw[mul_assoc,<- map_pow C,<- map_natCast C,<- map_mul C,Polynomial.coeff_mul_C]
     by_cases hi_ev:i % 2=0
     .exfalso; exact hnot ⟨hi_ev,by omega⟩
     .have:u.coeff i=0:=by by_contra h; exact hi_ev (hu i h)
      rw[this,zero_mul]
    .simp
   have hu_ev:∀ r,(C c * ∑ m∈Finset.range (a+1),C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0 ->
     r % 2=0:=by
    intro r hr
    rw[Polynomial.coeff_C_mul,udi] at hr
    have hsum_ne : ∑ m∈Finset.range (a+1),(C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A)).coeff r≠0 :=
     right_ne_zero_of_mul hr
    obtain ⟨m,_,hm⟩:=Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hm':C (x0 ^ 2) ^ m*(X ^ 2) ^ (a-m)*(Nat.choose a m:Polynomial A) =
      C ((x0 ^ 2) ^ m*(Nat.choose a m:A))*X ^ (2*(a-m)):=by
     simp only[map_mul,map_pow,map_natCast,pow_mul]; ring
    rw[hm',Polynomial.coeff_C_mul_X_pow] at hm
    split_ifs at hm with hrm
    .omega
    .exact absurd rfl hm
   have hzero:=hcoeff_ev _ l (b-l) hu_ev
   rw[Finset.mul_sum] at hzero
   exact hlnz hzero
  intro j i hnz
  have hg_sum:g = ∑ b∈g.support, ∑ a∈(g.coeff b).support,
    Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a)):=by
   conv_lhs => rw[g.as_sum_support]
   apply Finset.sum_congr rfl; intro b _
   conv_lhs => rw[(g.coeff b).as_sum_support]
   rw[map_sum]
  have hsh_sum:shiftBi x0 y0 g = ∑ b∈g.support, ∑ a∈(g.coeff b).support,
    shiftBi x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a))):=by
   conv_lhs => rw[hg_sum]
   unfold shiftBi; simp only[Polynomial.map_sum,Polynomial.sum_comp]
  rw[hsh_sum,udi,udi] at hnz
  obtain ⟨b,hb,hbnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw[udi,udi] at hbnz
  obtain ⟨a,ha,hanz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hbnz
  have hpar:=heven b a (Polynomial.mem_support_iff.mp ha)
  have hb2:b=2*(b/2):=by omega
  have ha2:a=2*(a/2):=by omega
  rw[hb2,ha2] at hanz
  exact hsh_monom _ (a/2) (b/2) j i hanz
 by_cases hg:g=0
 .subst hg; simp[biMult,shiftBi]
 .let s:=shiftBi x0 y0 g
  have hs:s≠0:=fun h => hg ((uzO x0 y0 g).mp h)
  let degs:=s.support.biUnion fun j => (s.coeff j).support.image fun i => i+j
  obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr hs
  obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
  have hne:degs.Nonempty:=⟨i+j,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩
  have hbm:biMult x0 y0 g=degs.min' hne:=by unfold biMult; simp only[degs,s,hne, ↓reduceDIte]
  rw[hbm]
  have hmem:=Finset.min'_mem degs hne
  rcases Finset.mem_biUnion.mp hmem with ⟨j',_,hi'⟩
  rcases Finset.mem_image.mp hi' with ⟨i',hi'm,heq⟩
  have hpar:=hsh_even j' i' (Polynomial.mem_support_iff.mp hi'm)
  omega
end BiPolyAlgebra
section KerDResultants
end KerDResultants
section KerD2UFD
variable {F:Type*} [Field F] [CharP F 2]
lemma u1w {A:Type*} [CommRing A] [CharP A 2] (p:Polynomial A) :
  p.derivative=0↔∀ j,j % 2=1 -> p.coeff j=0:=by
 constructor
 .intro h j hj
  have h0:=congrArg (fun q:Polynomial A => q.coeff (j-1)) h
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,<- Nat.cast_succ,Nat.succ_eq_add_one,
   show j-1+1=j by omega] at h0
  have hodd:((j:ℕ):A)=1:=by
   have:j=2*(j/2)+1:=by omega
   rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    CharTwo.two_eq_zero,zero_mul,zero_add]
  rwa [hodd,mul_one] at h0
 .intro h; ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,<- Nat.cast_succ]
  by_cases hn:(n+1) % 2=1
  .rw[h (n+1) hn,zero_mul]
  .have hev:((n+1:ℕ):A)=0:=by
    have:n+1=2*((n+1)/2):=by omega
    rw[this,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
   rw[hev,mul_zero]
lemma uABJ {A:Type*} [CommRing A] [CharP A 2] {p:Polynomial A}
  (hp:p.derivative=0):p.natDegree % 2=0:=by
 by_cases h0:p=0
 .simp[h0]
 .by_contra hne
  have hodd:p.natDegree % 2=1:=by omega
  have hz:=(u1w p).mp hp p.natDegree hodd
  exact Polynomial.leadingCoeff_ne_zero.mpr h0 hz
lemma uAVY (g:BiPoly F):(ubi.dXBi g).natDegree<=g.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj
 rw[ubi.coeff_dXBi,Polynomial.coeff_eq_zero_of_natDegree_lt hj,Polynomial.derivative_zero]
lemma uABK (f g:BiPoly F) (h:f.derivative=ubi.dXBi g) :
  f.natDegree<=g.natDegree+1\/f.natDegree % 2=0:=by
 by_cases hev:f.natDegree % 2=0
 .exact Or.inr hev
 .left
  have hf0:f≠0:=by intro h0; simp[h0] at hev
  have hodd:f.natDegree % 2=1:=by omega
  have hpos:1<=f.natDegree:=by omega
  have hcoeff:(f.derivative).coeff (f.natDegree-1)≠0:=by
   rw[Polynomial.coeff_derivative,<- Nat.cast_succ,Nat.succ_eq_add_one,
    show f.natDegree-1+1=f.natDegree by omega]
   have hc1:((f.natDegree:ℕ):Polynomial F)=1:=by
    have:f.natDegree=2*(f.natDegree/2)+1:=by omega
    rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
     CharTwo.two_eq_zero,zero_mul,zero_add]
   rw[hc1,mul_one]
   exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hle1:f.natDegree-1<=(f.derivative).natDegree:=Polynomial.le_natDegree_of_ne_zero hcoeff
  have hle2:(f.derivative).natDegree<=g.natDegree:=by rw[h]; exact uAVY g
  omega
theorem uAUY {Fpoly:ContactPoly F} (hker:contactDeriv Fpoly=0) (hdeg:Fpoly.natDegree<=2) :
  (Fpoly.coeff 2).derivative=0 /\
  (Fpoly.coeff 2).natDegree % 2=0 /\
  (Fpoly.coeff 1).derivative=ubi.dXBi (Fpoly.coeff 2) /\
  ((Fpoly.coeff 1).natDegree<=(Fpoly.coeff 2).natDegree+1\/(Fpoly.coeff 1).natDegree % 2=0) /\
  (Fpoly.coeff 0).derivative=ubi.dXBi (Fpoly.coeff 1) /\
  ((Fpoly.coeff 0).natDegree<=(Fpoly.coeff 1).natDegree+1\/(Fpoly.coeff 0).natDegree % 2=0):=by
 have hd0:ubi.dXBi (0:BiPoly F)=0:=by
  rw[Polynomial.ext_iff]; intro j; simp[ubi.coeff_dXBi]
 have hc3:=congrArg (fun Q:ContactPoly F => Q.coeff 3) hker
 rw[uhv,Polynomial.coeff_zero,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Fpoly.natDegree<3),hd0,zero_add] at hc3
 simp only[show (3:ℕ)≠0 by omega, ↓reduceIte,show 3-1=2 by rfl] at hc3
 have hc2:=congrArg (fun Q:ContactPoly F => Q.coeff 2) hker
 rw[uhv,Polynomial.coeff_zero] at hc2
 simp only[show (2:ℕ)≠0 by omega, ↓reduceIte,show 2-1=1 by rfl] at hc2
 have hf1d:(Fpoly.coeff 1).derivative=ubi.dXBi (Fpoly.coeff 2):=by
  have h:=congrArg (·+ubi.dXBi (Fpoly.coeff 2)) hc2
  rw[zero_add,add_comm,<- add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 have hc1:=congrArg (fun Q:ContactPoly F => Q.coeff 1) hker
 rw[uhv,Polynomial.coeff_zero] at hc1
 simp only[one_ne_zero, ↓reduceIte,Nat.sub_self] at hc1
 have hf0d:(Fpoly.coeff 0).derivative=ubi.dXBi (Fpoly.coeff 1):=by
  have h:=congrArg (·+ubi.dXBi (Fpoly.coeff 1)) hc1
  rw[zero_add,add_comm,<- add_assoc,CharTwo.add_self_eq_zero,zero_add] at h
  exact h
 exact ⟨hc3,uABJ hc3,hf1d,
  uABK _ _ hf1d,hf0d,
  uABK _ _ hf0d⟩
end KerD2UFD
end utP
end SubmissionBinaryLower
end ProximityPrize
end _Merged_B6401SmallAlg
section
section
set_option maxHeartbeats 1600000
namespace ProximityPrize.SubmissionBinaryLower
namespace u9M
open Polynomial ubl ubi ubw
open ucq
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
theorem u9F (wY s:ℕ) (hwY:2≤wY):udw wY 0 s=1:=by
 unfold udw
 rw[Finset.sum_eq_single 0]
 ·rw[Finset.sum_eq_single 0]
  ·simp
  ·intro r hr hne
   have hr1:r=1:=by have:=Finset.mem_range.mp hr; omega
   subst hr1; simp only[zero_mul,one_mul,zero_add]
   split_ifs with h1 h2
   ·omega
   ·rfl
   ·rfl
  ·intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro k hk hne
  apply Finset.sum_eq_zero; intro r _
  have hpos:0<k*(wY-1)+r*wY:=by
   have:0<k*(wY-1):=Nat.mul_pos (Nat.pos_of_ne_zero hne) (by omega)
   omega
  dsimp only
  split_ifs with h1 h2
  ·omega
  ·rfl
  ·rfl
 ·intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h
theorem uACd (wY s:ℕ) (hwY:0<wY) {W1 W2:ℕ} (h:W1≤W2) :
  udw wY W1 s≤udw wY W2 s:=by
 rw[← u6Q wY W1 s hwY,← u6Q wY W2 s hwY]
 apply Finset.card_le_card
 intro ⟨k,r,b,a⟩ he
 have hm:=(uew wY W1 s hwY k r b a).mp he
 exact (uew wY W2 s hwY k r b a).mpr ⟨hm.1,hm.2.1,hm.2.2.trans h⟩
theorem uAna (wY W s:ℕ) (hwY:0<wY) :
  yWeightSum wY W s≤(udw wY W s-1)*(W/wY):=by
 unfold yWeightSum
 have h0_mem:(0,0,0,0)∈ulV wY W s :=
  (uew wY W s hwY 0 0 0 0).mpr ⟨by omega,by omega,by simp⟩
 rw[← Finset.add_sum_erase _ _ h0_mem]
 simp only[Nat.mul_zero,Nat.add_zero,zero_add]
 calc
  ∑ e∈(ulV wY W s).erase (0,0,0,0),(2*e.2.2.1+e.2.1)
   ≤ ∑ _e∈(ulV wY W s).erase (0,0,0,0),(W/wY):=by
    apply Finset.sum_le_sum; intro ⟨k,r,b,a⟩ he
    have hm:=(uew wY W s hwY k r b a).mp (Finset.mem_of_mem_erase he)
    have hmul:(2*b+r)*wY≤W:=by nlinarith [hm.2.2]
    exact (Nat.le_div_iff_mul_le hwY).mpr hmul
  _=((ulV wY W s).erase (0,0,0,0)).card*(W/wY):=by
    rw[Finset.sum_const,smul_eq_mul]
  _=(udw wY W s-1)*(W/wY):=by
    rw[Finset.card_erase_of_mem h0_mem,u6Q wY W s hwY]
theorem uAeC {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι → Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (hwY:2≤wY) (hd:d ≤ s) (hW:W<W_F) (hDZ:D_ZF≤D_Z')
  (hD_ge:dy*(W/wY)≤D_Z')
  (hy:∀ i,(y i).natDegree≤dy)
  (f_coord:KerDIdx wY W_F d → Polynomial F)
  (hf_wYZ:wYZ dy (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)≤D_ZF)
  (hFne:(∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)≠0)
  (hFwdeg:wdeg wY (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (k:ι → ℕ)
  (hk_exact:∀ i,
   let Fi := ∑ e:KerDIdx wY W_F d,locC (f_coord e)*udF (C (x i)) (y i) e.1
   k i ≤ m∧(k i < m → twOrdGE Fi (k i)∧∃ p q,p+q=k i∧twCoeff Fi p q≠0))
  (hsurplus :
   Fintype.card ι*rankKerD m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,rankKerD (m-k i) (s-d))*(D_Z' - D_ZF+1)) :
  ∃ G:ContactPoly (Polynomial F),
   G≠0∧contactDeriv G=0∧G.natDegree ≤ s∧wdeg wY G≤W ∧
   wYZ dy G≤D_Z' ∧
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree≤D_Z') ∧
   (¬ ∃ Q':ContactPoly (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q') ∧
   (∀ (A:ℕ),W<2*A*m → ∀ (z:F) (P:Polynomial F),
    P.natDegree≤wY →
    ∀ (Az:Finset ι),A≤Az.card →
    (∀ i∈Az,P.eval (x i)=(y i).eval z) →
    evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1) z) P=0 →
    evalContact (ubu G z) P=0) ∧
   (∃ (g_coord:KerDIdx wY W s → Polynomial F)
     (v_coord:∀ i:ι,LocalBasisIdx (m-k i) (s-d) → Polynomial F),
    G = ∑ e:KerDIdx wY W s,cC (g_coord e)*ucS e.1 ∧
    ∀ i:ι,twOrdGE
     ((∑ e:KerDIdx wY W s,locC (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (v_coord i b)*udE b.1)) m):=by
 classical
 have hwY1:1≤wY:=by omega
 have hwYpos:0<wY:=by omega
 let Fpoly:ContactPoly (Polynomial F) := ∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1
 let alg:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let liftC:ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 let cap (e:KerDIdx wY W s):ℕ:=D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have hbr_le:∀ e:KerDIdx wY W s,dy*(2*e.1.2.2.1+e.1.2.1)≤dy*(W/wY):=by
  intro ⟨⟨k',r,b,a⟩,he⟩
  have hmem:=(uew wY W s hwYpos k' r b a).mp he
  have h1:(2*b+r)*wY≤W:=by nlinarith [hmem.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le hwYpos).mpr h1)
 let I_G:=Σ e:KerDIdx wY W s,Fin (cap e)
 let I_V:=(Σ i:ι,LocalBasisIdx (m-k i) (s-d)) × Fin (D_Z' - D_ZF+1)
 let I_all:=I_G ⊕ I_V
 let J_all:=ι × LocalBasisIdx m s × Fin (D_Z'+1)
 let gPoly (u:I_all → F) (e:KerDIdx wY W s):Polynomial F :=
  ∑ t:Fin (cap e),Polynomial.C (u (Sum.inl ⟨e,t⟩))*(Polynomial.X:Polynomial F) ^ t.val
 let vPoly (u:I_all → F) (i:ι) (b:LocalBasisIdx (m-k i) (s-d)):Polynomial F :=
  ∑ t:Fin (D_Z' - D_ZF+1),Polynomial.C (u (Sum.inr (⟨i,b⟩,t)))*(Polynomial.X:Polynomial F) ^ t.val
 let L : (I_all → F) →ₗ[F] (J_all → F) :=
  {toFun:=fun u j =>
    let (i,idx,t):=j
    ((∑ e:KerDIdx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
     (∑ b:LocalBasisIdx (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)).coeff t.val
   map_add':=by
    intro u1 u2; funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (u1+u2) e=gPoly u1 e+gPoly u2 e:=fun e => by
     dsimp[gPoly]; simp[add_mul,Finset.sum_add_distrib]
    have hv:∀ b,vPoly (u1+u2) i b=vPoly u1 i b+vPoly u2 i b:=fun b => by
     dsimp[vPoly]; simp[add_mul,Finset.sum_add_distrib]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply]; ring
   map_smul':=by
    intro a u; funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (a • u) e=C a*gPoly u e:=fun e => by
     dsimp[gPoly]; simp[Finset.mul_sum,mul_assoc]
    have hv:∀ b,vPoly (a • u) i b=C a*vPoly u i b:=fun b => by
     dsimp[vPoly]; simp[Finset.mul_sum,mul_assoc]
    simp only[hg,hv,mul_assoc,← Finset.mul_sum,← mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply] }
 have hcard:Fintype.card J_all<Fintype.card I_all:=by
  have hsub0:W-W_F=0:=by omega
  rw[hsub0,u9F wY (s-d) hwY] at hsurplus
  have hv_ge1:1≤udw wY W s:=by
   have:=uACd wY s hwYpos (Nat.zero_le W)
   rwa [u9F wY s hwY] at this
  have hIG_eq:Fintype.card I_G+dy*yWeightSum wY W s=udw wY W s*(D_Z'+1):=by
   have h1:Fintype.card I_G = ∑ e:KerDIdx wY W s,(D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)):=by
    simp only[I_G,Fintype.card_sigma,Fintype.card_fin,cap]
   have h2:dy*yWeightSum wY W s = ∑ e:KerDIdx wY W s,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold yWeightSum; rw[Finset.mul_sum]
    symm
    exact Finset.sum_attach (ulV wY W s) (fun e => dy*(2*e.2.2.1+e.2.1))
   rw[h1,h2,← Finset.sum_add_distrib]
   have hterm:∀ e:KerDIdx wY W s,
     (D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1))+dy*(2*e.1.2.2.1+e.1.2.1)=D_Z'+1:=by
    intro e; have:=(hbr_le e).trans hD_ge; omega
   simp_rw[hterm,Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W s hwYpos]
  have hyw_le:dy*yWeightSum wY W s≤dy*(udw wY W s-1)*(W/wY):=by
   have:=Nat.mul_le_mul_left dy (uAna wY W s hwYpos)
   calc
    dy*yWeightSum wY W s≤dy*((udw wY W s-1)*(W/wY)):=this
    _=dy*(udw wY W s-1)*(W/wY):=by ring
  have hIG_ge:(udw wY W s-1)*(D_Z'+1) ≤
    Fintype.card I_G+dy*(udw wY W s-1)*(W/wY):=by
   have h1:(udw wY W s-1)*(D_Z'+1)≤udw wY W s*(D_Z'+1) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   omega
  simp only[I_all,I_V,J_all,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  have hJ:Fintype.card ι*(rankKerD m s*(D_Z'+1))=Fintype.card ι*rankKerD m s*(D_Z'+1):=by ring
  omega
 obtain ⟨u,hu_ne,hLu⟩:=uAAg L hcard
 let G:ContactPoly (Polynomial F) := ∑ e:KerDIdx wY W s,cC (gPoly u e)*ucS e.1
 have hg_wtd:∀ e:KerDIdx wY W s,(gPoly u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)≤D_Z':=by
  intro e
  have hle:=(hbr_le e).trans hD_ge
  have hdeg:(gPoly u e).natDegree≤D_Z' - dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[gPoly]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
   have ht:=t.isLt; dsimp[cap] at ht
   exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have hf_wtd_ne:=uAAP hwYpos f_coord hf_wYZ
 have hlocal_van:∀ i:ι,
   twOrdGE ((∑ e:KerDIdx wY W s,locC (gPoly u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1)) m:=by
  intro i
  have hNF_zero:∀ idx:LocalBasisIdx m s,
    (∑ e:KerDIdx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
    (∑ b:LocalBasisIdx (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)=0:=by
   intro idx
   have hdeg1:(∑ e:KerDIdx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx).natDegree≤D_Z':=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => natDegree_mul_le.trans ?_)
    have h1:=hg_wtd e
    have h2:=uAVa hwY1 (x i) (y i) (hy i) e idx
    omega
   have hdeg2:(∑ b:LocalBasisIdx (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx).natDegree≤D_Z':=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b _ => natDegree_mul_le.trans ?_)
    have hv:(vPoly u i b).natDegree≤D_Z' - D_ZF :=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have hnf:=uAif hwY1 (x i) (y i) (hy i) f_coord hf_wtd_ne b.1 idx
    omega
   have hdeg:=(natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
   ext t; rw[coeff_zero]
   by_cases ht:t<D_Z'+1
   ·exact congrFun hLu (i,idx,⟨t,ht⟩)
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:twOrdGE ((∑ e:KerDIdx wY W s,locC (gPoly u e)*udF (C (x i)) (y i) e.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) *
     udE idx.1) m:=by
   have hrew:(∑ e:KerDIdx wY W s,locC (gPoly u e)*udF (C (x i)) (y i) e.1) -
     ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) *
      udE idx.1 =
     ∑ e:KerDIdx wY W s,locC (gPoly u e) *
      (udF (C (x i)) (y i) e.1 -
       ∑ idx:LocalBasisIdx m s,locC (ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1):=by
    simp_rw[locC,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl; intro e _
    have hms:∀ a b c:LocalPoly (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c =>
     eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[hms]; congr 1
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[hrew]; apply upx; intro e _
   have hmem:=(uew wY W s hwYpos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hmem.1 hmem.2.1)
  have h2:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1) m:=by
   have hrew:(∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
     (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1) -
     ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k i) (s-d),
      vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1 =
     ∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b) *
      ((∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1)*udE b.1 -
       ∑ idx:LocalBasisIdx m s,locC (uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1):=by
    have h2a:(∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1) =
      ∑ b:LocalBasisIdx (m-k i) (s-d),
       (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
       (locC (vPoly u i b)*udE b.1):=Finset.mul_sum _ _ _
    have h2b:(∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k i) (s-d),
       vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1) =
      ∑ b:LocalBasisIdx (m-k i) (s-d), ∑ idx:LocalBasisIdx m s,
       locC (vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1:=by
     trans ∑ idx:LocalBasisIdx m s, ∑ b:LocalBasisIdx (m-k i) (s-d),
       locC (vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1
     ·apply Finset.sum_congr rfl; intro idx _; unfold locC; simp only[map_sum,Finset.sum_mul]
     ·exact Finset.sum_comm
    rw[h2a,h2b,← Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl; intro b _
    have hms:∀ a b' c:LocalPoly (Polynomial F),a*(b' - c)=a*b' - a*c:=fun a b' c =>
     eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[hms]
    refine congrArg₂ (· - ·) (by rw[← mul_assoc,mul_comm _ (locC (vPoly u i b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    unfold locC; simp only[map_mul,mul_assoc]
   rw[hrew]; apply upx; intro b _
   have hb:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
   simpa using ulc (unY _)
    (uACZ hwYpos hd (C (x i)) (y i) f_coord b.1 hb)
  have hNF_eq:(∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,
    gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1) =
    ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1:=by
   apply Finset.sum_congr rfl; intro idx _; rw[sub_eq_zero.mp (hNF_zero idx)]
  have hcomb:=uxQ h1 h2
  rwa [hNF_eq,sub_sub_sub_cancel_right] at hcomb
 have hGne:G≠0:=by
  intro hG0
  have hg0:∀ e:KerDIdx wY W s,gPoly u e=0:=by
   intro ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s hwYpos k' r b a).mp he).1
   rcases (show r=0∨r=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun P:ContactPoly (Polynomial F) => ((P.coeff k').coeff (2*b)).coeff (2*a)) hG0
    dsimp only[G] at h; rw[uha hwYpos,coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:ContactPoly (Polynomial F) => ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hG0
    dsimp only[G] at h; rw[uha hwYpos,coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have hv0:∀ i:ι,∀ b:LocalBasisIdx (m-k i) (s-d),vPoly u i b=0:=by
   intro i
   by_cases hkm:k i < m
   ·have hloc:=hlocal_van i
    simp only[hg0,locC,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at hloc
    have hneg:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1)) m:=by
     intro p q hpq; have:=hloc p q hpq
     unfold twCoeff at this ⊢; rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact (sub_eq_zero.mp this).symm
    have hVvan:twOrdGE (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1) (m-k i):=by
     by_contra hnot
     have hSpec:=(hk_exact i).2 hkm
     have hfail:=uAGt hSpec.1 hSpec.2 hnot
     rw[Nat.add_sub_cancel' (le_of_lt hkm)] at hfail
     exact hfail hneg
    exact u4l (m-k i) (s-d) (vPoly u i) hVvan
   ·intro b; exfalso
    have hle:=(hk_exact i).1
    have h0:m-k i=0:=by omega
    have hlt:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).2.1
    omega
  apply hu_ne; funext x'
  rcases x' with ⟨e,t⟩ | ⟨⟨i,b⟩,t⟩
  ·have hc:=hg0 e; dsimp only[gPoly] at hc
   have ht:=congrArg (fun p:Polynomial F => p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ hne; have:t'.val≠t.val:=fun h => hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h; exact absurd (Finset.mem_univ _) h
  ·have hc:=hv0 i b; dsimp only[vPoly] at hc
   have ht:=congrArg (fun p:Polynomial F => p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ hne; have:t'.val≠t.val:=fun h => hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h; exact absurd (Finset.mem_univ _) h
 have hGmem:contactDeriv G=0∧G.natDegree ≤ s∧wdeg wY G≤W:=by
  refine (upr hwY1 G).mpr ⟨gPoly u,rfl, ?_⟩
  intro c' hc'; funext ⟨⟨k',r,b,a⟩,he⟩
  have hr:=((uew wY W s hwYpos k' r b a).mp he).1
  rcases (show r=0∨r=1 by omega) with rfl | rfl
  ·have h:=congrArg (fun P:ContactPoly (Polynomial F) => ((P.coeff k').coeff (2*b)).coeff (2*a)) hc'
   dsimp only[G] at h; rw[uha hwYpos,uha hwYpos] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:ContactPoly (Polynomial F) => ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[G] at h; rw[uha hwYpos,uha hwYpos] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have hwG:wYZ dy G≤D_Z':=u9H hwYpos (gPoly u) (fun e _ => hg_wtd e)
 refine ⟨G,hGne,hGmem.1,hGmem.2.1,hGmem.2.2,hwG,unG hwG, ?_, ?_,⟨gPoly u,vPoly u,rfl,hlocal_van⟩⟩
 ·
  rintro ⟨Q',hQ'0⟩
  have hQ':liftC G=liftC Fpoly*Q':=hQ'0
  have hinj:=IsFractionRing.injective (Polynomial F) (RatFunc F)
  have hGne_rat:liftC G≠0:=by
   intro h0; apply hGne
   refine Polynomial.ext fun k' => Polynomial.ext fun j' => Polynomial.ext fun i' => ?_
   have h:=congrArg (fun P:ContactPoly (RatFunc F) => ((P.coeff k').coeff j').coeff i') h0
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact hinj (by simp only[coeff_zero,map_zero]; exact h)
  have hFne_rat:liftC Fpoly≠0:=by
   intro h0; apply hFne
   refine Polynomial.ext fun k' => Polynomial.ext fun j' => Polynomial.ext fun i' => ?_
   have h:=congrArg (fun P:ContactPoly (RatFunc F) => ((P.coeff k').coeff j').coeff i') h0
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact hinj (by simp only[coeff_zero,map_zero]; exact h)
  have hQ'ne:Q'≠0:=by intro h0; rw[h0,mul_zero] at hQ'; exact hGne_rat hQ'
  have hGw_rat:wdeg wY (liftC G)≤W:=by
   rw[ug4]; intro k' j' i' hnz
   simp only[liftC,coe_mapRingHom,coeff_map] at hnz
   have hnz':((G.coeff k').coeff j').coeff i'≠0:=fun h0 => hnz (by rw[h0,map_zero])
   exact (ug4 wY W G).mp hGmem.2.2 k' j' i' hnz'
  have hFw_rat:W_F≤wdeg wY (liftC Fpoly):=by
   rw[← hFwdeg,ug4]; intro k' j' i' hnz
   have hnz':(((liftC Fpoly).coeff k').coeff j').coeff i'≠0:=by
    simp only[liftC,coe_mapRingHom,coeff_map]; intro h0; exact hnz (hinj (by rw[map_zero]; exact h0))
   exact (ug4 wY (wdeg wY (liftC Fpoly)) (liftC Fpoly)).mp le_rfl k' j' i' hnz'
  have hmul:=wdeg_mul wY hFne_rat hQ'ne
  rw[← hQ'] at hmul
  omega
 ·
  intro A' hWlt z P hP Az hAz hagree hFvan
  by_contra hGvan
  let E:=evalContact (ubu G z) P
  have hdvd_each:∀ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m)∣E:=by
   intro i hi
   have hloc_z:=u9B (hlocal_van i) z
   have hdvd:=uAHO (x i) ((y i).eval z) P (hagree i hi) hloc_z
   have hEv:evalLocal (x i) ((y i).eval z) P
     (evalZLocal ((∑ e:KerDIdx wY W s,locC (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1)) z)=E:=by
    have hsub:evalZLocal ((∑ e:KerDIdx wY W s,locC (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1)) z =
      evalZLocal (∑ e:KerDIdx wY W s,locC (gPoly u e)*udF (C (x i)) (y i) e.1) z -
      evalZLocal (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) z *
      evalZLocal (∑ b:LocalBasisIdx (m-k i) (s-d),locC (vPoly u i b)*udE b.1) z:=by
     rw[← usr]
     exact eq_sub_of_add_eq (G:=LocalPoly F)
      (by rw[← uAEr,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[hsub,map_sub,map_mul]
    have hEvG:evalLocal (x i) ((y i).eval z) P
      (evalZLocal (∑ e:KerDIdx wY W s,locC (gPoly u e)*udF (C (x i)) (y i) e.1) z)=E:=by
     dsimp only[E,G]
     rw[show evalZLocal (∑ e:KerDIdx wY W s,_) z = ∑ e:KerDIdx wY W s,
        evalZLocal (locC (gPoly u e)*udF (C (x i)) (y i) e.1) z
        from by unfold evalZLocal; simp[Polynomial.map_sum],
       show ubu (∑ e:KerDIdx wY W s,_) z = ∑ e:KerDIdx wY W s,
        ubu (cC (gPoly u e)*ucS e.1) z
        from by unfold ubu; simp[Polynomial.map_sum],
       map_sum,u4J]
     apply Finset.sum_congr rfl; intro e _
     rw[usr,uwo,uya,map_mul,uwm,
      u4K,
      show ubu (_*_) z=ubu (cC (gPoly u e)) z*ubu (ucS e.1) z
       from by unfold ubu; simp[Polynomial.map_mul],
      utc,utd,upN,u4I]
    have hEvF:evalLocal (x i) ((y i).eval z) P
      (evalZLocal (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) z)=0:=by
     rw[show evalZLocal (∑ e1:KerDIdx wY W_F d,_) z = ∑ e1:KerDIdx wY W_F d,
        evalZLocal (locC (f_coord e1)*udF (C (x i)) (y i) e1.1) z
        from by unfold evalZLocal; simp[Polynomial.map_sum],map_sum]
     trans evalContact (ubu Fpoly z) P
     ·dsimp only[Fpoly]
      rw[show ubu (∑ e1:KerDIdx wY W_F d,_) z = ∑ e1:KerDIdx wY W_F d,
         ubu (cC (f_coord e1)*ucS e1.1) z
         from by unfold ubu; simp[Polynomial.map_sum],u4J]
      apply Finset.sum_congr rfl; intro e1 _
      rw[usr,uwo,uya,map_mul,uwm,
       u4K,
       show ubu (_*_) z=ubu (cC (f_coord e1)) z*ubu (ucS e1.1) z
        from by unfold ubu; simp[Polynomial.map_mul],
       utc,utd,upN,u4I]
     ·exact hFvan
    rw[hEvG,hEvF,zero_mul,sub_zero]
   rwa [hEv] at hdvd
  have hdvd_prod:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   ·intro i _ j _ hij
    apply IsCoprime.pow
    have hne_x:x i≠x j:=fun h => hij (x.injective h)
    refine ⟨Polynomial.C (x j-x i)⁻¹,-Polynomial.C (x j-x i)⁻¹, ?_⟩
    have hne':x j-x i≠0:=sub_ne_zero.mpr hne_x.symm
    calc
     Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x i)) +
       -Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x j))
      = Polynomial.C (x j-x i)⁻¹*Polynomial.C (x j-x i):=by rw[map_sub]; ring
     _=1:=by rw[← map_mul,inv_mul_cancel₀ hne',map_one]
   ·exact hdvd_each
  have hdeg_prod:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have hle_deg:Az.card*(2*m)≤E.natDegree:=by
   rw[← hdeg_prod]; exact natDegree_le_of_dvd hdvd_prod hGvan
  have hE_deg:E.natDegree≤W:=by
   apply uy6 wY W hwY1 _ P hP
   rw[ug4]; intro k' j' i' hnz
   have hmem:ubu G z = ∑ e:KerDIdx wY W s,cC ((gPoly u e).eval z)*ucS e.1:=by
    dsimp only[G]; unfold ubu; simp only[Polynomial.map_sum,Polynomial.map_mul]
    apply Finset.sum_congr rfl; intro e _
    change ubu (cC (gPoly u e)) z*ubu (ucS e.1) z=_
    rw[utc,utd]
   rw[hmem,uha hwYpos] at hnz
   by_cases h00:j' % 2=0∧i' % 2=0
   ·simp only[h00,and_self, ↓reduceIte] at hnz
    split_ifs at hnz with hm1
    ·have hw:=((uew wY W s hwYpos _ _ _ _).mp hm1).2.2
     have hj2:2*(j'/2)=j':=by omega
     have hi2:2*(i'/2)=i':=by omega
     nlinarith only[hw,hj2,hi2]
    ·exact absurd rfl hnz
   ·simp only[h00, ↓reduceIte] at hnz
    by_cases h10:j' % 2=1∧i' % 2=0
    ·simp only[h10,and_self, ↓reduceIte] at hnz
     split_ifs at hnz with hm2
     ·have hw:=((uew wY W s hwYpos _ _ _ _).mp hm2).2.2
      have hj2:2*(j'/2)+1=j':=by omega
      have hi2:2*(i'/2)=i':=by omega
      nlinarith only[hw,hj2,hi2]
     ·exact absurd rfl hnz
    ·simp only[h10, ↓reduceIte] at hnz
     by_cases h01:j' % 2=0∧i' % 2=1∧0<k'
     ·simp only[h01,and_self, ↓reduceIte] at hnz
      split_ifs at hnz with hm3
      ·have hw:=((uew wY W s hwYpos _ _ _ _).mp hm3).2.2
       have hj2:2*(j'/2)=j':=by omega
       have hi2:2*(i'/2)+1=i':=by omega
       have hk1:(k' - 1)*(wY-1)+1*wY=k' * (wY-1)+1:=by zify [hwY1,h01.2.2]; ring
       nlinarith only[hw,hj2,hi2,hk1]
      ·exact absurd rfl hnz
     ·simp only[h01, ↓reduceIte] at hnz; exact absurd rfl hnz
  nlinarith only[hWlt,hAz,hle_deg,hE_deg]
theorem uAeB {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι → Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (hwY:2≤wY) (hd:d ≤ s) (hDZ:D_ZF≤D_Z')
  (hD_ge:dy*(W/wY)≤D_Z')
  (hy:∀ i,(y i).natDegree≤dy)
  (f_coord:KerDIdx wY W_F d → Polynomial F)
  (hf_wYZ:wYZ dy (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)≤D_ZF)
  (hFne:(∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)≠0)
  (hFdeg:(∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1).natDegree=d)
  (hFwdeg:wdeg wY (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (k:ι → ℕ)
  (hk_exact:∀ i,
   let Fi := ∑ e:KerDIdx wY W_F d,locC (f_coord e)*udF (C (x i)) (y i) e.1
   k i ≤ m∧(k i < m → twOrdGE Fi (k i)∧∃ p q,p+q=k i∧twCoeff Fi p q≠0))
  (hsurplus :
   Fintype.card ι*rankKerD m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,rankKerD (m-k i) (s-d))*(D_Z' - D_ZF+1)) :
  ∃ G:ContactPoly (Polynomial F),
   G≠0∧contactDeriv G=0∧G.natDegree ≤ s∧wdeg wY G≤W ∧
   wYZ dy G≤D_Z' ∧
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree≤D_Z') ∧
   (¬ ∃ Q':ContactPoly (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q') ∧
   (∀ (A:ℕ),W<2*A*m → ∀ (z:F) (P:Polynomial F),
    P.natDegree≤wY →
    ∀ (Az:Finset ι),A≤Az.card →
    (∀ i∈Az,P.eval (x i)=(y i).eval z) →
    evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1) z) P=0 →
    evalContact (ubu G z) P=0) ∧
   (∃ (g_coord:KerDIdx wY W s → Polynomial F)
     (v_coord:∀ i:ι,LocalBasisIdx (m-k i) (s-d) → Polynomial F),
    G = ∑ e:KerDIdx wY W s,cC (g_coord e)*ucS e.1 ∧
    ∀ i:ι,twOrdGE
     ((∑ e:KerDIdx wY W s,locC (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (v_coord i b)*udE b.1)) m):=by
 by_cases hW:W_F≤W
 ·exact uAug x y (by omega) hd hW hDZ hD_ge hy f_coord hf_wYZ
   hFne hFdeg hFwdeg k hk_exact hsurplus
 ·exact uAeC x y hwY hd (by omega) hDZ hD_ge hy f_coord hf_wYZ
   hFne hFwdeg k hk_exact hsurplus
end u9M
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace ProximityPrize.SubmissionBinaryLower
namespace ukB
open Polynomial ubl ubi ubw umb
open ucn ukp
open utP ucq u9M ukA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
private lemma uAaY {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 xv yv rv:R) :
  y0+x0*rv+(yv+y0+(xv+x0)*rv)=yv+xv*rv:=by
 linear_combination (y0+x0*rv)*h2
private lemma uAaW {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 xv:R) :
  x0 ^ 2+(xv ^ 2+x0 ^ 2)=xv ^ 2:=by
 linear_combination x0 ^ 2*h2
private lemma uAaX {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 xv yv rv:R) :
  y0 ^ 2+((yv+y0+(xv+x0)*rv) ^ 2+(xv ^ 2+x0 ^ 2)*rv ^ 2)=yv ^ 2:=by
 linear_combination (y0 ^ 2+yv*y0+(yv+y0)*(xv+x0)*rv+(xv ^ 2+xv*x0+x0 ^ 2)*rv ^ 2)*h2
noncomputable def uoz {A:Type*} [CommRing A] (x0 y0:A) :
  LocalPoly A →+* ContactPoly A :=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)) cR)
   (cY+cC y0+(cX+cC x0)*cR))
  (cX ^ 2+cC (x0 ^ 2))
lemma uAFv {A:Type*} [CommRing A] (x0 y0 c:A) :
  uoz x0 y0 (locC c)=cC c:=by
 simp[uoz,locC,cC]
lemma uAhY {A:Type*} [CommRing A] [CharP A 2] (x0 y0:A)
  (e:ℕ × ℕ × ℕ × ℕ) :
  uoz x0 y0 (udF x0 y0 e)=ucS e:=by
 have h2C:(2:ContactPoly A)=0:=by
  have h2A:(2:A)=0:=CharTwo.two_eq_zero
  have h1:(2:ContactPoly A)=cC (2:A):=by
   unfold cC; simp[show (2:A)=1+1 by norm_num,show (2:ContactPoly A)=1+1 by norm_num]
  rw[h1,h2A]; simp[cC]
 have hR:uoz x0 y0 locR=cR:=by simp[uoz,locR]
 have hW:uoz x0 y0 locW=cY+cC y0+(cX+cC x0)*cR:=by simp[uoz,locW]
 have hT:uoz x0 y0 locT=cX ^ 2+cC (x0 ^ 2):=by simp[uoz,locT]
 have hU:uoz x0 y0 localU =
   (cY+cC y0+(cX+cC x0)*cR) ^ 2+(cX ^ 2+cC (x0 ^ 2))*cR ^ 2:=by
  unfold localU; rw[map_add,map_pow,map_mul,map_pow,hW,hT,hR]
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,uAFv,hR,hW,hT,hU]
 have hw:cC y0+cC x0*cR+(cY+cC y0+(cX+cC x0)*cR)=cY+cX*cR :=
  uAaY h2C (cC x0) (cC y0) cX cY cR
 have ht:cC (x0 ^ 2)+(cX ^ 2+cC (x0 ^ 2))=cX ^ 2:=by
  have:cC (x0 ^ 2)=cC x0 ^ 2:=by unfold cC; simp[map_pow]
  rw[this]; exact uAaW h2C (cC x0) cX
 have hu:cC (y0 ^ 2)+((cY+cC y0+(cX+cC x0)*cR) ^ 2+(cX ^ 2+cC (x0 ^ 2))*cR ^ 2)=cY ^ 2:=by
  have hx:cC (x0 ^ 2)=cC x0 ^ 2:=by unfold cC; simp[map_pow]
  have hy:cC (y0 ^ 2)=cC y0 ^ 2:=by unfold cC; simp[map_pow]
  rw[hx,hy]; exact uAaX h2C (cC x0) (cC y0) cX cY cR
 rw[hw,ht,hu]
theorem u4m {A:Type*} [CommRing A] [CharP A 2] {wY W d:ℕ}
  (x0 y0:A) (f_coord:KerDIdx wY W d → A)
  (hFne:(∑ e:KerDIdx wY W d,cC (f_coord e)*ucS e.1)≠0) :
  (∑ e:KerDIdx wY W d,locC (f_coord e)*udF x0 y0 e.1)≠0:=by
 intro h0
 apply hFne
 have h1:=congrArg (uoz x0 y0) h0
 rw[map_sum,map_zero] at h1
 convert h1 using 1
 apply Finset.sum_congr rfl; intro e _
 rw[map_mul,uAFv,uAhY]
noncomputable def exactTwOrd {A:Type*} [CommRing A] (L:LocalPoly A):ℕ:=by
 classical
 exact if h:∃ n,∃ p q,p+q=n∧twCoeff L p q≠0 then Nat.find h else 0
lemma uAEw {A:Type*} [CommRing A] {L:LocalPoly A} (hL:L≠0) :
  ∃ n,∃ p q,p+q=n∧twCoeff L p q≠0:=by
 have hp:∃ p,L.coeff p≠0:=by
  by_contra hall; push Not at hall; apply hL; rw[Polynomial.ext_iff]; intro p; exact hall p
 obtain ⟨p,hp⟩:=hp
 have hq:∃ q,(L.coeff p).coeff q≠0:=by
  by_contra hall; push Not at hall; apply hp; rw[Polynomial.ext_iff]; intro q; exact hall q
 obtain ⟨q,hq⟩:=hq
 exact ⟨p+q,p,q,rfl,hq⟩
theorem u5r {A:Type*} [CommRing A] {L:LocalPoly A} (hL:L≠0) :
  twOrdGE L (exactTwOrd L):=by
 classical
 have hex:=uAEw hL
 unfold exactTwOrd; rw[dif_pos hex]
 intro p q hpq
 by_contra hnz
 exact Nat.find_min hex hpq ⟨p,q,rfl,hnz⟩
theorem uyc {A:Type*} [CommRing A] {L:LocalPoly A} (hL:L≠0) :
  ∃ p q,p+q=exactTwOrd L∧twCoeff L p q≠0:=by
 classical
 have hex:=uAEw hL
 unfold exactTwOrd; rw[dif_pos hex]
 exact Nat.find_spec hex
lemma u1H {F:Type*} [Field F] {wY W d k:ℕ}
  (x0:F) (y0:Polynomial F) (f_coord:KerDIdx wY W d → Polynomial F) (z:F)
  (h:twOrdGE (∑ e:KerDIdx wY W d,locC (f_coord e)*udF (C x0) y0 e.1) k) :
  twOrdGE (∑ e:KerDIdx wY W d,locC ((f_coord e).eval z)*udF x0 (y0.eval z) e.1) k:=by
 have hev:=u9B h z
 have hsum:evalZLocal (∑ e:KerDIdx wY W d,locC (f_coord e)*udF (C x0) y0 e.1) z =
   ∑ e:KerDIdx wY W d,locC ((f_coord e).eval z)*udF x0 (y0.eval z) e.1:=by
  unfold evalZLocal; simp only[Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  change evalZLocal (locC (f_coord e)*udF (C x0) y0 e.1) z=_
  rw[usr,uwo,uya]
 rwa [hsum] at hev
lemma usp {F:Type*} [Field F] {wY W d:ℕ}
  (f_coord:KerDIdx wY W d → Polynomial F) (z:F) :
  ubu (∑ e:KerDIdx wY W d,cC (f_coord e)*ucS e.1) z =
   ∑ e:KerDIdx wY W d,cC ((f_coord e).eval z)*ucS e.1:=by
 unfold ubu; simp only[Polynomial.map_sum]
 apply Finset.sum_congr rfl; intro e _
 change ubu (cC (f_coord e)*ucS e.1) z=_
 rw[show ubu (cC (f_coord e)*ucS e.1) z =
   ubu (cC (f_coord e)) z*ubu (ucS e.1) z
   from by unfold ubu; simp[Polynomial.map_mul],
  utc,utd]
lemma u3Q {F:Type*} [Field F] {wY W:ℕ} {Fpoly:ContactPoly F}
  (hW:wdeg wY Fpoly≤W) (k:ℕ) (hne:Fpoly.coeff k≠0) :
  wdegBi wY (Fpoly.coeff k)+k*(wY-1)≤W:=by
 have hsupp:(Fpoly.coeff k).support.Nonempty:=Polynomial.support_nonempty.mpr hne
 have hle:wdegBi wY (Fpoly.coeff k)≤W-k*(wY-1):=by
  rw[uoe]; intro j i hnz
  have:=(ug4 wY W Fpoly).mp hW k j i hnz; omega
 have hkw:k*(wY-1)≤W:=by
  obtain ⟨j,hj⟩:=hsupp
  have hne_j:(Fpoly.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have:=(ug4 wY W Fpoly).mp hW k j _ (Polynomial.leadingCoeff_ne_zero.mpr hne_j)
  omega
 omega
lemma uACg {F:Type*} [Field F] {wY W:ℕ} {Fpoly:ContactPoly F}
  (hW:wdeg wY Fpoly≤W) (k:ℕ) :
  wdegBi wY (Fpoly.coeff k)≤W-k*(wY-1):=by
 rw[uoe]; intro j i hnz
 have:=(ug4 wY W Fpoly).mp hW k j i hnz; omega
lemma uvk (f g:BiPoly (Polynomial Fld)) (df dg H:ℕ)
  (hf:∀ j i,((f.coeff j).coeff i).natDegree≤H)
  (hg:∀ j i,((g.coeff j).coeff i).natDegree≤H) :
  ∀ a,((Polynomial.resultant f g df dg).coeff a).natDegree≤(df+dg)*H:=by
 have hdeg_le:∀ (p q:Polynomial (Polynomial Fld)) (d1 d2:ℕ),
   (∀ i,(p.coeff i).natDegree≤d1) → (∀ i,(q.coeff i).natDegree≤d2) →
   ∀ i,((p*q).coeff i).natDegree≤d1+d2:=by
  intro p q d1 d2 hp hq i
  rw[Polynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _ => ?_)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp ab.1) (hq ab.2))
 have hprod_le:∀ (s:Finset (Fin (df+dg))) (u:Fin (df+dg) → Polynomial (Polynomial Fld)),
   (∀ x∈s,∀ i,((u x).coeff i).natDegree≤H) →
   ∀ i,((∏ x∈s,u x).coeff i).natDegree ≤ s.card*H:=by
  intro s u hu
  classical
  induction s using Finset.induction_on with
  | empty => intro i; simp[Polynomial.coeff_one]; split_ifs<;>simp
  | insert a s ha ih =>
    intro i
    rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm (s.card*H) H]
    exact hdeg_le _ _ H (s.card*H) (hu a (Finset.mem_insert_self _ _))
     (ih fun x hx => hu x (Finset.mem_insert_of_mem hx)) i
 intro a
 rw[Polynomial.resultant,Matrix.det_apply,udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
 dsimp only[Function.comp_apply]
 rw[Units.smul_def,zsmul_eq_mul]
 have hsign:∀ p:Polynomial (Polynomial Fld),
   ((((Equiv.Perm.sign σ:ℤ):Polynomial (Polynomial Fld))*p).coeff a).natDegree≤(p.coeff a).natDegree:=by
  intro p
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  ·rw[h1]; simp
  ·have hval:(Equiv.Perm.sign σ:ℤ) = -1:=by rw[h1]; rfl
   have hmul:((-1:ℤ):Polynomial (Polynomial Fld))*p = -p:=by
    rw[Int.cast_neg,Int.cast_one]; ring
   rw[hval,hmul,Polynomial.coeff_neg,Polynomial.natDegree_neg]
 refine (hsign _).trans ?_
 refine (hprod_le Finset.univ (fun j => Polynomial.sylvester f g df dg (σ j) j) ?_ a).trans (by simp)
 intro j _ i
 simp only[Polynomial.sylvester,Matrix.of_apply]
 refine Fin.addCases (fun r => ?_) (fun r => ?_) j
 ·simp only[Fin.addCases_left]; split_ifs
  ·exact hg _ i
  ·simp
 ·simp only[Fin.addCases_right]; split_ifs
  ·exact hf _ i
  ·simp
private lemma uAeA {K:Type*} [Field K]
  (pK:Polynomial (RatFunc K)) (hpK:pK≠0) :
  ∃ p:BiPoly K,p.IsPrimitive∧p≠0∧p.natDegree=pK.natDegree ∧
   Associated (p.map (algebraMap (Polynomial K) (RatFunc K))) pK:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have hclear:∀ j:ℕ,∃ (n d:Polynomial K),d≠0∧pK.coeff j*ι d=ι n:=by
  intro j
  obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial K)) (pK.coeff j)
  exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using hclear
 let D:Polynomial K := ∏ j∈Finset.range (pK.natDegree+1),den j
 have hD_ne:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
 let q:BiPoly K := ∑ j∈Finset.range (pK.natDegree+1),
  Polynomial.monomial j (num j * ∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l)
 have hq_map:q.map ι=C (ι D)*pK:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hj:j<pK.natDegree+1
  ·have hj_mem:j∈Finset.range (pK.natDegree+1):=Finset.mem_range.mpr hj
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have hD_split:D=den j * ∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l :=
     (Finset.mul_prod_erase _ _ hj_mem).symm
    rw[hD_split,map_mul,map_prod,← hden_eq j]; ring
   ·intro l _ hne; simp[Polynomial.coeff_monomial,hne]
   ·intro hnot; exact absurd hj_mem hnot
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:pK.natDegree<j),mul_zero]
   dsimp only[q]; rw[udi]
   have h0:(∑ x∈Finset.range (pK.natDegree+1),
     (Polynomial.monomial x (num x * ∏ l∈(Finset.range (pK.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero; intro x hx
    have:=Finset.mem_range.mp hx
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[h0,map_zero]
 have hq_ne:q≠0:=by
  intro h0; rw[h0,Polynomial.map_zero] at hq_map
  have hDι:ι D≠0:=fun h => hD_ne (hι (by rwa [map_zero]))
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hDι) hpK) hq_map.symm
 let p:BiPoly K:=q.primPart
 have hp_prim:p.IsPrimitive:=q.isPrimitive_primPart
 have hp_ne:p≠0:=q.primPart_ne_zero
 have hc_ne:q.content≠0:=Polynomial.content_eq_zero_iff.not.mpr hq_ne
 have hq_eq:q=C q.content*p:=q.eq_C_content_mul_primPart
 have hp_map:p.map ι=C (ι D*(ι q.content)⁻¹)*pK:=by
  have hcι:ι q.content≠0:=fun h => hc_ne (hι (by rwa [map_zero]))
  have hm:=congrArg (Polynomial.map ι) hq_eq
  rw[hq_map,Polynomial.map_mul,Polynomial.map_C] at hm
  have hm':=congrArg (C (ι q.content)⁻¹ * ·) hm
  simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ hcι,map_one,one_mul] at hm'
  rw[← hm',mul_comm (ι D)]
 have hu:IsUnit (C (ι D*(ι q.content)⁻¹):Polynomial (RatFunc K)):=by
  have hDι:ι D≠0:=fun h => hD_ne (hι (by rwa [map_zero]))
  have hcι:ι q.content≠0:=fun h => hc_ne (hι (by rwa [map_zero]))
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero hDι (inv_ne_zero hcι)))
 obtain ⟨u,hu_eq⟩:=hu
 have hassoc:Associated (p.map ι) pK :=
  ⟨u⁻¹,by rw[hp_map,← hu_eq,mul_comm (↑u:Polynomial (RatFunc K)) pK,mul_assoc,Units.mul_inv,mul_one]⟩
 have hdeg:p.natDegree=pK.natDegree:=by
  rw[← Polynomial.natDegree_map_eq_of_injective hι,hp_map]
  exact Polynomial.natDegree_C_mul (by
   have hDι:ι D≠0:=fun h => hD_ne (hι (by rwa [map_zero]))
   have hcι:ι q.content≠0:=fun h => hc_ne (hι (by rwa [map_zero]))
   exact mul_ne_zero hDι (inv_ne_zero hcι))
 exact ⟨p,hp_prim,hp_ne,hdeg,hassoc⟩
theorem uAGr {K:Type*} [Field K] {F:ContactPoly K}
  (hirr:Irreducible F) (hdeg:1≤F.natDegree) :
  let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
  ∀ p:Polynomial (RatFunc K),(∀ k,p∣(F.coeff k).map ι) → IsUnit p:=by
 classical
 intro ι p hp
 by_contra hnu
 have hp_ne:p≠0:=by
  intro h0; subst h0
  have hF0:F=0:=by
   rw[Polynomial.ext_iff]; intro k
   have hk:=zero_dvd_iff.mp (hp k)
   exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp hk
  exact hirr.ne_zero hF0
 obtain ⟨q,hq_prim,hq_ne,hq_deg,hq_assoc⟩:=uAeA p hp_ne
 have hq_pos:0<q.natDegree:=by
  rw[hq_deg]
  by_contra h0
  have hd0:p.natDegree=0:=by omega
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc0:p.coeff 0≠0:=fun h => hp_ne (by rw[hC,h,map_zero])
  exact hnu (by rw[hC]; exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0))
 have hq_dvd:∀ k,q∣F.coeff k:=fun k =>
  hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (hp k))
 choose c hc using hq_dvd
 let G:ContactPoly K := ∑ k∈Finset.range (F.natDegree+1),Polynomial.monomial k (c k)
 have hF_eq:F=Polynomial.C q*G:=by
  rw[Polynomial.ext_iff]; intro k
  rw[Polynomial.coeff_C_mul]
  dsimp only[G]; rw[udi]
  by_cases hk:k<F.natDegree+1
  ·rw[Finset.sum_eq_single k]
   ·simp[hc k]
   ·intro l _ hne; simp[Polynomial.coeff_monomial,hne]
   ·intro h; exact absurd (Finset.mem_range.mpr hk) h
  ·rw[Finset.sum_eq_zero,mul_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l hl; have:=Finset.mem_range.mp hl; simp[Polynomial.coeff_monomial,show l≠k by omega]
 rcases hirr.isUnit_or_isUnit hF_eq with huq | huG
 ·have hqU:IsUnit q:=by
   rcases huq with ⟨u,hu⟩
   have h1:=congrArg (fun r:ContactPoly K => r.coeff 0) u.mul_inv
   rw[hu,Polynomial.coeff_C_mul,Polynomial.coeff_one_zero] at h1
   exact isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹:ContactPoly K).coeff 0,h1⟩
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit hqU
  omega
 ·have hG0:=Polynomial.natDegree_eq_zero_of_isUnit huG
  have hF0:F.natDegree=0:=by
   rw[hF_eq,Polynomial.natDegree_C_mul hq_ne,hG0]
  omega
private theorem uAlH {K:Type*} [Field K]
  (F:ContactPoly K) (hirr:Irreducible F) (hdeg:F.natDegree=1)
  (hd1:1≤(F.coeff 1).natDegree) :
  F.coeff 0≠0∧F.coeff 1≠0 ∧
  Polynomial.resultant (F.coeff 0) (F.coeff 1) (F.coeff 0).natDegree (F.coeff 1).natDegree≠0:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have hFne:F≠0:=hirr.ne_zero
 have hf1_ne:F.coeff 1≠0:=by
  rw[← hdeg,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hFne
 have hnoc:=uAGr hirr (by omega)
 have hcop:IsCoprime ((F.coeff 0).map ι) ((F.coeff 1).map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
  ·rintro ⟨_,h1⟩; exact ((Polynomial.map_ne_zero_iff hι).mpr hf1_ne) h1
  ·intro p hp _ hp0 hp1
   apply hp
   apply hnoc p
   intro k
   rcases (show k=0∨k=1∨2≤k by omega) with rfl | rfl | hk2
   ·exact hp0
   ·exact hp1
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero]; exact dvd_zero p
 have hf0_ne:F.coeff 0≠0:=by
  intro h0
  have h1:IsUnit ((F.coeff 1).map ι):=by
   rcases hcop with ⟨a,b,hab⟩
   rw[h0,Polynomial.map_zero,mul_zero,zero_add] at hab
   exact isUnit_iff_exists_inv.mpr ⟨b,by rw[mul_comm]; exact hab⟩
  have hd0:=Polynomial.natDegree_eq_zero_of_isUnit h1
  rw[Polynomial.natDegree_map_eq_of_injective hι] at hd0
  omega
 refine ⟨hf0_ne,hf1_ne, ?_⟩
 intro hres0
 have hresL:Polynomial.resultant ((F.coeff 0).map ι) ((F.coeff 1).map ι)
   ((F.coeff 0).map ι).natDegree ((F.coeff 1).map ι).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
   Polynomial.resultant_map_map,hres0,map_zero]
 exact Polynomial.resultant_ne_zero _ _ hcop hresL
theorem u06 (Fpoly:ContactPoly (Polynomial Fld))
  (hirr:Irreducible (liftCRat Fpoly)) (hdeg:Fpoly.natDegree=1)
  (hd1:1≤(Fpoly.coeff 1).natDegree) :
  let f0:=Fpoly.coeff 0
  let f1:=Fpoly.coeff 1
  f0≠0∧f1≠0 ∧
  Polynomial.resultant f0 f1 f0.natDegree f1.natDegree≠0:=by
 intro f0 f1
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have halg:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have hmap_alg:Function.Injective (Polynomial.mapRingHom alg):=Polynomial.map_injective alg halg
 have hlift_bi:Function.Injective (liftBiRat (F:=Fld)) :=
  Polynomial.map_injective _ hmap_alg
 have hdeg_rat:(liftCRat Fpoly).natDegree=1:=by
  rw[liftCRat,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective hlift_bi,hdeg]
 have hcoeff:∀ k,(liftCRat Fpoly).coeff k=(Fpoly.coeff k).map (Polynomial.mapRingHom alg):=fun k => by
  simp only[liftCRat,liftBiRat,Polynomial.coe_mapRingHom,Polynomial.coeff_map]; rfl
 have hd1_rat:1≤((liftCRat Fpoly).coeff 1).natDegree:=by
  rw[hcoeff 1,Polynomial.natDegree_map_eq_of_injective hmap_alg]; exact hd1
 have ⟨hf0_rat,hf1_rat,hres_rat⟩:=uAlH (liftCRat Fpoly) hirr hdeg_rat hd1_rat
 refine ⟨fun h0 => hf0_rat (by rw[hcoeff 0,show Fpoly.coeff 0=0 from h0,Polynomial.map_zero]),
  fun h1 => hf1_rat (by rw[hcoeff 1,show Fpoly.coeff 1=0 from h1,Polynomial.map_zero]),
  fun hres0 => hres_rat ?_⟩
 rw[hcoeff 0,hcoeff 1,Polynomial.natDegree_map_eq_of_injective hmap_alg,
  Polynomial.natDegree_map_eq_of_injective hmap_alg,Polynomial.resultant_map_map,hres0,map_zero]
