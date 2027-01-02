import ProximityPrize.SubmissionBinaryLower.CertifiedPoint683
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part0
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT3Part3
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAnr
open ubl
open uke
open ukI
open uxT
open u1S
open Polynomial ubi ubw umb
open NQ ukp Og
open u3V hiding agy
open utP (agy)
open ucq u1P ukA
open hDJ
open ukM (A)
open ubx (ufs linePow udz)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw Fa
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
open udD (uxs u3t uvk
 uqg uxR u5x uu2)
private lemma ub{F:Type*} [Field F]
  (x0 y0:F)(f g:BiPoly F)(a d dg e:ℕ)
  (j:ave x0 y0 f d)(k:ave x0 y0 g e)
  (b:f.natDegree<=a)(c:g.natDegree<=dg):
  (X-C x0)^ug0 a d dg e∣Polynomial.resultant f g a dg:=by
 have h:=djv x0 y0 f g a d dg e j k b c
 rw[u8a x0 y0 f g a dg b c] at h
 exact bW3 x0 _ _ h
private lemma ua{F:Type*} [Field F]{x0 y0:F}{f:BiPoly F}{c d:ℕ}
  (b:c<=d)(h:ave x0 y0 f d):ave x0 y0 f c:=
 fun i j a=>h i j (lt_of_lt_of_le a b)
private lemma ug{F:Type*} [Field F] [CharP F 2](b:BiPoly F):
  let d:BiPoly F:= ∑ j∈Finset.range (b.natDegree/2+1),Polynomial.monomial j (b.coeff (2*j))
  (∀ j,d.coeff j=b.coeff (2*j)) /\
  b=Polynomial.expand (Polynomial F) 2 d+Polynomial.X*b.derivative:=by
 intro d
 have a: ∀ j,d.coeff j=b.coeff (2*j):=by
  intro j;dsimp[d];rw[udi]
  by_cases k:j<b.natDegree/2+1
  ·rw[Finset.sum_eq_single j]
   ·simp
   ·intro l _ g;simp[Polynomial.coeff_monomial,g]
   ·intro h;exact absurd (Finset.mem_range.mpr k) h
  ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt oQ]
   intro l o;have:=Finset.mem_range.mp o;simp[Polynomial.coeff_monomial,show l≠j by omega]
 refine⟨a, ?_⟩
 rw[Polynomial.ext_iff];intro n
 rw[Polynomial.coeff_add,Polynomial.coeff_expand (by norm_num:0<2)]
 cases n with
 | zero=>simp[a 0]
 | succ m=>
   rw[Polynomial.coeff_X_mul,Polynomial.coeff_derivative,<- Nat.cast_succ]
   by_cases c:2∣m+1
   ·rw[if_pos c,a,show 2*((m+1)/2)=m+1 by omega]
    have e:((m+1:ℕ):Polynomial F)=0:=by
     obtain⟨q,hq⟩:=c;rw[hq,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
    rw[e,mul_zero,add_zero]
   ·rw[if_neg c,zero_add]
    have f:((m+1:ℕ):Polynomial F)=1:=by
     have:m+1=2*((m+1)/2)+1:=by omega
     rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      CharTwo.two_eq_zero,zero_mul,zero_add]
    rw[f,mul_one]
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
private lemma ue(c:avh)(a:ukI.cMJ c=true)(j:c.m≠0):
  2<=c.s/\0<c.cHiDen/\0<c.δNum/\0<c.δDen:=by
 unfold ukI.cMJ at a
 have b:(c.m != 0)=true:=bne_iff_ne.mpr j
 by_contra d
 push Not at d
 have f:(c.cLoDen== 0 || c.cHiDen== 0)=true \/
   (c.m != 0 && (c.s<2 || c.vx== 0 || c.δNum== 0 || c.δDen== 0))=true:=by
  rcases lt_or_ge c.s 2 with k | k
  ·exact Or.inr (by simp[b,k])
  ·rcases Nat.eq_zero_or_pos c.cHiDen with h | h
   ·exact Or.inl (by simp[h])
   ·rcases Nat.eq_zero_or_pos c.δNum with e | e
    ·exact Or.inr (by simp[b,e])
    ·rcases Nat.eq_zero_or_pos c.δDen with g | g
     ·exact Or.inr (by simp[b,g])
     ·exfalso;have:=d k h e;omega
 rcases f with l | l
 ·rw[if_pos l] at a;cases a
 ·split_ifs at a<;>simp_all
private lemma uf(c:aej)(a:ukI.cMK c=true)(j:c.m≠0):
  2<=c.s/\0<c.cHiDen/\0<c.δNum/\0<c.δDen:=by
 unfold ukI.cMK at a
 have b:(c.m != 0)=true:=bne_iff_ne.mpr j
 by_contra d;push Not at d
 have f:(c.cLoDen== 0 || c.cHiDen== 0 || c.dg== 0 || c.dg>c.d1 || c.dg>c.d2)=true \/
   (c.m != 0 && (c.s<2 || c.vx== 0 || c.δNum== 0 || c.δDen== 0))=true:=by
  rcases lt_or_ge c.s 2 with k | k
  ·exact Or.inr (by simp[b,k])
  ·rcases Nat.eq_zero_or_pos c.cHiDen with h | h
   ·exact Or.inl (by simp[h])
   ·rcases Nat.eq_zero_or_pos c.δNum with e | e
    ·exact Or.inr (by simp[b,e])
    ·rcases Nat.eq_zero_or_pos c.δDen with g | g
     ·exact Or.inr (by simp[b,g])
     ·exfalso;have:=d k h e;omega
 rcases f with l | l
 ·rw[if_pos l] at a;cases a
 ·split_ifs at a<;>simp_all
private lemma uc{W_F d0 dg dStar W_g:ℕ}
  (w:0<wY)(z:(0:ℚ)<(wY:ℚ))
  (a:KerDIdx wY W_F 2->Fld)(y:Idx->Fld)(k:Idx->ℕ)
  (T: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,locC (a e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (g h1 h2:BiPoly Fld)
  (u:(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0≠0)
  (f:g≠0)(b:((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0).natDegree=d0)
  (d:g.natDegree=dg)(V:dg % 2=0)
  (c:max ((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0).natDegree
    (max (((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 2).natDegree+2)
         (((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 1).natDegree+1))<=dStar)
  (L:wdegBi wY ((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0)<=W_F)
  (m:wdegBi wY g=W_g)(n:dg*wY<=W_g)
  (h:(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 1=g*h1)
  (l:(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 2=g*h2)
  (N:g.derivative=0)
  (q: ∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   IsUnit p)
  (mode:ℕ)(E:mode=0\/mode=1):
  (∑ i:Idx,(uja mode dg dStar (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g)):ℚ)) <=
   ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ):=by
 let J:BiPoly Fld:=(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 0
 let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have r:IsRelPrime (J.map ι) (g.map ι):=fun p wb Q=>
  q p wb (Q.trans ⟨h1.map ι,by rw[h,Polynomial.map_mul]⟩)
   (Q.trans ⟨h2.map ι,by rw[l,Polynomial.map_mul]⟩)
 let R:Polynomial Fld:=g.leadingCoeff^(dStar-d0)*Polynomial.resultant J g d0 dg
 have K:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr f))
  (by rw[<- b,<- d];exact u8Z J g u f r)
 have D: ∀ j,j % 2=1->g.coeff j=0:=(u1w g).mp N
 have A:g∣(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 1:=by rw[h];exact dvd_mul_right _ _
 have B:g∣(∑ e:KerDIdx wY W_F 2,cC (a e)*ucS e.1).coeff 2:=by rw[l];exact dvd_mul_right _ _
 have o:d0<=dStar:=b ▸ (le_max_left _ _).trans c
 have M: ∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i))^uja mode dg dStar (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g))∣R:=by
  intro i _
  have G:=mKR mode dg dStar (k i) oQ
   (Nat.min_le_right (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g))
  refine(pow_dvd_pow _ G).trans ?_
  have⟨hvk,hvp⟩:=lZH w (BinaryIRSProfile.domain i) (y i) a (T i)
   g f D A B dStar c
  rw[b,d] at hvk hvp
  by_cases O:k i=0
  ·simp[uja,O]
  ·have x:(k i== 0)=false:=beq_false_of_ne O
   rcases E with rfl | rfl
   ·unfold uja;simp only[x,Bool.false_eq_true, ↓reduceIte,
     show (0== 3)=false by decide,show (0== 1 || 0== 2)=false by decide,cpc]
    exact hvk
   ·unfold uja;simp only[x,Bool.false_eq_true, ↓reduceIte,
     show (1== 3)=false by decide,show (1== 1 || 1== 2)=true by decide,cpc]
    rcases le_total (uk7 dStar (4*k i+4) (dg/2) (aoq (BinaryIRSProfile.domain i) (y i) g) 2-2*dg)
      (((List.range (dStar+1)).map (fun I=>
       ug0 I (2*k i-2) dg (aoq (BinaryIRSProfile.domain i) (y i) g) +
        (dStar-I)*(aoq (BinaryIRSProfile.domain i) (y i) g-dg))).foldl Nat.min
         (ug0 0 (2*k i-2) dg (aoq (BinaryIRSProfile.domain i) (y i) g) +
          dStar*(aoq (BinaryIRSProfile.domain i) (y i) g-dg))) with v | v
    ·rw[Nat.max_eq_right v]
     refine(pow_dvd_pow _ (hKr _ (List.range (dStar+1)) _ d0
      (List.mem_range.mpr oQ))).trans hvp
    ·rw[Nat.max_eq_left v];exact hvk
 have s:g.leadingCoeff.natDegree<=W_g-dg*wY:=by
  have we:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr f)
  have v:=(uoe wY W_g g).mp (le_of_eq m) dg _ (by rwa [<- d]);omega
 have H:=urX wY W_F W_g d0 dg J g L (le_of_eq m) (le_of_eq b) (le_of_eq d)
 have U:R.natDegree+dg*dStar*wY<=dg*W_F+dStar*W_g:=by
  have h1:R.natDegree<=(dStar-d0)*g.leadingCoeff.natDegree+(Polynomial.resultant J g d0 dg).natDegree:=
   Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
  have h2:(dStar-d0)*g.leadingCoeff.natDegree<=(dStar-d0)*(W_g-dg*wY):=
   Nat.mul_le_mul_left _ s
  have P:d0*dg*wY<=d0*W_g:=by rw[mul_assoc];exact Nat.mul_le_mul_left d0 n
  have wc:(dStar-d0)*(W_g-dg*wY)+(dStar-d0)*(dg*wY)=(dStar-d0)*W_g:=by
   rw[<- mul_add,Nat.sub_add_cancel n]
  have W:(dStar-d0)*W_g+d0*W_g=dStar*W_g:=by rw[<- add_mul,Nat.sub_add_cancel o]
  have F:(dStar-d0)*(dg*wY)+d0*dg*wY=dg*dStar*wY:=by
   rw[mul_assoc d0,<- add_mul,Nat.sub_add_cancel o];ring
  omega
 have wd:=uxL BinaryIRSProfile.domain Finset.univ R K _ M
 have S:(∑ i:Idx,uja mode dg dStar (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g)))+dg*dStar*wY<=dg*W_F+dStar*W_g:=by omega
 have hQ:((∑ i:Idx,uja mode dg dStar (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g)):ℕ):ℚ)+(dg:ℚ)*(dStar:ℚ)*(wY:ℚ) <=
   (dg:ℚ)*(W_F:ℚ)+(dStar:ℚ)*(W_g:ℚ):=by
  have t:(((∑ i:Idx,uja mode dg dStar (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g)))+dg*dStar*wY:ℕ):ℚ) <=
    ((dg*W_F+dStar*W_g:ℕ):ℚ):=by exact_mod_cast S
  rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at t
  exact t
 rw[Nat.cast_sum] at hQ
 have wa:((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ)=
   (dg:ℚ)*(W_F:ℚ)+(dStar:ℚ)*(W_g:ℚ)-(dg:ℚ)*(dStar:ℚ)*(wY:ℚ):=by
  linear_combination (dg:ℚ)*div_mul_cancel₀ (W_F:ℚ) z.ne'+(dStar:ℚ)*div_mul_cancel₀ (W_g:ℚ) z.ne'
 linarith only[hQ,wa]
private lemma ud{W_F d0 d1 d2 dg W_g:ℕ}
  (Q:0<wY)(T:(0:ℚ)<(wY:ℚ))
  (b:KerDIdx wY W_F 2->Fld)(y:Idx->Fld)(k:Idx->ℕ)
  (wk: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,locC (b e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (E:Polynomial Fld)(c h1 h2:BiPoly Fld)
  (o:E≠0)(z:c≠0)
  (M:((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 0).natDegree=d0)
  (N:((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 1).natDegree=d1)
  (O:((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 2).natDegree=d2)
  (d:(C E*c).natDegree=dg)(wo:2<=dg)
  (wa:d0<=11)(B:d1<=10)(H:d2+2<=10)
  (we:wdegBi wY ((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 0)<=W_F)
  (t:wdegBi wY (C E*c)=W_g)(v:dg*wY<=W_g)
  (J:((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 0).derivative=ubi.KN ((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 1))
  (f:(∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 1=(C E*c)*h1)
  (q:(∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 2=(C E*c)*h2)
  (A: ∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   IsUnit p)
  (l:∀ j i,(c.coeff j).coeff i≠0->i % 2=0/\j % 2=0):
  (∑ i:Idx,(uja 3 dg 10 (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) (C E*c))):ℚ)) <=
   ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(10:ℚ))+(10:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ):=by
 let S:BiPoly Fld:=(∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 0
 let g:BiPoly Fld:=C E*c
 let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have wl:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have s:g≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr o) z
 let A0:BiPoly Fld:= ∑ j∈Finset.range (S.natDegree/2+1),Polynomial.monomial j (S.coeff (2*j))
 have⟨hA0_c,hf0_sp⟩:=ug S
 let a:BiPoly Fld:=Polynomial.expand (Polynomial Fld) 2 A0
 have G:2*A0.natDegree<=10:=by
  have ws:A0.natDegree<=S.natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   rw[hA0_c];exact Polynomial.coeff_eq_zero_of_natDegree_lt oQ
  have J:S.natDegree=d0:=M
  omega
 have wm:a.natDegree=2*A0.natDegree:=by dsimp[a];rw[Polynomial.natDegree_expand,mul_comm]
 have wd:wdegBi wY a<=W_F:=by
  rw[uoe];intro j i n
  dsimp[a] at n
  rw[Polynomial.coeff_expand (by norm_num:0<2)] at n
  split_ifs at n with hj
  ·rw[hA0_c,show 2*(j/2)=j by omega] at n
   exact(uoe wY W_F S).mp we j i n
  ·simp at n
 have r:c∣S.derivative:=by
  rw[J,f]
  rw[mul_assoc,ubi.ar0]
  have P:ubi.KN c=0:=
   (hIe c).mpr fun j i hi=>by
    by_contra n;have:=l j i n;omega
  rw[ubi.ar0,P,zero_mul,zero_add]
  exact dvd_add ⟨ubi.KN (C E)*h1,by ring⟩ ⟨C E*ubi.KN h1,by ring⟩
 have m:IsRelPrime (a.map ι) (g.map ι):=by
  intro p wt D
  have wu:IsUnit (C (ι E):Polynomial (RatFunc Fld)):=
   Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun h=>o (wl (h.trans (map_zero ι).symm))))
  have wi:p∣c.map ι:=by
   dsimp[g] at D;rw[Polynomial.map_mul,Polynomial.map_C] at D
   rcases wu with ⟨u,hu⟩;rw[<- hu] at D
   rcases D with ⟨w,hw⟩
   exact⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
    have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
    simp only[<- mul_assoc,Units.inv_mul,one_mul] at this
    rw[this];ring⟩
  have F:p∣S.map ι:=by
   rw[hf0_sp,Polynomial.map_add,Polynomial.map_mul]
   refine dvd_add wt (dvd_mul_of_dvd_right (wi.trans ?_) _)
   rcases r with ⟨w,hw⟩;exact⟨w.map ι,by rw[hw,Polynomial.map_mul]⟩
  exact A p F
   (D.trans ⟨h1.map ι,by rw[f,Polynomial.map_mul]⟩)
   (D.trans ⟨h2.map ι,by rw[q,Polynomial.map_mul]⟩)
 have L:a≠0:=by
  intro h0
  have W: ¬ IsUnit (g.map ι):=by
   intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
   rw[Polynomial.natDegree_map_eq_of_injective wl,d] at this;omega
  exact W (m (by rw[h0,Polynomial.map_zero];exact dvd_zero _) dvd_rfl)
 let R:Polynomial Fld:=g.leadingCoeff^(10-a.natDegree)*Polynomial.resultant a g a.natDegree dg
 have wc:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr s))
  (by rw[<- d];exact u8Z a g L s m)
 have U:c∣(∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 1:=by rw[f];exact⟨C E*h1,by ring⟩
 have V:c∣(∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 2:=by rw[q];exact⟨C E*h2,by ring⟩
 have wf: ∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i))^uja 3 dg 10 (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g))∣R:=by
  intro i _
  refine(pow_dvd_pow _ (mKQ dg 10 (k i) _)).trans ?_
  have wh:=lZG Q (BinaryIRSProfile.domain i) (y i) b (wk i)
   E c A0 o z l hA0_c U V
   10 (by decide) G (N ▸ B) (O ▸ H)
  simpa only[g,a,d] using wh
 have I:g.leadingCoeff.natDegree<=W_g-dg*wY:=by
  have n:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr s)
  have ws:=(uoe wY W_g g).mp (le_of_eq t) dg _ (by rwa [<- d]);omega
 have wb:=urX wY W_F W_g a.natDegree dg a g wd (le_of_eq t) le_rfl (le_of_eq d)
 have wn:R.natDegree+dg*10*wY<=dg*W_F+10*W_g:=by
  have h1:R.natDegree<=(10-a.natDegree)*g.leadingCoeff.natDegree +
    (Polynomial.resultant a g a.natDegree dg).natDegree:=
   Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
  have h2:(10-a.natDegree)*g.leadingCoeff.natDegree<=(10-a.natDegree)*(W_g-dg*wY):=
   Nat.mul_le_mul_left _ I
  have x:a.natDegree<=10:=by omega
  have wg:a.natDegree*dg*wY<=a.natDegree*W_g:=by
   rw[mul_assoc];exact Nat.mul_le_mul_left a.natDegree v
  have wv:(10-a.natDegree)*(W_g-dg*wY)+(10-a.natDegree)*(dg*wY)=
    (10-a.natDegree)*W_g:=by rw[<- mul_add,Nat.sub_add_cancel v]
  have wp:(10-a.natDegree)*W_g+a.natDegree*W_g=10*W_g:=by
   rw[<- add_mul,Nat.sub_add_cancel x]
  have wq:(10-a.natDegree)*(dg*wY)+a.natDegree*dg*wY=dg*10*wY:=by
   rw[mul_assoc a.natDegree,<- add_mul,Nat.sub_add_cancel x];ring
  omega
 have ww:=uxL BinaryIRSProfile.domain Finset.univ R wc _ wf
 have wj:(∑ i:Idx,uja 3 dg 10 (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g)))+dg*10*wY<=dg*W_F+10*W_g:=by omega
 have hQ:((∑ i:Idx,uja 3 dg 10 (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g)):ℕ):ℚ)+(dg:ℚ)*10*(wY:ℚ) <=
   (dg:ℚ)*(W_F:ℚ)+10*(W_g:ℚ):=by
  have K:(((∑ i:Idx,uja 3 dg 10 (k i) (min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g)))+dg*10*wY:ℕ):ℚ) <=
    ((dg*W_F+10*W_g:ℕ):ℚ):=by exact_mod_cast wj
  rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at K
  exact K
 rw[Nat.cast_sum] at hQ
 have wr:((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-10)+10*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ)=
   (dg:ℚ)*(W_F:ℚ)+10*(W_g:ℚ)-(dg:ℚ)*10*(wY:ℚ):=by
  linear_combination (dg:ℚ)*div_mul_cancel₀ (W_F:ℚ) T.ne'+10*div_mul_cancel₀ (W_g:ℚ) T.ne'
 linarith only[hQ,wr]
lemma hTt{W_F:ℕ}(b:KerDIdx wY W_F 2->Fld)
  (y:Idx->Fld)(k:Idx->ℕ)
  (xa: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,locC (b e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (P:Polynomial Fld)(wh:P.natDegree<=wY)
  (Az:Finset Idx)(xb:A<=Az.card)
  (wa: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i)
  (T:(∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 1≠0)
  (U:(∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 2≠0)
  (we:((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 1).eval P≠0)
  (wo:((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 2).eval P≠0)
  (wt:(W_F:ℚ)/(wY:ℚ)<=cMax)
  (wc: ∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   IsUnit p):
  (∃ (m s cHiNum cHiDen δNum δDen:ℕ),
   0 < m/\2<=s/\0<cHiDen/\0<δNum/\0<δDen /\
   (W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ) /\
   (δNum:ℚ)/(δDen:ℚ) <
    ukI.aqM 2 m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,al3 2 m s (k i))/(N:ℚ) /\
   a5h 2 m s cHiNum cHiDen δNum δDen 1=true)\/uje.dy7 W_F k Az:=by
 set I:ContactPoly Fld:= ∑ e:KerDIdx wY W_F 2,cC (b e)*ucS e.1
 set f0:BiPoly Fld:=I.coeff 0
 set f1:BiPoly Fld:=I.coeff 1
 set f2:BiPoly Fld:=I.coeff 2
 set d0:ℕ:=f0.natDegree
 set d1:ℕ:=f1.natDegree
 set d2:ℕ:=f2.natDegree
 let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have xm:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have t:0<wY:=by norm_num[wY]
 have f:(0:ℚ)<(wY:ℚ):=by exact_mod_cast t
 have W:contactDeriv I=0/\I.natDegree<=2/\wdeg wY I<=W_F:=
  (upr (by norm_num[wY]) I).mpr ⟨b,rfl,fun c' xw=>by
   funext ⟨⟨k',r',b',a'⟩,he⟩
   have hr:=((uew wY W_F 2 t k' r' b' a').mp he).1
   rcases(show r'=0\/r'=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun Q:ContactPoly Fld=>((Q.coeff k').coeff (2*b')).coeff (2*a')) xw
    dsimp only[I] at h;rw[uha t,uha t] at h
    simpa [he] using h.symm
   ·have h:=congrArg (fun Q:ContactPoly Fld=>((Q.coeff k').coeff (2*b'+1)).coeff (2*a')) xw
    dsimp only[I] at h;rw[uha t,uha t] at h
    have V:(2*b'+1) % 2=1:=by omega
    have J:(2*a') % 2=0:=by omega
    have h3:(2*b'+1)/2=b':=by omega
    have h4:(2*a')/2=a':=by omega
    simpa [V,J,h3,h4,he] using h.symm⟩
 have⟨_,hd2_ev,_,hd1_par,hf0_d,hd0_par⟩:=egb W.1 W.2.1
 have wJ:wdegBi wY f0<=W_F:=by simpa using uACg W.2.2 0
 have xr:wdegBi wY f1+(wY-1)<=W_F:=by
  simpa only[one_mul] using u3Q W.2.2 1 T
 have xt:wdegBi wY f2+2*(wY-1)<=W_F:=u3Q W.2.2 2 U
 have wB:2*W_F<=51*wY:=by
  have:2*(W_F:ℚ)<=51*(wY:ℚ):=by
   have w5:(W_F:ℚ)/(wY:ℚ)<=51/2:=wt.trans (by norm_num[cMax])
   have:=(div_le_div_iff₀ f (by norm_num:(0:ℚ)<2)).mp w5;linarith
  exact_mod_cast this
 have x: ∀ h:BiPoly Fld,h≠0->h.natDegree*wY<=wdegBi wY h:=fun h w7=>by
  have xN:=Polynomial.leadingCoeff_ne_zero.mpr w7
  have F:=(uoe wY (wdegBi wY h) h).mp le_rfl h.natDegree _ (Polynomial.leadingCoeff_ne_zero.mpr xN)
  omega
 have xc:d1*wY<=wdegBi wY f1:=x f1 T
 have xd:d2*wY<=wdegBi wY f2:=x f2 U
 have xH:wdegBi wY f1+1048574<=W_F:=xr
 have xI:wdegBi wY f2+2*1048574<=W_F:=xt
 have xx:d1*1048575<=wdegBi wY f1:=xc
 have xy:d2*1048575<=wdegBi wY f2:=xd
 have xq:2*W_F<=51*1048575:=wB
 change d2 % 2=0 at hd2_ev
 have wn:d2<=22:=by omega
 have wm:d1<=24:=by omega
 have l: ∀ i:Idx,
   ave (BinaryIRSProfile.domain i) (y i) f1 (2*k i-1) /\
   ave (BinaryIRSProfile.domain i) (y i) f2 (2*k i-2):=fun i=>by
  have h:=ega t (BinaryIRSProfile.domain i) (y i) b (xa i)
  exact⟨h.2.1,h.2.2.1⟩
 obtain⟨qX,gPrim,V,J,hqX_ne,hgP_prim,hgP_ne,hh1_ne,hh2_ne,
  hf1_fac,hf2_fac,hrel_h,hgP_d,hg_d,hh2_d,hdg_eq,hdg_ev,hdvd_dX⟩:=
  lZF W.1 W.2.1 T U
 set g:BiPoly Fld:=C qX*gPrim
 change f1=g*V at hf1_fac
 change f2=g*J at hf2_fac
 change f0.derivative=ubi.KN f1 at hf0_d
 set dg:ℕ:=gPrim.natDegree
 have E:g≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr hqX_ne) hgP_ne
 have L:g.natDegree=dg:=hdg_eq
 have xF:d1=dg+V.natDegree:=by
  dsimp[d1];rw[hf1_fac,Polynomial.natDegree_mul E hh1_ne,L]
 have xG:d2=dg+J.natDegree:=by
  dsimp[d2];rw[hf2_fac,Polynomial.natDegree_mul E hh2_ne,L]
 have O: ∀ (h:BiPoly Fld)(w7:h≠0)(wV:ℕ)(xv:wdegBi wY h<=wV)(r:Idx->ℕ),
   (∀ i,ave (BinaryIRSProfile.domain i) (y i) h (r i)) ->
   ∑ i:Idx,(r i-h.natDegree)<=wV-h.natDegree*wY:=by
  intro h w7 wV xv r hr
  have wD: ∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i))^(r i-h.natDegree)∣h.leadingCoeff:=fun i _=>
   u8C (BinaryIRSProfile.domain i) (y i) h h.natDegree (r i) rfl (hr i)
  have w2:h.leadingCoeff.natDegree<=wV-h.natDegree*wY:=by
   have xR:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr w7)
   have F:=(uoe wY wV h).mp xv h.natDegree _ xR;omega
  exact(uxL BinaryIRSProfile.domain Finset.univ h.leadingCoeff
   (Polynomial.leadingCoeff_ne_zero.mpr w7) _ wD).trans w2
 by_cases xz:dg=0
 ·
  have xe:((max (d2+2) (d1+1)*wY-2:ℕ):ℚ)/(wY:ℚ)<=(W_F:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ f.le
   have V:(d2+2)*wY-2<=W_F:=by change (d2+2)*1048575-2<=W_F;omega
   have J:(d1+1)*wY-2<=W_F:=by change (d1+1)*1048575-2<=W_F;omega
   have h3:max (d2+2) (d1+1)*wY-2<=W_F:=by
    rcases le_total (d2+2) (d1+1) with F | F
    ·rw[Nat.max_eq_right F];exact J
    ·rw[Nat.max_eq_left F];exact V
   exact_mod_cast h3
  obtain⟨c,S,z,G,n,D,o⟩:=
   lNz d1 d2 wn hd2_ev wm hd1_par ((W_F:ℚ)/(wY:ℚ)) xe wt
  have wE:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1:=by
   have d:=u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)) f1 P
    (fun i=>2*k i-1) wh oQ we (fun i hi=>by rw[wa i hi];exact(l i).1)
   have K:((∑ i∈Az,(2*k i-1):ℕ):ℚ)<=((W_F-(wY-1):ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub oQ,Nat.cast_sub oQ,Nat.cast_one] at K
   have q:((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1=(W_F:ℚ)-((wY:ℚ)-1):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[K,q]
  have w3:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2:=by
   have d:=u8v BinaryIRSProfile.domain Az wY (W_F-2*(wY-1)) f2 P
    (fun i=>2*k i-2) wh oQ wo (fun i hi=>by rw[wa i hi];exact(l i).2)
   have K:((∑ i∈Az,(2*k i-2):ℕ):ℚ)<=((W_F-2*(wY-1):ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub oQ,Nat.cast_mul,Nat.cast_sub oQ,Nat.cast_ofNat,Nat.cast_one] at K
   have q:((W_F:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2=(W_F:ℚ)-2*((wY:ℚ)-1):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[K,q]
  have wp:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1:=by
   rw[z]
   have d:=O f1 T (W_F-(wY-1)) oQ (fun i=>2*k i-1) (fun i=>(l i).1)
   have K:((∑ i:Idx,(2*k i-1-d1):ℕ):ℚ)<=((W_F-(wY-1)-d1*wY:ℕ):ℚ):=by
    exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub oQ,Nat.cast_sub oQ,Nat.cast_sub oQ,
    Nat.cast_mul,Nat.cast_one] at K
   have q:((W_F:ℚ)/(wY:ℚ)-1-(d1:ℚ))*(wY:ℚ)+1=
     (W_F:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[K,q]
  have wS:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-2-(c.d2:ℚ))*(wY:ℚ)+2:=by
   rw[G]
   have d:=O f2 U (W_F-2*(wY-1)) oQ (fun i=>2*k i-2) (fun i=>(l i).2)
   have K:((∑ i:Idx,(2*k i-2-d2):ℕ):ℚ)<=((W_F-2*(wY-1)-d2*wY:ℕ):ℚ):=by
    exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub oQ,Nat.cast_sub oQ,Nat.cast_mul,
    Nat.cast_sub oQ,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at K
   have q:((W_F:ℚ)/(wY:ℚ)-2-(d2:ℚ))*(wY:ℚ)+2=
     (W_F:ℚ)-2*((wY:ℚ)-1)-(d2:ℚ)*(wY:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[K,q]
  have wU:1<=c.d1/\2<=c.d2 ->
    (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ)) <=
     ((c.d2:ℚ)*((W_F:ℚ)/(wY:ℚ)-1)+(c.d1:ℚ)*((W_F:ℚ)/(wY:ℚ)-2) -
      (c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+((c.d2:ℚ)+2*(c.d1:ℚ)):=by
   rw[z,G];intro _
   have xA:IsUnit (g.map ι):=by
    have xB:(g.map ι).natDegree=0:=by
     rw[Polynomial.natDegree_map_eq_of_injective xm,L,xz]
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero xB
    have xJ:(g.map ι).coeff 0≠0:=fun h0=>
     ((Polynomial.map_ne_zero_iff xm).mpr E) (by rw[hC,h0,map_zero])
    rw[hC];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ xJ)
   have xh:IsRelPrime (f1.map ι) (f2.map ι):=by
    intro p xk xl
    have V:p∣V.map ι:=by
     rw[hf1_fac,Polynomial.map_mul] at xk
     rcases xA with ⟨u,hu⟩;rw[<- hu] at xk
     rcases xk with ⟨w,hw⟩
     exact⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[<- mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    have J:p∣J.map ι:=by
     rw[hf2_fac,Polynomial.map_mul] at xl
     rcases xA with ⟨u,hu⟩;rw[<- hu] at xl
     rcases xl with ⟨w,hw⟩
     exact⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[<- mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    exact hrel_h V J
   have wW:Polynomial.resultant f1 f2 d1 d2≠0:=
    u8Z f1 f2 T U xh
   have wD: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^ug0 d1 (2*k i-1) d2 (2*k i-2) ∣
      Polynomial.resultant f1 f2 d1 d2:=fun i _=>
    ub (BinaryIRSProfile.domain i) (y i) f1 f2 d1 (2*k i-1) d2 (2*k i-2)
     (l i).1 (l i).2 le_rfl le_rfl
   have wx:=urX wY (W_F-(wY-1)) (W_F-2*(wY-1)) d1 d2 f1 f2
    oQ oQ le_rfl le_rfl
   have d:=(uxL BinaryIRSProfile.domain Finset.univ _ wW _ wD).trans wx
   have K:((∑ i:Idx,ug0 d1 (2*k i-1) d2 (2*k i-2):ℕ):ℚ) <=
     ((d2*(W_F-(wY-1))+d1*(W_F-2*(wY-1))-d1*d2*wY:ℕ):ℚ):=by
    exact_mod_cast d
   rw[Nat.cast_sum] at K
   have wl:d1*d2*wY<=d2*(W_F-(wY-1))+d1*(W_F-2*(wY-1)):=
    calc
     d1*d2*wY=d2*(d1*wY):=by ring
     _<=d2*(W_F-(wY-1)):=Nat.mul_le_mul_left d2 oQ
     _<=_:=Nat.le_add_right _ _
   rw[Nat.cast_sub wl,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:wY-1<=W_F),Nat.cast_sub (by omega:2*(wY-1)<=W_F),Nat.cast_mul,
    Nat.cast_sub (by omega:1<=wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at K
   have q:((d2:ℚ)*((W_F:ℚ)/(wY:ℚ)-1)+(d1:ℚ)*((W_F:ℚ)/(wY:ℚ)-2) -
     (d1:ℚ)*(d2:ℚ))*(wY:ℚ)+((d2:ℚ)+2*(d1:ℚ))=
     (d2:ℚ)*((W_F:ℚ)-((wY:ℚ)-1))+(d1:ℚ)*((W_F:ℚ)-2*((wY:ℚ)-1)) -
      (d1:ℚ)*(d2:ℚ)*(wY:ℚ):=by linear_combination ((d2:ℚ)+(d1:ℚ))*div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[K,q]
  by_cases R:uje.dyT c=true
  ·exact Or.inr (uje.mKN c W_F d1 d2 k Az R z D o xb wE wp)
  have wC:ukI.cMJ c=true:=by
   have wz:=Bool.eq_false_iff.mpr R
   simpa only[uls,wz,Bool.false_or] using n
  have⟨wH,hsurp_fn⟩:=ukI.lo8 c wC ((W_F:ℚ)/(wY:ℚ)) D o Az xb k
   wE w3 wp wS wU
  have wk:0<c.m:=Nat.pos_of_ne_zero wH
  have⟨hsurp,auZ⟩:=hsurp_fn wk
  have M:=ue c wC wH
  exact Or.inl ⟨c.m,c.s,c.cHiNum,c.cHiDen,c.δNum,c.δDen,wk,M.1,
   M.2.1,M.2.2.1,M.2.2.2,o,hsurp,auZ⟩
 ·
  have wM:2<=dg:=by omega
  have wy:f0≠0:=by
   intro h0
   have xj: ¬ IsUnit (g.map ι):=by
    intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_map_eq_of_injective xm,L] at this;omega
   exact xj (wc (g.map ι) (by rw[h0,Polynomial.map_zero];exact dvd_zero _)
    ⟨V.map ι,by rw[hf1_fac,Polynomial.map_mul]⟩
    ⟨J.map ι,by rw[hf2_fac,Polynomial.map_mul]⟩)
  set dStar:ℕ:=max d0 (max (d2+2) (d1+1))
  have ww:dStar=max (d2+2) (d1+1) \/
    (max (d2+2) (d1+1)<dStar/\dStar<=24/\dStar % 2=0):=by
   by_cases F:d0<=max (d2+2) (d1+1)
   ·exact Or.inl (Nat.max_eq_right F)
   ·right
    have q:dStar=d0:=Nat.max_eq_left oQ
    change d0<=d1+1\/d0 % 2=0 at hd0_par
    have xC:d0 % 2=0:=hd0_par.resolve_left oQ
    have xD:d0*1048575<=W_F:=(x f0 wy).trans wJ
    exact⟨by omega,by omega,by omega⟩
  have xf:((dStar*wY-2:ℕ):ℚ)/(wY:ℚ)<=(W_F:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ f.le
   have V:(d2+2)*wY-2<=W_F:=by change (d2+2)*1048575-2<=W_F;omega
   have J:(d1+1)*wY-2<=W_F:=by change (d1+1)*1048575-2<=W_F;omega
   have h0:d0*wY-2<=W_F:=by
    have h:=(x f0 wy).trans wJ;change d0*wY<=W_F at h;omega
   have h3:dStar*wY-2<=W_F:=by
    rcases le_total d0 (max (d2+2) (d1+1)) with F | F
    ·rw[show dStar=max (d2+2) (d1+1) from Nat.max_eq_right F]
     rcases le_total (d2+2) (d1+1) with h' | h'
     ·rw[Nat.max_eq_right h'];exact J
     ·rw[Nat.max_eq_left h'];exact V
    ·rw[show dStar=d0 from Nat.max_eq_left F];exact h0
   exact_mod_cast h3
  set W_g:ℕ:=wdegBi wY g
  set a:ℚ:=(W_g:ℚ)/(wY:ℚ)
  have w4:g.eval P≠0:=by
   intro h0;apply we;rw[hf1_fac,Polynomial.eval_mul,h0,zero_mul]
  have wQ:V.eval P≠0:=by
   intro h0;apply we;rw[hf1_fac,Polynomial.eval_mul,h0,mul_zero]
  have wR:J.eval P≠0:=by
   intro h0;apply wo;rw[hf2_fac,Polynomial.eval_mul,h0,mul_zero]
  have xs:wdegBi wY f1=W_g+wdegBi wY V:=by
   rw[hf1_fac];exact cMz wY E hh1_ne
  have xu:wdegBi wY f2=W_g+wdegBi wY J:=by
   rw[hf2_fac];exact cMz wY E hh2_ne
  have wg:dg*wY<=W_g:=by rw[<- L];exact x g E
  have wX:(d1-dg)*wY<=wdegBi wY V:=by
   rw[show d1-dg=V.natDegree by omega];exact x V hh1_ne
  have wZ:(d2-dg)*wY<=wdegBi wY J:=by
   rw[show d2-dg=J.natDegree by omega];exact x J hh2_ne
  have xn:(d1-dg)*1048575<=wdegBi wY V:=wX
  have xo:(d2-dg)*1048575<=wdegBi wY J:=wZ
  have wL:(dg:ℚ)<=a:=by
   dsimp[a];rw[le_div_iff₀ f];exact_mod_cast wg
  have wK:a<=max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)):=by
   refine le_max_of_le_right ?_
   have V:W_g+(2+(d2-dg))*wY<=W_F+2:=by
    change W_g+(2+(d2-dg))*1048575<=W_F+2;omega
   have J:W_g+(1+(d1-dg))*wY<=W_F+2:=by
    change W_g+(1+(d1-dg))*1048575<=W_F+2;omega
   have h3:W_g+max (2+(d2-dg)) (1+(d1-dg))*wY<=W_F+2:=by
    rcases le_total (2+(d2-dg)) (1+(d1-dg)) with F | F
    ·rw[Nat.max_eq_right F];exact J
    ·rw[Nat.max_eq_left F];exact V
   have K:(W_g:ℚ)+((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ)<=(W_F:ℚ)+2:=by
    exact_mod_cast h3
   dsimp[a]
   have q:(W_F:ℚ)/(wY:ℚ)-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)=
     ((W_F:ℚ)+2-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ))/(wY:ℚ):=by
    rw[sub_div,add_div,mul_div_cancel_right₀ _ f.ne'];ring
   rw[q];exact div_le_div_of_nonneg_right (by linarith only[K]) f.le
  set H:Idx->ℕ:=fun i=>min (2*k i) (aoq (BinaryIRSProfile.domain i) (y i) g)
  have wP: ∀ i,H i<=2*k i:=fun i=>Nat.min_le_left _ _
  have w0: ∀ i,ave (BinaryIRSProfile.domain i) (y i) g (H i):=fun i=>
   ua (Nat.min_le_right _ _) (um7 _ _ g)
  have wu: ∀ i,ave (BinaryIRSProfile.domain i) (y i) V (2*k i-1-H i):=fun i=>by
   have w6:=cP1 (BinaryIRSProfile.domain i) (y i) E hh1_ne
   rw[<- hf1_fac] at w6
   have xM:=dh8 (BinaryIRSProfile.domain i) (y i) T (l i).1
   exact ua (by dsimp[H];omega) (um7 _ _ V)
  have wv: ∀ i,ave (BinaryIRSProfile.domain i) (y i) J (2*k i-2-H i):=fun i=>by
   have w6:=cP1 (BinaryIRSProfile.domain i) (y i) E hh2_ne
   rw[<- hf2_fac] at w6
   have xM:=dh8 (BinaryIRSProfile.domain i) (y i) U (l i).2
   exact ua (by dsimp[H];omega) (um7 _ _ J)
  have wO:(∑ i∈Az,(H i:ℚ))<=a*(wY:ℚ):=by
   have d:=u8v BinaryIRSProfile.domain Az wY W_g g P H wh le_rfl w4
    (fun i hi=>by rw[wa i hi];exact w0 i)
   have K:((∑ i∈Az,H i:ℕ):ℚ)<=(W_g:ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum] at K;dsimp[a];rw[div_mul_cancel₀ _ f.ne'];exact K
  have wF:(∑ i∈Az,((2*k i-1-H i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1-a)*(wY:ℚ)+1:=by
   have d:=u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)-W_g) V P
    (fun i=>2*k i-1-H i) wh oQ wQ
    (fun i hi=>by rw[wa i hi];exact wu i)
   have K:((∑ i∈Az,(2*k i-1-H i):ℕ):ℚ)<=((W_F-(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub oQ,Nat.cast_sub oQ,Nat.cast_sub oQ,Nat.cast_one] at K
   dsimp[a]
   have q:((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+1=
     (W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[K,q]
  have wG:(∑ i∈Az,((2*k i-2-H i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2-a)*(wY:ℚ)+2:=by
   have d:=u8v BinaryIRSProfile.domain Az wY (W_F-2*(wY-1)-W_g) J P
    (fun i=>2*k i-2-H i) wh oQ wR
    (fun i hi=>by rw[wa i hi];exact wv i)
   have K:((∑ i∈Az,(2*k i-2-H i):ℕ):ℚ)<=((W_F-2*(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub oQ,Nat.cast_sub oQ,Nat.cast_mul,
    Nat.cast_sub oQ,Nat.cast_ofNat,Nat.cast_one] at K
   dsimp[a]
   have q:((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+2=
     (W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[K,q]
  have wq:(∑ i:Idx,((ul8.charge d2 dg d1 (H i)):ℚ))<=(a-(dg:ℚ))*(wY:ℚ):=by
   have d:(∑ i:Idx,ul8.charge d2 dg d1 (H i))<=W_g-dg*wY:=by
    by_cases wA:d2=8/\dg=8/\d1=9
    ·have wI:J.natDegree=0:=by have:=wA.1;have:=wA.2.1;omega
     have xp:=(hzi hgP_prim hgP_ne hh1_ne hh2_ne hgP_d hh2_d hrel_h hdvd_dX).1 wI
     have ws:=ul8.lZ1 wY BinaryIRSProfile.domain y k qX gPrim hqX_ne hgP_ne xp
     change (∑ i:Idx,max (H i-g.natDegree) (H i%2))<=W_g-g.natDegree*wY at ws
     rw[L] at ws
     simpa only[ul8.charge,if_pos wA] using ws
    ·have ws:=O g E W_g le_rfl H w0
     rw[L] at ws
     simpa only[ul8.charge,if_neg wA] using ws
   have K:((∑ i:Idx,(ul8.charge d2 dg d1 (H i)):ℕ):ℚ)<=((W_g-dg*wY:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub wg,Nat.cast_mul] at K
   dsimp[a];have q:((W_g:ℚ)/(wY:ℚ)-(dg:ℚ))*(wY:ℚ)=(W_g:ℚ)-(dg:ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[K,q]
  have wi:(∑ i:Idx,((2*k i-1-H i-(d1-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-a-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1:=by
   have d:=O V hh1_ne (W_F-(wY-1)-W_g) oQ (fun i=>2*k i-1-H i) wu
   rw[show V.natDegree=d1-dg by omega] at d
   have K:((∑ i:Idx,(2*k i-1-H i-(d1-dg)):ℕ):ℚ) <=
     ((W_F-(wY-1)-W_g-(d1-dg)*wY:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub oQ,Nat.cast_sub oQ,Nat.cast_sub oQ,
    Nat.cast_sub oQ,Nat.cast_mul,Nat.cast_one] at K
   dsimp[a]
   have q:((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1=
     (W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)-((d1-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[K,q]
  have wj:(∑ i:Idx,((2*k i-2-H i-(d2-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-2-a-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2:=by
   have d:=O J hh2_ne (W_F-2*(wY-1)-W_g) oQ (fun i=>2*k i-2-H i) wv
   rw[show J.natDegree=d2-dg by omega] at d
   have K:((∑ i:Idx,(2*k i-2-H i-(d2-dg)):ℕ):ℚ) <=
     ((W_F-2*(wY-1)-W_g-(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub oQ,Nat.cast_sub oQ,Nat.cast_sub oQ,
    Nat.cast_mul,Nat.cast_sub oQ,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at K
   dsimp[a]
   have q:((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2=
     (W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)-((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[K,q]
  have w9:1<=d1-dg/\2<=d2-dg ->
    (∑ i:Idx,(ug0 (d1-dg) (2*k i-1-H i) (d2-dg) (2*k i-2-H i):ℚ)) <=
     (((d2-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-a) +
      ((d1-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-2-a) -
      ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ) +
      (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ)):=by
   intro _
   have wW:Polynomial.resultant V J (d1-dg) (d2-dg)≠0:=by
    rw[show d1-dg=V.natDegree by omega,show d2-dg=J.natDegree by omega]
    exact u8Z V J hh1_ne hh2_ne hrel_h
   have wD: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i)) ^
      ug0 (d1-dg) (2*k i-1-H i) (d2-dg) (2*k i-2-H i) ∣
      Polynomial.resultant V J (d1-dg) (d2-dg):=fun i _=>
    ub (BinaryIRSProfile.domain i) (y i) V J
     (d1-dg) (2*k i-1-H i) (d2-dg) (2*k i-2-H i)
     (wu i) (wv i) oQ oQ
   have wx:=urX wY (W_F-(wY-1)-W_g) (W_F-2*(wY-1)-W_g)
    (d1-dg) (d2-dg) V J oQ oQ oQ oQ
   have d:=(uxL BinaryIRSProfile.domain Finset.univ _ wW _ wD).trans wx
   have K:((∑ i:Idx,ug0 (d1-dg) (2*k i-1-H i) (d2-dg) (2*k i-2-H i):ℕ):ℚ) <=
     (((d2-dg)*(W_F-(wY-1)-W_g)+(d1-dg)*(W_F-2*(wY-1)-W_g) -
      (d1-dg)*(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum] at K
   have wl:(d1-dg)*(d2-dg)*wY <=
     (d2-dg)*(W_F-(wY-1)-W_g)+(d1-dg)*(W_F-2*(wY-1)-W_g):=
    calc
     (d1-dg)*(d2-dg)*wY=(d2-dg)*((d1-dg)*wY):=by ring
     _<=(d2-dg)*(W_F-(wY-1)-W_g):=Nat.mul_le_mul_left _ oQ
     _<=_:=Nat.le_add_right _ _
   rw[Nat.cast_sub wl,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:W_g<=W_F-(wY-1)),Nat.cast_sub (by omega:wY-1<=W_F),
    Nat.cast_sub (by omega:W_g<=W_F-2*(wY-1)),Nat.cast_sub (by omega:2*(wY-1)<=W_F),
    Nat.cast_mul,Nat.cast_sub (by omega:1<=wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at K
   dsimp[a]
   have q:(((d2-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)) +
     ((d1-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ) +
     (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ))=
     ((d2-dg:ℕ):ℚ)*((W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)) +
     ((d1-dg:ℕ):ℚ)*((W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination (((d2-dg:ℕ):ℚ)+((d1-dg:ℕ):ℚ))*(div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne')
   linarith only[K,q]
  have wr: ∀ (mode:ℕ),mode=0\/mode=1 ->
    (∑ i:Idx,(uja mode dg dStar (k i) (H i):ℚ)) <=
     ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*a)*(wY:ℚ):=
   uc (d0:=d0) (dg:=dg) (dStar:=dStar) (W_g:=W_g) t f b y k xa g V J
    wy E rfl L hdg_ev le_rfl wJ rfl wg hf1_fac hf2_fac hg_d wc
  have w8:(∀ j i,(gPrim.coeff j).coeff i≠0->i % 2=0/\j % 2=0) ->
    dStar=11 ->
    (∑ i:Idx,(uja 3 dg 10 (k i) (H i):ℚ)) <=
     ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(10:ℚ))+(10:ℚ)*a)*(wY:ℚ):=fun wf wd=>
   ud (d0:=d0) (d1:=d1) (d2:=d2) (dg:=dg) (W_g:=W_g) t f b y k xa qX gPrim V J
    hqX_ne hgP_ne rfl rfl rfl L wM
    (wd ▸ le_max_left _ _)
    (by have h:d1+1<=11:=wd ▸ le_trans (le_max_right _ _) (le_max_right _ _);exact Nat.le_of_succ_le_succ h)
    (by have h:d2+2<=11:=wd ▸ le_trans (le_max_left _ _) (le_max_right _ _);have J:=hd2_ev;clear*-h J;omega)
    wJ rfl wg hf0_d hf1_fac hf2_fac wc wf
  have B: ∀ c∈u6R,c.d2=d2->c.dg=dg->c.d1=d1->ujj c=true ->
    (c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=(W_F:ℚ)/(wY:ℚ) ->
    (W_F:ℚ)/(wY:ℚ)<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ) ->
    c.mode≠2 ->
    (c.hasDStar=true ->
     let wb:ℕ:=if c.mode== 3 then c.dStar-1 else c.dStar
     (∑ i:Idx,(uja c.mode c.dg wb (k i) (H i):ℚ)) <=
      ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(wb:ℚ))+(wb:ℚ)*a)*(wY:ℚ)) ->
    (∃ (m s cHiNum cHiDen δNum δDen:ℕ),
     0 < m/\2<=s/\0<cHiDen/\0<δNum/\0<δDen /\
     (W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ) /\
     (δNum:ℚ)/(δDen:ℚ) <
      ukI.aqM 2 m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,al3 2 m s (k i))/(N:ℚ) /\
     a5h 2 m s cHiNum cHiDen δNum δDen 1=true)\/uje.dy7 W_F k Az:=by
   intro c S G v z n D o xg xi
   by_cases R:uje.dxh c=true
   ·exact Or.inr (uje.mjM c W_F d2 dg d1 k H Az a R
     G v z D o wL wK wP xb wO wF wG wq wi wj xi)
   ·have wC:ukI.cMK c=true:=by
     have wz:=Bool.eq_false_iff.mpr R
     simpa only[ujj,wz,Bool.false_or] using n
    have⟨wH,hsurp_fn⟩:=ukI.ln4 c wC ((W_F:ℚ)/(wY:ℚ)) a D o
     (by rw[v];exact wL) (by rw[G,z,v];exact wK)
     Az xb k H wP wO wF wG
     (by rw[G,v,z];exact wq) (by rw[z,v];exact wi)
     (by rw[G,v];exact wj) (by rw[z,G,v];exact w9)
     xi (fun J=>absurd J xg)
    have wk:0<c.m:=Nat.pos_of_ne_zero wH
    have⟨hsurp,auZ⟩:=hsurp_fn wk
    have M:=uf c wC wH
    exact Or.inl ⟨c.m,c.s,c.cHiNum,c.cHiDen,c.δNum,c.δDen,wk,M.1,
     M.2.1,M.2.2.1,M.2.2.2,o,hsurp,auZ⟩
  rcases lNA d2 dg d1 dStar oQ wn hd2_ev wM oQ hdg_ev
    oQ wm hd1_par ww ((W_F:ℚ)/(wY:ℚ)) xf wt with
   ⟨c,S,G,v,z,n,hmode_cases,D,o⟩
  rcases hmode_cases with ⟨xQ,wH⟩ | ⟨xS,w1,wT⟩
  ·exact B c S G v z n D o oQ (fun h=>by rw[xQ] at h;cases h)
  ·rcases wT with wH | xO | ⟨xK,xL,xE,wN,xP⟩
   ·refine B c S G v z n D o oQ (fun _=> ?_)
    dsimp only;rw[wH,w1,v];simp only[show (0== 3)=false by decide,Bool.false_eq_true, ↓reduceIte]
    exact wr 0 (Or.inl rfl)
   ·refine B c S G v z n D o oQ (fun _=> ?_)
    dsimp only;rw[xO,w1,v];simp only[show (1== 3)=false by decide,Bool.false_eq_true, ↓reduceIte]
    exact wr 1 (Or.inr rfl)
   ·have wI:J.natDegree=0:=by omega
    have wf:=(hzi hgP_prim hgP_ne hh1_ne hh2_ne hgP_d hh2_d hrel_h hdvd_dX).1 wI
    refine B c S G v z n D o oQ (fun _=> ?_)
    dsimp only;rw[xP,w1,v,wN]
    simp only[beq_self_eq_true, ↓reduceIte]
    exact w8 wf wN
lemma hFz{B D_ZF:ℕ}(g:B<=24)(f:D_ZF<=195):
  max (D_ZF:ℚ) (urM.uhQ 1 B D_ZF)<=(4000000000000:ℚ):=by
 have d:(B:ℚ)<=24:=by exact_mod_cast g
 have h:(0:ℚ)<=(B:ℚ):=Nat.cast_nonneg B
 have e:(D_ZF:ℚ)<=195:=by exact_mod_cast f
 have a:(0:ℚ)<=(D_ZF:ℚ):=Nat.cast_nonneg D_ZF
 apply max_le
 ·linarith
 ·unfold urM.uhQ
  have c:B-(2*wY+1)=0:=by norm_num[wY];omega
  rw[c,Nat.cast_zero]
  have b:(B:ℚ)*(D_ZF:ℚ)<=24*195:=
   mul_le_mul d e a (by norm_num)
  norm_num[N,wY,A]
  ring_nf at b ⊢
  linarith[b,d,a]
lemma k4g
  (r v:Idx->Fld){W_F D_ZF:ℕ}
  (wl:W_F<=20692293)
  (o:D_ZF<=195)
  (c:KerDIdx wY W_F 2->Polynomial Fld)
  (wf:Irreducible (∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1))
  (H:contactDeriv (∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1)=0)
  (wp:Irreducible (adY (∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1)))
  (J:(∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1).natDegree=2)
  (I:(∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1).coeff 1≠0)
  (w:wdeg wY (∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1)=W_F)
  (wd:wYZ 1 (∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1)<=D_ZF)
  (S:Finset Fld)(P:Fld->Polynomial Fld)(Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (wb: ∀ z∈S,evalContact (ubu (∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1) z) (P z)=0)
  (B: ∀ z∈S,A<=(Az z).card)
  (y: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=r i+z*v i)
  (U: ∀ z∈S,ufs r v (Az z)):
  (S.card:ℚ)<=9000000000000000000:=by
 classical
 have wn:(W_F:ℚ)/(wY:ℚ)<=cMax:=by
  apply(div_le_iff₀ (by decide:(0:ℚ)< wY)).mpr
  have hw:(W_F:ℚ)<=20692293:=by exact_mod_cast wl
  exact hw.trans (by norm_num[cMax,wY])
 let h:ContactPoly (Polynomial Fld):= ∑ e:KerDIdx wY W_F 2,cC (c e)*ucS e.1
 have wQ:h≠0:=fun L=>wp.ne_zero (by change adY h=0;rw[L,map_zero])
 have D:h.coeff 2≠0:=by
  rw[<- J,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr wQ
 have wo:2*(wY-1)<=W_F:=by
  have h1:=uxR (le_of_eq w) 2 D;omega
 have T: ∀ k' j' i',(((h.coeff k').coeff j').coeff i').natDegree<=D_ZF:=
  unG wd
 let E:=h.coeff 0
 let f1:=h.coeff 1
 let f2:=h.coeff 2
 have wc:2*W_F<=51*wY:=by
  have xb:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  have wH:(W_F:ℚ)/(wY:ℚ)<=51/2:=wn.trans (by norm_num[cMax])
  have:=(div_le_div_iff₀ xb (by norm_num:(0:ℚ)<2)).mp wH
  exact_mod_cast (show (2:ℚ)*(W_F:ℚ)<=51*(wY:ℚ) by linarith)
 have wu:E.natDegree<=25:=by
  by_cases L:E=0
  ·simp[L]
  ·have w8:agy wY E<=W_F:=by
    simpa only[Nat.zero_mul,Nat.sub_zero] using u5x (le_of_eq w) 0
   have h1:=uu2 wY E L
   have wK:wY=1048575:=rfl
   rw[wK] at w8 h1 wc;omega
 have V:f1.natDegree<=24:=by
  have w9:agy wY f1+(wY-1)<=W_F:=by
   simpa only[one_mul] using uxR (le_of_eq w) 1 I
  have h1:=uu2 wY f1 I
  have wK:wY=1048575:=rfl
  rw[wK] at w9 h1 wc;omega
 have W:f2.natDegree<=24:=by
  have xa:agy wY f2+2*(wY-1)<=W_F:=uxR (le_of_eq w) 2 D
  have h1:=uu2 wY f2 D
  have wK:wY=1048575:=rfl
  rw[wK] at xa h1 wc;omega
 obtain⟨hf0_ne,t,hht_ne,hres_ne⟩:=lNB h wp J I D wu
 let G:BiPoly (Polynomial Fld):=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
 have w1:G.natDegree<=24:=by
  refine(Polynomial.natDegree_add_le _ _).trans (max_le V ?_)
  exact(Polynomial.natDegree_C_mul_le _ _).trans W
 have wa: ∀ j a,((G.coeff j).coeff a).natDegree<=D_ZF:=by
  intro j a
  dsimp only[G]
  rw[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C_mul]
  refine(Polynomial.natDegree_add_le _ _).trans (max_le (T 1 j a) ?_)
  exact(Polynomial.natDegree_C_mul_le _ _).trans (T 2 j a)
 let R:Polynomial (Polynomial Fld):=Polynomial.resultant E G E.natDegree G.natDegree
 let O:=S.filter fun z=>triEval f1 z (P z)=0
 let Q:=S.filter fun z=>triEval f2 z (P z)=0
 let M:=S.filter fun z=> ¬ (uep E z≠0/\(uep E z).natDegree=E.natDegree)
 let N:=S.filter fun z=> ¬ (uep G z≠0/\(uep G z).natDegree=G.natDegree)
 let wq:=S.filter fun z=>R.map (Polynomial.evalRingHom z)=0
 let d:=S.filter fun z=>
  triEval f1 z (P z)≠0/\triEval f2 z (P z)≠0 /\
  (uep E z≠0/\(uep E z).natDegree=E.natDegree) /\
  (uep G z≠0/\(uep G z).natDegree=G.natDegree) /\
  R.map (Polynomial.evalRingHom z)≠0
 have wh: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=r i+z^1*v i:=fun z f i hi=>by
  simpa only[pow_one] using (y z f i).mp hi
 have wV:(O.card:ℚ)<=(4000000000000:ℚ):=
  (urM.un4 r v 1 le_rfl f1 24 D_ZF I V (fun j a=>T 1 j a)
   O P Az (fun z f=>hP z (Finset.mem_filter.mp f).1) (fun z f=>(Finset.mem_filter.mp f).2)
   (fun z f=>B z (Finset.mem_filter.mp f).1) (fun z f=>wh z (Finset.mem_filter.mp f).1)
   (fun z f=>U z (Finset.mem_filter.mp f).1)).trans (hFz le_rfl o)
 have wW:(Q.card:ℚ)<=(4000000000000:ℚ):=
  (urM.un4 r v 1 le_rfl f2 24 D_ZF D W (fun j a=>T 2 j a)
   Q P Az (fun z f=>hP z (Finset.mem_filter.mp f).1) (fun z f=>(Finset.mem_filter.mp f).2)
   (fun z f=>B z (Finset.mem_filter.mp f).1) (fun z f=>wh z (Finset.mem_filter.mp f).1)
   (fun z f=>U z (Finset.mem_filter.mp f).1)).trans (hFz le_rfl o)
 have wj:M.card<=D_ZF:=u3t E hf0_ne (fun j a=>T 0 j a) S
 have wk:N.card<=D_ZF:=u3t G hht_ne wa S
 have wr:wq.card<=49*D_ZF:=
  (uqg R hres_ne
   (udD.uvk E G E.natDegree G.natDegree D_ZF (fun j a=>T 0 j a) wa) S).trans
   (Nat.mul_le_mul_right D_ZF oQ)
 have ws:S.card<=d.card+O.card+Q.card+M.card+N.card+wq.card:=by
  have w4:S⊆d∪(O∪(Q∪(M∪(N∪wq)))):=by
   intro z f;simp only[Finset.mem_union,d,O,Q,M,N,wq,Finset.mem_filter]
   by_cases h1:triEval f1 z (P z)=0
   ·exact Or.inr (Or.inl ⟨f,h1⟩)
   ·by_cases h2:triEval f2 z (P z)=0
    ·exact Or.inr (Or.inr (Or.inl ⟨f,h2⟩))
    ·by_cases h3:uep E z≠0/\(uep E z).natDegree=E.natDegree
     ·by_cases h4:uep G z≠0/\(uep G z).natDegree=G.natDegree
      ·by_cases h5:R.map (Polynomial.evalRingHom z)=0
       ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f,h5⟩))))
       ·exact Or.inl ⟨f,h1,h2,h3,h4,h5⟩
      ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f,h4⟩))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f,h3⟩)))
  have xf:=(Finset.card_le_card w4).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
     (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _)) _))
  omega
 let wN (i:Idx):LocalPoly (Polynomial Fld):=
  ∑ e:KerDIdx wY W_F 2,locC (c e)*udF (Polynomial.C (BinaryIRSProfile.domain i)) (linePow r v 1 i) e.1
 have K: ∀ i:Idx,wN i≠0:=fun i=>
  u4m (Polynomial.C (BinaryIRSProfile.domain i)) (linePow r v 1 i) c wQ
 let k:Idx->ℕ:=fun i=>exactTwOrd (wN i)
 have x: ∀ i:Idx,twOrdGE (wN i) (k i)/\(∀ m,k i < m -> ∃ p q,p+q=k i/\acO (wN i) p q≠0):=
  fun i=>⟨u5r (K i),fun _ _=>uyc (K i)⟩
 have n:(d.card:ℚ)<=(bOr 2:ℚ):=by
  by_cases wR:d.Nonempty
  ·obtain⟨z0,hz0⟩:=wR
   obtain⟨hz0S,hf1P,hf2P,⟨hf0z_ne,hd0z⟩,⟨hhtz_ne,hdhz⟩,hRz_ne⟩:=Finset.mem_filter.mp hz0
   have wz:ubu h z0= ∑ e:KerDIdx wY W_F 2,cC ((c e).eval z0)*ucS e.1:=
    usp c z0
   have w0:(∑ e:KerDIdx wY W_F 2,cC ((c e).eval z0)*ucS e.1).coeff 0=uep E z0:=by
    rw[<- wz];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,E]
   have wB:(∑ e:KerDIdx wY W_F 2,cC ((c e).eval z0)*ucS e.1).coeff 1=uep f1 z0:=by
    rw[<- wz];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f1]
   have wD:(∑ e:KerDIdx wY W_F 2,cC ((c e).eval z0)*ucS e.1).coeff 2=uep f2 z0:=by
    rw[<- wz];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f2]
   have wG:uep G z0=uep f1 z0+Polynomial.C (Polynomial.C t)*uep f2 z0:=by
    unfold uep G;simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
   have wt: ∀ p:Polynomial (RatFunc Fld),
     p∣(uep E z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     p∣(uep f1 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     p∣(uep f2 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     IsUnit p:=by
    intro p w2 w6 w7
    let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
    have wL:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
    have wZ:p∣(uep G z0).map ι:=by
     rw[wG,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
     exact dvd_add w6 (dvd_mul_of_dvd_right w7 _)
    have wP:Polynomial.resultant (uep E z0) (uep G z0)
      (uep E z0).natDegree (uep G z0).natDegree≠0:=by
     rw[hd0z,hdhz]
     have hm:=Polynomial.resultant_map_map E G E.natDegree G.natDegree
      (Polynomial.mapRingHom (Polynomial.evalRingHom z0))
     dsimp only[R] at hRz_ne
     rw[<- Polynomial.coe_mapRingHom,<- hm] at hRz_ne
     exact hRz_ne
    have wv:Polynomial.resultant ((uep E z0).map ι) ((uep G z0).map ι)
      ((uep E z0).map ι).natDegree ((uep G z0).map ι).natDegree≠0:=by
     rw[Polynomial.natDegree_map_eq_of_injective wL,Polynomial.natDegree_map_eq_of_injective wL,
      Polynomial.resultant_map_map]
     exact fun L=>wP (wL (L.trans (map_zero ι).symm))
    by_contra w5
    apply wv
    have wg:(uep E z0).map ι≠0:=(Polynomial.map_ne_zero_iff wL).mpr hf0z_ne
    have wF:(uep G z0).map ι≠0:=(Polynomial.map_ne_zero_iff wL).mpr hhtz_ne
    have we:p≠0:=fun L=>wg (zero_dvd_iff.mp (L ▸ w2))
    have wO:0<p.natDegree:=Nat.pos_of_ne_zero fun L=>
     w5 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree we,L];rfl))
    rcases w2 with ⟨a,ha⟩
    rcases wZ with ⟨b,hb⟩
    have wX:a≠0:=fun L=>wg (by rw[ha,L,mul_zero])
    have wA:b≠0:=fun L=>wF (by rw[hb,L,mul_zero])
    have wI:Polynomial.resultant p p p.natDegree p.natDegree=0:=by
     have L:=djJ (0:Polynomial (RatFunc Fld)) p 1 p.natDegree p.natDegree
      (by simp) (by simp) rfl
     rw[zero_add,one_mul] at L;rw[L]
     exact Matrix.det_eq_zero_of_column_eq_zero (Fin.natAdd p.natDegree ⟨0,wO⟩)
      (fun _=>by simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right];split_ifs<;>simp)
    rw[ha,hb,Polynomial.natDegree_mul we wX,Polynomial.natDegree_mul we wA,
     Polynomial.resultant_mul_left p a (p*b) (p.natDegree+b.natDegree) (by rw[Polynomial.natDegree_mul we wA]),
     Polynomial.resultant_mul_right p p b p.natDegree le_rfl,wI,zero_mul,zero_mul]
   have wJ: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,
     locC ((c e).eval z0)*udF (BinaryIRSProfile.domain i) (r i+z0*v i) e.1) (k i):=fun i=>by
    have h1:=u1H (BinaryIRSProfile.domain i) (linePow r v 1 i) c z0 (x i).1
    simpa [udz] using h1
   have wC:uep f1 z0≠0:=fun L=>hf1P (by change (uep f1 z0).eval (P z0)=0;rw[L,Polynomial.eval_zero])
   have wE:uep f2 z0≠0:=fun L=>hf2P (by change (uep f2 z0).eval (P z0)=0;rw[L,Polynomial.eval_zero])
   rcases(hTt (fun e=>(c e).eval z0) (fun i=>r i+z0*v i) k
     wJ (P z0) (hP z0 hz0S) (Az z0) (B z0 hz0S) (fun i hi=>(y z0 hz0S i).mp hi)
     (by rw[wB];exact wC) (by rw[wD];exact wE)
     (by rw[wB];exact hf1P) (by rw[wD];exact hf2P)
     wn (by simpa only[w0,wB,wD] using wt)) with ww | wx
   ·obtain⟨m,s,cHiN,cHiD,δN,δD,hm,hs,hcHiD,hδN,hδD,hcHi,hsurp,auZ⟩:=ww
    exact ukI.hFB r v auZ (Or.inl rfl) oQ hs hm
     hcHiD hδN hδD wo hcHi c wp J w wd k
     (fun i=>⟨(x i).1,(x i).2 m⟩) hsurp d P Az
     (fun z f=>hP z (Finset.mem_filter.mp f).1) (fun z f=>wb z (Finset.mem_filter.mp f).1)
     (fun z f=>B z (Finset.mem_filter.mp f).1)
     (fun z f i=>by simpa only[pow_one] using y z (Finset.mem_filter.mp f).1 i)
     (fun z f=>U z (Finset.mem_filter.mp f).1) o
   ·
    let wm:up4.Model r v:={
     WF:=W_F,fc:=c,F:=h,eq:=rfl,weight:=w,slope:=J,
     invariant:=H,irreducible:=wf,lifted:=wp,k:=k,
     ord:=fun i=>(x i).1,
     exactOrd:=fun i=>uyc (K i),lower:=wo}
    have wM:ucK.mixed 1 h<=197:=by
     apply(ucK.dhx 1 h).trans
     rw[J,one_mul]
     exact Nat.add_le_add_right (wd.trans o) _
    have wS {d2 dg d1 ds mode:ℕ}{l u:ℚ}(wT:uje.sV d2 dg d1 ds mode l u)
      (rr:Idx->ℕ)(g:ℚ)
      (lo:l<=(W_F:ℚ)/wY)(hi:(W_F:ℚ)/wY<=u)(gl:(dg:ℚ)<=g)
      (gu:g<=uje.top d2 dg d1 ((W_F:ℚ)/wY))
      (wi:uje.Profile d2 dg d1 ds mode k rr (Az z0) ((W_F:ℚ)/wY) g):
      (d.card:ℚ)<=bOr 2:=by
     have wy:=uje.lZN wT wm wM rr (Az z0) g lo hi gl gu wi
      d P Az (fun z f=>hP z (Finset.mem_filter.mp f).1)
      (fun z f=>B z (Finset.mem_filter.mp f).1)
      (fun z f i hi=>(y z (Finset.mem_filter.mp f).1 i).mp hi)
      (fun z f=>wb z (Finset.mem_filter.mp f).1)
      (fun z f=>(Finset.mem_filter.mp f).2.1)
      (fun z f=>U z (Finset.mem_filter.mp f).1)
     exact wy.trans (by decide+kernel)
    rcases wx with ⟨_,_,_,_,_,_,_,wT,rr,g,lo,hi,gl,gu,wi⟩ | ⟨lo,hi⟩ | ⟨lo,hi,wi⟩
    ·exact wS wT rr g lo hi gl gu wi
    ·exact(uje.c1r.iVK wm wM lo hi
      d P Az (fun z f=>hP z (Finset.mem_filter.mp f).1)
      (fun z f=>B z (Finset.mem_filter.mp f).1)
      (fun z f i hi=>(y z (Finset.mem_filter.mp f).1 i).mp hi)
      (fun z f=>wb z (Finset.mem_filter.mp f).1)
      (fun z f=>(Finset.mem_filter.mp f).2.1)
      (fun z f=>U z (Finset.mem_filter.mp f).1)).trans (by decide+kernel)
    ·exact(uje.u4h wm wM (Az z0) lo hi wi
      d P Az (fun z f=>hP z (Finset.mem_filter.mp f).1)
      (fun z f=>B z (Finset.mem_filter.mp f).1)
      (fun z f i hi=>(y z (Finset.mem_filter.mp f).1 i).mp hi)
      (fun z f=>wb z (Finset.mem_filter.mp f).1)
      (fun z f=>(Finset.mem_filter.mp f).2.1)
      (fun z f=>U z (Finset.mem_filter.mp f).1)).trans (by decide+kernel)
  ·rw[Finset.not_nonempty_iff_eq_empty.mp wR,Finset.card_empty,Nat.cast_zero];positivity
 have w3:(S.card:ℚ)<=(d.card:ℚ)+(O.card:ℚ)+(Q.card:ℚ) +
   (M.card:ℚ)+(N.card:ℚ)+(wq.card:ℚ):=by exact_mod_cast ws
 have xc:(M.card:ℚ)<=195:=by exact_mod_cast (wj.trans o)
 have xd:(N.card:ℚ)<=195:=by exact_mod_cast (wk.trans o)
 have xe:(wq.card:ℚ)<=49*195:=by exact_mod_cast (wr.trans (Nat.mul_le_mul_left 49 o))
 dsimp only[bOr] at n;norm_num at n
 have wU:(d.card:ℚ)<=8999990000000000000:=by exact_mod_cast n
 linarith
lemma quadratic
  (d e:Idx->Fld)(F:ContactPoly (Polynomial Fld))
  (h:Irreducible F)(o:contactDeriv F=0)
  (g:F.natDegree=2)(k:F.coeff 1≠0)
  (b:wdeg wY F<=20692293)(a:wYZ 1 F<=195)
  (S:Finset Fld)(P:Fld->Polynomial Fld)(Az:Fld->Finset Idx)
  (m: ∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ufs d e (Az z))
  (f: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=d i+z*e i)
  (n: ∀ z∈S,evalContact (ubu F z) (P z)=0):
  S.card<=9000000000000000000:=by
 let W:=wdeg wY F
 obtain⟨c,eq,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=2) (by decide) F).mp
   ⟨o,g.le,le_rfl⟩
 have p:W<=20692293:=b
 have j:=k4g (D_ZF:=195) d e p le_rfl c (eq ▸ h) (eq ▸ o)
  (eq ▸ uzn.u7W h oQ) (eq ▸ g)
  (eq ▸ k) (by rw[<- eq]) (eq ▸ a) S P Az
  (fun z l=>(m z l).1) (eq ▸ n)
  (fun z l=>(m z l).2.1) f (fun z l=>(m z l).2.2)
 exact_mod_cast j
