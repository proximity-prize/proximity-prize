import ProximityPrize.SubmissionBinaryLower.GroupOfP64StripOrders41
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
set_option Elab.async false
set_option linter.all false
section UnitBinary6407Hybrid12
section
set_option maxHeartbeats 800000
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
private lemma a7 (u₀ u₁ : Idx->Fld) (q:ℕ) (hq:q=1\/q=2)
    (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
    (hP:∀ z∈S,(P z).natDegree<=wY)
    (a8:∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (a9:∀ z∈S,ufs u₀ u₁ (Az z))
    (L:Finset Idx) (size:L.card=wY+1) :
    (S.filter fun z => L ⊆ Az z).card<=1048576:=by
 classical
 let x:=BinaryIRSProfile.domain
 let p₀ :=Lagrange.interpolate L x u₀
 let p₁ :=Lagrange.interpolate L x u₁
 have inj:Set.InjOn x L:=x.injective.injOn
 have deg₀ : p₀.natDegree<=wY:=uzz.u4u
   (Lagrange.degree_interpolate_lt u₀ inj) size.le
 have deg₁ : p₁.natDegree<=wY:=uzz.u4u
   (Lagrange.degree_interpolate_lt u₁ inj) size.le
 have n₀ : ∀ i∈L,p₀.eval (x i)=u₀ i:=fun _ h => Lagrange.eval_interpolate_at_node _ inj h
 have n₁ : ∀ i∈L,p₁.eval (x i)=u₁ i:=fun _ h => Lagrange.eval_interpolate_at_node _ inj h
 let T:=S.filter fun z => L ⊆ Az z
 let extra (i:Idx):=T.filter fun z => i ∈ Az z/\ ¬(p₀.eval (x i)=u₀ i/\p₁.eval (x i)=u₁ i)
 have cover:T ⊆ (Finset.univ \ L).biUnion extra:=by
   intro z hz
   have hm:=(Finset.mem_filter.mp hz).1
   by_contra hn
   apply a9 z hm
   refine ⟨p₀,p₁,deg₀,deg₁,?_⟩
   intro i hi
   by_cases h:i∈L
   · exact ⟨n₀ i h,n₁ i h⟩
   by_contra fail
   exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,h⟩,
     Finset.mem_filter.mpr ⟨hz,hi,fail⟩⟩)
 have identify (z:Fld) (hz:z ∈ T):P z=p₀ + Polynomial.C (z^q)*p₁ :=by
   obtain ⟨mem,sub⟩:=Finset.mem_filter.mp hz
   apply sub_eq_zero.mp
   apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s:=L) (v:=x) inj
   · have h:=natDegree_sub_le_of_le (hP z mem)
       ((natDegree_add_le _ _).trans (max_le deg₀ ((natDegree_C_mul_le (z^q) p₁).trans deg₁)))
     exact lt_of_le_of_lt (degree_le_natDegree (p:=P z - (p₀+Polynomial.C (z^q)*p₁))) (by exact_mod_cast h.trans_lt (by omega:wY < L.card))
   intro i hi
   rw [eval_sub,eval_add,eval_mul,eval_C,n₀ i hi,n₁ i hi]
   exact sub_eq_zero.mpr ((a8 z mem i).mp (sub hi))
 have affine (i:Idx) (z:Fld) (hz:z∈extra i) :
     z^q*(p₁.eval (x i) - u₁ i)=u₀ i - p₀.eval (x i)/\p₁.eval (x i) - u₁ i ≠ 0:=by
   obtain ⟨ht,hi,bad⟩:=Finset.mem_filter.mp hz
   have e:=(a8 z (Finset.mem_filter.mp ht).1 i).mp hi
   change (P z).eval (x i)=_ at e
   rw [identify z ht,eval_add,eval_mul,eval_C] at e
   have eq:z^q*(p₁.eval (x i) - u₁ i)=u₀ i - p₀.eval (x i):=by
     linear_combination e
   refine ⟨eq,fun h => bad ⟨?_,sub_eq_zero.mp h⟩⟩
   rw [h,mul_zero] at eq
   exact (sub_eq_zero.mp eq.symm).symm
 have each (i:Idx):(extra i).card<=1:=by
   apply Finset.card_le_one.mpr
   intro z hz y hy
   have h:=affine i z hz
   have poweq:=mul_right_cancel₀ h.2 (h.1.trans (affine i y hy).1.symm)
   rcases hq with rfl|rfl
   · simpa using poweq
   exact frobenius_inj Fld 2 (by simpa [frobenius_def] using poweq)
 refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
   ((Finset.sum_le_sum (fun i _ => each i)).trans ?_))
 rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ _),
     Finset.card_univ,BinaryIRSProfile.card_index,size]
 decide
lemma zA4 {R:Tri} (ai:Irreducible R) (ao:1<=R.natDegree)
  (q₀ d:ℕ) (hq₀:q₀=1\/q₀=2) (aj:WtLE 0 q₀ 1 d R)
  (u₀ u₁:Idx->Fld) (Vs:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈Vs,(P z).natDegree<=wY)
  (a9: ∀ z∈Vs,triEval R z (P z)=0)
  (a8: ∀ z∈Vs,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (ap: ∀ z∈Vs,ufs u₀ u₁ (Az z))
  (hf:wY+1<=(urs.k3F R BinaryIRSProfile.domain (linePow u₀ u₁ q₀)).card):
  Vs.card<=N*d:=by
 classical
 have aw:yzd R 1<=d:=by
  unfold ucT.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have aq:R.coeff j≠0:=mem_support_iff.mp hj
  have hdegX:Polynomial.Bivariate.degreeX (R.coeff j)+q₀*j<=d:=by
   unfold Polynomial.Bivariate.degreeX
   obtain ⟨a₀,ha₀⟩:=Polynomial.support_nonempty.mpr aq
   have hqj:q₀*j<=d:=by
    have hl:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha₀)
    have hw:=aj a₀ j ((R.coeff j).coeff a₀).natDegree hl
    omega
   have hsup:(R.coeff j).support.sup (fun a=> ((R.coeff j).coeff a).natDegree)<=d-q₀*j:=by
    apply Finset.sup_le
    intro a ha
    have hl:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha)
    have hw:=aj a j ((R.coeff j).coeff a).natDegree hl
    omega
   omega
  rcases hq₀ with rfl|rfl<;>omega
 have hd:1<=d:=by
  have hh:=ucT.YZ.ukg R 1 R.natDegree (leadingCoeff_ne_zero.mpr ai.ne_zero)
  omega
 obtain ⟨Λs,hΛsub,hΛcard⟩:=Finset.exists_subset_card_eq hf
 have ab:Vs ⊆ Λs.biUnion (fun i=> Vs.filter fun z=> i ∉ Az z) ∪
   Vs.filter fun z=> Λs ⊆ Az z:=by
  intro z hz
  by_cases hsub:Λs ⊆ Az z
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hsub⟩)
  ·apply Finset.mem_union_left
   rw[Finset.not_subset] at hsub
   obtain ⟨i,hi,aA⟩:=hsub
   exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hz,aA⟩⟩
 have ak: ∀ i∈Λs,(Vs.filter fun z=> i ∉ Az z).card<=d:=by
  intro i hi
  have am:lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)=R.natDegree:=
   (Finset.mem_filter.mp (hΛsub hi)).2
  exact (kGw BinaryIRSProfile.domain (linePow u₀ u₁ q₀) ai ao i
   am Vs P Az a9 (fun z hz h=> (a8 z hz i).mpr (by rwa [udz] at h))).trans aw
 have al:=a7 u₀ u₁ q₀ hq₀ Vs P Az hP a8 ap Λs hΛcard
 calc
  Vs.card<=_:=Finset.card_le_card ab
  _<=(Λs.biUnion (fun i=> Vs.filter fun z=> i ∉ Az z)).card +
     (Vs.filter fun z=> Λs ⊆ Az z).card:=Finset.card_union_le _ _
  _<=(∑ i∈Λs,(Vs.filter fun z=> i ∉ Az z).card)+1048576:=
     Nat.add_le_add Finset.card_biUnion_le al
  _<=(∑ _i∈Λs,d)+1048576:=Nat.add_le_add_right (Finset.sum_le_sum ak) _
  _<=N*d:=by rw[Finset.sum_const,smul_eq_mul,hΛcard];unfold wY N;omega
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zzZ (h w S₁ S₂ Δ slack β₀ h_top P₀:ℤ)
  (hh:h_top<=h) (h_top_pos:1<=h_top) (hΔ:0<=Δ) (hβ0_nn:0<=β₀)
  (hS₁:h*(A-β₀)<=S₁)
  (hP₀:8*(wY:ℤ)*slack*h_top^2 +
   16*(wY:ℤ)*((A:ℤ)-wY+β₀)*h_top+((wY:ℤ)+2)^2<=
   64*(wY:ℤ)*P₀*h_top^2)
  (hcount:(4*w-((A:ℤ)+4*Δ+1))^2+((wY:ℤ)+2)*(4*w-((A:ℤ)+4*Δ+1))<=
   2*(wY:ℤ)*(8*S₂-2*S₁+slack*h^2)):
  2*h*w-h^2*(wY:ℤ)-S₂<=P₀*h^2+2*Δ*h:=by
 let D:ℤ:=(wY:ℤ)
 let C₀:ℤ:=(A:ℤ)+4*Δ+1
 have hsq:0<=(8*(w-h*D)-(2*C₀-D-2))^2:=sq_nonneg _
 have aC:4*((4*w-C₀)^2+(D+2)*(4*w-C₀)) =
   64*D*(2*h*w-h^2*D)+(8*(w-h*D)-(2*C₀-D-2))^2 -
    (D+2)^2-16*D*(2*C₀-D-2)*h:=by ring
 have hDpos:(0:ℤ)<D:=by dsimp[D,wY];norm_num
 have ak:64*D*(2*h*w-h^2*D-S₂)<=
   8*D*slack*h^2+16*D*((A:ℤ)-D+β₀+8*Δ)*h+(D+2)^2:=by
  have h4:4*((4*w-C₀)^2+(D+2)*(4*w-C₀))<=
    8*D*(8*S₂-2*S₁+slack*h^2):=by
   dsimp[D,C₀];linarith
  have ao:2*C₀-D-2=2*(A:ℤ)-D+8*Δ:=by dsimp[C₀];ring
  have hS1':16*D*(h*(A-β₀))<=16*D*S₁:=
   mul_le_mul_of_nonneg_left hS₁ (by positivity)
  nlinarith only[aC,hsq,h4,ao,hS1']
 have a8:0<h_top:=by omega
 have aj:0<h:=by omega
 have hscale1:h_top*h<=h^2:=by nlinarith
 have a9:h_top^2<=h^2:=by nlinarith
 have al:8*D*slack*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2<=
   64*D*P₀*h^2:=by
  have hmul:(8*D*slack*h_top^2+16*D*((A:ℤ)-D+β₀)*h_top+(D+2)^2)*h^2<=
    (64*D*P₀*h_top^2)*h^2:=
   mul_le_mul_of_nonneg_right hP₀ (sq_nonneg h)
  have am:0<=16*D*((A:ℤ)-D+β₀):=by
   have:(0:ℤ)<=(A:ℤ)-D:=by dsimp[D,A,wY];norm_num
   nlinarith
  have ab:(16*D*((A:ℤ)-D+β₀)*h)*h_top^2<=
    (16*D*((A:ℤ)-D+β₀)*h_top)*h^2:=by
   calc
    (16*D*((A:ℤ)-D+β₀)*h)*h_top^2
     = (16*D*((A:ℤ)-D+β₀))*(h_top*h)*h_top:=by ring
    _<=(16*D*((A:ℤ)-D+β₀))*(h_top*h)*h:=
      mul_le_mul_of_nonneg_left hh (mul_nonneg am (mul_nonneg a8.le aj.le))
    _=(16*D*((A:ℤ)-D+β₀)*h_top)*h^2:=by ring
  have ai:(D+2)^2*h_top^2<=(D+2)^2*h^2:=
   mul_le_mul_of_nonneg_left a9 (sq_nonneg _)
  have av:(8*D*slack*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2)*h_top^2<=
    (64*D*P₀*h^2)*h_top^2:=by nlinarith only[hmul,ab,ai]
  exact le_of_mul_le_mul_right av (pow_pos a8 2)
 have aw:64*D*(2*h*w-h^2*D-S₂)<=64*D*(P₀*h^2+2*Δ*h):=by
  nlinarith only[ak,al]
 exact le_of_mul_le_mul_left aw (by positivity)
lemma zA0 (h J c m q_aux slack:ℕ) (a9:0<q_aux)
  (ab:J*c<=q_aux*(slack*h^2))
  (a8:q_aux*m<=(q_aux+J)*c):m<=c+slack*h^2:=by
 by_contra hn
 have hm:c+slack*h^2+1<=m:=by omega
 have hm':=Nat.mul_le_mul_left q_aux hm
 nlinarith only[a8,ab,hm',a9]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zA1 (u₀ u₁:Idx->Fld) (q₀:ℕ) (hq₀:q₀=1\/q₀=2)
  {R:Tri} (ak:Irreducible R) (hpos:1<=R.natDegree)
  {Vs:Finset Fld} {P:Fld->Fld[X]} {Az:Fld->Finset Idx}
  (hP: ∀ z∈Vs,(P z).natDegree<=wY)
  (al: ∀ z∈Vs,triEval R z (P z)=0)
  (aq: ∀ z∈Vs,A<=(Az z).card)
  (am: ∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (Δ_max:ℕ)
  (aj: ∀ z∈Vs,
   ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    ((Az z).card-(A:ℤ))<=Δ_max)
  (q_aux:ℕ) (ab:1<=q_aux)
  (hC0:A+4*Δ_max+1<=4*wd R wY)
  (hφ: ∀ i,4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1<=
   q_aux+(4*wd R wY-(A+4*Δ_max+1))/wY)
  (hcrit:(q_aux+(4*wd R wY-(A+4*Δ_max+1))/wY) *
   (∑ i,(4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1) *
      (4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1+1)/2) <
   q_aux*unz.kDY (4*wd R wY-(A+4*Δ_max+1)))
  (hF:((4*wd R wY-(A+4*Δ_max+1))/wY+R.natDegree)*(4*wd R wY) <
   Fintype.card Fld):
  let J:=(4*wd R wY-(A+4*Δ_max+1))/wY
  Vs.card<=J*yzd R 1+R.natDegree*(q₀*(q_aux+J-1)):=by
 classical
 let w:=wd R wY
 let C₀:=A+4*Δ_max+1
 let W:=4*w-C₀
 let J:=W/wY
 let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
 have aA:R≠0:=ak.ne_zero
 let p:=uADS.K09 (fun i=> 4*μ i-1) W q_aux hφ ab
 have ai:Fintype.card (P64GS.kDX p)<Fintype.card (P64GS.kDW p):=by
  have h1:=uADS.K0b p
  have h2:q_aux*unz.kDY W<=Fintype.card (P64GS.kDW p):=
   uADS.K0c (fun i=> 4*μ i-1) W q_aux hφ ab
  change Fintype.card (P64GS.kDX p)<=(q_aux+J)*(∑ i,(4*μ i-1)*(4*μ i-1+1)/2) at h1
  dsimp only[J,W,C₀,w,μ] at h1 h2
  omega
 obtain ⟨Ψ₀,hΨ₀0,hvan₀,hcaps₀⟩:=P64GS.kDZ ai BinaryIRSProfile.domain u₀ u₁
 change ∀ j a,((Ψ₀.coeff j).coeff a)≠0 →
  j<J+1/\a+wY*j<W+1/\((Ψ₀.coeff j).coeff a).natDegree+j<q_aux+J at hcaps₀
 let Ψ:Tri:=if q₀=1 then Ψ₀ else paramSquare Ψ₀
 have a8:Function.Injective ((Polynomial.expand Fld 2).toRingHom:Fld[X]->Fld[X]):=
  Polynomial.expand_injective (by norm_num)
 have hΨ0:Ψ≠0:=by
  dsimp[Ψ];split_ifs
  ·exact hΨ₀0
  ·exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ a8)).mpr hΨ₀0
 have aD: ∀ i,YQB Ψ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) (4*μ i-1):=by
  intro i
  rcases hq₀ with rfl|rfl
  ·simp only[Ψ,↓reduceIte,ke0]
   exact fun a b hab=> hvan₀ i a b hab
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num,↓reduceIte]
   have h1:YQB Ψ₀ (BinaryIRSProfile.domain i) (u3e.kGj u₀ u₁ i) (4*μ i-1):=
    fun a b hab=> hvan₀ i a b hab
   have hΨ0':paramSquare Ψ₀≠0:=by simpa [Ψ] using hΨ0
   rw[YQC hΨ0']
   rw[YQC hΨ₀0] at h1
   have aJ:(YQz Ψ₀ (BinaryIRSProfile.domain i) (u3e.kGj u₀ u₁ i)).map
     (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom) =
     YQz (paramSquare Ψ₀) (BinaryIRSProfile.domain i) (linePow u₀ u₁ 2 i):=by
    change (Polynomial.Bivariate.shift Ψ₀ (Polynomial.C (BinaryIRSProfile.domain i))
     (u3e.kGj u₀ u₁ i)).map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)=_
    rw[shift_map]
    have hx:(Polynomial.expand Fld 2).toRingHom (Polynomial.C (BinaryIRSProfile.domain i)) =
      Polynomial.C (BinaryIRSProfile.domain i):=by simp
    have hy:(Polynomial.expand Fld 2).toRingHom (u3e.kGj u₀ u₁ i)=linePow u₀ u₁ 2 i:=by
     simpa [ke0] using kdT u₀ u₁ 1 i
    rw[hx,hy];rfl
   have ht:=tord_map (Polynomial.expand Fld 2).toRingHom a8
    (YQz Ψ₀ (BinaryIRSProfile.domain i) (u3e.kGj u₀ u₁ i))
    ((u4k _ _ _).not.mpr hΨ₀0)
   rw[aJ] at ht
   change 4*μ i-1<=lineOrd (paramSquare Ψ₀) _ _
   change lineOrd (paramSquare Ψ₀) _ _=lineOrd Ψ₀ _ _ at ht
   rw[ht];exact h1
 have hΨw:wd Ψ wY<=W:=by
  have h0:wd Ψ₀ wY<=W:=by
   have:=ucT.Weighted.YRa Ψ₀ wY (W+1) hΨ₀0
    (fun j a ha=> (hcaps₀ j a ha).2.1)
   omega
  dsimp[Ψ];split_ifs
  ·exact h0
  ·change wd (Ψ₀.map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)) wY<=W
   rwa [k3Y _ a8]
 have hΨdeg:Ψ.natDegree<=J:=by
  have h0:Ψ₀.natDegree<=J:=by
   rw[natDegree_le_iff_coeff_eq_zero]
   intro j hj;by_contra hne
   have ha:=(hcaps₀ j (Ψ₀.coeff j).natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hne)).1
   omega
  dsimp[Ψ];split_ifs
  ·exact h0
  ·exact natDegree_map_le.trans h0
 have hΨz: ∀ j a,((Ψ.coeff j).coeff a).natDegree<=q₀*(q_aux+J-1):=by
  intro j a
  rcases hq₀ with rfl|rfl
  ·simp only[Ψ,↓reduceIte,one_mul]
   by_cases h0:(Ψ₀.coeff j).coeff a=0
   ·simp[h0]
   ·have:=(hcaps₀ j a h0).2.2;omega
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num,↓reduceIte]
   have ao:((paramSquare Ψ₀).coeff j).coeff a=Polynomial.expand Fld 2 ((Ψ₀.coeff j).coeff a):=by
    simp[paramSquare,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
   rw[ao]
   by_cases h0:(Ψ₀.coeff j).coeff a=0
   ·simp[h0]
   ·rw[Polynomial.natDegree_expand]
    have:=(hcaps₀ j a h0).2.2
    omega
 obtain ⟨a,Ψ',aw,hΨeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) hΨ0 ak
 have ap:R^a≠0:=pow_ne_zero a aA
 have hΨ'0:Ψ'≠0:=by rintro rfl;exact hΨ0 (by rw[hΨeq,mul_zero])
 have hwmul:wd Ψ wY=a*w+wd Ψ' wY:=by
  rw[hΨeq,ucT.Weighted.uwM _ _ _ ap hΨ'0,
   YQZ R aA]
 have aQ:a<4:=by
  have h4w:0<4*w:=by omega
  have:a*w<4*w:=by omega
  exact Nat.lt_of_mul_lt_mul_right this
 have hw'le:wd Ψ' wY+a*w+C₀<=4*w:=by omega
 have hdeg':Ψ'.natDegree<=J:=by
  have:Ψ.natDegree=(R^a).natDegree+Ψ'.natDegree:=by rw[hΨeq,natDegree_mul ap hΨ'0]
  omega
 have hyz': ∀ j a_idx,((Ψ'.coeff j).coeff a_idx).natDegree<=q₀*(q_aux+J-1):=by
  have hΨ0cap:yzd Ψ 0<=q₀*(q_aux+J-1):=by
   unfold ucT.YZ.uiM
   apply Finset.sup_le
   intro j _
   simp only[Nat.zero_mul,add_zero]
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le
   intro a_idx _
   exact hΨz j a_idx
  have hyz_mul:yzd Ψ 0=yzd (R^a) 0+yzd Ψ' 0:=by
   rw[hΨeq,ucT.YZ.YR3 _ _ 0 ap hΨ'0]
  intro j a_idx
  by_cases hj:Ψ'.coeff j=0
  ·simp[hj]
  ·have h1:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (Ψ'.coeff j) a_idx
   have h2:=ucT.YZ.ukg Ψ' 0 j hj
   omega
 have aB: ∀ z∈Vs,triEval Ψ' z (P z)=0:=by
  intro z hz
  by_contra hne
  have av: ∀ i∈Az z,4*μ i-1-a*μ i<=
    (triEval Ψ' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro i hi
   have h1:=YR8 ap hΨ'0 (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) _
    (hΨeq ▸ aD i)
   rw[YQK aA] at h1
   exact YQL Ψ' (BinaryIRSProfile.domain i) z (linePow u₀ u₁ q₀ i) (P z) _
    h1 (by rw[udz];exact am z hz i hi) hne
  have aF: ∑ i∈Az z,(4*μ i-1-a*μ i)<=wd Ψ' wY:=
   (Finset.sum_le_sum av).trans ((uzU _ _ (Az z)).trans
    (YR6 Ψ' z (P z) wY (hP z hz)))
  have a9: ∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i)<=wd Ψ' wY:=by
   have h1: ∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i)<=
     ∑ i∈Az z,((4*μ i-1-a*μ i:ℕ):ℤ):=
    Finset.sum_le_sum fun i _=> by
     have:=uADS.K0d (4*μ i) (a*μ i);push_cast at this;exact this
   exact h1.trans (by exact_mod_cast aF)
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib] at a9
  simp only[Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at a9
  have hAz:(A:ℤ)<=(Az z).card:=by exact_mod_cast aq z hz
  have hw'Z:((wd Ψ' wY:ℕ):ℤ)+a*w+(A+4*Δ_max+1)<=4*w:=by
   exact_mod_cast hw'le
  have hatZ:(a:ℤ)+1<=4:=by exact_mod_cast aQ
  have hdefZ:=aj z hz
  have aK:0<=(3-(a:ℤ))*((Az z).card-(A:ℤ)):=
   mul_nonneg (by omega) (by linarith)
  have aN:0<=(4-(a:ℤ))*((Δ_max:ℤ)-((w:ℤ) - ∑ i∈Az z,(μ i:ℤ)+((Az z).card-(A:ℤ)))):=
   mul_nonneg (by omega) (by linarith)
  have aM:0<=(a:ℤ)*(Δ_max:ℤ):=by positivity
  linarith only[a9,hw'Z,aK,aN,aM]
 have aH: ∀ j,(R.coeff j).natDegree<=4*w:=fun j=>
  (uoN.u32 R wY j).trans (by dsimp only[w];omega)
 have aL: ∀ j,(Ψ'.coeff j).natDegree<=4*w:=fun j=>
  (uoN.u32 Ψ' wY j).trans (by omega)
 have hF':(Ψ'.natDegree+R.natDegree)*(4*w)<Fintype.card Fld:=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by dsimp only[J,W,C₀,w] at hdeg';omega)) hF
 have aG:=uoN.kGn R Ψ' ak (by omega) aw
  (yzd R 1) (q₀*(q_aux+J-1)) (4*w)
  (fun j a_idx=> uoN.kGo R j a_idx) hyz' aH aL hF' Vs P
  (fun z hz=> ⟨al z hz,aB z hz⟩)
 calc
  Vs.card<=Ψ'.natDegree*yzd R 1+R.natDegree*(q₀*(q_aux+J-1)):=aG
  _<=J*yzd R 1+R.natDegree*(q₀*(q_aux+J-1)):=by gcongr
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zA5 (R:Tri) (a8:Irreducible R) (hh:1<=R.natDegree)
  (w q d C:ℕ) (am:q*R.natDegree<=d) (hC:0<C)
  (ap:wd R wY<=w) (ak:WtLE 0 q 1 d R)
  (y:Idx->Fld[X]) (i:Idx) (hy:(y i).natDegree<=q)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx) (τ:Fld->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (a9: ∀ z∈S,triEval R z (P z)=0)
  (ai: ∀ z∈S,YN8 R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈Aset z,1<=lineOrd R (BinaryIRSProfile.domain j) (y j))
  (ab: ∀ z∈S,∀ j∈Aset z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (aj: ∀ z∈S,(P z).eval (BinaryIRSProfile.domain i)≠(y i).eval z)
  (hτ: ∀ z∈S,2*(τ z:ℤ)*k3C R BinaryIRSProfile.domain y (Aset z) w wY<=C):
  ∑ z∈S,τ z*lineOrd R (BinaryIRSProfile.domain i) (y i)^2<=
   C*R.natDegree^2*(2*d+1):=by
 classical
 let h:=R.natDegree
 let μ:=lineOrd R (BinaryIRSProfile.domain i) (y i)
 change ∑ z∈S,τ z*μ^2<=C*h^2*(2*d+1)
 by_cases hμ0:μ=0
 ·simp[hμ0]
 have hμpos:0<μ:=Nat.pos_of_ne_zero hμ0
 have hμh:μ<=h:=uy0 a8 hh (BinaryIRSProfile.domain i) (y i)
 have al:q*μ<=d:=(Nat.mul_le_mul_left q hμh).trans am
 obtain ⟨ν,R'',_,ao,hu⟩:=uAoQ.k40 R a8 hh (BinaryIRSProfile.domain i) (y i)
 let E:=u9o.kZg h d μ
 have hc:=u9o.uAQD R a8 wY w q d (2*h-μ) E (2*h) (C*μ) ν
  ap ak BinaryIRSProfile.domain y i hy R'' ao hu hμh al (by omega) (Nat.succ_pos _)
  (Nat.mul_pos hC hμpos) (by omega) (u9o.leading h d μ (by omega) hμpos hμh)
  S P Aset (fun z=> τ z*μ^2) hP a9 ai hμ ab aj (fun z hz=> ?_)
 ·have hμE:μ*E<=2*h*d+h:=by
   have he:=Nat.mul_div_le (2*h*d) μ
   unfold E u9o.kZg
   rw[Nat.mul_add,Nat.mul_one]
   omega
  calc
   ∑ z∈S,τ z*μ^2<=h*(C*μ)*E:=hc
   _=C*h*(μ*E):=by ring
   _<=C*h*(2*h*d+h):=Nat.mul_le_mul_left _ hμE
   _=C*h^2*(2*d+1):=by ring
 ·have he:((2*h:ℕ):ℤ)-(2*h-μ:ℕ)=μ:=by
   rw[Nat.cast_sub (by omega:μ<=2*h)];omega
  rw[he]
  have ht:=mul_le_mul_of_nonneg_right (hτ z hz) (show 0<=(μ:ℤ)^2 by positivity)
  push_cast;nlinarith only[ht]
theorem zA6 (R:Tri) (ai:Irreducible R) (hh:1<=R.natDegree)
  (w q d C:ℕ) (hC:0<C)
  (al:wd R wY<=w) (ak:WtLE 0 q 1 d R)
  (y:Idx->Fld[X]) (hy: ∀ j,(y j).natDegree<=q) (i:Idx)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx) (τ:Fld->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (a8: ∀ z∈S,triEval R z (P z)=0)
  (ab: ∀ z∈S,YN8 R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈Aset z,1<=lineOrd R (BinaryIRSProfile.domain j) (y j))
  (a9: ∀ z∈S,∀ j∈Aset z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (hi: ∀ z∈S,i∈Aset z)
  (hτ: ∀ z∈S,2*(τ z:ℤ)*k3C R BinaryIRSProfile.domain y (Aset z) w wY<=C):
  ∑ z∈S,τ z*(R.natDegree-lineOrd R (BinaryIRSProfile.domain i) (y i))^2<=
   C*R.natDegree^2*(2*d+2*q*R.natDegree+1):=by
 classical
 let h:=R.natDegree
 let μ:=lineOrd R (BinaryIRSProfile.domain i) (y i)
 change ∑ z∈S,τ z*(h-μ)^2<=C*h^2*(2*d+2*q*h+1)
 have hμh:μ<=h:=uy0 ai hh (BinaryIRSProfile.domain i) (y i)
 by_cases hfull:μ=h
 ·simp[hfull]
 have hμlt:μ<h:=by omega
 let σ:Idx->ℕ:=fun j=> if j=i then 2*h else 0
 let U:=h+μ
 let E:=u9m.k3E h q d μ
 have hσ: ∀ j,q*σ j<E:=by
  intro j;by_cases hj:j=i
  ·simpa [σ,hj] using u9m.k3T h q d μ
  ·simp only[σ,if_neg hj,Nat.mul_zero];exact Nat.succ_pos _
 have aj:(∑ j,urO.k3D q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have he:(∑ j,urO.k3D q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j))) =
    urO.k3D q d E (2*h) μ:=by
   have ht: ∀ j,urO.k3D q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j)) =
     if j=i then urO.k3D q d E (2*h) μ else 0:=by
    intro j;by_cases hj:j=i<;>simp[σ,hj,μ,urO.k3D]
   simp_rw[ht];simp
  rw[he]
  exact u9m.k3V h q d μ (by omega) hμlt
 have hb: ∀ z∈S,umQ.bias σ (Aset z) U=(h-μ:ℕ):=by
  intro z hz
  have hs: ∑ j∈Aset z,σ j=2*h:=by simp[σ,hi z hz]
  have hs': ∑ j∈Aset z,(σ j:ℤ)=2*h:=by exact_mod_cast hs
  unfold umQ.bias
  rw[hs',Nat.cast_sub hμh];dsimp[U];push_cast;ring
 have hc:=umQ.uAQD R ai wY w q d U E (C*(h-μ)) al ak
  BinaryIRSProfile.domain y hy σ (by dsimp[U,h];omega) (Nat.succ_pos _)
  (Nat.mul_pos hC (Nat.sub_pos_of_lt hμlt)) hσ aj S P Aset
  (fun z=> τ z*(h-μ)^2) hP a8 ab hμ a9 (fun z hz=> ?_) (fun z hz=> ?_)
 ·have hE:(h-μ)*E<=2*h*d+2*q*h^2+h:=by
   have he:=Nat.mul_div_le (2*h*d) (h-μ)
   have ht:h-μ<=h:=Nat.sub_le _ _
   have hm:=Nat.mul_le_mul_right (2*q*h) ht
   unfold E u9m.k3E
   nlinarith
  calc
   ∑ z∈S,τ z*(h-μ)^2<=h*(C*(h-μ))*E:=hc
   _=C*h*((h-μ)*E):=by ring
   _<=C*h*(2*h*d+2*q*h^2+h):=Nat.mul_le_mul_left _ hE
   _=C*h^2*(2*d+2*q*h+1):=by ring
 ·rw[hb z hz];exact_mod_cast Nat.sub_pos_of_lt hμlt
 ·rw[hb z hz]
  have ht:=mul_le_mul_of_nonneg_right (hτ z hz)
   (show 0<=((h-μ:ℕ):ℤ)^2 by positivity)
  push_cast;nlinarith only[ht]
theorem zA2 (R:Tri) (ai:Irreducible R) (hh:1<=R.natDegree)
  (w q d C:ℕ) (am:q*R.natDegree<=d) (hC:0<C)
  (al:wd R wY<=w) (aj:WtLE 0 q 1 d R)
  (y:Idx->Fld[X]) (hy: ∀ j,(y j).natDegree<=q)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx) (τ:Fld->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (a9: ∀ z∈S,triEval R z (P z)=0)
  (ab: ∀ z∈S,YN8 R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈Aset z,1<=lineOrd R (BinaryIRSProfile.domain j) (y j))
  (a8: ∀ z∈S,∀ j,j∈Aset z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (hτ: ∀ z∈S,2*(τ z:ℤ)*k3C R BinaryIRSProfile.domain y (Aset z) w wY<=C):
  ∑ z∈S,τ z*uoM.mass R.natDegree
    (fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)) (Aset z)<=
   C*R.natDegree^2*N*(4*d+2*q*R.natDegree+2):=by
 classical
 let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
 have ak: ∀ i,(∑ z∈S,τ z*(if i∈Aset z then (R.natDegree-μ i)^2 else μ i^2))<=
   C*R.natDegree^2*(4*d+2*q*R.natDegree+2):=by
  intro i
  let Sm:=S.filter fun z=> i∈Aset z
  let Su:=S.filter fun z=> i ∉ Aset z
  have hm:=zA6 R ai hh w q d C hC al aj y hy i Sm P Aset τ
   (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=> a9 z (Finset.mem_filter.mp hz).1)
   (fun z hz=> ab z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hμ z (Finset.mem_filter.mp hz).1)
   (fun z hz j hj=> (a8 z (Finset.mem_filter.mp hz).1 j).mp hj)
   (fun _ hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> hτ z (Finset.mem_filter.mp hz).1)
  have hu:=zA5 R ai hh w q d C am hC al aj y i (hy i) Su P Aset τ
   (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=> a9 z (Finset.mem_filter.mp hz).1)
   (fun z hz=> ab z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hμ z (Finset.mem_filter.mp hz).1)
   (fun z hz j hj=> (a8 z (Finset.mem_filter.mp hz).1 j).mp hj)
   (fun z hz he=> (Finset.mem_filter.mp hz).2 ((a8 z (Finset.mem_filter.mp hz).1 i).mpr he))
   (fun z hz=> hτ z (Finset.mem_filter.mp hz).1)
  have he:(∑ z∈S,τ z*(if i∈Aset z then (R.natDegree-μ i)^2 else μ i^2)) =
    (∑ z∈Sm,τ z*(R.natDegree-μ i)^2)+(∑ z∈Su,τ z*μ i^2):=by
   simp only[Sm,Su,Finset.sum_filter,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro z _;split_ifs<;>simp_all
  rw[he];dsimp only[μ];nlinarith only[hm,hu]
 simp only[uoM.mass,Finset.mul_sum]
 rw[Finset.sum_comm]
 calc
  _<= ∑ _:Idx,C*R.natDegree^2*(4*d+2*q*R.natDegree+2):=
    Finset.sum_le_sum (fun i _=> ak i)
  _=C*R.natDegree^2*N*(4*d+2*q*R.natDegree+2):=by
    rw[Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul]
    change 2097152*_=_;dsimp only[N];ring
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zA7 (h w Nz Δ P₀ M₀ N_eff:ℕ) (μ:Idx->ℕ) (Aset:Finset Idx)
  (hμh: ∀ i,μ i<=h) (hμ: ∀ i∈Aset,1<=μ i)
  (am:A<=Aset.card)
  (hN:(Nz:ℤ)=(w:ℤ)-wY - ∑ i∈Aset,((μ i-1:ℕ):ℤ))
  (hM0:(M₀:ℤ)+P₀=(A:ℤ)-wY)
  (ak:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (aA:2*N_eff<=M₀*h)
  (aj:(Nz:ℤ)<=(Aset.card:ℤ)-wY\/(Nz:ℤ)<=N_eff)
  (hprofile:2*(h:ℤ)*w-h^2*wY-(∑ i,(μ i:ℤ)^2)<=P₀*h^2+2*Δ*h):
  M₀*h^2*Nz<=N_eff*uoM.mass h μ Aset:=by
 have hm:=u6A.k3X h μ Aset hμh
 have hN':(Nz:ℤ)=(w:ℤ)-wY-(∑ i∈Aset,(μ i:ℤ))+Aset.card:=
  hN.trans (u6A.k3G μ Aset w wY hμ)
 have he:(uoM.mass h μ Aset:ℤ) =
   ((h:ℤ)^2-2*h)*((Aset.card:ℤ)-wY)+2*h*Nz -
    (2*h*w-h^2*wY-(∑ i,(μ i:ℤ)^2)):=by
  nlinarith only[hm,congrArg (fun t:ℤ=> 2*h*t) hN']
 have a9:(uoM.mass h μ Aset:ℤ)>=
   ((h:ℤ)^2-2*h)*((Aset.card:ℤ)-wY)+2*h*Nz-P₀*h^2-2*Δ*h:=by
  linarith
 have av:2*(N_eff:ℤ)<=(M₀:ℤ)*h:=by exact_mod_cast aA
 have hcardZ:(A:ℤ)<=Aset.card:=by exact_mod_cast am
 have al:(0:ℤ)<=(Aset.card:ℤ)-A:=by linarith
 have ai:(0:ℤ)<=h:=Nat.cast_nonneg h
 have hPΔ_nn:(0:ℤ)<=(P₀:ℤ)+Δ:=by positivity
 have ap:(M₀:ℤ)*h^2*Nz<=N_eff*uoM.mass h μ Aset:=by
  rcases aj with hbr1|hbr2
  ·set δ:ℤ:=((Aset.card:ℤ)-wY)-Nz
   set E:ℤ:=(Aset.card:ℤ)-A
   have hδ_nn:0<=δ:=by dsimp[δ];linarith
   have h1:0<=(h:ℤ)*((Δ:ℤ)+δ)*((M₀:ℤ)*h-2*N_eff):=
    mul_nonneg (mul_nonneg ai (by linarith)) (by linarith)
   have h2:0<=(h:ℤ)^2*E*((P₀:ℤ)+Δ):=
    mul_nonneg (mul_nonneg (sq_nonneg _) al) hPΔ_nn
   have ab:(0:ℤ)<=N_eff:=Nat.cast_nonneg N_eff
   have aB:=mul_le_mul_of_nonneg_left a9 ab
   have hid:(N_eff:ℤ)*(((h:ℤ)^2-2*h)*((Aset.card:ℤ)-wY)+2*h*Nz-P₀*h^2-2*Δ*h) -
     (M₀:ℤ)*h^2*Nz =
     (h:ℤ)*((Δ:ℤ)+δ)*((M₀:ℤ)*h-2*N_eff)+(h:ℤ)^2*E*((P₀:ℤ)+Δ):=by
    have ao:(P₀:ℤ)=(A:ℤ)-wY-M₀:=by linarith
    rw[ao,ak];dsimp[δ,E];ring
   linarith
  ·have h1:0<=(h:ℤ)*((N_eff:ℤ)-Nz)*((M₀:ℤ)*h-2*N_eff):=
    mul_nonneg (mul_nonneg ai (by linarith)) (by linarith)
   have a8:(0:ℤ)<N_eff:=by
    have:(0:ℤ)<(A:ℤ)-wY:=by dsimp[A,wY];norm_num
    linarith
   have h2:0<=(N_eff:ℤ)*(((h:ℤ)^2-2*h)*((Aset.card:ℤ)-A)):=by
    have aq:(M₀:ℤ)<=N_eff:=by linarith
    have aC:(2:ℤ)<=h:=by nlinarith only[av,aq,a8]
    exact mul_nonneg a8.le (mul_nonneg (by nlinarith only[aC]) al)
   have aB:=mul_le_mul_of_nonneg_left a9 a8.le
   have hid2:(N_eff:ℤ)*(((h:ℤ)^2-2*h)*((Aset.card:ℤ)-wY)+2*h*Nz-P₀*h^2-2*Δ*h) -
     (M₀:ℤ)*h^2*Nz =
     (h:ℤ)*((N_eff:ℤ)-Nz)*((M₀:ℤ)*h-2*N_eff) +
      (N_eff:ℤ)*(((h:ℤ)^2-2*h)*((Aset.card:ℤ)-A)):=by
    have ao:(P₀:ℤ)=(A:ℤ)-wY-M₀:=by linarith
    rw[ao,ak];ring
   linarith
 exact_mod_cast ap
theorem zA8 (h w Nz Δ Δ_prof a8 P₀ M₀ N_eff:ℕ) (μ : Idx-> ℕ) (Aset:Finset Idx)
  (aY:2<=h) (aN:1<=a8) (hΔ_le : Δ_prof<= Δ)
  (hμh:∀ i,μ i<=h) (hμ : ∀ i ∈ Aset,1<= μ i)
  (aK:A<=Aset.card)
  (hN:(Nz:ℤ)=(w:ℤ) - wY - ∑ i ∈ Aset,((μ i - 1:ℕ):ℤ))
  (hM0:(M₀ : ℤ)+P₀ = (A:ℤ) - wY)
  (aF:(N_eff:ℤ)=(A:ℤ) - wY + Δ)
  (aS:2*(A - wY)<=M₀ * h)
  (aD:(Nz:ℤ)<=(Aset.card:ℤ) - wY\/(Nz:ℤ)<=N_eff)
  (aO : Δ_prof=0\/(Δ_prof:ℤ)<=(a8:ℤ)*((Nz:ℤ) - ((A:ℤ) - wY)))
  (hprofile:(a8:ℤ)*(2*(h:ℤ)*w - h ^ 2*wY - (∑ i,(μ i:ℤ) ^ 2))<=
    (a8:ℤ)*P₀ * h ^ 2+2*(Δ_prof:ℤ)*h) :
  M₀ * h ^ 2*Nz<=N_eff*uoM.mass h μ Aset:=by
 have hm:=u6A.k3X h μ Aset hμh
 have hN' : (Nz:ℤ)=(w:ℤ) - wY - (∑ i ∈ Aset,(μ i:ℤ))+Aset.card:=
  hN.trans (u6A.k3G μ Aset w wY hμ)
 have he:(uoM.mass h μ Aset:ℤ) =
   ((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - wY)+2*h * Nz -
    (2*h * w - h ^ 2*wY - (∑ i,(μ i:ℤ) ^ 2)):=by
  nlinarith only [hm,congrArg (fun t:ℤ => 2*h * t) hN']
 have aJ:(1:ℤ)<=a8:=by exact_mod_cast aN
 have a9:(0:ℤ) < a8:=by omega
 have ak:(2:ℤ)<=h:=by exact_mod_cast aY
 have aj:(0:ℤ)<=(h:ℤ) ^ 2 - 2*h:=by nlinarith only [ak]
 have hcardZ:(A:ℤ)<=Aset.card:=by exact_mod_cast aK
 have ap:(0:ℤ)<=(Aset.card:ℤ) - A:=by linarith
 have ab:(0:ℤ)<=N_eff:=Nat.cast_nonneg N_eff
 have ai:(a8:ℤ)*(uoM.mass h μ Aset:ℤ)>=
   (a8:ℤ)*(((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - wY)+2*h * Nz - P₀ * h ^ 2) -
    2*(Δ_prof:ℤ)*h:=by
  nlinarith only [he,hprofile,a9]
 have am:(a8:ℤ)*((M₀ : ℤ)*h ^ 2*Nz)<=
   (a8:ℤ)*((N_eff:ℤ)*uoM.mass h μ Aset):=by
  by_cases hNz_le:(Nz:ℤ)<=N_eff
  · rcases aO with hΔ0|hlow
    · subst hΔ0
      simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero] at ai
      have av:((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - wY)+2*h * Nz - P₀ * h ^ 2<=
        (uoM.mass h μ Aset:ℤ):=le_of_mul_le_mul_left ai a9
      have hsub:((A - wY:ℕ):ℤ)=(A:ℤ) - wY:=Nat.cast_sub (by decide:wY<=A)
      have aI:2*((A:ℤ) - wY)<=(M₀ : ℤ)*h:=by
       have h1:((2*(A - wY):ℕ):ℤ)<=((M₀ * h:ℕ):ℤ):=by exact_mod_cast aS
       push_cast [hsub] at h1;exact h1
      by_cases hNzA:(A:ℤ) - wY<=Nz
      · have h1:(M₀ : ℤ)*h ^ 2<=(uoM.mass h μ Aset:ℤ):=by
         have aG:0<=((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - A):=mul_nonneg aj ap
         have aP:0<=2*(h:ℤ)*((Nz:ℤ) - ((A:ℤ) - wY)):=by nlinarith only [ak,hNzA]
         have aq:((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - wY)+2*h * Nz - P₀ * h ^ 2 =
           (M₀ : ℤ)*h ^ 2+((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - A) +
            2*(h:ℤ)*((Nz:ℤ) - ((A:ℤ) - wY)):=by
          have aH:(P₀ : ℤ)=(A:ℤ) - wY - M₀ :=by linarith
          rw [aH];ring
         linarith only [av,aq,aG,aP]
        have al:(0:ℤ)<=(M₀ : ℤ)*h ^ 2:=by positivity
        have h2:(M₀ : ℤ)*h ^ 2*Nz<=(N_eff:ℤ)*uoM.mass h μ Aset:=by
         nlinarith only [h1,hNz_le,al,ab]
        exact mul_le_mul_of_nonneg_left h2 a9.le
      · set u:ℤ :=((A:ℤ) - wY) - Nz
        have aR:0<=u:=by dsimp [u];linarith
        have aM:u<=(A:ℤ) - wY:=by dsimp [u];linarith [Nat.cast_nonneg (α := ℤ) Nz]
        have aX:0<=(Δ : ℤ)*((M₀ : ℤ)*h - 2*u):=
         mul_nonneg (Nat.cast_nonneg Δ) (by linarith only [aI,aM])
        have aV:0<=u*((M₀ : ℤ)*h - 2*((A:ℤ) - wY)):=
         mul_nonneg aR (by linarith only [aI])
        have aG:0<=(N_eff:ℤ)*(((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - A)):=
         mul_nonneg ab (mul_nonneg aj ap)
        have aq:(N_eff:ℤ)*(((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - wY)+2*h * Nz - P₀ * h ^ 2) -
          (M₀ : ℤ)*h ^ 2*Nz =
          (N_eff:ℤ)*(((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - A)) +
           (h:ℤ)*((Δ : ℤ)*((M₀ : ℤ)*h - 2*u)+u*((M₀ : ℤ)*h - 2*((A:ℤ) - wY))):=by
         have aH:(P₀ : ℤ)=(A:ℤ) - wY - M₀ :=by linarith
         rw [aH,aF];dsimp [u];ring
        have aW:=mul_le_mul_of_nonneg_left av ab
        have h2:(M₀ : ℤ)*h ^ 2*Nz<=(N_eff:ℤ)*uoM.mass h μ Aset:=by
         nlinarith only [aW,aq,aG,aX,aV,ak]
        exact mul_le_mul_of_nonneg_left h2 a9.le
    · have aG:0<=(a8:ℤ)*(((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - A)):=
       mul_nonneg a9.le (mul_nonneg aj ap)
      have aP:0<=2*(h:ℤ)*((a8:ℤ)*((Nz:ℤ) - ((A:ℤ) - wY)) - (Δ_prof:ℤ)):=
       mul_nonneg (by linarith only [ak]) (by linarith only [hlow])
      have aq:(a8:ℤ)*(((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - wY)+2*h * Nz - P₀ * h ^ 2) -
        2*(Δ_prof:ℤ)*h =
        (a8:ℤ)*((M₀ : ℤ)*h ^ 2) +
         (a8:ℤ)*(((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - A)) +
         2*(h:ℤ)*((a8:ℤ)*((Nz:ℤ) - ((A:ℤ) - wY)) - (Δ_prof:ℤ)):=by
       have aH:(P₀ : ℤ)=(A:ℤ) - wY - M₀ :=by linarith
       rw [aH];ring
      have aA:(a8:ℤ)*((M₀ : ℤ)*h ^ 2)<=(a8:ℤ)*(uoM.mass h μ Aset:ℤ):=by
       linarith only [ai,aq,aG,aP]
      have al:(0:ℤ)<=(a8:ℤ)*((M₀ : ℤ)*h ^ 2):=by positivity
      have hmul:=mul_le_mul_of_nonneg_left aA ab
      nlinarith only [hmul,hNz_le,al]
  · have aw:(N_eff:ℤ) < Nz:=lt_of_not_ge hNz_le
    have aL:(Nz:ℤ)<=(Aset.card:ℤ) - wY:=by
     rcases aD with h1|h2
     · exact h1
     · linarith
    have aB:((h:ℤ) ^ 2 - 2*h)*Nz<=((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - wY):=
     mul_le_mul_of_nonneg_left aL aj
    have ao:(a8:ℤ)*((h:ℤ) ^ 2*Nz - P₀ * h ^ 2) - 2*(Δ_prof:ℤ)*h<=
      (a8:ℤ)*(uoM.mass h μ Aset:ℤ):=by
     have h1:(a8:ℤ)*(((h:ℤ) ^ 2 - 2*h)*Nz+2*h * Nz - P₀ * h ^ 2)<=
       (a8:ℤ)*(((h:ℤ) ^ 2 - 2*h)*((Aset.card:ℤ) - wY)+2*h * Nz - P₀ * h ^ 2):=
      mul_le_mul_of_nonneg_left (by linarith only [aB]) a9.le
     have h2:((h:ℤ) ^ 2 - 2*h)*Nz+2*h * Nz - P₀ * h ^ 2=(h:ℤ) ^ 2*Nz - P₀ * h ^ 2:=by ring
     linarith only [ai,h1,h2]
    have hmul:=mul_le_mul_of_nonneg_left ao ab
    have hΔ_leZ:(Δ_prof:ℤ)<= Δ :=by exact_mod_cast hΔ_le
    have aC:0<=(a8:ℤ)*P₀ * h ^ 2*((Nz:ℤ) - N_eff):=by
     have:(0:ℤ)<=(a8:ℤ)*P₀ * h ^ 2:=by positivity
     exact mul_nonneg this (by linarith only [aw])
    have hΔ_term:2*(Δ_prof:ℤ)*N_eff<=(a8:ℤ) * Δ * h*Nz:=by
     have h1:(Δ_prof:ℤ)*(2*N_eff)<=(Δ : ℤ)*(2*N_eff):=
      mul_le_mul_of_nonneg_right hΔ_leZ (by linarith only [ab])
     have h2:2*(N_eff:ℤ)<=(a8:ℤ)*h * Nz:=by
      have aU:(2:ℤ)<=(a8:ℤ)*h:=by nlinarith only [aJ,ak]
      nlinarith only [aU,aw,ab]
     have h3:(Δ : ℤ)*(2*N_eff)<=(Δ : ℤ)*((a8:ℤ)*h * Nz):=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Δ)
     linarith only [h1,h3]
    have aq:(N_eff:ℤ)*((a8:ℤ)*((h:ℤ) ^ 2*Nz - P₀ * h ^ 2) - 2*(Δ_prof:ℤ)*h) -
      (a8:ℤ)*((M₀ : ℤ)*h ^ 2*Nz) =
      (a8:ℤ)*P₀ * h ^ 2*((Nz:ℤ) - N_eff) +
       (h:ℤ)*((a8:ℤ) * Δ * h*Nz - 2*(Δ_prof:ℤ)*N_eff):=by
     have hM_eq:(M₀ : ℤ)=(A:ℤ) - wY - P₀ :=by linarith
     rw [hM_eq,aF];ring
    nlinarith only [hmul,aq,aC,hΔ_term,ak]
 have aQ:(M₀ : ℤ)*h ^ 2*Nz<=(N_eff:ℤ)*uoM.mass h μ Aset:=
  le_of_mul_le_mul_left am a9
 exact_mod_cast aQ
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zA9 (R:Tri) (a9:Irreducible R) (hh:1<=R.natDegree)
  (aI:Polynomial.derivative R≠0) (w q d Δ P₀ M₀ N_eff:ℕ) (hq:0<q)
  (aF:wd R wY<=w) (ai:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*w<Fintype.card Fld)
  (y:Idx->Fld[X]) (hy: ∀ i,(y i).natDegree<=q)
  (aP:(M₀:ℤ)+P₀=(A:ℤ)-wY) (hM0pos:0<M₀)
  (aA:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (aM:2*N_eff<=M₀*R.natDegree)
  (hprofile:2*(R.natDegree:ℤ)*w-R.natDegree^2*wY -
   (∑ i,(lineOrd R (BinaryIRSProfile.domain i) (y i):ℤ)^2)<=
   P₀*R.natDegree^2+2*Δ*R.natDegree)
  (aB:(urs.k3F R BinaryIRSProfile.domain y).card<A)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (a8: ∀ z∈S,triEval R z (P z)=0)
  (al: ∀ z∈S,A<=(Aset z).card)
  (ab: ∀ z∈S,∀ i,i∈Aset z↔(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (am: ∀ z∈S,
   k3C R BinaryIRSProfile.domain y (Aset z) w wY<=((Aset z).card:ℤ)-wY\/
   k3C R BinaryIRSProfile.domain y (Aset z) w wY<=N_eff):
  M₀*S.card<=2*N_eff*N*(4*d+2*q*R.natDegree+2) +
   M₀*(N*d+2*R.natDegree*d):=by
 classical
 let good:=S.filter fun z=> Aset z ⊆ lam BinaryIRSProfile.domain y R/\YN8 R (P z) z≠0
 let missing:=S.filter fun z=> ¬ Aset z ⊆ lam BinaryIRSProfile.domain y R
 let dead:=S.filter fun z=> YN8 R (P z) z=0
 have aH:=uADT.k3H R a9.ne_zero q d ai
 have hd:1<=d:=by have:=Nat.mul_pos hq (by omega:0<R.natDegree);omega
 have hμgood: ∀ z∈good,∀ i∈Aset z,1<=lineOrd R (BinaryIRSProfile.domain i) (y i):=by
  intro z hz i hi
  have aw:=(Finset.mem_filter.mp hz).2.1 hi
  have hp:=(Finset.mem_filter.mp aw).2;omega
 have ao: ∀ z∈good,∃ i∈Aset z,lineOrd R (BinaryIRSProfile.domain i) (y i)<R.natDegree:=by
  intro z hz;by_contra hn;push_neg at hn
  have hsub:Aset z ⊆ urs.k3F R BinaryIRSProfile.domain y:=by
   intro i hi;apply Finset.mem_filter.mpr
   exact ⟨Finset.mem_univ _,le_antisymm (uy0 a9 hh _ _) (hn i hi)⟩
  have:=(Finset.card_le_card hsub).trans_lt aB
  have:=al z (Finset.mem_filter.mp hz).1;omega
 have aC:M₀*good.card<=2*N_eff*N*(4*d+2*q*R.natDegree+2):=by
  let h:=R.natDegree
  let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
  let Nz:Fld->ℕ:=fun z=> (k3C R BinaryIRSProfile.domain y (Aset z) w wY).toNat
  have hN: ∀ z∈good,0<k3C R BinaryIRSProfile.domain y (Aset z) w wY:=by
   intro z hz;obtain ⟨i,hi,aN⟩:=ao z hz
   exact uoM.k3W R a9 hh wY w q d hd aH aF ai
    BinaryIRSProfile.domain y hy z (P z) (Aset z)
    (hP z (Finset.mem_filter.mp hz).1) (a8 z (Finset.mem_filter.mp hz).1)
    (Finset.mem_filter.mp hz).2.2 (hμgood z hz)
    (fun j hj=> (ab z (Finset.mem_filter.mp hz).1 j).mp hj) i hi aN
  have aj: ∀ z∈good,(Nz z:ℤ)=k3C R BinaryIRSProfile.domain y (Aset z) w wY:=
   fun z hz=> Int.toNat_of_nonneg (hN z hz).le
  have aO: ∀ z∈good,0<Nz z:=fun z hz=> by have:=aj z hz;have:=hN z hz;omega
  let C:= ∏ z∈good,(2*Nz z)
  let τ:Fld->ℕ:=fun z=> C/(2*Nz z)
  have hC:0<C:=Finset.prod_pos (fun z hz=> Nat.mul_pos (by norm_num) (aO z hz))
  have hτeq: ∀ z∈good,2*τ z*Nz z=C:=by
   intro z hz
   have aK:2*Nz z∣C:=Finset.dvd_prod_of_mem (fun z=> 2*Nz z) hz
   have he:=Nat.mul_div_cancel' aK
   change 2*(C/(2*Nz z))*Nz z=C;nlinarith only[he]
  have hτ: ∀ z∈good,2*(τ z:ℤ)*k3C R BinaryIRSProfile.domain y (Aset z) w wY<=C:=by
   intro z hz;rw[← aj z hz];exact_mod_cast (hτeq z hz).le
  have hc:=zA2 R a9 hh w q d C aH hC aF ai y hy good P Aset τ
   (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=> a8 z (Finset.mem_filter.mp hz).1)
   (fun _ hz=> (Finset.mem_filter.mp hz).2.2) hμgood
   (fun z hz=> ab z (Finset.mem_filter.mp hz).1) hτ
  have hμh: ∀ i,μ i<=h:=fun i=> uy0 a9 hh _ _
  have av: ∀ z∈good,M₀*(C*h^2)<=2*N_eff*(τ z*uoM.mass h μ (Aset z)):=by
   intro z hz
   have aG:=(Finset.mem_filter.mp hz).1
   have aQ:(Nz z:ℤ)<=((Aset z).card:ℤ)-wY\/(Nz z:ℤ)<=N_eff:=by
    rw[aj z hz];exact am z aG
   have hl:=zA7 h w (Nz z) Δ P₀ M₀ N_eff μ (Aset z) hμh (hμgood z hz)
    (al z aG) (aj z hz) aP aA aM aQ hprofile
   have hm:=Nat.mul_le_mul_left (2*τ z) hl
   have he:=congrArg (fun k:ℕ=> M₀*k*h^2) (hτeq z hz)
   nlinarith only[hm,he]
  have hs:=Finset.sum_le_sum av
  simp only[Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
  have aJ:(C*h^2)*(M₀*good.card)<=
    (C*h^2)*(2*N_eff*N*(4*d+2*q*h+2)):=by
   nlinarith only[hc,hs]
  exact Nat.le_of_mul_le_mul_left aJ (Nat.mul_pos hC (pow_pos (by dsimp[h];omega) 2))
 have ak:missing.card<=N*d:=k3K R a9.ne_zero q d N ai
  (by rw[BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P Aset a8
  (fun z hz i hi=> (ab z hz i).mp hi)
 have aD:dead.card<=2*R.natDegree*d:=
  k3L R a9 (by omega) aI wY w q d aF ai hF S P a8
 have aq:S ⊆ good ∪ missing ∪ dead:=by
  intro z hz
  by_cases ha:Aset z ⊆ lam BinaryIRSProfile.domain y R
  ·by_cases hd0:YN8 R (P z) z=0
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hd0⟩)
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,hd0⟩))
  ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
 have ap:S.card<=good.card+missing.card+dead.card:=
  (Finset.card_le_card aq).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_right (Finset.card_union_le _ _) _))
 nlinarith only[ap,aC,ak,aD]
theorem zAa (R:Tri) (a9:Irreducible R) (hh:2<=R.natDegree)
  (aP:Polynomial.derivative R ≠ 0) (w q d Δ Δ_prof ab P₀ M₀ N_eff:ℕ)
  (hq:0 < q) (aI:1<=ab) (hΔ_le : Δ_prof<= Δ)
  (aN:wd R wY<=w) (aj:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*w < Fintype.card Fld)
  (y:Idx->Fld[X]) (hy:∀ i,(y i).natDegree<=q)
  (aW:(M₀ : ℤ)+P₀ = (A:ℤ) - wY) (hM0pos:0 < M₀)
  (aJ:(N_eff:ℤ)=(A:ℤ) - wY + Δ)
  (aQ:2*(A - wY)<=M₀ * R.natDegree)
  (hprofile:(ab:ℤ)*(2*(R.natDegree:ℤ)*w - R.natDegree ^ 2*wY -
   (∑ i,(lineOrd R (BinaryIRSProfile.domain i) (y i):ℤ) ^ 2))<=
   (ab:ℤ)*P₀ * R.natDegree ^ 2+2*(Δ_prof:ℤ)*R.natDegree)
  (aK:(urs.k3F R BinaryIRSProfile.domain y).card < A)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP:∀ z ∈ S,(P z).natDegree<=wY)
  (a8:∀ z ∈ S,triEval R z (P z)=0)
  (ao:∀ z ∈ S,A<=(Aset z).card)
  (ai:∀ z ∈ S,∀ i,i ∈ Aset z ↔ (P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (ap:∀ z ∈ S,
   k3C R BinaryIRSProfile.domain y (Aset z) w wY<=((Aset z).card:ℤ) - wY\/
   k3C R BinaryIRSProfile.domain y (Aset z) w wY<=N_eff)
  (am : Δ_prof=0\/ ∀ z ∈ S,
   (Δ_prof:ℤ)<=(ab:ℤ)*((w:ℤ) - (∑ i ∈ Aset z,(lineOrd R (BinaryIRSProfile.domain i) (y i):ℤ)) +
    ((Aset z).card - (A:ℤ)))) :
  M₀ * S.card<=2*N_eff*N * (4*d+2*q * R.natDegree+2) +
   M₀ * (N*d+2*R.natDegree*d):=by
 classical
 have aC:1<=R.natDegree:=by omega
 let good:=S.filter fun z => Aset z ⊆ lam BinaryIRSProfile.domain y R/\YN8 R (P z) z ≠ 0
 let missing:=S.filter fun z => ¬ Aset z ⊆ lam BinaryIRSProfile.domain y R
 let dead:=S.filter fun z => YN8 R (P z) z=0
 have aO:=uADT.k3H R a9.ne_zero q d aj
 have hd:1<=d:=by have:=Nat.mul_pos hq (by omega:0 < R.natDegree);omega
 have hμgood:∀ z ∈ good,∀ i ∈ Aset z,1<=lineOrd R (BinaryIRSProfile.domain i) (y i):=by
  intro z hz i hi
  have aG:=(Finset.mem_filter.mp hz).2.1 hi
  have hp:=(Finset.mem_filter.mp aG).2;omega
 have av:∀ z ∈ good,∃ i ∈ Aset z,lineOrd R (BinaryIRSProfile.domain i) (y i) < R.natDegree:=by
  intro z hz;by_contra hn;push_neg at hn
  have hsub:Aset z ⊆ urs.k3F R BinaryIRSProfile.domain y:=by
   intro i hi;apply Finset.mem_filter.mpr
   exact ⟨Finset.mem_univ _,le_antisymm (uy0 a9 aC _ _) (hn i hi)⟩
  have:=(Finset.card_le_card hsub).trans_lt aK
  have:=ao z (Finset.mem_filter.mp hz).1;omega
 have aL:M₀ * good.card<=2*N_eff*N * (4*d+2*q * R.natDegree+2):=by
  let h:=R.natDegree
  let μ : Idx-> ℕ :=fun i => lineOrd R (BinaryIRSProfile.domain i) (y i)
  let Nz:Fld-> ℕ :=fun z => (k3C R BinaryIRSProfile.domain y (Aset z) w wY).toNat
  have hN:∀ z ∈ good,0 < k3C R BinaryIRSProfile.domain y (Aset z) w wY:=by
   intro z hz;obtain ⟨i,hi,aU⟩:=av z hz
   exact uoM.k3W R a9 aC wY w q d hd aO aN aj
    BinaryIRSProfile.domain y hy z (P z) (Aset z)
    (hP z (Finset.mem_filter.mp hz).1) (a8 z (Finset.mem_filter.mp hz).1)
    (Finset.mem_filter.mp hz).2.2 (hμgood z hz)
    (fun j hj => (ai z (Finset.mem_filter.mp hz).1 j).mp hj) i hi aU
  have ak:∀ z ∈ good,(Nz z:ℤ)=k3C R BinaryIRSProfile.domain y (Aset z) w wY:=
   fun z hz => Int.toNat_of_nonneg (hN z hz).le
  have aV:∀ z ∈ good,0 < Nz z:=fun z hz => by have:=ak z hz;have:=hN z hz;omega
  let C:= ∏ z ∈ good,(2*Nz z)
  let τ : Fld-> ℕ :=fun z => C / (2*Nz z)
  have hC:0 < C:=Finset.prod_pos (fun z hz => Nat.mul_pos (by norm_num) (aV z hz))
  have hτeq:∀ z ∈ good,2 * τ z*Nz z=C:=by
   intro z hz
   have aS:2*Nz z ∣ C:=Finset.dvd_prod_of_mem (fun z => 2*Nz z) hz
   have he:=Nat.mul_div_cancel' aS
   change 2*(C / (2*Nz z))*Nz z=C;nlinarith only [he]
  have hτ : ∀ z ∈ good,2*(τ z:ℤ)*k3C R BinaryIRSProfile.domain y (Aset z) w wY<=C:=by
   intro z hz;rw [← ak z hz];exact_mod_cast (hτeq z hz).le
  have hc:=zA2 R a9 aC w q d C aO hC aN aj y hy good P Aset τ
   (fun z hz => hP z (Finset.mem_filter.mp hz).1)
   (fun z hz => a8 z (Finset.mem_filter.mp hz).1)
   (fun _ hz => (Finset.mem_filter.mp hz).2.2) hμgood
   (fun z hz => ai z (Finset.mem_filter.mp hz).1) hτ
  have hμh:∀ i,μ i<=h:=fun i => uy0 a9 aC _ _
  have aB:∀ z ∈ good,M₀ * (C*h ^ 2)<=2*N_eff*(τ z*uoM.mass h μ (Aset z)):=by
   intro z hz
   have aH:=(Finset.mem_filter.mp hz).1
   have aX:(Nz z:ℤ)<=((Aset z).card:ℤ) - wY\/(Nz z:ℤ)<=N_eff:=by
    rw [ak z hz];exact ap z aH
   have aq : Δ_prof=0\/(Δ_prof:ℤ)<=(ab:ℤ)*((Nz z:ℤ) - ((A:ℤ) - wY)):=by
    rcases am with rfl|hld
    · exact Or.inl rfl
    · right
      have aD:(Nz z:ℤ)=(w:ℤ) - wY - (∑ i ∈ Aset z,(μ i:ℤ))+(Aset z).card:=
       (ak z hz).trans (u6A.k3G μ (Aset z) w wY (hμgood z hz))
      have hldz:=hld z aH
      have aF:(Nz z:ℤ) - ((A:ℤ) - wY) =
        (w:ℤ) - (∑ i ∈ Aset z,(μ i:ℤ))+((Aset z).card - (A:ℤ)):=by
       linarith only [aD]
      rwa [aF]
   have hl:=zA8 h w (Nz z) Δ Δ_prof ab P₀ M₀ N_eff μ (Aset z)
    hh aI hΔ_le hμh (hμgood z hz) (ao z aH) (ak z hz) aW aJ aQ aX aq hprofile
   have hm:=Nat.mul_le_mul_left (2 * τ z) hl
   have he:=congrArg (fun k:ℕ => M₀ * k*h ^ 2) (hτeq z hz)
   nlinarith only [hm,he]
  have hs:=Finset.sum_le_sum aB
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
  have aR:(C*h ^ 2)*(M₀ * good.card)<=
    (C*h ^ 2)*(2*N_eff*N * (4*d+2*q * h+2)):=by
   nlinarith only [hc,hs]
  exact Nat.le_of_mul_le_mul_left aR (Nat.mul_pos hC (pow_pos (by dsimp [h];omega) 2))
 have al:missing.card<=N*d:=k3K R a9.ne_zero q d N aj
  (by rw [BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P Aset a8
  (fun z hz i hi => (ai z hz i).mp hi)
 have aM:dead.card<=2*R.natDegree*d:=
  k3L R a9 (by omega) aP wY w q d aN aj hF S P a8
 have aA:S ⊆ good ∪ missing ∪ dead:=by
  intro z hz
  by_cases ha:Aset z ⊆ lam BinaryIRSProfile.domain y R
  · by_cases hd0:YN8 R (P z) z=0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hd0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,hd0⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
 have aw:S.card<=good.card+missing.card+dead.card:=
  (Finset.card_le_card aA).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_right (Finset.card_union_le _ _) _))
 nlinarith only [aw,aL,al,aM]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zAb (R:Tri) (a8:Irreducible R) (hh:1<=R.natDegree)
  (aO:Polynomial.derivative R≠0) (w q d Δ N_eff β:ℕ) (hq:0<q)
  (aN:wd R wY<=w) (al:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*w<Fintype.card Fld)
  (aJ:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (hβ:10000*R.natDegree<=β)
  (y:Idx->Fld[X]) (hy: ∀ i,(y i).natDegree<=q)
  (hβeq:(∑ i,lineOrd R (BinaryIRSProfile.domain i) (y i))+β=R.natDegree*A)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (a9: ∀ z∈S,triEval R z (P z)=0)
  (aj: ∀ z∈S,A<=(Aset z).card)
  (ak: ∀ z∈S,∀ i∈Aset z,(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (ab: ∀ z∈S,
   k3C R BinaryIRSProfile.domain y (Aset z) w wY<=((Aset z).card:ℤ)-wY\/
   k3C R BinaryIRSProfile.domain y (Aset z) w wY<=N_eff):
  10000^2*S.card<=2*N_eff*(8*N*d+10000*(4*q*R.natDegree+1)) +
   10000^2*(N*d+2*R.natDegree*d):=by
 classical
 by_cases hS:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=hS
  let h:=R.natDegree
  let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
  let good:=S.filter fun z=> Aset z ⊆ lam BinaryIRSProfile.domain y R/\YN8 R (P z) z≠0
  let missing:=S.filter fun z=> ¬ Aset z ⊆ lam BinaryIRSProfile.domain y R
  let dead:=S.filter fun z=> YN8 R (P z) z=0
  have hμgood: ∀ z∈good,∀ i∈Aset z,1<=μ i:=by
   intro z hz i hi
   have aF:=(Finset.mem_filter.mp hz).2.1 hi
   have hp:=(Finset.mem_filter.mp aF).2;dsimp only[μ];omega
  have aL:10000^2*good.card<=2*N_eff*(8*N*d+10000*(4*q*h+1)):=by
   by_cases hgne:good.Nonempty
   ·obtain ⟨zg,aP⟩:=hgne
    have aD:=(Finset.mem_filter.mp aP).1
    have aI:h*wY<=w:=by
     have:=YR5 R a8.ne_zero wY
     rw[mul_comm] at this
     exact this.trans aN
    have ai:k3C R BinaryIRSProfile.domain y (Aset zg) w wY =
      (w:ℤ)-wY-(∑ i∈Aset zg,(μ i:ℤ))+(Aset zg).card:=
     u6A.k3G μ (Aset zg) w wY (hμgood zg aP)
    have aq: ∑ i∈Aset zg,μ i<= ∑ i,μ i:=
     Finset.sum_le_univ_sum_of_nonneg (fun _=> Nat.zero_le _)
    have aG:(w:ℤ) - ∑ i∈Aset zg,(μ i:ℤ)<=Δ:=by
     rcases ab zg aD with h1|h2
     ·rw[ai] at h1;linarith
     ·rw[ai] at h2;have:(A:ℤ)<=(Aset zg).card:=by exact_mod_cast aj zg aD
      linarith
    have hβN':β<=4*h*N_eff:=by
     have h1:(h:ℤ)*wY<=w:=by exact_mod_cast aI
     have h2:(∑ i∈Aset zg,(μ i:ℤ))<= ∑ i,(μ i:ℤ):=by exact_mod_cast aq
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast hβeq
     have aW:(1:ℤ)<=h:=by exact_mod_cast hh
     have hΔnn:(0:ℤ)<=Δ:=Nat.cast_nonneg Δ
     have aV:(0:ℤ)<=(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     exact_mod_cast (show (β:ℤ)<=4*h*N_eff by nlinarith only[h1,h2,h3,aG,aW,hΔnn,aV,aJ])
    let Q:= ∑ i,(d-q*μ i)
    let U:=4*(∑ i,μ i)+β
    let E:=u9k.parameter h q Q β
    have aS:q*h<=d:=uADT.k3H R a8.ne_zero q d al
    have aU: ∀ i,q*μ i<=d:=fun i=>
     (Nat.mul_le_mul_left q (uy0 a8 hh _ _)).trans aS
    have hQ:(Q:ℤ) = ∑ i,((d:ℤ)-q*μ i):=by
     dsimp only[Q];rw[Nat.cast_sum]
     apply Finset.sum_congr rfl;intro i _;rw[Nat.cast_sub (aU i),Nat.cast_mul]
    have aQ:Q<=N*d:=by
     calc
      Q<= ∑ _:Idx,d:=Finset.sum_le_sum fun i _=> Nat.sub_le _ _
      _=Fintype.card Idx*d:=by simp
      _=N*d:=by rw[BinaryIRSProfile.card_index];rfl
    have hβpos:0<β:=by clear * - hh hβ;omega
    have hU:0<U:=by dsimp[U];omega
    have ap: ∀ z∈good,(β:ℤ)+4*h*((Aset z).card-A:ℕ)<=
      umQ.bias (fun _=> 4*h) (Aset z) U:=by
     intro z hz
     have aA:=(Finset.mem_filter.mp hz).1
     have aK:=aj z aA
     unfold umQ.bias
     simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_sub aK]
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast hβeq
     dsimp[U];push_cast;linarith only[h3]
    have ao: ∀ z∈good,
      k3C R BinaryIRSProfile.domain y (Aset z) w wY<=
       N_eff+((Aset z).card-A:ℕ):=by
     intro z hz
     have aA:=(Finset.mem_filter.mp hz).1
     have aK:=aj z aA
     rw[Nat.cast_sub aK]
     rcases ab z aA with h1|h2
     ·linarith
     ·linarith
    have hb: ∀ z∈good,0<umQ.bias (fun _=> 4*h) (Aset z) U:=fun z hz=> by
     have aR:=ap z hz
     have hx:(0:ℤ)<=4*h*((Aset z).card-A:ℕ):=by positivity
     have hβ0:(0:ℤ)<β:=by exact_mod_cast hβpos
     linarith
    have av: ∀ z∈good,2*(β:ℤ)*k3C R BinaryIRSProfile.domain y (Aset z) w wY<=
      (2*N_eff:ℕ)*umQ.bias (fun _=> 4*h) (Aset z) U:=by
     intro z hz
     have aT:=ao z hz
     have aR:=ap z hz
     have hβN'':(β:ℤ)<=4*h*N_eff:=by exact_mod_cast hβN'
     have h1:=mul_le_mul_of_nonneg_left aT (show 0<=2*(β:ℤ) by positivity)
     have h2:=mul_le_mul_of_nonneg_right hβN'' (Nat.cast_nonneg ((Aset z).card-A))
     have h3:=mul_le_mul_of_nonneg_left aR (show 0<=2*(N_eff:ℤ) by positivity)
     push_cast;linarith only[h1,h2,h3]
    have hNeff_pos:0<N_eff:=by
     have:(0:ℤ)<(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     omega
    have hc:=umQ.uAQD R a8 wY w q d U E (2*N_eff) aN al
     BinaryIRSProfile.domain y hy (fun _=> 4*h) hU
     (u9k.k41 h q Q β) (by positivity)
     (fun _=> u9k.k42 h q Q β)
     (u9k.k43 h q d Q β μ (by omega) hβpos hQ)
     good P Aset (fun _=> β)
     (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
     (fun z hz=> a9 z (Finset.mem_filter.mp hz).1)
     (fun _ hz=> (Finset.mem_filter.mp hz).2.2) hμgood
     (fun z hz=> ak z (Finset.mem_filter.mp hz).1) hb av
    have hc':good.card*β<=h*(2*N_eff)*E:=by simpa using hc
    have aC:10000*good.card<=2*N_eff*E:=by
     apply le_of_mul_le_mul_left (a:=h) ?_ (by omega)
     calc
      h*(10000*good.card)=good.card*(10000*h):=by ring
      _<=good.card*β:=Nat.mul_le_mul_left _ hβ
      _<=h*(2*N_eff)*E:=hc'
      _=h*(2*N_eff*E):=by ring
    have hk:10000*(8*h*Q/β)<=8*Q:=by
     apply le_of_mul_le_mul_left (a:=h) ?_ (by omega)
     calc
      h*(10000*(8*h*Q/β))=(10000*h)*(8*h*Q/β):=by ring
      _<=β*(8*h*Q/β):=Nat.mul_le_mul_right _ hβ
      _<=8*h*Q:=Nat.mul_div_le _ _
      _=h*(8*Q):=by ring
    have hE:10000*E<=8*N*d+10000*(4*q*h+1):=by
     change 10000*(8*h*Q/β+4*q*h+1)<=_
     rw[Nat.add_assoc,Nat.mul_add]
     exact Nat.add_le_add_right (hk.trans (by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 aQ)) _
    calc
     10000^2*good.card=10000*(10000*good.card):=by ring
     _<=10000*(2*N_eff*E):=Nat.mul_le_mul_left 10000 aC
     _=2*N_eff*(10000*E):=by ring
     _<=2*N_eff*(8*N*d+10000*(4*q*h+1)):=Nat.mul_le_mul_left _ hE
   ·rw[Finset.not_nonempty_iff_eq_empty.mp hgne];simp
  have am:missing.card<=N*d:=k3K R a8.ne_zero q d N al
   (by rw[BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P Aset a9 ak
  have aM:dead.card<=2*R.natDegree*d:=
   k3L R a8 (by omega) aO wY w q d aN al hF S P a9
  have aB:S ⊆ good ∪ missing ∪ dead:=by
   intro z hz
   by_cases ha:Aset z ⊆ lam BinaryIRSProfile.domain y R
   ·by_cases hd0:YN8 R (P z) z=0
    ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hd0⟩)
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,hd0⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
  have aw:S.card<=good.card+missing.card+dead.card:=
   (Finset.card_le_card aB).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  nlinarith only[aw,aL,am,aM]
 ·rw[Finset.not_nonempty_iff_eq_empty.mp hS];simp
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zAc
  (u₀ u₁:Idx->Fld) (q₀ a8 h₀ d Δ P₀ M₀ N_eff:ℕ)
  (hq₀:1<=q₀) (hh₀:1<=h₀) (aD:0<M₀)
  (bD:(M₀:ℤ)+P₀=(A:ℤ)-wY)
  (b9:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (b7:2*N_eff<=M₀*(h₀+1))
  (R:Tri) (av:Irreducible R) (hh:1<=R.natDegree)
  (q:ℕ) (hq:1<=q) (am:q*R.natDegree=q₀*a8) (aP:R.natDegree<=a8)
  (aN:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*wd R wY<Fintype.card Fld)
  (ap:(urs.k3F R BinaryIRSProfile.domain (linePow u₀ u₁ q)).card<A)
  (hprofile:2*(R.natDegree:ℤ)*wd R wY-R.natDegree^2*wY -
   (∑ i,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)^2)<=
   P₀*R.natDegree^2+2*Δ*R.natDegree)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (a9: ∀ z∈S,triEval R z (P z)=0)
  (aw: ∀ z∈S,A<=(Aset z).card)
  (ai: ∀ z∈S,∀ i,i∈Aset z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (aZ: ∀ z∈S,ufs u₀ u₁ (Aset z))
  (ab: ∀ z∈S,
   k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY<=
    ((Aset z).card:ℤ)-wY\/
   k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY<=N_eff)
  (C_per_d C_per_h:ℚ)
  (aG:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))<=C_per_d)
  (aI:(1:ℚ)<=C_per_d)
  (aQ:((2*N_eff*N*4:ℕ):ℚ)/(M₀:ℚ)+(N:ℚ)<=C_per_d)
  (ak:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=C_per_h)
  (aV:((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(M₀:ℚ)<=C_per_h):
  (S.card:ℚ)<=C_per_d*(d:ℚ)+4*(a8:ℚ)*(d:ℚ)+C_per_h*(a8:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q S P Aset with
 | ind h ih=>
  subst heq
  by_cases hsmall:R.natDegree<=h₀
  ·
   have hH: ∀ j a,((R.coeff j).coeff a).natDegree<=d:=
    uwg R q d aN
   have bl:=un4 u₀ u₁ q hq R R.natDegree d av.ne_zero le_rfl hH
    S P Aset hP a9 aw (fun z hz i hi=> (ai z hz i).mp hi) aZ
   have aO:max (d:ℚ) (uhQ q R.natDegree d)<=
     C_per_d*(d:ℚ)+4*(a8:ℚ)*(d:ℚ)+C_per_h*(a8:ℚ):=by
    apply max_le
    ·have h1:(0:ℚ)<=4*(a8:ℚ)*(d:ℚ):=by positivity
     have h2:(0:ℚ)<=C_per_h*(a8:ℚ):=by
      have:(0:ℚ)<=C_per_h:=le_trans (by positivity) ak
      positivity
     nlinarith only[aI,h1,h2,show (0:ℚ)<=(d:ℚ) by positivity]
    ·unfold uhQ
     dsimp only
     have al:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(a8:ℚ):=by exact_mod_cast am
     have aH:(R.natDegree:ℚ)<=(h₀:ℚ):=by exact_mod_cast hsmall
     have aJ:((R.natDegree-(2*wY+1):ℕ):ℚ)<=((h₀-(2*wY+1):ℕ):ℚ):=by
      exact_mod_cast Nat.sub_le_sub_right hsmall (2*wY+1)
     have aA:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
     have aK:(1:ℚ)<=2*(wY:ℚ)-1:=by dsimp[wY];norm_num
     have aL:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
       2*((R.natDegree-(2*wY+1):ℕ):ℚ)<=
       1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
      nlinarith only[aH,aJ,aK]
     have ao:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
     have aB:(0:ℚ)<=(a8:ℚ):=Nat.cast_nonneg a8
     have aT:=mul_le_mul_of_nonneg_left aL (mul_nonneg aA ao)
     rw[al,mul_right_comm (q:ℚ) ((N-wY-1:ℕ):ℚ) (R.natDegree:ℚ),al]
     nlinarith only[aG,ak,aH,aT,ao,aB,
      show (0:ℚ)<=4*(a8:ℚ)*(d:ℚ) by positivity]
   exact bl.trans aO
  ·
   have bj:h₀+1<=R.natDegree:=by omega
   by_cases hY:Polynomial.derivative R=0
   ·by_cases hX:unf.dXPoly R=0
    ·
     let T:=kzZ R
     have aj:kzV T=R:=kAh R hY hX
     have aS:Irreducible T:=kAk R av hY hX
     have hdeg:R.natDegree=T.natDegree*2:=by rw[← aj,kA8]
     have ba:1<=T.natDegree:=by omega
     have bf:T.natDegree<R.natDegree:=by omega
     have aC:wd R wY=2*wd T wY:=by
      rw[← aj,k3M T aS.ne_zero wY]
     let S':=S.image (kzY:Fld->Fld)
     let P':Fld->Fld[X]:=fun t=> P (t^2)
     let A':Fld->Finset Idx:=fun t=> Aset (t^2)
     have aF: ∀ t∈S',t^2∈S:=by
      intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
     have aR:S'.card=S.card:=Finset.card_image_of_injective S kAi
     have bq:WtLE 0 (2*q) 1 d T:=k3N T q d (by rwa [aj])
     have hF':2*T.natDegree*wd T wY<Fintype.card Fld:=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
     have aX: ∀ i,Polynomial.expand Fld 2 (linePow u₀ u₁ q i)=linePow u₀ u₁ (2*q) i:=
      kdT u₀ u₁ q
     have hm: ∀ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) =
       2*lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
      intro i;rw[← aj,k3I T aS.ne_zero,aX]
     have ap':(urs.k3F T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q))).card<A:=by
      have aW:urs.k3F R BinaryIRSProfile.domain (linePow u₀ u₁ q) =
        urs.k3F T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)):=by
       rw[← aj,uAoL.k3Z T aS.ne_zero]
       simp only[aX]
      exact aW ▸ ap
     have hprofile':2*(T.natDegree:ℤ)*wd T wY-T.natDegree^2*wY -
       (∑ i,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):ℤ)^2)<=
       P₀*T.natDegree^2+2*Δ*T.natDegree:=by
      rw[hdeg,aC] at hprofile
      simp_rw[hm,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at hprofile
      rw[← Finset.mul_sum] at hprofile
      have hΔnn:(0:ℤ)<=Δ*T.natDegree:=by positivity
      nlinarith only[hprofile,hΔnn]
     have a9': ∀ t∈S',triEval T t (P' t)=0:=by
      intro t ht
      have hc:=a9 _ (aF t ht)
      rw[← aj] at hc
      exact eq_zero_of_pow_eq_zero ((kAj T t (P' t)).symm.trans hc)
     have ai': ∀ t∈S',∀ i,i∈A' t ↔
       (P' t).eval (BinaryIRSProfile.domain i)=u₀ i+t^(2*q)*u₁ i:=by
      intro t ht i
      have bB:=ai _ (aF t ht) i
      rwa [show (t^2)^q=t^(2*q) by rw[← pow_mul]] at bB
     have ab': ∀ t∈S',
       k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=
        ((A' t).card:ℤ)-wY\/
       k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=N_eff:=by
      intro t ht
      have bC:=aF t ht
      let sT:ℤ:= ∑ i∈A' t,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):ℤ)
      let sR:ℤ:= ∑ i∈Aset (t^2),(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)
      have hs_eq:sR=2*sT:=by
       dsimp[sR,sT,A'];simp_rw[hm,Nat.cast_mul,Nat.cast_ofNat];rw[← Finset.mul_sum]
      let sumT:ℤ:= ∑ i∈A' t,((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)
      let sumR:ℤ:= ∑ i∈A' t,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ)
      have hsum_rel:sumR<=2*sumT+(A' t).card:=by
       have bA: ∀ i∈A' t,
         ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ)<=
         2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1:=by
        intro i _;rw[hm i];omega
       calc
        sumR<= ∑ i∈A' t,(2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1):=
          Finset.sum_le_sum bA
        _=2*sumT+(A' t).card:=by
          rw[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
      by_cases hcase:(wd T wY:ℤ)-sumT<=(A' t).card
      ·left;change (wd T wY:ℤ)-wY-sumT<=_;linarith
      ·have aq:k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=
         k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset (t^2)) (wd R wY) wY:=by
        change (wd T wY:ℤ)-wY-sumT<=(wd R wY:ℤ)-wY-sumR
        have hw2:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast aC
        linarith
       rcases ab (t^2) bC with h1|h2
       ·left;exact aq.trans h1
       ·right;exact aq.trans h2
     have bt:=ih T.natDegree bf T aS ba (2*q) (by omega)
      (by rw[← am,hdeg];ring) (by omega) bq hF' ap' hprofile'
      S' P' A' (fun t ht=> hP _ (aF t ht)) a9' (fun t ht=> aw _ (aF t ht))
      ai' (fun t ht=> aZ _ (aF t ht)) ab' rfl
     rwa [aR] at bt
    ·
     have hc:=unf.kGs R av (by omega) hY hX (wd R wY)
      (uoN.u32 R wY) hF S P a9
     have bu:=uAQ1.k3O R av.ne_zero q d (by omega) aN
     have hm:S.card<=4*a8*d:=by nlinarith only[hc,bu,aP]
     have h1:(0:ℚ)<=C_per_d*(d:ℚ):=mul_nonneg (le_trans (by norm_num) aI) (Nat.cast_nonneg _)
     have h2:(0:ℚ)<=C_per_h*(a8:ℚ):=mul_nonneg (le_trans (by positivity) ak) (Nat.cast_nonneg _)
     have bE:(S.card:ℚ)<=4*(a8:ℚ)*(d:ℚ):=by exact_mod_cast hm
     linarith only[bE,h1,h2]
   ·
    have b7':2*N_eff<=M₀*R.natDegree:=b7.trans (Nat.mul_le_mul_left M₀ bj)
    have hc:=zA9 R av hh hY (wd R wY) q d Δ P₀ M₀ N_eff (by omega) le_rfl aN hF
     (linePow u₀ u₁ q) (ugF u₀ u₁ q) bD aD b9 b7' hprofile ap
     S P Aset hP a9 aw (fun z hz i=> by rw[udz];exact ai z hz i) ab
    have aY:(0:ℚ)<(M₀:ℚ):=by exact_mod_cast aD
    have a_:(M₀:ℚ)*(S.card:ℚ)<=
      (2*N_eff*N:ℕ)*(4*(d:ℚ)+2*(q:ℚ)*(R.natDegree:ℚ)+2) +
      (M₀:ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
     have hc':((M₀*S.card:ℕ):ℚ)<=
       ((2*N_eff*N*(4*d+2*q*R.natDegree+2)+M₀*(N*d+2*R.natDegree*d):ℕ):ℚ):=by
      exact_mod_cast hc
     push_cast at hc' ⊢;linarith only[hc']
    have al:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(a8:ℚ):=by exact_mod_cast am
    have aM:(1:ℚ)<=(a8:ℚ):=by exact_mod_cast (le_trans hh aP)
    have aU:(R.natDegree:ℚ)<=(a8:ℚ):=by exact_mod_cast aP
    have hdiv:(S.card:ℚ)<=
      (((2*N_eff*N*4:ℕ):ℚ)/(M₀:ℚ)+(N:ℚ))*(d:ℚ) +
      2*(R.natDegree:ℚ)*(d:ℚ) +
      (((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(M₀:ℚ))*(a8:ℚ):=by
     refine le_of_mul_le_mul_left ?_ aY
     have bo:(0:ℚ)<=2*((2*N_eff*N:ℕ):ℚ):=by positivity
     have bm:=mul_le_mul_of_nonneg_left aM bo
     field_simp[aY.ne']
     push_cast at a_ bm ⊢
     rw[mul_assoc (2:ℚ) (q:ℚ) (R.natDegree:ℚ),al] at a_
     linarith only[a_,bm]
    have ao:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
    have aB:(0:ℚ)<=(a8:ℚ):=Nat.cast_nonneg a8
    nlinarith only[hdiv,aQ,aV,aU,ao,aB]
theorem zA3
  (u₀ u₁ : Idx->Fld) (q₀ a8 h₀ d Δ Δ_prof P₀ M₀ N_eff:ℕ)
  (hq₀ : 1<=q₀) (hh₀ : 1<=h₀) (aH:0 < M₀) (hΔ_le : Δ_prof<= Δ)
  (bJ:(M₀ : ℤ)+P₀ = (A:ℤ) - wY)
  (bl:(N_eff:ℤ)=(A:ℤ) - wY + Δ)
  (aQ:2*(A - wY)<=M₀ * (h₀ + 1))
  (R:Tri) (aD:Irreducible R) (hh:1<=R.natDegree)
  (q a9:ℕ) (hq:1<=q) (bj:1<=a9)
  (av:q*R.natDegree=q₀ * a8) (aU:R.natDegree<=a8)
  (aR:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*wd R wY < Fintype.card Fld)
  (aw:(urs.k3F R BinaryIRSProfile.domain (linePow u₀ u₁ q)).card < A)
  (hprofile:(a9:ℤ)*(2*(R.natDegree:ℤ)*wd R wY - R.natDegree ^ 2*wY -
   (∑ i,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ) ^ 2))<=
   (a9:ℤ)*P₀ * R.natDegree ^ 2+2*(Δ_prof:ℤ)*R.natDegree)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP:∀ z ∈ S,(P z).natDegree<=wY)
  (ab:∀ z ∈ S,triEval R z (P z)=0)
  (ao:∀ z ∈ S,A<=(Aset z).card)
  (ak:∀ z ∈ S,∀ i,i ∈ Aset z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z ^ q*u₁ i)
  (be:∀ z ∈ S,ufs u₀ u₁ (Aset z))
  (aj:∀ z ∈ S,
   k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY<=
    ((Aset z).card:ℤ) - wY\/
   k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY<=N_eff)
  (ai : Δ_prof=0\/ ∀ z ∈ S,
   (Δ_prof:ℤ)<=(a9:ℤ)*((wd R wY:ℤ) -
    (∑ i ∈ Aset z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    ((Aset z).card - (A:ℤ))))
  (C_per_d C_per_h:ℚ)
  (aI:(2*(h₀ : ℚ) - 1)+(((N - wY:ℕ):ℚ) / ((A - wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ) - 1)*(2*(h₀ : ℚ) - 1)+2*((h₀ - (2*wY+1):ℕ):ℚ))<=C_per_d)
  (aL:(1:ℚ)<=C_per_d)
  (aV:((2*N_eff*N * 4:ℕ):ℚ) / (M₀ : ℚ)+(N:ℚ)<=C_per_d)
  (am:(q₀ : ℚ)*((((N - wY:ℕ):ℚ) / ((A - wY:ℕ):ℚ))+((N - wY - 1:ℕ):ℚ))<=C_per_h)
  (a_:((2*N_eff*N * (2*q₀ + 2):ℕ):ℚ) / (M₀ : ℚ)<=C_per_h) :
  (S.card:ℚ)<=C_per_d*(d:ℚ)+4*(a8:ℚ)*(d:ℚ)+C_per_h*(a8:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q a9 S P Aset with
 | ind h ih =>
  subst heq
  by_cases hsmall:R.natDegree<=h₀
  · have hH:∀ j a,((R.coeff j).coeff a).natDegree<=d:=
     uwg R q d aR
    have bx:=un4 u₀ u₁ q hq R R.natDegree d aD.ne_zero le_rfl hH
     S P Aset hP ab ao (fun z hz i hi => (ak z hz i).mp hi) be
    have aS:max (d:ℚ) (uhQ q R.natDegree d)<=
      C_per_d*(d:ℚ)+4*(a8:ℚ)*(d:ℚ)+C_per_h*(a8:ℚ):=by
     apply max_le
     · have h1:(0:ℚ)<=4*(a8:ℚ)*(d:ℚ):=by positivity
       have h2:(0:ℚ)<=C_per_h*(a8:ℚ):=by
        have:(0:ℚ)<=C_per_h:=le_trans (by positivity) am
        positivity
       nlinarith only [aL,h1,h2,show (0:ℚ)<=(d:ℚ) by positivity]
     · unfold uhQ
       dsimp only
       have ap:(q:ℚ)*(R.natDegree:ℚ)=(q₀ : ℚ)*(a8:ℚ):=by exact_mod_cast av
       have aK:(R.natDegree:ℚ)<=(h₀ : ℚ):=by exact_mod_cast hsmall
       have aM:((R.natDegree - (2*wY+1):ℕ):ℚ)<=((h₀ - (2*wY+1):ℕ):ℚ):=by
        exact_mod_cast Nat.sub_le_sub_right hsmall (2*wY+1)
       have aF:(0:ℚ)<=((N - wY:ℕ):ℚ) / ((A - wY:ℕ):ℚ):=by positivity
       have aN:(1:ℚ)<=2*(wY:ℚ) - 1:=by dsimp [wY];norm_num
       have aO:1+(2*(wY:ℚ) - 1)*(2*(R.natDegree:ℚ) - 1) +
         2*((R.natDegree - (2*wY+1):ℕ):ℚ)<=
         1+(2*(wY:ℚ) - 1)*(2*(h₀ : ℚ) - 1)+2*((h₀ - (2*wY+1):ℕ):ℚ):=by
        nlinarith only [aK,aM,aN]
       have aA:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
       have aG:(0:ℚ)<=(a8:ℚ):=Nat.cast_nonneg a8
       have aY:=mul_le_mul_of_nonneg_left aO (mul_nonneg aF aA)
       rw [ap,mul_right_comm (q:ℚ) ((N - wY - 1:ℕ):ℚ) (R.natDegree:ℚ),ap]
       nlinarith only [aI,am,aK,aY,aA,aG,
        show (0:ℚ)<=4*(a8:ℚ)*(d:ℚ) by positivity]
    exact bx.trans aS
  · have bu:h₀ + 1<=R.natDegree:=by omega
    by_cases hY:Polynomial.derivative R=0
    · by_cases hX:unf.dXPoly R=0
      · let T:=kzZ R
        have al:kzV T=R:=kAh R hY hX
        have aX:Irreducible T:=kAk R aD hY hX
        have hdeg:R.natDegree=T.natDegree*2:=by rw [← al,kA8]
        have bm:1<=T.natDegree:=by omega
        have bt:T.natDegree < R.natDegree:=by omega
        have aq:wd R wY=2*wd T wY:=by
         rw [← al,k3M T aX.ne_zero wY]
        let S':=S.image (kzY:Fld->Fld)
        let P' : Fld->Fld[X]:=fun t => P (t ^ 2)
        let A' : Fld->Finset Idx:=fun t => Aset (t ^ 2)
        have aC:∀ t ∈ S',t ^ 2 ∈ S:=by
         intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
        have aW:S'.card=S.card:=Finset.card_image_of_injective S kAi
        have bD:WtLE 0 (2*q) 1 d T:=k3N T q d (by rwa [al])
        have hF' : 2*T.natDegree*wd T wY < Fintype.card Fld:=
         (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
        have b9:∀ i,Polynomial.expand Fld 2 (linePow u₀ u₁ q i)=linePow u₀ u₁ (2*q) i:=
         kdT u₀ u₁ q
        have hm:∀ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) =
          2*lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
         intro i;rw [← al,k3I T aX.ne_zero,b9]
        have aw' : (urs.k3F T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q))).card < A:=by
         have b7:urs.k3F R BinaryIRSProfile.domain (linePow u₀ u₁ q) =
           urs.k3F T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)):=by
          rw [← al,uAoL.k3Z T aX.ne_zero]
          simp only [b9]
         exact b7 ▸ aw
        have hprofile' : ((2*a9:ℕ):ℤ)*(2*(T.natDegree:ℤ)*wd T wY - T.natDegree ^ 2*wY -
          (∑ i,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):ℤ) ^ 2))<=
          ((2*a9:ℕ):ℤ)*P₀ * T.natDegree ^ 2+2*(Δ_prof:ℤ)*T.natDegree:=by
         rw [hdeg,aq] at hprofile
         simp_rw [hm,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at hprofile
         rw [← Finset.mul_sum] at hprofile
         push_cast at hprofile ⊢
         linarith only [hprofile]
        have ab' : ∀ t ∈ S',triEval T t (P' t)=0:=by
         intro t ht
         have hc:=ab _ (aC t ht)
         rw [← al] at hc
         exact eq_zero_of_pow_eq_zero ((kAj T t (P' t)).symm.trans hc)
        have ak' : ∀ t ∈ S',∀ i,i ∈ A' t ↔
          (P' t).eval (BinaryIRSProfile.domain i)=u₀ i+t ^ (2*q)*u₁ i:=by
         intro t ht i
         have bH:=ak _ (aC t ht) i
         rwa [show (t ^ 2) ^ q=t ^ (2*q) by rw [← pow_mul]] at bH
        have aj' : ∀ t ∈ S',
          k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=
           ((A' t).card:ℤ) - wY\/
          k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=N_eff:=by
         intro t ht
         have bI:=aC t ht
         let sumT:ℤ := ∑ i ∈ A' t,((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i) - 1:ℕ):ℤ)
         let sumR:ℤ := ∑ i ∈ A' t,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) - 1:ℕ):ℤ)
         have hsum_rel:sumR<=2*sumT+(A' t).card:=by
          have bG:∀ i ∈ A' t,
            ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) - 1:ℕ):ℤ)<=
            2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i) - 1:ℕ):ℤ)+1:=by
           intro i _;rw [hm i];omega
          calc
           sumR<= ∑ i ∈ A' t,(2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i) - 1:ℕ):ℤ)+1):=
             Finset.sum_le_sum bG
           _=2*sumT+(A' t).card:=by
             rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
         by_cases hcase:(wd T wY:ℤ) - sumT<=(A' t).card
         · left;change (wd T wY:ℤ) - wY - sumT<=_;linarith
         · have aB:k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=
            k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset (t ^ 2)) (wd R wY) wY:=by
            change (wd T wY:ℤ) - wY - sumT<=(wd R wY:ℤ) - wY - sumR
            have bA:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast aq
            linarith
           rcases aj (t ^ 2) bI with h1|h2
           · left;exact aB.trans h1
           · right;exact aB.trans h2
        have ai' : Δ_prof=0\/ ∀ t ∈ S',
          (Δ_prof:ℤ)<=((2*a9:ℕ):ℤ)*((wd T wY:ℤ) -
           (∑ i ∈ A' t,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):ℤ)) +
           ((A' t).card - (A:ℤ))):=by
         rcases ai with rfl|hld
         · exact Or.inl rfl
         · right;intro t ht
           have aT:=hld (t ^ 2) (aC t ht)
           have bA:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast aq
           have bL:(∑ i ∈ A' t,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) =
             2*(∑ i ∈ A' t,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):ℤ)):=by
            simp_rw [hm,Nat.cast_mul,Nat.cast_ofNat];rw [← Finset.mul_sum]
           have bo:(0:ℤ)<=((A' t).card:ℤ) - A:=by
            have:(A:ℤ)<=(A' t).card:=by exact_mod_cast ao _ (aC t ht)
            linarith
           have aJ:(0:ℤ)<=a9:=Nat.cast_nonneg a9
           change (Δ_prof:ℤ)<=(a9:ℤ)*((wd R wY:ℤ) -
             (∑ i ∈ A' t,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
             ((A' t).card - (A:ℤ))) at aT
           rw [bA,bL] at aT
           push_cast
           nlinarith only [aT,bo,aJ]
        have bE:=ih T.natDegree bt T aX bm (2*q) (2*a9) (by omega) (by omega)
         (by rw [← av,hdeg];ring) (by omega) bD hF' aw' hprofile'
         S' P' A' (fun t ht => hP _ (aC t ht)) ab' (fun t ht => ao _ (aC t ht))
         ak' (fun t ht => be _ (aC t ht)) aj' ai' rfl
        rwa [aW] at bE
      · have hc:=unf.kGs R aD (by omega) hY hX (wd R wY)
         (uoN.u32 R wY) hF S P ab
        have bF:=uAQ1.k3O R aD.ne_zero q d (by omega) aR
        have hm:S.card<=4*a8*d:=by nlinarith only [hc,bF,aU]
        have h1:(0:ℚ)<=C_per_d*(d:ℚ):=mul_nonneg (le_trans (by norm_num) aL) (Nat.cast_nonneg _)
        have h2:(0:ℚ)<=C_per_h*(a8:ℚ):=mul_nonneg (le_trans (by positivity) am) (Nat.cast_nonneg _)
        have bK:(S.card:ℚ)<=4*(a8:ℚ)*(d:ℚ):=by exact_mod_cast hm
        linarith only [bK,h1,h2]
    · have bM:2<=R.natDegree:=by omega
      have aQ' : 2*(A - wY)<=M₀ * R.natDegree:=aQ.trans (Nat.mul_le_mul_left M₀ bu)
      have hc:=zAa R aD bM hY (wd R wY) q d Δ Δ_prof a9 P₀ M₀ N_eff
       (by omega) bj hΔ_le le_rfl aR hF (linePow u₀ u₁ q) (ugF u₀ u₁ q)
       bJ aH bl aQ' hprofile aw S P Aset hP ab ao
       (fun z hz i => by rw [udz];exact ak z hz i) aj ai
      have ba:(0:ℚ) < (M₀ : ℚ):=by exact_mod_cast aH
      have bf:(M₀ : ℚ)*(S.card:ℚ)<=
        (2*N_eff*N:ℕ)*(4*(d:ℚ)+2*(q:ℚ)*(R.natDegree:ℚ)+2) +
        (M₀ : ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
       have hc' : ((M₀ * S.card:ℕ):ℚ)<=
         ((2*N_eff*N * (4*d+2*q * R.natDegree+2)+M₀ * (N*d+2*R.natDegree*d):ℕ):ℚ):=by
        exact_mod_cast hc
       push_cast at hc' ⊢;linarith only [hc']
      have ap:(q:ℚ)*(R.natDegree:ℚ)=(q₀ : ℚ)*(a8:ℚ):=by exact_mod_cast av
      have aP:(1:ℚ)<=(a8:ℚ):=by exact_mod_cast (le_trans hh aU)
      have aZ:(R.natDegree:ℚ)<=(a8:ℚ):=by exact_mod_cast aU
      have hdiv:(S.card:ℚ)<=
        (((2*N_eff*N * 4:ℕ):ℚ) / (M₀ : ℚ)+(N:ℚ))*(d:ℚ) +
        2*(R.natDegree:ℚ)*(d:ℚ) +
        (((2*N_eff*N * (2*q₀ + 2):ℕ):ℚ) / (M₀ : ℚ))*(a8:ℚ):=by
       refine le_of_mul_le_mul_left ?_ ba
       have bC:(0:ℚ)<=2*((2*N_eff*N:ℕ):ℚ):=by positivity
       have bB:=mul_le_mul_of_nonneg_left aP bC
       field_simp [ba.ne']
       push_cast at bf bB ⊢
       rw [mul_assoc (2:ℚ) (q:ℚ) (R.natDegree:ℚ),ap] at bf
       linarith only [bf,bB]
      have aA:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
      have aG:(0:ℚ)<=(a8:ℚ):=Nat.cast_nonneg a8
      nlinarith only [hdiv,aV,a_,aZ,aA,aG]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zAd
  (u₀ u₁:Idx->Fld) (q₀ a8 h₀ d Δ N_eff:ℕ)
  (hq₀:1<=q₀) (hh₀:1<=h₀)
  (aW:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (R:Tri) (aq:Irreducible R) (hh:1<=R.natDegree)
  (q:ℕ) (hq:1<=q) (am:q*R.natDegree=q₀*a8) (aN:R.natDegree<=a8)
  (aK:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*wd R wY<Fintype.card Fld)
  (hβ:10000*R.natDegree<=R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (a9: ∀ z∈S,triEval R z (P z)=0)
  (av: ∀ z∈S,A<=(Aset z).card)
  (ai: ∀ z∈S,∀ i∈Aset z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (aU: ∀ z∈S,ufs u₀ u₁ (Aset z))
  (ab: ∀ z∈S,
   k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY<=
    ((Aset z).card:ℤ)-wY\/
   k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY<=N_eff)
  (C_per_d C_per_h:ℚ)
  (aD:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))<=C_per_d)
  (aG:(1:ℚ)<=C_per_d)
  (aT:((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)<=C_per_d)
  (ak:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=C_per_h)
  (aP:((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)<=C_per_h):
  (S.card:ℚ)<=C_per_d*(d:ℚ)+4*(a8:ℚ)*(d:ℚ)+C_per_h*(a8:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q S P Aset with
 | ind h ih=>
  subst heq
  by_cases hsmall:R.natDegree<=h₀
  ·have hH: ∀ j a,((R.coeff j).coeff a).natDegree<=d:=
    uwg R q d aK
   have a_:=un4 u₀ u₁ q hq R R.natDegree d aq.ne_zero le_rfl hH
    S P Aset hP a9 av ai aU
   have aM:max (d:ℚ) (uhQ q R.natDegree d)<=
     C_per_d*(d:ℚ)+4*(a8:ℚ)*(d:ℚ)+C_per_h*(a8:ℚ):=by
    apply max_le
    ·have h1:(0:ℚ)<=4*(a8:ℚ)*(d:ℚ):=by positivity
     have h2:(0:ℚ)<=C_per_h*(a8:ℚ):=mul_nonneg (le_trans (by positivity) ak) (Nat.cast_nonneg _)
     nlinarith only[aG,h1,h2,show (0:ℚ)<=(d:ℚ) by positivity]
    ·unfold uhQ
     dsimp only
     have al:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(a8:ℚ):=by exact_mod_cast am
     have aF:(R.natDegree:ℚ)<=(h₀:ℚ):=by exact_mod_cast hsmall
     have aH:((R.natDegree-(2*wY+1):ℕ):ℚ)<=((h₀-(2*wY+1):ℕ):ℚ):=by
      exact_mod_cast Nat.sub_le_sub_right hsmall (2*wY+1)
     have aw:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
     have aI:(1:ℚ)<=2*(wY:ℚ)-1:=by dsimp[wY];norm_num
     have aJ:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
       2*((R.natDegree-(2*wY+1):ℕ):ℚ)<=
       1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
      nlinarith only[aF,aH,aI]
     have ao:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
     have aA:(0:ℚ)<=(a8:ℚ):=Nat.cast_nonneg a8
     have aR:=mul_le_mul_of_nonneg_left aJ (mul_nonneg aw ao)
     rw[al,mul_right_comm (q:ℚ) ((N-wY-1:ℕ):ℚ) (R.natDegree:ℚ),al]
     nlinarith only[aD,ak,aF,aR,ao,aA,
      show (0:ℚ)<=4*(a8:ℚ)*(d:ℚ) by positivity]
   exact a_.trans aM
  ·by_cases hY:Polynomial.derivative R=0
   ·by_cases hX:unf.dXPoly R=0
    ·let T:=kzZ R
     have aj:kzV T=R:=kAh R hY hX
     have aV:Irreducible T:=kAk R aq hY hX
     have hdeg:R.natDegree=T.natDegree*2:=by rw[← aj,kA8]
     have aX:1<=T.natDegree:=by omega
     have aZ:T.natDegree<R.natDegree:=by omega
     have aQ:wd R wY=2*wd T wY:=by
      rw[← aj,k3M T aV.ne_zero wY]
     let S':=S.image (kzY:Fld->Fld)
     let P':Fld->Fld[X]:=fun t=> P (t^2)
     let A':Fld->Finset Idx:=fun t=> Aset (t^2)
     have aC: ∀ t∈S',t^2∈S:=by
      intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
     have aO:S'.card=S.card:=Finset.card_image_of_injective S kAi
     have be:WtLE 0 (2*q) 1 d T:=k3N T q d (by rwa [aj])
     have hF':2*T.natDegree*wd T wY<Fintype.card Fld:=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
     have b9: ∀ i,Polynomial.expand Fld 2 (linePow u₀ u₁ q i)=linePow u₀ u₁ (2*q) i:=
      kdT u₀ u₁ q
     have hm: ∀ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) =
       2*lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
      intro i;rw[← aj,k3I T aV.ne_zero,b9]
     have hβ':10000*T.natDegree<=T.natDegree*A -
       ∑ i,lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
      simp_rw[hm] at hβ
      rw[← Finset.mul_sum,hdeg,show T.natDegree*2*A=2*(T.natDegree*A) by ring,
       ← Nat.mul_sub_left_distrib] at hβ
      omega
     have a9': ∀ t∈S',triEval T t (P' t)=0:=by
      intro t ht;have hc:=a9 _ (aC t ht);rw[← aj] at hc
      exact eq_zero_of_pow_eq_zero ((kAj T t (P' t)).symm.trans hc)
     have ai': ∀ t∈S',∀ i∈A' t,
       (P' t).eval (BinaryIRSProfile.domain i)=u₀ i+t^(2*q)*u₁ i:=by
      intro t ht i hi
      have bm:=ai _ (aC t ht) i hi
      rwa [show (t^2)^q=t^(2*q) by rw[← pow_mul]] at bm
     have ab': ∀ t∈S',
       k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=
        ((A' t).card:ℤ)-wY\/
       k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=N_eff:=by
      intro t ht
      have bo:=aC t ht
      let sumT:ℤ:= ∑ i∈A' t,((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)
      let sumR:ℤ:= ∑ i∈A' t,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ)
      have hsum_rel:sumR<=2*sumT+(A' t).card:=by
       have bl: ∀ i∈A' t,
         ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ)<=
         2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1:=by
        intro i _;rw[hm i];omega
       calc
        sumR<= ∑ i∈A' t,(2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1):=
          Finset.sum_le_sum bl
        _=2*sumT+(A' t).card:=by
          rw[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
      by_cases hcase:(wd T wY:ℤ)-sumT<=(A' t).card
      ·left;change (wd T wY:ℤ)-wY-sumT<=_;linarith
      ·have ap:k3C T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=
         k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset (t^2)) (wd R wY) wY:=by
        change (wd T wY:ℤ)-wY-sumT<=(wd R wY:ℤ)-wY-sumR
        have hw2:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast aQ
        linarith
       rcases ab (t^2) bo with h1|h2
       ·left;exact ap.trans h1
       ·right;exact ap.trans h2
     have bf:=ih T.natDegree aZ T aV aX (2*q) (by omega)
      (by rw[← am,hdeg];ring) (by omega) be hF' hβ'
      S' P' A' (fun t ht=> hP _ (aC t ht)) a9' (fun t ht=> av _ (aC t ht))
      ai' (fun t ht=> aU _ (aC t ht)) ab' rfl
     rwa [aO] at bf
    ·have hc:=unf.kGs R aq (by omega) hY hX (wd R wY)
      (uoN.u32 R wY) hF S P a9
     have bj:=uAQ1.k3O R aq.ne_zero q d (by omega) aK
     have hm:S.card<=4*a8*d:=by nlinarith only[hc,bj,aN]
     have h1:(0:ℚ)<=C_per_d*(d:ℚ):=mul_nonneg (le_trans (by norm_num) aG) (Nat.cast_nonneg _)
     have h2:(0:ℚ)<=C_per_h*(a8:ℚ):=mul_nonneg (le_trans (by positivity) ak) (Nat.cast_nonneg _)
     have bq:(S.card:ℚ)<=4*(a8:ℚ)*(d:ℚ):=by exact_mod_cast hm
     linarith only[bq,h1,h2]
   ·let β:=R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
    have hβpos:0<β:=by dsimp[β];omega
    have hβeq:(∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))+β=R.natDegree*A:=by
     dsimp[β] at hβpos ⊢;omega
    have hc:=zAb R aq hh hY (wd R wY) q d Δ N_eff β (by omega) le_rfl aK hF
     aW hβ (linePow u₀ u₁ q) (ugF u₀ u₁ q) hβeq S P Aset hP a9 av
     (fun z hz i hi=> by rw[udz];exact ai z hz i hi) ab
    have b7:(10000^2:ℚ)*(S.card:ℚ)<=
      (2*N_eff:ℕ)*(8*(N:ℚ)*(d:ℚ)+10000*(4*(q:ℚ)*(R.natDegree:ℚ)+1)) +
      (10000^2:ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
     have hc':((10000^2*S.card:ℕ):ℚ)<=
       ((2*N_eff*(8*N*d+10000*(4*q*R.natDegree+1)) +
        10000^2*(N*d+2*R.natDegree*d):ℕ):ℚ):=by exact_mod_cast hc
     push_cast at hc' ⊢;linarith only[hc']
    have al:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(a8:ℚ):=by exact_mod_cast am
    have aL:(1:ℚ)<=(a8:ℚ):=by exact_mod_cast (le_trans hh aN)
    have aS:(R.natDegree:ℚ)<=(a8:ℚ):=by exact_mod_cast aN
    have hdiv:(S.card:ℚ)<=
      (((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ))*(d:ℚ) +
      2*(R.natDegree:ℚ)*(d:ℚ) +
      (((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ))*(a8:ℚ):=by
     have aB:(0:ℚ)<(10000^2:ℚ):=by norm_num
     refine le_of_mul_le_mul_left ?_ aB
     have ba:(0:ℚ)<=(N_eff:ℚ):=Nat.cast_nonneg N_eff
     field_simp[aB.ne']
     push_cast at b7 ⊢
     nlinarith only[b7,al,aL,ba]
    have ao:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
    have aA:(0:ℚ)<=(a8:ℚ):=Nat.cast_nonneg a8
    nlinarith only[hdiv,aT,aP,aS,ao,aA]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma zAe (Φ:Tri) (hΦ:Φ≠0) (H:ℕ)
  (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H) (S:Finset Fld):
  (YQH Φ S).card<=H:=by
 classical
 have hj:Φ.coeff Φ.natDegree≠0:=leadingCoeff_ne_zero.mpr hΦ
 let j:=Φ.natDegree
 let a:=(Φ.coeff j).natDegree
 have ha:(Φ.coeff j).coeff a≠0:=leadingCoeff_ne_zero.mpr hj
 have hsub:YQH Φ S ⊆ ((Φ.coeff j).coeff a).roots.toFinset:=by
  intro z hz
  rw[YQH,Finset.mem_filter] at hz
  rw[Multiset.mem_toFinset,mem_roots ha,IsRoot.def]
  have hc:=congrArg (fun p:Polynomial (Polynomial Fld)=> (p.coeff j).coeff a) hz.2
  simpa [YQA] using hc
 calc
  (YQH Φ S).card<=((Φ.coeff j).coeff a).roots.toFinset.card:=Finset.card_le_card hsub
  _<=((Φ.coeff j).coeff a).roots.card:=Multiset.toFinset_card_le _
  _<=((Φ.coeff j).coeff a).natDegree:=card_roots' _
  _<=H:=hH j a
lemma zAf (R:Tri) (q₀:ℕ):WtLE 0 q₀ 1 (yzd R q₀) R:=by
 intro a b l hl
 have a8:R.coeff b≠0:=fun h=> hl (by simp[c3,h])
 have ha0:(R.coeff b).coeff a≠0:=fun h=> hl (by simp[c3,h])
 have h1:l<=((R.coeff b).coeff a).natDegree:=le_natDegree_of_ne_zero (by simpa [c3] using hl)
 have h2:((R.coeff b).coeff a).natDegree<=Polynomial.Bivariate.degreeX (R.coeff b):=
  Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a
 have h3:=ucT.YZ.ukg R q₀ b a8
 omega
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem zAg
  (Φ R:Tri) (hΦ:Φ≠0) (hR:R∈factors Φ) (q₀:ℕ) (u₀ u₁:Idx->Fld)
  (m Δ_max:ℕ) (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (aq: ∀ z∈S,A<=(Az z).card)
  (al: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hΦgap: ∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(A:ℤ))<=Δ_max)
  (aH: ∀ a Q'',Φ=R^a*Q''-> ¬ R∣Q''->a<=2*m):
  ∀ z∈YQD Φ S P R,
   ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    ((Az z).card-(A:ℤ))<=Δ_max:=by
 classical
 intro z hz
 rw[YQD,Finset.mem_filter] at hz
 obtain ⟨aj,_,hRz,ai⟩:=hz
 have ap:Irreducible R:=
  (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp hR)).irreducible
 obtain ⟨a,Q'',a8,hΦeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) hΦ ap
 have am:R≠0:=ap.ne_zero
 have hQ''0:Q''≠0:=by rintro rfl;exact hΦ (by rw[hΦeq,mul_zero])
 have aB:1<=a:=by
  by_contra h0;have aI:a=0:=by omega
  subst aI;rw[pow_zero,one_mul] at hΦeq
  exact a8 (hΦeq ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hR))
 have aA:a<=2*m:=aH a Q'' hΦeq a8
 have hQ''ne:triEval Q'' z (P z)≠0:=by
  intro h0
  obtain ⟨R',hR'mem,hR'0⟩:=YR7 Q'' hQ''0 z (P z) h0
  have hR'irr:Irreducible R':=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R' hR'mem).irreducible
  have aC:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri) hR'mem
  obtain ⟨q',hq'mem,hR'q'⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (α:=Tri)
   hΦ hR'irr (hΦeq ▸ dvd_mul_of_dvd_right aC (R^a))
  have hq'0:triEval q' z (P z)=0:=by
   obtain ⟨u,hu⟩:=hR'q'
   rw[← hu]
   exact (uiw.u89 z (P z) R' u).trans (by rw[hR'0,zero_mul])
  have aG:=ai q' (Multiset.mem_toFinset.mpr hq'mem) hq'0
  subst aG
  exact a8 (hR'q'.symm.dvd.trans aC)
 have av: ∀ i∈Az z,
   lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)<=
    (triEval Q'' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=fun i hi=>
  YQL Q'' (BinaryIRSProfile.domain i) z (linePow u₀ u₁ q₀ i) (P z) _
   ((YQC hQ''0 _ _ _).mpr le_rfl) (by rw[udz];exact al z aj i hi) hQ''ne
 have hsumQ'': ∑ i∈Az z,lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)<=wd Q'' wY:=
  (Finset.sum_le_sum av).trans ((uzU _ _ (Az z)).trans
   (YR6 Q'' z (P z) wY (hP z aj)))
 have ao:wd Φ wY=a*wd R wY+wd Q'' wY:=by
  rw[hΦeq,ucT.Weighted.uwM _ _ _ (pow_ne_zero a am) hQ''0,
   YQZ R am]
 have a9: ∀ i,lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) =
   a*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) +
    lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):=by
  intro i;rw[hΦeq,u7g (pow_ne_zero a am) hQ''0,YQK am]
 have ab:=hΦgap z aj
 simp_rw[a9,Nat.cast_add,Nat.cast_mul] at ab
 rw[Finset.sum_add_distrib,← Finset.mul_sum] at ab
 have aJ:(wd Φ wY:ℤ)=a*wd R wY+wd Q'' wY:=by exact_mod_cast ao
 have hQ''Z:(∑ i∈Az z,(lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ))<=wd Q'' wY:=by
  exact_mod_cast hsumQ''
 have ak:(A:ℤ)<=(Az z).card:=by exact_mod_cast aq z aj
 have aD:(1:ℤ)<=a:=by exact_mod_cast aB
 have aF:(a:ℤ)<=2*m:=by exact_mod_cast aA
 have aw:(a:ℤ)*(((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
   ((Az z).card-(A:ℤ)))<=Δ_max:=by
  nlinarith only[ab,aJ,hQ''Z,ak,aF]
 have hΔnn:(0:ℤ)<=Δ_max:=Nat.cast_nonneg Δ_max
 nlinarith only[aw,aD,hΔnn]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
theorem Ke2
  (u₀ u₁:Idx->Fld) (q₀:ℕ) (hq₀:q₀=1\/q₀=2)
  (Φ:Tri) (B H W_Φ m Δ_max:ℕ)
  (hΦ:Φ≠0) (hB:Φ.natDegree<=B)
  (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (hWΦ:wd Φ wY<=W_Φ)
  (hFΦ:2*B*W_Φ<Fintype.card Fld)
  (bA:(4*W_Φ/wY+B)*(4*W_Φ)<Fintype.card Fld)
  (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (bO: ∀ z∈S,triEval Φ z (P z)=0)
  (aj: ∀ z∈S,A<=(Az z).card)
  (ab: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (aG: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hΦgap: ∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(A:ℤ))<=Δ_max)
  (h₀ q_aux slack P₀ M₀ N_eff:ℕ)
  (hh₀:1<=h₀) (aY:1<=q_aux) (aO:0<M₀)
  (bM:B<=2*m*(h₀+1))
  (hC0_h:A+4*Δ_max+1<=4*(h₀+1)*wY)
  (bo:4*B<=q_aux)
  (a_:(4*W_Φ/wY)*(8*N)<=q_aux*slack)
  (hP₀:8*(wY:ℤ)*slack*(h₀+1:ℤ)^2 +
   16*(wY:ℤ)*((A:ℤ)-wY+10000)*(h₀+1:ℤ)+((wY:ℤ)+2)^2<=
   64*(wY:ℤ)*P₀*(h₀+1:ℤ)^2)
  (cj:(M₀:ℤ)+P₀=(A:ℤ)-wY)
  (aD:(N_eff:ℤ)=(A:ℤ)-wY+Δ_max)
  (C_per_d C_per_h:ℚ)
  (dM:2*N_eff<=M₀*(h₀+1)\/
   (2*(A-wY)<=M₀*(h₀+1)/\
    (2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
     (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ)) +
     ((max (4*W_Φ/wY) (4*B):ℕ):ℚ)<=C_per_d/\
    (1:ℚ)+((max (4*W_Φ/wY) (4*B):ℕ):ℚ)<=C_per_d/\
    ((2*N_eff*N*4:ℕ):ℚ)/(M₀:ℚ)+(N:ℚ)+((max (4*W_Φ/wY) (4*B):ℕ):ℚ)<=C_per_d/\
    (q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ)) +
     (q₀:ℚ)*((q_aux:ℚ)+(4*W_Φ/wY:ℕ))<=C_per_h/\
    ((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(M₀:ℚ)+(q₀:ℚ)*((q_aux:ℚ)+(4*W_Φ/wY:ℕ))<=C_per_h))
  (ap:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))<=C_per_d)
  (aT:(208984:ℚ)<=C_per_d)
  (aK:((2*N_eff*N*4:ℕ):ℚ)/(M₀:ℚ)+(N:ℚ)<=C_per_d)
  (bV:((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)<=C_per_d)
  (bG:(q₀:ℚ)*((q_aux:ℚ)+(4*W_Φ/wY:ℕ))<=C_per_h)
  (a9:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=C_per_h)
  (aZ:((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(M₀:ℚ)<=C_per_h)
  (bJ:((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)<=C_per_h):
  let D_tot:ℚ:=(H:ℚ)+(q₀:ℚ)*(B:ℚ)
  (S.card:ℚ)<=C_per_d*D_tot +
   (max (4*W_Φ/wY:ℕ) (4*B)+B:ℚ)*D_tot+C_per_h*(B:ℚ)+(H:ℚ):=by
 classical
 have hq₀pos:1<=q₀:=by rcases hq₀ with rfl|rfl<;>omega
 have al:(1:ℚ)<=C_per_d:=le_trans (by norm_num) aT
 have cg:=YRb Φ hΦ S P bO
 have dH:=zAe Φ hΦ H hH S
 have hΦ_yz:yzd Φ q₀<=H+q₀*B:=by
  unfold ucT.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have dI:j<=B:=(Polynomial.le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans hB
  have hdX:Polynomial.Bivariate.degreeX (Φ.coeff j)<=H:=by
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le;intro a _;exact hH j a
  have hqj:=Nat.mul_le_mul_left q₀ dI
  omega
 have hΦ_yz1:yzd Φ 1<=H+q₀*B:=by
  have bD:yzd Φ 1<=yzd Φ q₀:=by
   change Φ.support.sup _<=yzd Φ q₀
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (Φ.coeff j)+1*j
     <=Polynomial.Bivariate.degreeX (Φ.coeff j)+q₀*j:=by rcases hq₀ with rfl|rfl<;>omega
    _<=yzd Φ q₀:=ucT.YZ.ukg Φ q₀ j (mem_support_iff.mp hj)
  exact bD.trans hΦ_yz
 have cy:(YQE Φ S P).card<=B*(H+q₀*B):=by
  have hF':2*Φ.natDegree*wd Φ wY<Fintype.card Fld:=
   (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB) hWΦ).trans_lt hFΦ
  exact (uoN.kGu Φ hΦ wY hF' S P).trans
   (Nat.mul_le_mul hB hΦ_yz1)
 let M_B:ℕ:=max (4*W_Φ/wY) (4*B)
 have cW: ∀ R∈factors Φ,
   ((YQD Φ S P R).card:ℚ)<=
    C_per_d*(yzd R q₀:ℚ)+(M_B:ℚ)*(yzd R q₀:ℚ)+C_per_h*(R.natDegree:ℚ):=by
  intro R hR
  have ak:Irreducible R:=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp hR)).irreducible
  have bK:R≠0:=ak.ne_zero
  have ci:R∣Φ:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hR)
  by_cases hdeg0:R.natDegree=0
  ·rw[YRc Φ S P R hR hdeg0];simp
   have:(0:ℚ)<=C_per_d:=le_trans (by norm_num) al
   have:(0:ℚ)<=C_per_h:=le_trans (by positivity) a9
   positivity
  have ai:1<=R.natDegree:=by omega
  have aA:R.natDegree<=B:=(Polynomial.natDegree_le_of_dvd ci hΦ).trans hB
  have aP:wd R wY<=W_Φ:=by
   obtain ⟨C,hC⟩:=ci
   have be:C≠0:=by rintro rfl;exact hΦ (by simpa using hC)
   have hmul:=ucT.Weighted.uwM R C wY bK be
   rw[← hC] at hmul
   omega
  have aF:WtLE 0 q₀ 1 (yzd R q₀) R:=zAf R q₀
  have cQ:yzd R 1<=yzd R q₀:=by
   change R.support.sup _<=yzd R q₀
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (R.coeff j)+1*j
     <=Polynomial.Bivariate.degreeX (R.coeff j)+q₀*j:=by rcases hq₀ with rfl|rfl<;>omega
    _<=yzd R q₀:=ucT.YZ.ukg R q₀ j (mem_support_iff.mp hj)
  let Vs:=YQD Φ S P R
  have a8: ∀ z∈Vs,z∈S:=fun z hz=> (Finset.mem_filter.mp hz).1
  have aC: ∀ z∈Vs,triEval R z (P z)=0:=fun z hz=> (Finset.mem_filter.mp hz).2.2.1
  by_cases hsmall:R.natDegree<=h₀
  ·
   have dD: ∀ j a,((R.coeff j).coeff a).natDegree<=yzd R q₀:=
    uwg R q₀ (yzd R q₀) aF
   have di:=un4 u₀ u₁ q₀ hq₀pos R R.natDegree (yzd R q₀) bK le_rfl dD
    Vs P Az (fun z hz=> hP z (a8 z hz)) aC (fun z hz=> aj z (a8 z hz))
    (fun z hz i hi=> (ab z (a8 z hz) i).mp hi) (fun z hz=> aG z (a8 z hz))
   refine di.trans (max_le ?_ ?_)
   ·have h1:(0:ℚ)<=(M_B:ℚ)*(yzd R q₀:ℚ):=by positivity
    have h2:(0:ℚ)<=C_per_h*(R.natDegree:ℚ):=
     mul_nonneg (le_trans (by positivity) a9) (Nat.cast_nonneg _)
    nlinarith only[al,h1,h2,show (0:ℚ)<=(yzd R q₀:ℚ) by positivity]
   ·unfold uhQ
    dsimp only
    have bq:(R.natDegree:ℚ)<=(h₀:ℚ):=by exact_mod_cast hsmall
    have bj:((R.natDegree-(2*wY+1):ℕ):ℚ)<=((h₀-(2*wY+1):ℕ):ℚ):=by
     exact_mod_cast Nat.sub_le_sub_right hsmall (2*wY+1)
    have aS:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
    have bl:(1:ℚ)<=2*(wY:ℚ)-1:=by dsimp[wY];norm_num
    have bu:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
      2*((R.natDegree-(2*wY+1):ℕ):ℚ)<=
      1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
     nlinarith only[bq,bj,bl]
    have bx:(0:ℚ)<=(yzd R q₀:ℚ):=Nat.cast_nonneg _
    have cx:(0:ℚ)<=(R.natDegree:ℚ):=Nat.cast_nonneg _
    have bP:=mul_le_mul_of_nonneg_left bu (mul_nonneg aS bx)
    nlinarith only[ap,a9,bq,bP,bx,cx,
     show (0:ℚ)<=(M_B:ℚ)*(yzd R q₀:ℚ) by positivity]
  ·
   have aV:h₀+1<=R.natDegree:=by omega
   by_cases hlight:wY+1<=(urs.k3F R BinaryIRSProfile.domain (linePow u₀ u₁ q₀)).card
   ·have hl:=zA4 ak ai q₀ (yzd R q₀) hq₀ aF u₀ u₁ Vs P Az
     (fun z hz=> hP z (a8 z hz)) aC
     (fun z hz=> ab z (a8 z hz)) (fun z hz=> aG z (a8 z hz)) hlight
    have dL:(Vs.card:ℚ)<=(N:ℚ)*(yzd R q₀:ℚ):=by exact_mod_cast hl
    have boundN:(N:ℚ)<=C_per_d:=(le_add_of_nonneg_left (by positivity)).trans aK
    have nn:(0:ℚ)<=C_per_h:=le_trans (by positivity) a9
    exact (dL.trans (mul_le_mul_of_nonneg_right boundN (Nat.cast_nonneg _))).trans
     ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
   ·have aB:(urs.k3F R BinaryIRSProfile.domain (linePow u₀ u₁ q₀)).card<A:=
     lt_of_lt_of_le (lt_of_not_ge hlight) (by norm_num[A,wY])
    have aW: ∀ z∈Vs,
      ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
       ((Az z).card-(A:ℤ))<=Δ_max:=
     zAg Φ R hΦ hR q₀ u₀ u₁ m Δ_max S P Az hP aj
      (fun z hz i hi=> (ab z hz i).mp hi) hΦgap (fun a Q'' hΦeq _=> by
       have hQ''0:Q''≠0:=by rintro rfl;exact hΦ (by rw[hΦeq,mul_zero])
       have hd:a*R.natDegree<=Φ.natDegree:=by
        rw[hΦeq,natDegree_mul (pow_ne_zero a bK) hQ''0,natDegree_pow];omega
       have:a*(h₀+1)<=2*m*(h₀+1):=
        (Nat.mul_le_mul_left a aV).trans (hd.trans (hB.trans bM))
       exact Nat.le_of_mul_le_mul_right this (by omega))
    have ao: ∀ z∈Vs,
      k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q₀) (Az z) (wd R wY) wY<=
       ((Az z).card:ℤ)-wY\/
      k3C R BinaryIRSProfile.domain (linePow u₀ u₁ q₀) (Az z) (wd R wY) wY<=N_eff:=by
     intro z hz
     right
     have bC: ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)-(Az z).card<=
       ∑ i∈Az z,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1:ℕ):ℤ):=by
      have dK: ∀ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)-1<=
        ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1:ℕ):ℤ):=fun i _=> by omega
      calc
       _ = ∑ i∈Az z,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)-1):=by
          rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
       _<=_:=Finset.sum_le_sum dK
     have dB:=aW z hz
     change (wd R wY:ℤ)-wY-_<=_
     linarith only[bC,dB,aD]
    have bI:2*R.natDegree*wd R wY<Fintype.card Fld:=
     (Nat.mul_le_mul (Nat.mul_le_mul_left 2 aA) aP).trans_lt hFΦ
    by_cases hbias:10000*R.natDegree<=
      R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
    ·
     have dC:=zAd u₀ u₁ q₀ R.natDegree h₀ (yzd R q₀) Δ_max N_eff
      hq₀pos hh₀ aD R ak ai q₀ hq₀pos rfl le_rfl aF bI hbias Vs P Az
      (fun z hz=> hP z (a8 z hz)) aC (fun z hz=> aj z (a8 z hz))
      (fun z hz i hi=> (ab z (a8 z hz) i).mp hi) (fun z hz=> aG z (a8 z hz))
      ao C_per_d C_per_h ap al bV a9 bJ
     have aQ:(4*R.natDegree:ℚ)<=(M_B:ℚ):=by
      exact_mod_cast (Nat.mul_le_mul_left 4 aA).trans (le_max_right _ _)
     nlinarith only[dC,aQ,show (0:ℚ)<=(yzd R q₀:ℚ) by positivity]
    ·
     let W:=4*wd R wY-(A+4*Δ_max+1)
     let J:=W/wY
     let c4:= ∑ i,(4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1) *
      (4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1+1)/2
     have c9:R.natDegree*wY<=wd R wY:=by
      have:=YR5 R bK wY;rwa [mul_comm] at this
     have be:A+4*Δ_max+1<=4*wd R wY:=by
      have:4*(h₀+1)*wY<=4*wd R wY:=by nlinarith only[aV,c9]
      omega
     have hφ: ∀ i,4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1<=q_aux+J:=by
      intro i
      have hμh:=uy0 ak ai (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
      calc
       4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1
        <=4*B:=by omega
       _<=q_aux:=bo
       _<=q_aux+J:=Nat.le_add_right _ _
     have aH:J<=4*W_Φ/wY:=Nat.div_le_div_right (by dsimp[W];omega)
     by_cases hcrit:(q_aux+J)*c4<q_aux*unz.kDY W
     ·
      have bB:(J+R.natDegree)*(4*wd R wY)<Fintype.card Fld:=
       (Nat.mul_le_mul (Nat.add_le_add aH aA) (Nat.mul_le_mul_left 4 aP)).trans_lt bA
      have dj:=zA1 u₀ u₁ q₀ hq₀ ak ai
       (fun z hz=> hP z (a8 z hz)) aC (fun z hz=> aj z (a8 z hz))
       (fun z hz i hi=> (ab z (a8 z hz) i).mp hi) Δ_max aW q_aux aY be hφ hcrit bB
      have cP:J<=M_B:=aH.trans (le_max_left _ _)
      have cw:Vs.card<=M_B*yzd R q₀+R.natDegree*(q₀*(q_aux+4*W_Φ/wY)):=by
       have h1:=Nat.mul_le_mul cP cQ
       have h2:q₀*(q_aux+J-1)<=q₀*(q_aux+4*W_Φ/wY):=
        Nat.mul_le_mul_left q₀ ((Nat.sub_le _ _).trans (Nat.add_le_add_left aH q_aux))
       have h3:=Nat.mul_le_mul_left R.natDegree h2
       exact dj.trans (Nat.add_le_add h1 h3)
      have cs:(Vs.card:ℚ)<=(M_B:ℚ)*(yzd R q₀:ℚ) +
        (R.natDegree:ℚ)*((q₀:ℚ)*((q_aux:ℚ)+(4*W_Φ/wY:ℕ))):=by
       exact_mod_cast cw
      have bW:(0:ℚ)<=C_per_d*(yzd R q₀:ℚ):=
       mul_nonneg (le_trans (by norm_num) al) (Nat.cast_nonneg _)
      nlinarith only[cs,bG,bW,show (0:ℚ)<=(R.natDegree:ℚ) by positivity]
     ·
      push_neg at hcrit
      let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
      have aI:(c4:ℤ)=8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)):=by
       dsimp[c4,μ];rw[Nat.cast_sum];simp_rw[uAY5.con_term]
       rw[Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
      have hS₂:(∑ i,(μ i:ℤ)^2)<=(R.natDegree:ℤ)^2*N:=by
       calc
        _<= ∑ _:Idx,(R.natDegree:ℤ)^2:=Finset.sum_le_sum fun i _=>
          by exact_mod_cast Nat.pow_le_pow_left (uy0 ak ai _ _) 2
        _=(R.natDegree:ℤ)^2*N:=by
          rw[Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
          change ((2097152:ℕ):ℤ)*_=_;dsimp only[N];push_cast;ring
      have hS₁nn:(0:ℤ)<= ∑ i,(μ i:ℤ):=Finset.sum_nonneg (fun _ _=> Nat.cast_nonneg _)
      have aX:c4<=8*R.natDegree^2*N:=by
       exact_mod_cast (show (c4:ℤ)<=8*R.natDegree^2*N by nlinarith only[aI,hS₂,hS₁nn])
      have cm:J*c4<=q_aux*(slack*R.natDegree^2):=by
       have h1:=Nat.mul_le_mul aH aX
       calc
        J*c4<=(4*W_Φ/wY)*(8*R.natDegree^2*N):=h1
        _=((4*W_Φ/wY)*(8*N))*R.natDegree^2:=by ring
        _<=(q_aux*slack)*R.natDegree^2:=Nat.mul_le_mul_right _ a_
        _=q_aux*(slack*R.natDegree^2):=by ring
      have hM:=zA0 R.natDegree J c4 (unz.kDY W) q_aux slack (by omega) cm hcrit
      have hM':(unz.kDY W:ℤ)<=8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)) +
        slack*R.natDegree^2:=by
       have:(unz.kDY W:ℤ)<=c4+slack*R.natDegree^2:=by exact_mod_cast hM
       rwa [aI] at this
      have aJ:(W:ℤ)=4*wd R wY-((A:ℤ)+4*Δ_max+1):=by
       dsimp[W];rw[Nat.cast_sub be];push_cast;ring
      have am:=uAY5.K0a W
      rw[aJ] at am
      have aM:(4*(wd R wY:ℤ)-((A:ℤ)+4*Δ_max+1))^2 +
        ((wY:ℤ)+2)*(4*(wd R wY:ℤ)-((A:ℤ)+4*Δ_max+1))<=
        2*(wY:ℤ)*(8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ))+slack*R.natDegree^2):=by
       have bt:(2*(wY:ℤ))=2097150:=by dsimp[wY]
       have bH:((wY:ℤ)+2)=1048577:=by dsimp[wY]
       rw[bt,bH]
       exact am.trans (mul_le_mul_of_nonneg_left hM' (by norm_num))
      have hS₁:(R.natDegree:ℤ)*((A:ℤ)-10000)<= ∑ i,(μ i:ℤ):=by
       have:R.natDegree*(A-10000)<= ∑ i,μ i:=by
        have:R.natDegree*A - ∑ i,μ i<10000*R.natDegree:=by dsimp only[μ];omega
        have:R.natDegree*A=R.natDegree*(A-10000)+10000*R.natDegree:=by
         dsimp[A];ring
        omega
       have cH:((A-10000:ℕ):ℤ)=(A:ℤ)-10000:=by dsimp[A]
       rw[← cH];exact_mod_cast this
      have aQ:(4*R.natDegree:ℚ)<=(M_B:ℚ):=by
       exact_mod_cast (Nat.mul_le_mul_left 4 aA).trans (le_max_right _ _)
      rcases dM with hMh_old|⟨hMhA,hCd_ark_b,hCd_1_b,hCd_c7_b,hCh_ark_b,hCh_c7_b⟩
      · have cB:=zzZ R.natDegree (wd R wY) (∑ i,(μ i:ℤ)) (∑ i,(μ i:ℤ)^2)
         Δ_max slack 10000 (h₀+1) P₀ (by exact_mod_cast aV) (by omega) (Nat.cast_nonneg _)
         (by norm_num) hS₁ hP₀ aM
        have cO:=zAc u₀ u₁ q₀ R.natDegree h₀ (yzd R q₀) Δ_max P₀ M₀ N_eff
         hq₀pos hh₀ aO cj aD hMh_old R ak ai q₀ hq₀pos rfl le_rfl aF bI aB cB
         Vs P Az (fun z hz=> hP z (a8 z hz)) aC (fun z hz=> aj z (a8 z hz))
         (fun z hz=> ab z (a8 z hz)) (fun z hz=> aG z (a8 z hz)) ao
         C_per_d C_per_h ap al aK a9 aZ
        nlinarith only[cO,aQ,show (0:ℚ)<=(yzd R q₀:ℚ) by positivity]
      · let Wf:ℕ -> ℕ :=fun d' => 4*wd R wY - (A+4*d'+1)
        let Jf:ℕ -> ℕ :=fun d' => Wf d' / wY
        have aq:∀ d' ≤ Δ_max,q_aux*unz.kDY (Wf d')<=(q_aux+Jf d')*c4 →
          ((1:ℕ):ℤ)*(2*(R.natDegree:ℤ)*wd R wY - R.natDegree ^ 2*wY - (∑ i,(μ i:ℤ) ^ 2))<=
          ((1:ℕ):ℤ)*P₀ * R.natDegree ^ 2+2*(d' : ℤ)*R.natDegree:=by
         intro d' hd' hge
         have be' : A+4*d'+1<=4*wd R wY:=by omega
         have hJ' : Jf d'<=4*W_Φ / wY:=Nat.div_le_div_right (by dsimp [Wf];omega)
         have cm' : Jf d'*c4<=q_aux*(slack*R.natDegree ^ 2):=by
          have h1:=Nat.mul_le_mul hJ' aX
          calc Jf d'*c4<=(4*W_Φ / wY)*(8*R.natDegree ^ 2*N):=h1
           _=((4*W_Φ / wY)*(8*N))*R.natDegree ^ 2:=by ring
           _<=(q_aux*slack)*R.natDegree ^ 2:=Nat.mul_le_mul_right _ a_
           _=q_aux*(slack*R.natDegree ^ 2):=by ring
         have bE:=zA0 R.natDegree (Jf d') c4 (unz.kDY (Wf d')) q_aux slack (by omega) cm' hge
         have bE' : (unz.kDY (Wf d'):ℤ)<=8*(∑ i,(μ i:ℤ) ^ 2) - 2*(∑ i,(μ i:ℤ)) +
           slack*R.natDegree ^ 2:=by
          have:(unz.kDY (Wf d'):ℤ)<=c4+slack*R.natDegree ^ 2:=by exact_mod_cast bE
          rwa [aI] at this
         have aJ' : (Wf d' : ℤ)=4*wd R wY - ((A:ℤ)+4*d'+1):=by
          dsimp [Wf];rw [Nat.cast_sub be'];push_cast;ring
         have am':=uAY5.K0a (Wf d')
         rw [aJ'] at am'
         have aM' : (4*(wd R wY:ℤ) - ((A:ℤ)+4*d'+1)) ^ 2 +
           ((wY:ℤ)+2)*(4*(wd R wY:ℤ) - ((A:ℤ)+4*d'+1))<=
           2*(wY:ℤ)*(8*(∑ i,(μ i:ℤ) ^ 2) - 2*(∑ i,(μ i:ℤ))+slack*R.natDegree ^ 2):=by
          have bt:(2*(wY:ℤ))=2097150:=by dsimp [wY]
          have bH:((wY:ℤ)+2)=1048577:=by dsimp [wY]
          rw [bt,bH]
          exact am'.trans (mul_le_mul_of_nonneg_left bE' (by norm_num))
         have hp:=zzZ R.natDegree (wd R wY) (∑ i,(μ i:ℤ)) (∑ i,(μ i:ℤ) ^ 2)
          d' slack 10000 (h₀ + 1) P₀ (by exact_mod_cast aV) (by omega) (Nat.cast_nonneg _)
          (by norm_num) hS₁ hP₀ aM'
         simpa using hp
        let Scrit:=(Finset.range (Δ_max+1)).filter fun d' => (q_aux+Jf d')*c4 < q_aux*unz.kDY (Wf d')
        by_cases hSc:Scrit.Nonempty
        · let d1:=Scrit.max' hSc
          have aR:d1 ∈ Scrit:=Finset.max'_mem Scrit hSc
          have hd1_le:d1<= Δ_max:=Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp aR).1)
          have aw:(q_aux+Jf d1)*c4 < q_aux*unz.kDY (Wf d1):=(Finset.mem_filter.mp aR).2
          have hd1_ne:d1 ≠ Δ_max:=by
           intro hd1_eq
           rw [hd1_eq] at aw
           change (q_aux+J)*c4 < q_aux*unz.kDY W at aw
           omega
          have av:d1+1<= Δ_max:=by omega
          have aN:q_aux*unz.kDY (Wf (d1+1))<=(q_aux+Jf (d1+1))*c4:=by
           by_contra hlt;push_neg at hlt
           have cU:d1+1 ∈ Scrit:=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hlt⟩
           have bD:=Finset.le_max' Scrit (d1+1) cU
           change d1+1<=d1 at bD;omega
          let Vs_lo:=Vs.filter fun z =>
           ((wd R wY:ℤ) - ∑ i ∈ Az z,(μ i:ℤ))+((Az z).card - (A:ℤ))<=d1
          let Vs_hi:=Vs.filter fun z =>
           ((d1+1:ℕ):ℤ)<=((wd R wY:ℤ) - ∑ i ∈ Az z,(μ i:ℤ))+((Az z).card - (A:ℤ))
          have bf:Vs ⊆ Vs_lo ∪ Vs_hi:=by
           intro z hz
           by_cases bD:((wd R wY:ℤ) - ∑ i ∈ Az z,(μ i:ℤ))+((Az z).card - (A:ℤ))<=d1
           · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,bD⟩)
           · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,by omega⟩)
          have b9:(Vs.card:ℚ)<=(Vs_lo.card:ℚ)+(Vs_hi.card:ℚ):=by
           exact_mod_cast (Finset.card_le_card bf).trans (Finset.card_union_le _ _)
          have aL:Jf d1<=4*W_Φ / wY:=Nat.div_le_div_right (by dsimp [Wf];omega)
          have cv:A+4*d1+1<=4*wd R wY:=by omega
          have hφ_1:∀ i,4 * μ i - 1<=q_aux+Jf d1:=fun i => by
           have hμh : μ i<=R.natDegree:=uy0 ak ai (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
           have hμB : μ i<=B:=hμh.trans aA
           calc 4 * μ i - 1<=4*B:=by omega
            _<=q_aux:=bo
            _<=q_aux+Jf d1:=Nat.le_add_right _ _
          have cF:(Jf d1+R.natDegree)*(4*wd R wY) < Fintype.card Fld:=
           (Nat.mul_le_mul (Nat.add_le_add aL aA) (Nat.mul_le_mul_left 4 aP)).trans_lt bA
          have bF:=zA1 u₀ u₁ q₀ hq₀ ak ai
           (fun z hz => hP z (a8 z (Finset.mem_filter.mp hz).1))
           (fun z hz => aC z (Finset.mem_filter.mp hz).1)
           (fun z hz => aj z (a8 z (Finset.mem_filter.mp hz).1))
           (fun z hz i hi => (ab z (a8 z (Finset.mem_filter.mp hz).1) i).mp hi)
           d1 (fun z hz => (Finset.mem_filter.mp hz).2) q_aux aY cv hφ_1 aw cF
          have bL:Jf d1<=M_B:=aL.trans (le_max_left _ _)
          have bm:Vs_lo.card<=M_B*yzd R q₀ + R.natDegree*(q₀ * (q_aux+4*W_Φ / wY)):=by
           have h1:=Nat.mul_le_mul bL cQ
           have h2:q₀ * (q_aux+Jf d1 - 1)<=q₀ * (q_aux+4*W_Φ / wY):=
            Nat.mul_le_mul_left q₀ ((Nat.sub_le _ _).trans (Nat.add_le_add_left aL q_aux))
           exact bF.trans (Nat.add_le_add h1 (Nat.mul_le_mul_left R.natDegree h2))
          have dk:(Vs_lo.card:ℚ)<=(M_B:ℚ)*(yzd R q₀ : ℚ) +
            ((q₀ : ℚ)*((q_aux:ℚ)+(4*W_Φ / wY:ℕ)))*(R.natDegree:ℚ):=by
           have:(Vs_lo.card:ℚ)<=(M_B:ℚ)*(yzd R q₀ : ℚ) +
             (R.natDegree:ℚ)*((q₀ : ℚ)*((q_aux:ℚ)+(4*W_Φ / wY:ℕ))):=by exact_mod_cast bm
           linarith only [this]
          have ba:=aq (d1+1) av aN
          have cZ:=zA3 u₀ u₁ q₀ R.natDegree h₀ (yzd R q₀) Δ_max (d1+1) P₀ M₀ N_eff
           hq₀pos hh₀ aO av cj aD hMhA R ak ai q₀ 1 hq₀pos le_rfl rfl le_rfl aF bI aB
           ba Vs_hi P Az
           (fun z hz => hP z (a8 z (Finset.mem_filter.mp hz).1))
           (fun z hz => aC z (Finset.mem_filter.mp hz).1)
           (fun z hz => aj z (a8 z (Finset.mem_filter.mp hz).1))
           (fun z hz => ab z (a8 z (Finset.mem_filter.mp hz).1))
           (fun z hz => aG z (a8 z (Finset.mem_filter.mp hz).1))
           (fun z hz => ao z (Finset.mem_filter.mp hz).1)
           (Or.inr fun z hz => by simpa using (Finset.mem_filter.mp hz).2)
           (C_per_d - (M_B:ℚ)) (C_per_h - (q₀ : ℚ)*((q_aux:ℚ)+(4*W_Φ / wY:ℕ)))
           (by dsimp only [M_B];linarith only [hCd_ark_b])
           (by dsimp only [M_B];linarith only [hCd_1_b])
           (by dsimp only [M_B];linarith only [hCd_c7_b])
           (by linarith only [hCh_ark_b])
           (by linarith only [hCh_c7_b])
          nlinarith only [b9,dk,cZ,aQ,show (0:ℚ)<=(yzd R q₀ : ℚ) by positivity]
        · have cq:q_aux*unz.kDY (Wf 0)<=(q_aux+Jf 0)*c4:=by
           by_contra hlt;push_neg at hlt
           exact hSc ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),hlt⟩⟩
          have bQ:=aq 0 (Nat.zero_le _) cq
          have cO:=zA3 u₀ u₁ q₀ R.natDegree h₀ (yzd R q₀) Δ_max 0 P₀ M₀ N_eff
           hq₀pos hh₀ aO (Nat.zero_le _) cj aD hMhA R ak ai q₀ 1 hq₀pos le_rfl rfl le_rfl aF bI aB
           bQ Vs P Az
           (fun z hz => hP z (a8 z hz)) aC (fun z hz => aj z (a8 z hz))
           (fun z hz => ab z (a8 z hz)) (fun z hz => aG z (a8 z hz)) ao
           (Or.inl rfl) C_per_d C_per_h ap al aK a9 aZ
          nlinarith only [cO,aQ,show (0:ℚ)<=(yzd R q₀ : ℚ) by positivity]
 have bZ: ∑ R∈factors Φ,yzd R q₀<=H+q₀*B:=
  (sum_yz_le Φ hΦ q₀).trans hΦ_yz
 have ch: ∑ R∈factors Φ,R.natDegree<=B:=(YR0 Φ hΦ).trans hB
 have b7:(∑ R∈factors Φ,((YQD Φ S P R).card:ℚ))<=
   (C_per_d+(M_B:ℚ))*((H:ℚ)+(q₀:ℚ)*(B:ℚ))+C_per_h*(B:ℚ):=by
  calc
   _<= ∑ R∈factors Φ,(C_per_d*(yzd R q₀:ℚ)+(M_B:ℚ)*(yzd R q₀:ℚ) +
       C_per_h*(R.natDegree:ℚ)):=Finset.sum_le_sum cW
   _=(C_per_d+(M_B:ℚ))*(∑ R∈factors Φ,(yzd R q₀:ℚ)) +
     C_per_h*(∑ R∈factors Φ,(R.natDegree:ℚ)):=by
      simp_rw[← add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
   _<=(C_per_d+(M_B:ℚ))*((H:ℚ)+(q₀:ℚ)*(B:ℚ))+C_per_h*(B:ℚ):=by
      have dJ:(∑ R∈factors Φ,(yzd R q₀:ℚ))<=(H:ℚ)+(q₀:ℚ)*(B:ℚ):=by
       exact_mod_cast bZ
      have dN:(∑ R∈factors Φ,(R.natDegree:ℚ))<=(B:ℚ):=by exact_mod_cast ch
      have h1:(0:ℚ)<=C_per_d+(M_B:ℚ):=by
       have:=le_trans (by norm_num:(0:ℚ)<=1) al;positivity
      have h2:(0:ℚ)<=C_per_h:=le_trans (by positivity) a9
      nlinarith only[dJ,dN,h1,h2]
 have cN:(S.card:ℚ)<=(YQH Φ S).card+(YQE Φ S P).card +
   ∑ R∈factors Φ,((YQD Φ S P R).card:ℚ):=by exact_mod_cast cg
 have cT:((YQH Φ S).card:ℚ)<=(H:ℚ):=by exact_mod_cast dH
 have bN:((YQE Φ S P).card:ℚ)<=(B:ℚ)*((H:ℚ)+(q₀:ℚ)*(B:ℚ)):=by
  exact_mod_cast cy
 have aU:(M_B:ℚ)=max ((4*W_Φ/wY:ℕ):ℚ) (4*(B:ℚ)):=by
  dsimp only[M_B];rw[Nat.cast_max];push_cast;rfl
 nlinarith only[cN,cT,bN,b7,aU]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
end
end UnitBinary6407Hybrid12
