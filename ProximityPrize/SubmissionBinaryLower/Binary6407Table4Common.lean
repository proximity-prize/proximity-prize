import ProximityPrize.SubmissionBinaryLower.GroupOfP64StripOrders41
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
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
private lemma uCDw (u₀ u₁ : Idx -> Fld) (q : ℕ) (hq : q=1 \/ q=2)
    (S : Finset Fld) (P : Fld -> Fld[X]) (Az : Fld -> Finset Idx)
    (hP : ∀ z∈S, (P z).natDegree <= wY)
    (hmatch : ∀ z∈S, ∀ i, i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (hbad : ∀ z∈S, ufs u₀ u₁ (Az z))
    (L : Finset Idx) (size : L.card=wY+1) :
    (S.filter fun z => L ⊆ Az z).card <= 1048576 := by
 classical
 let x := BinaryIRSProfile.domain
 let p₀ := Lagrange.interpolate L x u₀
 let p₁ := Lagrange.interpolate L x u₁
 have inj : Set.InjOn x L := x.injective.injOn
 have deg₀ : p₀.natDegree <= wY := uzz.u4u
   (Lagrange.degree_interpolate_lt u₀ inj) size.le
 have deg₁ : p₁.natDegree <= wY := uzz.u4u
   (Lagrange.degree_interpolate_lt u₁ inj) size.le
 have n₀ : ∀ i∈L, p₀.eval (x i)=u₀ i := fun _ h => Lagrange.eval_interpolate_at_node _ inj h
 have n₁ : ∀ i∈L, p₁.eval (x i)=u₁ i := fun _ h => Lagrange.eval_interpolate_at_node _ inj h
 let T := S.filter fun z => L ⊆ Az z
 let extra (i : Idx) := T.filter fun z => i ∈ Az z /\ ¬(p₀.eval (x i)=u₀ i /\ p₁.eval (x i)=u₁ i)
 have cover : T ⊆ (Finset.univ \ L).biUnion extra := by
   intro z hz
   have hm := (Finset.mem_filter.mp hz).1
   by_contra hn
   apply hbad z hm
   refine ⟨p₀,p₁,deg₀,deg₁,?_⟩
   intro i hi
   by_cases h : i∈L
   · exact ⟨n₀ i h,n₁ i h⟩
   by_contra fail
   exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,h⟩,
     Finset.mem_filter.mpr ⟨hz,hi,fail⟩⟩)
 have identify (z : Fld) (hz : z ∈ T) : P z = p₀ + Polynomial.C (z^q)*p₁ := by
   obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hz
   apply sub_eq_zero.mp
   apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s:=L) (v:=x) inj
   · have h := natDegree_sub_le_of_le (hP z mem)
       ((natDegree_add_le _ _).trans (max_le deg₀ ((natDegree_C_mul_le (z^q) p₁).trans deg₁)))
     exact lt_of_le_of_lt (degree_le_natDegree (p:=P z - (p₀+Polynomial.C (z^q)*p₁))) (by exact_mod_cast h.trans_lt (by omega : wY < L.card))
   intro i hi
   rw [eval_sub,eval_add,eval_mul,eval_C,n₀ i hi,n₁ i hi]
   exact sub_eq_zero.mpr ((hmatch z mem i).mp (sub hi))
 have affine (i : Idx) (z : Fld) (hz : z∈extra i) :
     z^q * (p₁.eval (x i) - u₁ i) = u₀ i - p₀.eval (x i) /\ p₁.eval (x i) - u₁ i ≠ 0 := by
   obtain ⟨ht,hi,bad⟩ := Finset.mem_filter.mp hz
   have e := (hmatch z (Finset.mem_filter.mp ht).1 i).mp hi
   change (P z).eval (x i) = _ at e
   rw [identify z ht,eval_add,eval_mul,eval_C] at e
   have eq : z^q * (p₁.eval (x i) - u₁ i) = u₀ i - p₀.eval (x i) := by
     linear_combination e
   refine ⟨eq,fun h => bad ⟨?_,sub_eq_zero.mp h⟩⟩
   rw [h,mul_zero] at eq
   exact (sub_eq_zero.mp eq.symm).symm
 have each (i : Idx) : (extra i).card <= 1 := by
   apply Finset.card_le_one.mpr
   intro z hz y hy
   have h := affine i z hz
   have poweq := mul_right_cancel₀ h.2 (h.1.trans (affine i y hy).1.symm)
   rcases hq with rfl | rfl
   · simpa using poweq
   exact frobenius_inj Fld 2 (by simpa [frobenius_def] using poweq)
 refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
   ((Finset.sum_le_sum (fun i _ => each i)).trans ?_))
 rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ _),
     Finset.card_univ,BinaryIRSProfile.card_index,size]
 decide
lemma uCHP {R:Tri} (hirr:Irreducible R) (hpos:1<=R.natDegree)
  (q₀ d:ℕ) (hq₀:q₀=1\/q₀=2) (hRyz:WtLE 0 q₀ 1 d R)
  (u₀ u₁:Idx->Fld) (Vs:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈Vs,(P z).natDegree<=wY)
  (hcurve: ∀ z∈Vs,triEval R z (P z)=0)
  (hmatch: ∀ z∈Vs,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈Vs,ufs u₀ u₁ (Az z))
  (hf:wY+1<=(urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q₀)).card):
  Vs.card<=N*d:=by
 classical
 have h1d:yzd R 1<=d:=by
  unfold ucT.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have hj0:R.coeff j≠0:=mem_support_iff.mp hj
  have hdegX:Polynomial.Bivariate.degreeX (R.coeff j)+q₀*j<=d:=by
   unfold Polynomial.Bivariate.degreeX
   obtain ⟨a₀,ha₀⟩:=Polynomial.support_nonempty.mpr hj0
   have hqj:q₀*j<=d:=by
    have hl:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha₀)
    have hw:=hRyz a₀ j ((R.coeff j).coeff a₀).natDegree hl
    omega
   have hsup:(R.coeff j).support.sup (fun a=> ((R.coeff j).coeff a).natDegree)<=d-q₀*j:=by
    apply Finset.sup_le
    intro a ha
    have hl:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha)
    have hw:=hRyz a j ((R.coeff j).coeff a).natDegree hl
    omega
   omega
  rcases hq₀ with rfl | rfl<;>omega
 have hd:1<=d:=by
  have hh := ucT.YZ.ukg R 1 R.natDegree (leadingCoeff_ne_zero.mpr hirr.ne_zero)
  omega
 obtain ⟨Λs,hΛsub,hΛcard⟩:=Finset.exists_subset_card_eq hf
 have hcover:Vs ⊆ Λs.biUnion (fun i=> Vs.filter fun z=> i ∉ Az z) ∪
   Vs.filter fun z=> Λs ⊆ Az z:=by
  intro z hz
  by_cases hsub:Λs ⊆ Az z
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hsub⟩)
  ·apply Finset.mem_union_left
   rw[Finset.not_subset] at hsub
   obtain ⟨i,hi,hiA⟩:=hsub
   exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hz,hiA⟩⟩
 have hline: ∀ i∈Λs,(Vs.filter fun z=> i ∉ Az z).card<=d:=by
  intro i hi
  have hfull:lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)=R.natDegree:=
   (Finset.mem_filter.mp (hΛsub hi)).2
  exact (uBXT BinaryIRSProfile.domain (linePow u₀ u₁ q₀) hirr hpos i
   hfull Vs P Az hcurve (fun z hz h=> (hmatch z hz i).mpr (by rwa [udz] at h))).trans h1d
 have hfilt:=uCDw u₀ u₁ q₀ hq₀ Vs P Az hP hmatch hbad Λs hΛcard
 calc
  Vs.card<=_:=Finset.card_le_card hcover
  _<=(Λs.biUnion (fun i=> Vs.filter fun z=> i ∉ Az z)).card +
     (Vs.filter fun z=> Λs ⊆ Az z).card:=Finset.card_union_le _ _
  _<=(∑ i∈Λs,(Vs.filter fun z=> i ∉ Az z).card)+1048576:=
     Nat.add_le_add Finset.card_biUnion_le hfilt
  _<=(∑ _i∈Λs,d)+1048576:=Nat.add_le_add_right (Finset.sum_le_sum hline) _
  _<=N*d:=by rw[Finset.sum_const,smul_eq_mul,hΛcard]; unfold wY N; omega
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
theorem uBCL (h w S₁ S₂ Δ slack β₀ h_top P₀:ℤ)
  (hh:h_top<=h) (h_top_pos:1<=h_top) (hΔ:0<=Δ) (hβ0_nn:0<=β₀)
  (hS₁:h*(A-β₀)<=S₁)
  (hP₀:8*(wY:ℤ)*slack*h_top^2 +
   16*(wY:ℤ)*((A:ℤ)-wY+β₀)*h_top+((wY:ℤ)+2)^2 <=
   64*(wY:ℤ)*P₀*h_top^2)
  (hcount:(4*w-((A:ℤ)+4*Δ+1))^2+((wY:ℤ)+2)*(4*w-((A:ℤ)+4*Δ+1)) <=
   2*(wY:ℤ)*(8*S₂-2*S₁+slack*h^2)):
  2*h*w-h^2*(wY:ℤ)-S₂<=P₀*h^2+2*Δ*h:=by
 let D:ℤ:=(wY:ℤ)
 let C₀:ℤ:=(A:ℤ)+4*Δ+1
 have hsq:0<=(8*(w-h*D)-(2*C₀-D-2))^2:=sq_nonneg _
 have hid:4*((4*w-C₀)^2+(D+2)*(4*w-C₀)) =
   64*D*(2*h*w-h^2*D)+(8*(w-h*D)-(2*C₀-D-2))^2 -
    (D+2)^2-16*D*(2*C₀-D-2)*h:=by ring
 have hDpos:(0:ℤ)<D:=by dsimp[D,wY];norm_num
 have hstep1:64*D*(2*h*w-h^2*D-S₂) <=
   8*D*slack*h^2+16*D*((A:ℤ)-D+β₀+8*Δ)*h+(D+2)^2:=by
  have h4:4*((4*w-C₀)^2+(D+2)*(4*w-C₀)) <=
    8*D*(8*S₂-2*S₁+slack*h^2):=by
   dsimp[D,C₀];linarith
  have hC0eq:2*C₀-D-2=2*(A:ℤ)-D+8*Δ:=by dsimp[C₀];ring
  have hS1':16*D*(h*(A-β₀))<=16*D*S₁:=
   mul_le_mul_of_nonneg_left hS₁ (by positivity)
  nlinarith only[hid,hsq,h4,hC0eq,hS1']
 have hht_pos:0<h_top:=by omega
 have hh_pos:0<h:=by omega
 have hscale1:h_top*h<=h^2:=by nlinarith
 have hscale2:h_top^2<=h^2:=by nlinarith
 have hP0_h:8*D*slack*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2 <=
   64*D*P₀*h^2:=by
  have hmul:(8*D*slack*h_top^2+16*D*((A:ℤ)-D+β₀)*h_top+(D+2)^2)*h^2 <=
    (64*D*P₀*h_top^2)*h^2:=
   mul_le_mul_of_nonneg_right hP₀ (sq_nonneg h)
  have hA_ge:0<=16*D*((A:ℤ)-D+β₀):=by
   have:(0:ℤ)<=(A:ℤ)-D:=by dsimp[D,A,wY];norm_num
   nlinarith
  have hterm1:(16*D*((A:ℤ)-D+β₀)*h)*h_top^2 <=
    (16*D*((A:ℤ)-D+β₀)*h_top)*h^2:=by
   calc
    (16*D*((A:ℤ)-D+β₀)*h)*h_top^2
     = (16*D*((A:ℤ)-D+β₀))*(h_top*h)*h_top:=by ring
    _<=(16*D*((A:ℤ)-D+β₀))*(h_top*h)*h:=
      mul_le_mul_of_nonneg_left hh (mul_nonneg hA_ge (mul_nonneg hht_pos.le hh_pos.le))
    _=(16*D*((A:ℤ)-D+β₀)*h_top)*h^2:=by ring
  have hterm2:(D+2)^2*h_top^2<=(D+2)^2*h^2:=
   mul_le_mul_of_nonneg_left hscale2 (sq_nonneg _)
  have htot:(8*D*slack*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2)*h_top^2 <=
    (64*D*P₀*h^2)*h_top^2:=by nlinarith only[hmul,hterm1,hterm2]
  exact le_of_mul_le_mul_right htot (pow_pos hht_pos 2)
 have hfin:64*D*(2*h*w-h^2*D-S₂)<=64*D*(P₀*h^2+2*Δ*h):=by
  nlinarith only[hstep1,hP0_h]
 exact le_of_mul_le_mul_left hfin (by positivity)
lemma uAsY (h J c m q_aux slack:ℕ) (hqpos:0<q_aux)
  (hJc:J*c<=q_aux*(slack*h^2))
  (hcrit:q_aux*m<=(q_aux+J)*c):m<=c+slack*h^2:=by
 by_contra hn
 have hm:c+slack*h^2+1<=m:=by omega
 have hm':=Nat.mul_le_mul_left q_aux hm
 nlinarith only[hcrit,hJc,hm',hqpos]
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
theorem uApf (u₀ u₁:Idx->Fld) (q₀:ℕ) (hq₀:q₀=1\/q₀=2)
  {R:Tri} (hirr:Irreducible R) (hpos:1<=R.natDegree)
  {Vs:Finset Fld} {P:Fld->Fld[X]} {Az:Fld->Finset Idx}
  (hP: ∀ z∈Vs,(P z).natDegree<=wY)
  (hcurve: ∀ z∈Vs,triEval R z (P z)=0)
  (hcard: ∀ z∈Vs,A<=(Az z).card)
  (hmatch: ∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (Δ_max:ℕ)
  (hdefect: ∀ z∈Vs,
   ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    ((Az z).card-(A:ℤ))<=Δ_max)
  (q_aux:ℕ) (hq_aux:1<=q_aux)
  (hC0:A+4*Δ_max+1<=4*wd R wY)
  (hφ: ∀ i,4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1 <=
   q_aux+(4*wd R wY-(A+4*Δ_max+1))/wY)
  (hcrit:(q_aux+(4*wd R wY-(A+4*Δ_max+1))/wY) *
   (∑ i,(4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1) *
      (4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1+1)/2) <
   q_aux*unz.Mbox (4*wd R wY-(A+4*Δ_max+1)))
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
 have hR0:R≠0:=hirr.ne_zero
 let p:=uADS.auxParams (fun i=> 4*μ i-1) W q_aux hφ hq_aux
 have hcard_gs:Fintype.card (P64GS.ConIndex p)<Fintype.card (P64GS.VarIndex p):=by
  have h1:=uADS.uBXR p
  have h2:q_aux*unz.Mbox W<=Fintype.card (P64GS.VarIndex p):=
   uADS.uBXc (fun i=> 4*μ i-1) W q_aux hφ hq_aux
  change Fintype.card (P64GS.ConIndex p)<=(q_aux+J)*(∑ i,(4*μ i-1)*(4*μ i-1+1)/2) at h1
  dsimp only[J,W,C₀,w,μ] at h1 h2
  omega
 obtain ⟨Ψ₀,hΨ₀0,hvan₀,hcaps₀⟩:=P64GS.uCBj hcard_gs BinaryIRSProfile.domain u₀ u₁
 change ∀ j a,((Ψ₀.coeff j).coeff a)≠0 ->
  j<J+1/\a+wY*j<W+1/\((Ψ₀.coeff j).coeff a).natDegree+j<q_aux+J at hcaps₀
 let Ψ:Tri:=if q₀=1 then Ψ₀ else paramSquare Ψ₀
 have hexp_inj:Function.Injective ((Polynomial.expand Fld 2).toRingHom:Fld[X]->Fld[X]):=
  Polynomial.expand_injective (by norm_num)
 have hΨ0:Ψ≠0:=by
  dsimp[Ψ];split_ifs
  ·exact hΨ₀0
  ·exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ hexp_inj)).mpr hΨ₀0
 have hord: ∀ i,OrdGE Ψ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) (4*μ i-1):=by
  intro i
  rcases hq₀ with rfl | rfl
  ·simp only[Ψ, ↓reduceIte,uA27]
   exact fun a b hab=> hvan₀ i a b hab
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num, ↓reduceIte]
   have h1:OrdGE Ψ₀ (BinaryIRSProfile.domain i) (u3e.lineOf u₀ u₁ i) (4*μ i-1):=
    fun a b hab=> hvan₀ i a b hab
   have hΨ0':paramSquare Ψ₀≠0:=by simpa [Ψ] using hΨ0
   rw[ordGE_iff hΨ0']
   rw[ordGE_iff hΨ₀0] at h1
   have heq:(lineShift Ψ₀ (BinaryIRSProfile.domain i) (u3e.lineOf u₀ u₁ i)).map
     (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom) =
     lineShift (paramSquare Ψ₀) (BinaryIRSProfile.domain i) (linePow u₀ u₁ 2 i):=by
    change (Polynomial.Bivariate.shift Ψ₀ (Polynomial.C (BinaryIRSProfile.domain i))
     (u3e.lineOf u₀ u₁ i)).map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)=_
    rw[shift_map]
    have hx:(Polynomial.expand Fld 2).toRingHom (Polynomial.C (BinaryIRSProfile.domain i)) =
      Polynomial.C (BinaryIRSProfile.domain i):=by simp
    have hy:(Polynomial.expand Fld 2).toRingHom (u3e.lineOf u₀ u₁ i)=linePow u₀ u₁ 2 i:=by
     simpa [uA27] using uATN u₀ u₁ 1 i
    rw[hx,hy];rfl
   have ht:=tord_map (Polynomial.expand Fld 2).toRingHom hexp_inj
    (lineShift Ψ₀ (BinaryIRSProfile.domain i) (u3e.lineOf u₀ u₁ i))
    ((u4k _ _ _).not.mpr hΨ₀0)
   rw[heq] at ht
   change 4*μ i-1<=lineOrd (paramSquare Ψ₀) _ _
   change lineOrd (paramSquare Ψ₀) _ _=lineOrd Ψ₀ _ _ at ht
   rw[ht];exact h1
 have hΨw:wd Ψ wY<=W:=by
  have h0:wd Ψ₀ wY<=W:=by
   have:=ucT.Weighted.uD1R Ψ₀ wY (W+1) hΨ₀0
    (fun j a ha=> (hcaps₀ j a ha).2.1)
   omega
  dsimp[Ψ];split_ifs
  ·exact h0
  ·change wd (Ψ₀.map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)) wY<=W
   rwa [uBQH _ hexp_inj]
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
  rcases hq₀ with rfl | rfl
  ·simp only[Ψ, ↓reduceIte,one_mul]
   by_cases h0:(Ψ₀.coeff j).coeff a=0
   ·simp[h0]
   ·have:=(hcaps₀ j a h0).2.2;omega
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num, ↓reduceIte]
   have hcoeff:((paramSquare Ψ₀).coeff j).coeff a=Polynomial.expand Fld 2 ((Ψ₀.coeff j).coeff a):=by
    simp[paramSquare,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
   rw[hcoeff]
   by_cases h0:(Ψ₀.coeff j).coeff a=0
   ·simp[h0]
   ·rw[Polynomial.natDegree_expand]
    have:=(hcaps₀ j a h0).2.2
    omega
 obtain ⟨a,Ψ',hndvd,hΨeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) hΨ0 hirr
 have hRa:R^a≠0:=pow_ne_zero a hR0
 have hΨ'0:Ψ'≠0:=by rintro rfl;exact hΨ0 (by rw[hΨeq,mul_zero])
 have hwmul:wd Ψ wY=a*w+wd Ψ' wY:=by
  rw[hΨeq,ucT.Weighted.uwM _ _ _ hRa hΨ'0,
   uAnY R hR0]
 have hat:a<4:=by
  have h4w:0<4*w:=by omega
  have:a*w<4*w:=by omega
  exact Nat.lt_of_mul_lt_mul_right this
 have hw'le:wd Ψ' wY+a*w+C₀<=4*w:=by omega
 have hdeg':Ψ'.natDegree<=J:=by
  have:Ψ.natDegree=(R^a).natDegree+Ψ'.natDegree:=by rw[hΨeq,natDegree_mul hRa hΨ'0]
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
   rw[hΨeq,ucT.YZ.uBQS _ _ 0 hRa hΨ'0]
  intro j a_idx
  by_cases hj:Ψ'.coeff j=0
  ·simp[hj]
  ·have h1:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (Ψ'.coeff j) a_idx
   have h2:=ucT.YZ.ukg Ψ' 0 j hj
   omega
 have hkill: ∀ z∈Vs,triEval Ψ' z (P z)=0:=by
  intro z hz
  by_contra hne
  have hmult: ∀ i∈Az z,4*μ i-1-a*μ i <=
    (triEval Ψ' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro i hi
   have h1:=uCcr hRa hΨ'0 (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) _
    (hΨeq ▸ hord i)
   rw[uAF7 hR0] at h1
   exact uAF2 Ψ' (BinaryIRSProfile.domain i) z (linePow u₀ u₁ q₀ i) (P z) _
    h1 (by rw[udz];exact hmatch z hz i hi) hne
  have hsum: ∑ i∈Az z,(4*μ i-1-a*μ i)<=wd Ψ' wY:=
   (Finset.sum_le_sum hmult).trans ((uzU _ _ (Az z)).trans
    (uA9S Ψ' z (P z) wY (hP z hz)))
  have hsumZ: ∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i)<=wd Ψ' wY:=by
   have h1: ∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i) <=
     ∑ i∈Az z,((4*μ i-1-a*μ i:ℕ):ℤ):=
    Finset.sum_le_sum fun i _=> by
     have:=uADS.uDgv (4*μ i) (a*μ i);push_cast at this;exact this
   exact h1.trans (by exact_mod_cast hsum)
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hsumZ
  simp only[Finset.sum_const,nsmul_eq_mul,mul_one,<- Finset.mul_sum] at hsumZ
  have hAz:(A:ℤ)<=(Az z).card:=by exact_mod_cast hcard z hz
  have hw'Z:((wd Ψ' wY:ℕ):ℤ)+a*w+(A+4*Δ_max+1)<=4*w:=by
   exact_mod_cast hw'le
  have hatZ:(a:ℤ)+1<=4:=by exact_mod_cast hat
  have hdefZ:=hdefect z hz
  have hp1:0<=(3-(a:ℤ))*((Az z).card-(A:ℤ)):=
   mul_nonneg (by omega) (by linarith)
  have hp2:0<=(4-(a:ℤ))*((Δ_max:ℤ)-((w:ℤ) - ∑ i∈Az z,(μ i:ℤ)+((Az z).card-(A:ℤ)))):=
   mul_nonneg (by omega) (by linarith)
  have hp3:0<=(a:ℤ)*(Δ_max:ℤ):=by positivity
  linarith only[hsumZ,hw'Z,hp1,hp2,hp3]
 have hXR: ∀ j,(R.coeff j).natDegree<=4*w:=fun j=>
  (uoN.u32 R wY j).trans (by dsimp only[w];omega)
 have hXG: ∀ j,(Ψ'.coeff j).natDegree<=4*w:=fun j=>
  (uoN.u32 Ψ' wY j).trans (by omega)
 have hF':(Ψ'.natDegree+R.natDegree)*(4*w)<Fintype.card Fld:=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by dsimp only[J,W,C₀,w] at hdeg';omega)) hF
 have hRes:=uoN.uASO R Ψ' hirr (by omega) hndvd
  (yzd R 1) (q₀*(q_aux+J-1)) (4*w)
  (fun j a_idx=> uoN.uASg R j a_idx) hyz' hXR hXG hF' Vs P
  (fun z hz=> ⟨hcurve z hz,hkill z hz⟩)
 calc
  Vs.card<=Ψ'.natDegree*yzd R 1+R.natDegree*(q₀*(q_aux+J-1)):=hRes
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
theorem uDi1 (R:Tri) (hirr:Irreducible R) (hh:1<=R.natDegree)
  (w q d C:ℕ) (hqh:q*R.natDegree<=d) (hC:0<C)
  (hRw:wd R wY<=w) (hRyz:WtLE 0 q 1 d R)
  (y:Idx->Fld[X]) (i:Idx) (hy:(y i).natDegree<=q)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx) (τ:Fld->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈Aset z,1<=lineOrd R (BinaryIRSProfile.domain j) (y j))
  (hmatch: ∀ z∈S,∀ j∈Aset z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (hmiss: ∀ z∈S,(P z).eval (BinaryIRSProfile.domain i)≠(y i).eval z)
  (hτ: ∀ z∈S,2*(τ z:ℤ)*normalDefect R BinaryIRSProfile.domain y (Aset z) w wY<=C):
  ∑ z∈S,τ z*lineOrd R (BinaryIRSProfile.domain i) (y i)^2 <=
   C*R.natDegree^2*(2*d+1):=by
 classical
 let h:=R.natDegree
 let μ:=lineOrd R (BinaryIRSProfile.domain i) (y i)
 change ∑ z∈S,τ z*μ^2<=C*h^2*(2*d+1)
 by_cases hμ0:μ=0
 ·simp[hμ0]
 have hμpos:0<μ:=Nat.pos_of_ne_zero hμ0
 have hμh:μ<=h:=uy0 hirr hh (BinaryIRSProfile.domain i) (y i)
 have hqd:q*μ<=d:=(Nat.mul_le_mul_left q hμh).trans hqh
 obtain ⟨ν,R'',_,hR0,hu⟩:=uAoQ.uCBn R hirr hh (BinaryIRSProfile.domain i) (y i)
 let E:=u9o.missingE h d μ
 have hc:=u9o.uAQD R hirr wY w q d (2*h-μ) E (2*h) (C*μ) ν
  hRw hRyz BinaryIRSProfile.domain y i hy R'' hR0 hu hμh hqd (by omega) (Nat.succ_pos _)
  (Nat.mul_pos hC hμpos) (by omega) (u9o.leading h d μ (by omega) hμpos hμh)
  S P Aset (fun z=> τ z*μ^2) hP hcurve hderiv hμ hmatch hmiss (fun z hz=> ?_)
 ·have hμE:μ*E<=2*h*d+h:=by
   have he:=Nat.mul_div_le (2*h*d) μ
   unfold E u9o.missingE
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
theorem uDi0 (R:Tri) (hirr:Irreducible R) (hh:1<=R.natDegree)
  (w q d C:ℕ) (hC:0<C)
  (hRw:wd R wY<=w) (hRyz:WtLE 0 q 1 d R)
  (y:Idx->Fld[X]) (hy: ∀ j,(y j).natDegree<=q) (i:Idx)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx) (τ:Fld->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈Aset z,1<=lineOrd R (BinaryIRSProfile.domain j) (y j))
  (hmatch: ∀ z∈S,∀ j∈Aset z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (hi: ∀ z∈S,i∈Aset z)
  (hτ: ∀ z∈S,2*(τ z:ℤ)*normalDefect R BinaryIRSProfile.domain y (Aset z) w wY<=C):
  ∑ z∈S,τ z*(R.natDegree-lineOrd R (BinaryIRSProfile.domain i) (y i))^2 <=
   C*R.natDegree^2*(2*d+2*q*R.natDegree+1):=by
 classical
 let h:=R.natDegree
 let μ:=lineOrd R (BinaryIRSProfile.domain i) (y i)
 change ∑ z∈S,τ z*(h-μ)^2<=C*h^2*(2*d+2*q*h+1)
 have hμh:μ<=h:=uy0 hirr hh (BinaryIRSProfile.domain i) (y i)
 by_cases hfull:μ=h
 ·simp[hfull]
 have hμlt:μ<h:=by omega
 let σ:Idx->ℕ:=fun j=> if j=i then 2*h else 0
 let U:=h+μ
 let E:=u9m.positiveParameter h q d μ
 have hσ: ∀ j,q*σ j<E:=by
  intro j;by_cases hj:j=i
  ·simpa [σ,hj] using u9m.uBB5 h q d μ
  ·simp only[σ,if_neg hj,Nat.mul_zero];exact Nat.succ_pos _
 have hlead:(∑ j,urO.quadraticCost q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have he:(∑ j,urO.quadraticCost q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j))) =
    urO.quadraticCost q d E (2*h) μ:=by
   have ht: ∀ j,urO.quadraticCost q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j)) =
     if j=i then urO.quadraticCost q d E (2*h) μ else 0:=by
    intro j;by_cases hj:j=i<;>simp[σ,hj,μ,urO.quadraticCost]
   simp_rw[ht];simp
  rw[he]
  exact u9m.uBB4 h q d μ (by omega) hμlt
 have hb: ∀ z∈S,umQ.bias σ (Aset z) U=(h-μ:ℕ):=by
  intro z hz
  have hs: ∑ j∈Aset z,σ j=2*h:=by simp[σ,hi z hz]
  have hs': ∑ j∈Aset z,(σ j:ℤ)=2*h:=by exact_mod_cast hs
  unfold umQ.bias
  rw[hs',Nat.cast_sub hμh];dsimp[U];push_cast;ring
 have hc:=umQ.uAQD R hirr wY w q d U E (C*(h-μ)) hRw hRyz
  BinaryIRSProfile.domain y hy σ (by dsimp[U,h];omega) (Nat.succ_pos _)
  (Nat.mul_pos hC (Nat.sub_pos_of_lt hμlt)) hσ hlead S P Aset
  (fun z=> τ z*(h-μ)^2) hP hcurve hderiv hμ hmatch (fun z hz=> ?_) (fun z hz=> ?_)
 ·have hE:(h-μ)*E<=2*h*d+2*q*h^2+h:=by
   have he:=Nat.mul_div_le (2*h*d) (h-μ)
   have ht:h-μ<=h:=Nat.sub_le _ _
   have hm:=Nat.mul_le_mul_right (2*q*h) ht
   unfold E u9m.positiveParameter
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
theorem uBPK (R:Tri) (hirr:Irreducible R) (hh:1<=R.natDegree)
  (w q d C:ℕ) (hqh:q*R.natDegree<=d) (hC:0<C)
  (hRw:wd R wY<=w) (hRyz:WtLE 0 q 1 d R)
  (y:Idx->Fld[X]) (hy: ∀ j,(y j).natDegree<=q)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx) (τ:Fld->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈Aset z,1<=lineOrd R (BinaryIRSProfile.domain j) (y j))
  (hmatch: ∀ z∈S,∀ j,j∈Aset z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (hτ: ∀ z∈S,2*(τ z:ℤ)*normalDefect R BinaryIRSProfile.domain y (Aset z) w wY<=C):
  ∑ z∈S,τ z*uoM.mass R.natDegree
    (fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)) (Aset z) <=
   C*R.natDegree^2*N*(4*d+2*q*R.natDegree+2):=by
 classical
 let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
 have hline: ∀ i,(∑ z∈S,τ z*(if i∈Aset z then (R.natDegree-μ i)^2 else μ i^2)) <=
   C*R.natDegree^2*(4*d+2*q*R.natDegree+2):=by
  intro i
  let Sm:=S.filter fun z=> i∈Aset z
  let Su:=S.filter fun z=> i ∉ Aset z
  have hm:=uDi0 R hirr hh w q d C hC hRw hRyz y hy i Sm P Aset τ
   (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hcurve z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hderiv z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hμ z (Finset.mem_filter.mp hz).1)
   (fun z hz j hj=> (hmatch z (Finset.mem_filter.mp hz).1 j).mp hj)
   (fun _ hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> hτ z (Finset.mem_filter.mp hz).1)
  have hu:=uDi1 R hirr hh w q d C hqh hC hRw hRyz y i (hy i) Su P Aset τ
   (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hcurve z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hderiv z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hμ z (Finset.mem_filter.mp hz).1)
   (fun z hz j hj=> (hmatch z (Finset.mem_filter.mp hz).1 j).mp hj)
   (fun z hz he=> (Finset.mem_filter.mp hz).2 ((hmatch z (Finset.mem_filter.mp hz).1 i).mpr he))
   (fun z hz=> hτ z (Finset.mem_filter.mp hz).1)
  have he:(∑ z∈S,τ z*(if i∈Aset z then (R.natDegree-μ i)^2 else μ i^2)) =
    (∑ z∈Sm,τ z*(R.natDegree-μ i)^2)+(∑ z∈Su,τ z*μ i^2):=by
   simp only[Sm,Su,Finset.sum_filter,<- Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro z _;split_ifs<;>simp_all
  rw[he];dsimp only[μ];nlinarith only[hm,hu]
 simp only[uoM.mass,Finset.mul_sum]
 rw[Finset.sum_comm]
 calc
  _ <= ∑ _:Idx,C*R.natDegree^2*(4*d+2*q*R.natDegree+2):=
    Finset.sum_le_sum (fun i _=> hline i)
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
theorem uCW8 (h w Nz Δ P₀ M₀ N_eff:ℕ) (μ:Idx->ℕ) (Aset:Finset Idx)
  (hμh: ∀ i,μ i<=h) (hμ: ∀ i∈Aset,1<=μ i)
  (hcard:A<=Aset.card)
  (hN:(Nz:ℤ)=(w:ℤ)-wY - ∑ i∈Aset,((μ i-1:ℕ):ℤ))
  (hM0:(M₀:ℤ)+P₀=(A:ℤ)-wY)
  (hNeff:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (hMh:2*N_eff<=M₀*h)
  (hNbound:(Nz:ℤ)<=(Aset.card:ℤ)-wY\/(Nz:ℤ)<=N_eff)
  (hprofile:2*(h:ℤ)*w-h^2*wY-(∑ i,(μ i:ℤ)^2)<=P₀*h^2+2*Δ*h):
  M₀*h^2*Nz<=N_eff*uoM.mass h μ Aset:=by
 have hm:=u6A.uA8o h μ Aset hμh
 have hN':(Nz:ℤ)=(w:ℤ)-wY-(∑ i∈Aset,(μ i:ℤ))+Aset.card:=
  hN.trans (u6A.uASz μ Aset w wY hμ)
 have he:(uoM.mass h μ Aset:ℤ) =
   ((h:ℤ)^2-2*h)*((Aset.card:ℤ)-wY)+2*h*Nz -
    (2*h*w-h^2*wY-(∑ i,(μ i:ℤ)^2)):=by
  nlinarith only[hm,congrArg (fun t:ℤ=> 2*h*t) hN']
 have hmass_lb:(uoM.mass h μ Aset:ℤ) >=
   ((h:ℤ)^2-2*h)*((Aset.card:ℤ)-wY)+2*h*Nz-P₀*h^2-2*Δ*h:=by
  linarith
 have hMhZ:2*(N_eff:ℤ)<=(M₀:ℤ)*h:=by exact_mod_cast hMh
 have hcardZ:(A:ℤ)<=Aset.card:=by exact_mod_cast hcard
 have hE_nn:(0:ℤ)<=(Aset.card:ℤ)-A:=by linarith
 have hh_nn:(0:ℤ)<=h:=Nat.cast_nonneg h
 have hPΔ_nn:(0:ℤ)<=(P₀:ℤ)+Δ:=by positivity
 have hgoal:(M₀:ℤ)*h^2*Nz<=N_eff*uoM.mass h μ Aset:=by
  rcases hNbound with hbr1 | hbr2
  ·set δ:ℤ:=((Aset.card:ℤ)-wY)-Nz
   set E:ℤ:=(Aset.card:ℤ)-A
   have hδ_nn:0<=δ:=by dsimp[δ];linarith
   have h1:0<=(h:ℤ)*((Δ:ℤ)+δ)*((M₀:ℤ)*h-2*N_eff):=
    mul_nonneg (mul_nonneg hh_nn (by linarith)) (by linarith)
   have h2:0<=(h:ℤ)^2*E*((P₀:ℤ)+Δ):=
    mul_nonneg (mul_nonneg (sq_nonneg _) hE_nn) hPΔ_nn
   have hNeff_nn:(0:ℤ)<=N_eff:=Nat.cast_nonneg N_eff
   have hm1:=mul_le_mul_of_nonneg_left hmass_lb hNeff_nn
   have hid:(N_eff:ℤ)*(((h:ℤ)^2-2*h)*((Aset.card:ℤ)-wY)+2*h*Nz-P₀*h^2-2*Δ*h) -
     (M₀:ℤ)*h^2*Nz =
     (h:ℤ)*((Δ:ℤ)+δ)*((M₀:ℤ)*h-2*N_eff)+(h:ℤ)^2*E*((P₀:ℤ)+Δ):=by
    have hP0:(P₀:ℤ)=(A:ℤ)-wY-M₀:=by linarith
    rw[hP0,hNeff];dsimp[δ,E];ring
   linarith
  ·have h1:0<=(h:ℤ)*((N_eff:ℤ)-Nz)*((M₀:ℤ)*h-2*N_eff):=
    mul_nonneg (mul_nonneg hh_nn (by linarith)) (by linarith)
   have hNeff_pos:(0:ℤ)<N_eff:=by
    have:(0:ℤ)<(A:ℤ)-wY:=by dsimp[A,wY];norm_num
    linarith
   have h2:0<=(N_eff:ℤ)*(((h:ℤ)^2-2*h)*((Aset.card:ℤ)-A)):=by
    have hMle:(M₀:ℤ)<=N_eff:=by linarith
    have hh2:(2:ℤ)<=h:=by nlinarith only[hMhZ,hMle,hNeff_pos]
    exact mul_nonneg hNeff_pos.le (mul_nonneg (by nlinarith only[hh2]) hE_nn)
   have hm1:=mul_le_mul_of_nonneg_left hmass_lb hNeff_pos.le
   have hid2:(N_eff:ℤ)*(((h:ℤ)^2-2*h)*((Aset.card:ℤ)-wY)+2*h*Nz-P₀*h^2-2*Δ*h) -
     (M₀:ℤ)*h^2*Nz =
     (h:ℤ)*((N_eff:ℤ)-Nz)*((M₀:ℤ)*h-2*N_eff) +
      (N_eff:ℤ)*(((h:ℤ)^2-2*h)*((Aset.card:ℤ)-A)):=by
    have hP0:(P₀:ℤ)=(A:ℤ)-wY-M₀:=by linarith
    rw[hP0,hNeff];ring
   linarith
 exact_mod_cast hgoal
theorem uCW7 (h w Nz Δ Δ_prof pow2 P₀ M₀ N_eff : ℕ) (μ : Idx -> ℕ) (Aset : Finset Idx)
  (hh2 : 2 <= h) (hpow2 : 1 <= pow2) (hΔ_le : Δ_prof <= Δ)
  (hμh : ∀ i, μ i <= h) (hμ : ∀ i ∈ Aset, 1 <= μ i)
  (hcard : A <= Aset.card)
  (hN : (Nz : ℤ) = (w : ℤ) - wY - ∑ i ∈ Aset, ((μ i - 1 : ℕ) : ℤ))
  (hM0 : (M₀ : ℤ) + P₀ = (A : ℤ) - wY)
  (hNeff : (N_eff : ℤ) = (A : ℤ) - wY + Δ)
  (hMhA : 2 * (A - wY) <= M₀ * h)
  (hNbound : (Nz : ℤ) <= (Aset.card : ℤ) - wY \/ (Nz : ℤ) <= N_eff)
  (hNlow : Δ_prof = 0 \/ (Δ_prof : ℤ) <= (pow2 : ℤ) * ((Nz : ℤ) - ((A : ℤ) - wY)))
  (hprofile : (pow2 : ℤ) * (2 * (h : ℤ) * w - h ^ 2 * wY - (∑ i, (μ i : ℤ) ^ 2)) <=
    (pow2 : ℤ) * P₀ * h ^ 2 + 2 * (Δ_prof : ℤ) * h) :
  M₀ * h ^ 2 * Nz <= N_eff * uoM.mass h μ Aset := by
 have hm := u6A.uA8o h μ Aset hμh
 have hN' : (Nz : ℤ) = (w : ℤ) - wY - (∑ i ∈ Aset, (μ i : ℤ)) + Aset.card :=
  hN.trans (u6A.uASz μ Aset w wY hμ)
 have he : (uoM.mass h μ Aset : ℤ) =
   ((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - wY) + 2 * h * Nz -
    (2 * h * w - h ^ 2 * wY - (∑ i, (μ i : ℤ) ^ 2)) := by
  nlinarith only [hm, congrArg (fun t : ℤ => 2 * h * t) hN']
 have hpow2Z : (1 : ℤ) <= pow2 := by exact_mod_cast hpow2
 have hpow2_pos : (0 : ℤ) < pow2 := by omega
 have hh2Z : (2 : ℤ) <= h := by exact_mod_cast hh2
 have hh2_nn : (0 : ℤ) <= (h : ℤ) ^ 2 - 2 * h := by nlinarith only [hh2Z]
 have hcardZ : (A : ℤ) <= Aset.card := by exact_mod_cast hcard
 have hE_nn : (0 : ℤ) <= (Aset.card : ℤ) - A := by linarith
 have hNeff_nn : (0 : ℤ) <= N_eff := Nat.cast_nonneg N_eff
 have hmass_lb : (pow2 : ℤ) * (uoM.mass h μ Aset : ℤ) >=
   (pow2 : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2) -
    2 * (Δ_prof : ℤ) * h := by
  nlinarith only [he, hprofile, hpow2_pos]
 have hgoal_pow : (pow2 : ℤ) * ((M₀ : ℤ) * h ^ 2 * Nz) <=
   (pow2 : ℤ) * ((N_eff : ℤ) * uoM.mass h μ Aset) := by
  by_cases hNz_le : (Nz : ℤ) <= N_eff
  · rcases hNlow with hΔ0 | hlow
    · subst hΔ0
      simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hmass_lb
      have hmass0 : ((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2 <=
        (uoM.mass h μ Aset : ℤ) := le_of_mul_le_mul_left hmass_lb hpow2_pos
      have hsub : ((A - wY : ℕ) : ℤ) = (A : ℤ) - wY := Nat.cast_sub (by decide : wY <= A)
      have hMhAZ : 2 * ((A : ℤ) - wY) <= (M₀ : ℤ) * h := by
       have h1 : ((2 * (A - wY) : ℕ) : ℤ) <= ((M₀ * h : ℕ) : ℤ) := by exact_mod_cast hMhA
       push_cast [hsub] at h1; exact h1
      by_cases hNzA : (A : ℤ) - wY <= Nz
      · have h1 : (M₀ : ℤ) * h ^ 2 <= (uoM.mass h μ Aset : ℤ) := by
         have hEA : 0 <= ((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - A) := mul_nonneg hh2_nn hE_nn
         have h2h : 0 <= 2 * (h : ℤ) * ((Nz : ℤ) - ((A : ℤ) - wY)) := by nlinarith only [hh2Z, hNzA]
         have hid : ((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2 =
           (M₀ : ℤ) * h ^ 2 + ((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - A) +
            2 * (h : ℤ) * ((Nz : ℤ) - ((A : ℤ) - wY)) := by
          have hP0 : (P₀ : ℤ) = (A : ℤ) - wY - M₀ := by linarith
          rw [hP0]; ring
         linarith only [hmass0, hid, hEA, h2h]
        have hM_nn : (0 : ℤ) <= (M₀ : ℤ) * h ^ 2 := by positivity
        have h2 : (M₀ : ℤ) * h ^ 2 * Nz <= (N_eff : ℤ) * uoM.mass h μ Aset := by
         nlinarith only [h1, hNz_le, hM_nn, hNeff_nn]
        exact mul_le_mul_of_nonneg_left h2 hpow2_pos.le
      · set u : ℤ := ((A : ℤ) - wY) - Nz
        have hu_nn : 0 <= u := by dsimp [u]; linarith
        have hu_le : u <= (A : ℤ) - wY := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℤ) Nz]
        have ht1 : 0 <= (Δ : ℤ) * ((M₀ : ℤ) * h - 2 * u) :=
         mul_nonneg (Nat.cast_nonneg Δ) (by linarith only [hMhAZ, hu_le])
        have ht2 : 0 <= u * ((M₀ : ℤ) * h - 2 * ((A : ℤ) - wY)) :=
         mul_nonneg hu_nn (by linarith only [hMhAZ])
        have hEA : 0 <= (N_eff : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - A)) :=
         mul_nonneg hNeff_nn (mul_nonneg hh2_nn hE_nn)
        have hid : (N_eff : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2) -
          (M₀ : ℤ) * h ^ 2 * Nz =
          (N_eff : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - A)) +
           (h : ℤ) * ((Δ : ℤ) * ((M₀ : ℤ) * h - 2 * u) + u * ((M₀ : ℤ) * h - 2 * ((A : ℤ) - wY))) := by
         have hP0 : (P₀ : ℤ) = (A : ℤ) - wY - M₀ := by linarith
         rw [hP0, hNeff]; dsimp [u]; ring
        have hm1 := mul_le_mul_of_nonneg_left hmass0 hNeff_nn
        have h2 : (M₀ : ℤ) * h ^ 2 * Nz <= (N_eff : ℤ) * uoM.mass h μ Aset := by
         nlinarith only [hm1, hid, hEA, ht1, ht2, hh2Z]
        exact mul_le_mul_of_nonneg_left h2 hpow2_pos.le
    · have hEA : 0 <= (pow2 : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - A)) :=
       mul_nonneg hpow2_pos.le (mul_nonneg hh2_nn hE_nn)
      have h2h : 0 <= 2 * (h : ℤ) * ((pow2 : ℤ) * ((Nz : ℤ) - ((A : ℤ) - wY)) - (Δ_prof : ℤ)) :=
       mul_nonneg (by linarith only [hh2Z]) (by linarith only [hlow])
      have hid : (pow2 : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2) -
        2 * (Δ_prof : ℤ) * h =
        (pow2 : ℤ) * ((M₀ : ℤ) * h ^ 2) +
         (pow2 : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - A)) +
         2 * (h : ℤ) * ((pow2 : ℤ) * ((Nz : ℤ) - ((A : ℤ) - wY)) - (Δ_prof : ℤ)) := by
       have hP0 : (P₀ : ℤ) = (A : ℤ) - wY - M₀ := by linarith
       rw [hP0]; ring
      have hmass_ge : (pow2 : ℤ) * ((M₀ : ℤ) * h ^ 2) <= (pow2 : ℤ) * (uoM.mass h μ Aset : ℤ) := by
       linarith only [hmass_lb, hid, hEA, h2h]
      have hM_nn : (0 : ℤ) <= (pow2 : ℤ) * ((M₀ : ℤ) * h ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hmass_ge hNeff_nn
      nlinarith only [hmul, hNz_le, hM_nn]
  · have hNz_gt : (N_eff : ℤ) < Nz := lt_of_not_ge hNz_le
    have hNz_A : (Nz : ℤ) <= (Aset.card : ℤ) - wY := by
     rcases hNbound with h1 | h2
     · exact h1
     · linarith
    have hterm_ge : ((h : ℤ) ^ 2 - 2 * h) * Nz <= ((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - wY) :=
     mul_le_mul_of_nonneg_left hNz_A hh2_nn
    have hmass_ge2 : (pow2 : ℤ) * ((h : ℤ) ^ 2 * Nz - P₀ * h ^ 2) - 2 * (Δ_prof : ℤ) * h <=
      (pow2 : ℤ) * (uoM.mass h μ Aset : ℤ) := by
     have h1 : (pow2 : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * Nz + 2 * h * Nz - P₀ * h ^ 2) <=
       (pow2 : ℤ) * (((h : ℤ) ^ 2 - 2 * h) * ((Aset.card : ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hterm_ge]) hpow2_pos.le
     have h2 : ((h : ℤ) ^ 2 - 2 * h) * Nz + 2 * h * Nz - P₀ * h ^ 2 = (h : ℤ) ^ 2 * Nz - P₀ * h ^ 2 := by ring
     linarith only [hmass_lb, h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hmass_ge2 hNeff_nn
    have hΔ_leZ : (Δ_prof : ℤ) <= Δ := by exact_mod_cast hΔ_le
    have hP0_term : 0 <= (pow2 : ℤ) * P₀ * h ^ 2 * ((Nz : ℤ) - N_eff) := by
     have : (0 : ℤ) <= (pow2 : ℤ) * P₀ * h ^ 2 := by positivity
     exact mul_nonneg this (by linarith only [hNz_gt])
    have hΔ_term : 2 * (Δ_prof : ℤ) * N_eff <= (pow2 : ℤ) * Δ * h * Nz := by
     have h1 : (Δ_prof : ℤ) * (2 * N_eff) <= (Δ : ℤ) * (2 * N_eff) :=
      mul_le_mul_of_nonneg_right hΔ_leZ (by linarith only [hNeff_nn])
     have h2 : 2 * (N_eff : ℤ) <= (pow2 : ℤ) * h * Nz := by
      have hp1 : (2 : ℤ) <= (pow2 : ℤ) * h := by nlinarith only [hpow2Z, hh2Z]
      nlinarith only [hp1, hNz_gt, hNeff_nn]
     have h3 : (Δ : ℤ) * (2 * N_eff) <= (Δ : ℤ) * ((pow2 : ℤ) * h * Nz) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Δ)
     linarith only [h1, h3]
    have hid : (N_eff : ℤ) * ((pow2 : ℤ) * ((h : ℤ) ^ 2 * Nz - P₀ * h ^ 2) - 2 * (Δ_prof : ℤ) * h) -
      (pow2 : ℤ) * ((M₀ : ℤ) * h ^ 2 * Nz) =
      (pow2 : ℤ) * P₀ * h ^ 2 * ((Nz : ℤ) - N_eff) +
       (h : ℤ) * ((pow2 : ℤ) * Δ * h * Nz - 2 * (Δ_prof : ℤ) * N_eff) := by
     have hM_eq : (M₀ : ℤ) = (A : ℤ) - wY - P₀ := by linarith
     rw [hM_eq, hNeff]; ring
    nlinarith only [hmul, hid, hP0_term, hΔ_term, hh2Z]
 have hgoal : (M₀ : ℤ) * h ^ 2 * Nz <= (N_eff : ℤ) * uoM.mass h μ Aset :=
  le_of_mul_le_mul_left hgoal_pow hpow2_pos
 exact_mod_cast hgoal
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
theorem uDiy (R:Tri) (hirr:Irreducible R) (hh:1<=R.natDegree)
  (hsep:Polynomial.derivative R≠0) (w q d Δ P₀ M₀ N_eff:ℕ) (hq:0<q)
  (hRw:wd R wY<=w) (hRyz:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*w<Fintype.card Fld)
  (y:Idx->Fld[X]) (hy: ∀ i,(y i).natDegree<=q)
  (hM0:(M₀:ℤ)+P₀=(A:ℤ)-wY) (hM0pos:0<M₀)
  (hNeff:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (hMh:2*N_eff<=M₀*R.natDegree)
  (hprofile:2*(R.natDegree:ℤ)*w-R.natDegree^2*wY -
   (∑ i,(lineOrd R (BinaryIRSProfile.domain i) (y i):ℤ)^2) <=
   P₀*R.natDegree^2+2*Δ*R.natDegree)
  (hfull:(urs.fullLines R BinaryIRSProfile.domain y).card<A)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hcard: ∀ z∈S,A<=(Aset z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Aset z↔(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (hNbound: ∀ z∈S,
   normalDefect R BinaryIRSProfile.domain y (Aset z) w wY<=((Aset z).card:ℤ)-wY \/
   normalDefect R BinaryIRSProfile.domain y (Aset z) w wY<=N_eff):
  M₀*S.card<=2*N_eff*N*(4*d+2*q*R.natDegree+2) +
   M₀*(N*d+2*R.natDegree*d):=by
 classical
 let good:=S.filter fun z=> Aset z ⊆ lam BinaryIRSProfile.domain y R/\derivativeAlong R (P z) z≠0
 let missing:=S.filter fun z=> ¬ Aset z ⊆ lam BinaryIRSProfile.domain y R
 let dead:=S.filter fun z=> derivativeAlong R (P z) z=0
 have hqh:=uADT.uAV3 R hirr.ne_zero q d hRyz
 have hd:1<=d:=by have:=Nat.mul_pos hq (by omega:0<R.natDegree);omega
 have hμgood: ∀ z∈good,∀ i∈Aset z,1<=lineOrd R (BinaryIRSProfile.domain i) (y i):=by
  intro z hz i hi
  have hline:=(Finset.mem_filter.mp hz).2.1 hi
  have hp:=(Finset.mem_filter.mp hline).2;omega
 have hproper: ∀ z∈good,∃ i∈Aset z,lineOrd R (BinaryIRSProfile.domain i) (y i)<R.natDegree:=by
  intro z hz;by_contra hn;push_neg at hn
  have hsub:Aset z ⊆ urs.fullLines R BinaryIRSProfile.domain y:=by
   intro i hi;apply Finset.mem_filter.mpr
   exact ⟨Finset.mem_univ _,le_antisymm (uy0 hirr hh _ _) (hn i hi)⟩
  have:=(Finset.card_le_card hsub).trans_lt hfull
  have:=hcard z (Finset.mem_filter.mp hz).1;omega
 have hgood:M₀*good.card<=2*N_eff*N*(4*d+2*q*R.natDegree+2):=by
  let h:=R.natDegree
  let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
  let Nz:Fld->ℕ:=fun z=> (normalDefect R BinaryIRSProfile.domain y (Aset z) w wY).toNat
  have hN: ∀ z∈good,0<normalDefect R BinaryIRSProfile.domain y (Aset z) w wY:=by
   intro z hz;obtain ⟨i,hi,hin⟩:=hproper z hz
   exact uoM.uBB3 R hirr hh wY w q d hd hqh hRw hRyz
    BinaryIRSProfile.domain y hy z (P z) (Aset z)
    (hP z (Finset.mem_filter.mp hz).1) (hcurve z (Finset.mem_filter.mp hz).1)
    (Finset.mem_filter.mp hz).2.2 (hμgood z hz)
    (fun j hj=> (hmatch z (Finset.mem_filter.mp hz).1 j).mp hj) i hi hin
  have hNeq: ∀ z∈good,(Nz z:ℤ)=normalDefect R BinaryIRSProfile.domain y (Aset z) w wY:=
   fun z hz=> Int.toNat_of_nonneg (hN z hz).le
  have hNp: ∀ z∈good,0<Nz z:=fun z hz=> by have:=hNeq z hz;have:=hN z hz;omega
  let C:= ∏ z∈good,(2*Nz z)
  let τ:Fld->ℕ:=fun z=> C/(2*Nz z)
  have hC:0<C:=Finset.prod_pos (fun z hz=> Nat.mul_pos (by norm_num) (hNp z hz))
  have hτeq: ∀ z∈good,2*τ z*Nz z=C:=by
   intro z hz
   have hdvd:2*Nz z∣C:=Finset.dvd_prod_of_mem (fun z=> 2*Nz z) hz
   have he:=Nat.mul_div_cancel' hdvd
   change 2*(C/(2*Nz z))*Nz z=C;nlinarith only[he]
  have hτ: ∀ z∈good,2*(τ z:ℤ)*normalDefect R BinaryIRSProfile.domain y (Aset z) w wY<=C:=by
   intro z hz;rw[<- hNeq z hz];exact_mod_cast (hτeq z hz).le
  have hc:=uBPK R hirr hh w q d C hqh hC hRw hRyz y hy good P Aset τ
   (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hcurve z (Finset.mem_filter.mp hz).1)
   (fun _ hz=> (Finset.mem_filter.mp hz).2.2) hμgood
   (fun z hz=> hmatch z (Finset.mem_filter.mp hz).1) hτ
  have hμh: ∀ i,μ i<=h:=fun i=> uy0 hirr hh _ _
  have hpoint: ∀ z∈good,M₀*(C*h^2)<=2*N_eff*(τ z*uoM.mass h μ (Aset z)):=by
   intro z hz
   have hzS:=(Finset.mem_filter.mp hz).1
   have hNb:(Nz z:ℤ)<=((Aset z).card:ℤ)-wY\/(Nz z:ℤ)<=N_eff:=by
    rw[hNeq z hz];exact hNbound z hzS
   have hl:=uCW8 h w (Nz z) Δ P₀ M₀ N_eff μ (Aset z) hμh (hμgood z hz)
    (hcard z hzS) (hNeq z hz) hM0 hNeff hMh hNb hprofile
   have hm:=Nat.mul_le_mul_left (2*τ z) hl
   have he:=congrArg (fun k:ℕ=> M₀*k*h^2) (hτeq z hz)
   nlinarith only[hm,he]
  have hs:=Finset.sum_le_sum hpoint
  simp only[Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum] at hs
  have htot:(C*h^2)*(M₀*good.card) <=
    (C*h^2)*(2*N_eff*N*(4*d+2*q*h+2)):=by
   nlinarith only[hc,hs]
  exact Nat.le_of_mul_le_mul_left htot (Nat.mul_pos hC (pow_pos (by dsimp[h];omega) 2))
 have hmissing:missing.card<=N*d:=uAaH R hirr.ne_zero q d N hRyz
  (by rw[BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P Aset hcurve
  (fun z hz i hi=> (hmatch z hz i).mp hi)
 have hdead:dead.card<=2*R.natDegree*d:=
  uAaF R hirr (by omega) hsep wY w q d hRw hRyz hF S P hcurve
 have hcover:S ⊆ good ∪ missing ∪ dead:=by
  intro z hz
  by_cases ha:Aset z ⊆ lam BinaryIRSProfile.domain y R
  ·by_cases hd0:derivativeAlong R (P z) z=0
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hd0⟩)
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,hd0⟩))
  ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
 have hScard:S.card<=good.card+missing.card+dead.card:=
  (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_right (Finset.card_union_le _ _) _))
 nlinarith only[hScard,hgood,hmissing,hdead]
theorem uDiz (R : Tri) (hirr : Irreducible R) (hh : 2 <= R.natDegree)
  (hsep : Polynomial.derivative R ≠ 0) (w q d Δ Δ_prof pow2 P₀ M₀ N_eff : ℕ)
  (hq : 0 < q) (hpow2 : 1 <= pow2) (hΔ_le : Δ_prof <= Δ)
  (hRw : wd R wY <= w) (hRyz : WtLE 0 q 1 d R)
  (hF : 2 * R.natDegree * w < Fintype.card Fld)
  (y : Idx -> Fld[X]) (hy : ∀ i, (y i).natDegree <= q)
  (hM0 : (M₀ : ℤ) + P₀ = (A : ℤ) - wY) (hM0pos : 0 < M₀)
  (hNeff : (N_eff : ℤ) = (A : ℤ) - wY + Δ)
  (hMhA : 2 * (A - wY) <= M₀ * R.natDegree)
  (hprofile : (pow2 : ℤ) * (2 * (R.natDegree : ℤ) * w - R.natDegree ^ 2 * wY -
   (∑ i, (lineOrd R (BinaryIRSProfile.domain i) (y i) : ℤ) ^ 2)) <=
   (pow2 : ℤ) * P₀ * R.natDegree ^ 2 + 2 * (Δ_prof : ℤ) * R.natDegree)
  (hfull : (urs.fullLines R BinaryIRSProfile.domain y).card < A)
  (S : Finset Fld) (P : Fld -> Fld[X]) (Aset : Fld -> Finset Idx)
  (hP : ∀ z ∈ S, (P z).natDegree <= wY)
  (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
  (hcard : ∀ z ∈ S, A <= (Aset z).card)
  (hmatch : ∀ z ∈ S, ∀ i, i ∈ Aset z ↔ (P z).eval (BinaryIRSProfile.domain i) = (y i).eval z)
  (hNbound : ∀ z ∈ S,
   normalDefect R BinaryIRSProfile.domain y (Aset z) w wY <= ((Aset z).card : ℤ) - wY \/
   normalDefect R BinaryIRSProfile.domain y (Aset z) w wY <= N_eff)
  (hlow_def : Δ_prof = 0 \/ ∀ z ∈ S,
   (Δ_prof : ℤ) <= (pow2 : ℤ) * ((w : ℤ) - (∑ i ∈ Aset z, (lineOrd R (BinaryIRSProfile.domain i) (y i) : ℤ)) +
    ((Aset z).card - (A : ℤ)))) :
  M₀ * S.card <= 2 * N_eff * N * (4 * d + 2 * q * R.natDegree + 2) +
   M₀ * (N * d + 2 * R.natDegree * d) := by
 classical
 have hh1 : 1 <= R.natDegree := by omega
 let good := S.filter fun z => Aset z ⊆ lam BinaryIRSProfile.domain y R /\ derivativeAlong R (P z) z ≠ 0
 let missing := S.filter fun z => ¬ Aset z ⊆ lam BinaryIRSProfile.domain y R
 let dead := S.filter fun z => derivativeAlong R (P z) z = 0
 have hqh := uADT.uAV3 R hirr.ne_zero q d hRyz
 have hd : 1 <= d := by have := Nat.mul_pos hq (by omega : 0 < R.natDegree); omega
 have hμgood : ∀ z ∈ good, ∀ i ∈ Aset z, 1 <= lineOrd R (BinaryIRSProfile.domain i) (y i) := by
  intro z hz i hi
  have hline := (Finset.mem_filter.mp hz).2.1 hi
  have hp := (Finset.mem_filter.mp hline).2; omega
 have hproper : ∀ z ∈ good, ∃ i ∈ Aset z, lineOrd R (BinaryIRSProfile.domain i) (y i) < R.natDegree := by
  intro z hz; by_contra hn; push_neg at hn
  have hsub : Aset z ⊆ urs.fullLines R BinaryIRSProfile.domain y := by
   intro i hi; apply Finset.mem_filter.mpr
   exact ⟨Finset.mem_univ _, le_antisymm (uy0 hirr hh1 _ _) (hn i hi)⟩
  have := (Finset.card_le_card hsub).trans_lt hfull
  have := hcard z (Finset.mem_filter.mp hz).1; omega
 have hgood : M₀ * good.card <= 2 * N_eff * N * (4 * d + 2 * q * R.natDegree + 2) := by
  let h := R.natDegree
  let μ : Idx -> ℕ := fun i => lineOrd R (BinaryIRSProfile.domain i) (y i)
  let Nz : Fld -> ℕ := fun z => (normalDefect R BinaryIRSProfile.domain y (Aset z) w wY).toNat
  have hN : ∀ z ∈ good, 0 < normalDefect R BinaryIRSProfile.domain y (Aset z) w wY := by
   intro z hz; obtain ⟨i, hi, hin⟩ := hproper z hz
   exact uoM.uBB3 R hirr hh1 wY w q d hd hqh hRw hRyz
    BinaryIRSProfile.domain y hy z (P z) (Aset z)
    (hP z (Finset.mem_filter.mp hz).1) (hcurve z (Finset.mem_filter.mp hz).1)
    (Finset.mem_filter.mp hz).2.2 (hμgood z hz)
    (fun j hj => (hmatch z (Finset.mem_filter.mp hz).1 j).mp hj) i hi hin
  have hNeq : ∀ z ∈ good, (Nz z : ℤ) = normalDefect R BinaryIRSProfile.domain y (Aset z) w wY :=
   fun z hz => Int.toNat_of_nonneg (hN z hz).le
  have hNp : ∀ z ∈ good, 0 < Nz z := fun z hz => by have := hNeq z hz; have := hN z hz; omega
  let C := ∏ z ∈ good, (2 * Nz z)
  let τ : Fld -> ℕ := fun z => C / (2 * Nz z)
  have hC : 0 < C := Finset.prod_pos (fun z hz => Nat.mul_pos (by norm_num) (hNp z hz))
  have hτeq : ∀ z ∈ good, 2 * τ z * Nz z = C := by
   intro z hz
   have hdvd : 2 * Nz z ∣ C := Finset.dvd_prod_of_mem (fun z => 2 * Nz z) hz
   have he := Nat.mul_div_cancel' hdvd
   change 2 * (C / (2 * Nz z)) * Nz z = C; nlinarith only [he]
  have hτ : ∀ z ∈ good, 2 * (τ z : ℤ) * normalDefect R BinaryIRSProfile.domain y (Aset z) w wY <= C := by
   intro z hz; rw [<- hNeq z hz]; exact_mod_cast (hτeq z hz).le
  have hc := uBPK R hirr hh1 w q d C hqh hC hRw hRyz y hy good P Aset τ
   (fun z hz => hP z (Finset.mem_filter.mp hz).1)
   (fun z hz => hcurve z (Finset.mem_filter.mp hz).1)
   (fun _ hz => (Finset.mem_filter.mp hz).2.2) hμgood
   (fun z hz => hmatch z (Finset.mem_filter.mp hz).1) hτ
  have hμh : ∀ i, μ i <= h := fun i => uy0 hirr hh1 _ _
  have hpoint : ∀ z ∈ good, M₀ * (C * h ^ 2) <= 2 * N_eff * (τ z * uoM.mass h μ (Aset z)) := by
   intro z hz
   have hzS := (Finset.mem_filter.mp hz).1
   have hNb : (Nz z : ℤ) <= ((Aset z).card : ℤ) - wY \/ (Nz z : ℤ) <= N_eff := by
    rw [hNeq z hz]; exact hNbound z hzS
   have hNlow_z : Δ_prof = 0 \/ (Δ_prof : ℤ) <= (pow2 : ℤ) * ((Nz z : ℤ) - ((A : ℤ) - wY)) := by
    rcases hlow_def with rfl | hld
    · exact Or.inl rfl
    · right
      have hNz_id : (Nz z : ℤ) = (w : ℤ) - wY - (∑ i ∈ Aset z, (μ i : ℤ)) + (Aset z).card :=
       (hNeq z hz).trans (u6A.uASz μ (Aset z) w wY (hμgood z hz))
      have hldz := hld z hzS
      have heq_z : (Nz z : ℤ) - ((A : ℤ) - wY) =
        (w : ℤ) - (∑ i ∈ Aset z, (μ i : ℤ)) + ((Aset z).card - (A : ℤ)) := by
       linarith only [hNz_id]
      rwa [heq_z]
   have hl := uCW7 h w (Nz z) Δ Δ_prof pow2 P₀ M₀ N_eff μ (Aset z)
    hh hpow2 hΔ_le hμh (hμgood z hz) (hcard z hzS) (hNeq z hz) hM0 hNeff hMhA hNb hNlow_z hprofile
   have hm := Nat.mul_le_mul_left (2 * τ z) hl
   have he := congrArg (fun k : ℕ => M₀ * k * h ^ 2) (hτeq z hz)
   nlinarith only [hm, he]
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_const, nsmul_eq_mul, <- Finset.mul_sum] at hs
  have htot : (C * h ^ 2) * (M₀ * good.card) <=
    (C * h ^ 2) * (2 * N_eff * N * (4 * d + 2 * q * h + 2)) := by
   nlinarith only [hc, hs]
  exact Nat.le_of_mul_le_mul_left htot (Nat.mul_pos hC (pow_pos (by dsimp [h]; omega) 2))
 have hmissing : missing.card <= N * d := uAaH R hirr.ne_zero q d N hRyz
  (by rw [BinaryIRSProfile.card_index]; rfl) BinaryIRSProfile.domain y hy S P Aset hcurve
  (fun z hz i hi => (hmatch z hz i).mp hi)
 have hdead : dead.card <= 2 * R.natDegree * d :=
  uAaF R hirr (by omega) hsep wY w q d hRw hRyz hF S P hcurve
 have hcover : S ⊆ good ∪ missing ∪ dead := by
  intro z hz
  by_cases ha : Aset z ⊆ lam BinaryIRSProfile.domain y R
  · by_cases hd0 : derivativeAlong R (P z) z = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hd0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, ha, hd0⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, ha⟩))
 have hScard : S.card <= good.card + missing.card + dead.card :=
  (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_right (Finset.card_union_le _ _) _))
 nlinarith only [hScard, hgood, hmissing, hdead]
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
theorem uBWa (R:Tri) (hirr:Irreducible R) (hh:1<=R.natDegree)
  (hsep:Polynomial.derivative R≠0) (w q d Δ N_eff β:ℕ) (hq:0<q)
  (hRw:wd R wY<=w) (hRyz:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*w<Fintype.card Fld)
  (hNeff:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (hβ:10000*R.natDegree<=β)
  (y:Idx->Fld[X]) (hy: ∀ i,(y i).natDegree<=q)
  (hβeq:(∑ i,lineOrd R (BinaryIRSProfile.domain i) (y i))+β=R.natDegree*A)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hcard: ∀ z∈S,A<=(Aset z).card)
  (hmatch: ∀ z∈S,∀ i∈Aset z,(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (hNbound: ∀ z∈S,
   normalDefect R BinaryIRSProfile.domain y (Aset z) w wY<=((Aset z).card:ℤ)-wY \/
   normalDefect R BinaryIRSProfile.domain y (Aset z) w wY<=N_eff):
  10000^2*S.card<=2*N_eff*(8*N*d+10000*(4*q*R.natDegree+1)) +
   10000^2*(N*d+2*R.natDegree*d):=by
 classical
 by_cases hS:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=hS
  let h:=R.natDegree
  let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
  let good:=S.filter fun z=> Aset z ⊆ lam BinaryIRSProfile.domain y R/\derivativeAlong R (P z) z≠0
  let missing:=S.filter fun z=> ¬ Aset z ⊆ lam BinaryIRSProfile.domain y R
  let dead:=S.filter fun z=> derivativeAlong R (P z) z=0
  have hμgood: ∀ z∈good,∀ i∈Aset z,1<=μ i:=by
   intro z hz i hi
   have hline:=(Finset.mem_filter.mp hz).2.1 hi
   have hp:=(Finset.mem_filter.mp hline).2;dsimp only[μ];omega
  have hgood:10000^2*good.card<=2*N_eff*(8*N*d+10000*(4*q*h+1)):=by
   by_cases hgne:good.Nonempty
   ·obtain ⟨zg,hzg⟩:=hgne
    have hzgS:=(Finset.mem_filter.mp hzg).1
    have hwlow:h*wY<=w:=by
     have:=uA9R R hirr.ne_zero wY
     rw[mul_comm] at this
     exact this.trans hRw
    have hdef_eq:normalDefect R BinaryIRSProfile.domain y (Aset zg) w wY =
      (w:ℤ)-wY-(∑ i∈Aset zg,(μ i:ℤ))+(Aset zg).card:=
     u6A.uASz μ (Aset zg) w wY (hμgood zg hzg)
    have hsum_le: ∑ i∈Aset zg,μ i <= ∑ i,μ i:=
     Finset.sum_le_univ_sum_of_nonneg (fun _=> Nat.zero_le _)
    have hN_le:(w:ℤ) - ∑ i∈Aset zg,(μ i:ℤ)<=Δ:=by
     rcases hNbound zg hzgS with h1 | h2
     ·rw[hdef_eq] at h1;linarith
     ·rw[hdef_eq] at h2;have:(A:ℤ)<=(Aset zg).card:=by exact_mod_cast hcard zg hzgS
      linarith
    have hβN':β<=4*h*N_eff:=by
     have h1:(h:ℤ)*wY<=w:=by exact_mod_cast hwlow
     have h2:(∑ i∈Aset zg,(μ i:ℤ)) <= ∑ i,(μ i:ℤ):=by exact_mod_cast hsum_le
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast hβeq
     have hh1:(1:ℤ)<=h:=by exact_mod_cast hh
     have hΔnn:(0:ℤ)<=Δ:=Nat.cast_nonneg Δ
     have hAD:(0:ℤ)<=(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     exact_mod_cast (show (β:ℤ)<=4*h*N_eff by nlinarith only[h1,h2,h3,hN_le,hh1,hΔnn,hAD,hNeff])
    let Q:= ∑ i,(d-q*μ i)
    let U:=4*(∑ i,μ i)+β
    let E:=u9k.parameter h q Q β
    have hqh:q*h<=d:=uADT.uAV3 R hirr.ne_zero q d hRyz
    have hqd: ∀ i,q*μ i<=d:=fun i=>
     (Nat.mul_le_mul_left q (uy0 hirr hh _ _)).trans hqh
    have hQ:(Q:ℤ) = ∑ i,((d:ℤ)-q*μ i):=by
     dsimp only[Q];rw[Nat.cast_sum]
     apply Finset.sum_congr rfl;intro i _;rw[Nat.cast_sub (hqd i),Nat.cast_mul]
    have hQle:Q<=N*d:=by
     calc
      Q <= ∑ _:Idx,d:=Finset.sum_le_sum fun i _=> Nat.sub_le _ _
      _=Fintype.card Idx*d:=by simp
      _=N*d:=by rw[BinaryIRSProfile.card_index];rfl
    have hβpos:0<β:=by clear * - hh hβ;omega
    have hU:0<U:=by dsimp[U];omega
    have hbias: ∀ z∈good,(β:ℤ)+4*h*((Aset z).card-A:ℕ) <=
      umQ.bias (fun _=> 4*h) (Aset z) U:=by
     intro z hz
     have hzS:=(Finset.mem_filter.mp hz).1
     have hcz:=hcard z hzS
     unfold umQ.bias
     simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_sub hcz]
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast hβeq
     dsimp[U];push_cast;linarith only[h3]
    have hdefect: ∀ z∈good,
      normalDefect R BinaryIRSProfile.domain y (Aset z) w wY <=
       N_eff+((Aset z).card-A:ℕ):=by
     intro z hz
     have hzS:=(Finset.mem_filter.mp hz).1
     have hcz:=hcard z hzS
     rw[Nat.cast_sub hcz]
     rcases hNbound z hzS with h1 | h2
     ·linarith
     ·linarith
    have hb: ∀ z∈good,0<umQ.bias (fun _=> 4*h) (Aset z) U:=fun z hz=> by
     have hb0:=hbias z hz
     have hx:(0:ℤ)<=4*h*((Aset z).card-A:ℕ):=by positivity
     have hβ0:(0:ℤ)<β:=by exact_mod_cast hβpos
     linarith
    have hslope: ∀ z∈good,2*(β:ℤ)*normalDefect R BinaryIRSProfile.domain y (Aset z) w wY <=
      (2*N_eff:ℕ)*umQ.bias (fun _=> 4*h) (Aset z) U:=by
     intro z hz
     have hn0:=hdefect z hz
     have hb0:=hbias z hz
     have hβN'':(β:ℤ)<=4*h*N_eff:=by exact_mod_cast hβN'
     have h1:=mul_le_mul_of_nonneg_left hn0 (show 0<=2*(β:ℤ) by positivity)
     have h2:=mul_le_mul_of_nonneg_right hβN'' (Nat.cast_nonneg ((Aset z).card-A))
     have h3:=mul_le_mul_of_nonneg_left hb0 (show 0<=2*(N_eff:ℤ) by positivity)
     push_cast;linarith only[h1,h2,h3]
    have hNeff_pos:0<N_eff:=by
     have:(0:ℤ)<(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     omega
    have hc:=umQ.uAQD R hirr wY w q d U E (2*N_eff) hRw hRyz
     BinaryIRSProfile.domain y hy (fun _=> 4*h) hU
     (u9k.uCeu h q Q β) (by positivity)
     (fun _=> u9k.uCev h q Q β)
     (u9k.uCSH h q d Q β μ (by omega) hβpos hQ)
     good P Aset (fun _=> β)
     (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
     (fun z hz=> hcurve z (Finset.mem_filter.mp hz).1)
     (fun _ hz=> (Finset.mem_filter.mp hz).2.2) hμgood
     (fun z hz=> hmatch z (Finset.mem_filter.mp hz).1) hb hslope
    have hc':good.card*β<=h*(2*N_eff)*E:=by simpa using hc
    have hcard1:10000*good.card<=2*N_eff*E:=by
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
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 hQle)) _
    calc
     10000^2*good.card=10000*(10000*good.card):=by ring
     _<=10000*(2*N_eff*E):=Nat.mul_le_mul_left 10000 hcard1
     _=2*N_eff*(10000*E):=by ring
     _<=2*N_eff*(8*N*d+10000*(4*q*h+1)):=Nat.mul_le_mul_left _ hE
   ·rw[Finset.not_nonempty_iff_eq_empty.mp hgne];simp
  have hmissing:missing.card<=N*d:=uAaH R hirr.ne_zero q d N hRyz
   (by rw[BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P Aset hcurve hmatch
  have hdead:dead.card<=2*R.natDegree*d:=
   uAaF R hirr (by omega) hsep wY w q d hRw hRyz hF S P hcurve
  have hcover:S ⊆ good ∪ missing ∪ dead:=by
   intro z hz
   by_cases ha:Aset z ⊆ lam BinaryIRSProfile.domain y R
   ·by_cases hd0:derivativeAlong R (P z) z=0
    ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hd0⟩)
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,hd0⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
  have hScard:S.card<=good.card+missing.card+dead.card:=
   (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  nlinarith only[hScard,hgood,hmissing,hdead]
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
theorem uBXX
  (u₀ u₁:Idx->Fld) (q₀ h_orig h₀ d Δ P₀ M₀ N_eff:ℕ)
  (hq₀:1<=q₀) (hh₀:1<=h₀) (hM0pos:0<M₀)
  (hM0:(M₀:ℤ)+P₀=(A:ℤ)-wY)
  (hNeff:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (hMh:2*N_eff<=M₀*(h₀+1))
  (R:Tri) (hirr:Irreducible R) (hh:1<=R.natDegree)
  (q:ℕ) (hq:1<=q) (hqh_eq:q*R.natDegree=q₀*h_orig) (hRle:R.natDegree<=h_orig)
  (hRyz:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*wd R wY<Fintype.card Fld)
  (hfull:(urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q)).card<A)
  (hprofile:2*(R.natDegree:ℤ)*wd R wY-R.natDegree^2*wY -
   (∑ i,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)^2) <=
   P₀*R.natDegree^2+2*Δ*R.natDegree)
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hcard: ∀ z∈S,A<=(Aset z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Aset z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (hbad: ∀ z∈S,ufs u₀ u₁ (Aset z))
  (hNbound: ∀ z∈S,
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY <=
    ((Aset z).card:ℤ)-wY \/
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY<=N_eff)
  (C_per_d C_per_h:ℚ)
  (hCd_ark:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))<=C_per_d)
  (hCd_1:(1:ℚ)<=C_per_d)
  (hCd_c7:((2*N_eff*N*4:ℕ):ℚ)/(M₀:ℚ)+(N:ℚ)<=C_per_d)
  (hCh_ark:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=C_per_h)
  (hCh_c7:((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(M₀:ℚ)<=C_per_h):
  (S.card:ℚ)<=C_per_d*(d:ℚ)+4*(h_orig:ℚ)*(d:ℚ)+C_per_h*(h_orig:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q S P Aset with
 | ind h ih=>
  subst heq
  by_cases hsmall:R.natDegree<=h₀
  ·
   have hH: ∀ j a,((R.coeff j).coeff a).natDegree<=d:=
    uwg R q d hRyz
   have hark:=un4 u₀ u₁ q hq R R.natDegree d hirr.ne_zero le_rfl hH
    S P Aset hP hcurve hcard (fun z hz i hi=> (hmatch z hz i).mp hi) hbad
   have hmax_le:max (d:ℚ) (uhQ q R.natDegree d) <=
     C_per_d*(d:ℚ)+4*(h_orig:ℚ)*(d:ℚ)+C_per_h*(h_orig:ℚ):=by
    apply max_le
    ·have h1:(0:ℚ)<=4*(h_orig:ℚ)*(d:ℚ):=by positivity
     have h2:(0:ℚ)<=C_per_h*(h_orig:ℚ):=by
      have:(0:ℚ)<=C_per_h:=le_trans (by positivity) hCh_ark
      positivity
     nlinarith only[hCd_1,h1,h2,show (0:ℚ)<=(d:ℚ) by positivity]
    ·unfold uhQ
     dsimp only
     have hqh_q:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(h_orig:ℚ):=by exact_mod_cast hqh_eq
     have hRle0:(R.natDegree:ℚ)<=(h₀:ℚ):=by exact_mod_cast hsmall
     have hsub_le:((R.natDegree-(2*wY+1):ℕ):ℚ)<=((h₀-(2*wY+1):ℕ):ℚ):=by
      exact_mod_cast Nat.sub_le_sub_right hsmall (2*wY+1)
     have htheta_nn:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
     have hwY_ge1:(1:ℚ)<=2*(wY:ℚ)-1:=by dsimp[wY];norm_num
     have hpsi_le:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
       2*((R.natDegree-(2*wY+1):ℕ):ℚ) <=
       1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
      nlinarith only[hRle0,hsub_le,hwY_ge1]
     have hd_nn:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
     have hh_nn:(0:ℚ)<=(h_orig:ℚ):=Nat.cast_nonneg h_orig
     have htdpsi:=mul_le_mul_of_nonneg_left hpsi_le (mul_nonneg htheta_nn hd_nn)
     rw[hqh_q,mul_right_comm (q:ℚ) ((N-wY-1:ℕ):ℚ) (R.natDegree:ℚ),hqh_q]
     nlinarith only[hCd_ark,hCh_ark,hRle0,htdpsi,hd_nn,hh_nn,
      show (0:ℚ)<=4*(h_orig:ℚ)*(d:ℚ) by positivity]
   exact hark.trans hmax_le
  ·
   have hbig:h₀+1<=R.natDegree:=by omega
   by_cases hY:Polynomial.derivative R=0
   ·by_cases hX:unf.dXPoly R=0
    ·
     let T:=twistPoly R
     have hback:frobLift T=R:=uATd R hY hX
     have hTi:Irreducible T:=uAha R hirr hY hX
     have hdeg:R.natDegree=T.natDegree*2:=by rw[<- hback,uAGc]
     have hTpos:1<=T.natDegree:=by omega
     have hTlt:T.natDegree<R.natDegree:=by omega
     have hspace:wd R wY=2*wd T wY:=by
      rw[<- hback,uAmJ T hTi.ne_zero wY]
     let S':=S.image (sqrtF:Fld->Fld)
     let P':Fld->Fld[X]:=fun t=> P (t^2)
     let A':Fld->Finset Idx:=fun t=> Aset (t^2)
     have hSq: ∀ t∈S',t^2∈S:=by
      intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
     have hScard:S'.card=S.card:=Finset.card_image_of_injective S uAmT
     have hwt:WtLE 0 (2*q) 1 d T:=uAjY T q d (by rwa [hback])
     have hF':2*T.natDegree*wd T wY<Fintype.card Fld:=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
     have hexp: ∀ i,Polynomial.expand Fld 2 (linePow u₀ u₁ q i)=linePow u₀ u₁ (2*q) i:=
      uATN u₀ u₁ q
     have hm: ∀ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) =
       2*lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
      intro i;rw[<- hback,uAUg T hTi.ne_zero,hexp]
     have hfull':(urs.fullLines T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q))).card<A:=by
      have heq_fl:urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q) =
        urs.fullLines T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)):=by
       rw[<- hback,uAoL.uAv1 T hTi.ne_zero]
       simp only[hexp]
      exact heq_fl ▸ hfull
     have hprofile':2*(T.natDegree:ℤ)*wd T wY-T.natDegree^2*wY -
       (∑ i,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):ℤ)^2) <=
       P₀*T.natDegree^2+2*Δ*T.natDegree:=by
      rw[hdeg,hspace] at hprofile
      simp_rw[hm,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at hprofile
      rw[<- Finset.mul_sum] at hprofile
      have hΔnn:(0:ℤ)<=Δ*T.natDegree:=by positivity
      nlinarith only[hprofile,hΔnn]
     have hcurve': ∀ t∈S',triEval T t (P' t)=0:=by
      intro t ht
      have hc:=hcurve _ (hSq t ht)
      rw[<- hback] at hc
      exact eq_zero_of_pow_eq_zero ((uAm2 T t (P' t)).symm.trans hc)
     have hmatch': ∀ t∈S',∀ i,i∈A' t ↔
       (P' t).eval (BinaryIRSProfile.domain i)=u₀ i+t^(2*q)*u₁ i:=by
      intro t ht i
      have hm0:=hmatch _ (hSq t ht) i
      rwa [show (t^2)^q=t^(2*q) by rw[<- pow_mul]] at hm0
     have hNbound': ∀ t∈S',
       normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY <=
        ((A' t).card:ℤ)-wY \/
       normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=N_eff:=by
      intro t ht
      have htS:=hSq t ht
      let sT:ℤ:= ∑ i∈A' t,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):ℤ)
      let sR:ℤ:= ∑ i∈Aset (t^2),(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)
      have hs_eq:sR=2*sT:=by
       dsimp[sR,sT,A'];simp_rw[hm,Nat.cast_mul,Nat.cast_ofNat];rw[<- Finset.mul_sum]
      let sumT:ℤ:= ∑ i∈A' t,((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)
      let sumR:ℤ:= ∑ i∈A' t,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ)
      have hsum_rel:sumR<=2*sumT+(A' t).card:=by
       have hpt: ∀ i∈A' t,
         ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ) <=
         2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1:=by
        intro i _;rw[hm i];omega
       calc
        sumR <= ∑ i∈A' t,(2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1):=
          Finset.sum_le_sum hpt
        _=2*sumT+(A' t).card:=by
          rw[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
      by_cases hcase:(wd T wY:ℤ)-sumT<=(A' t).card
      ·left;change (wd T wY:ℤ)-wY-sumT<=_;linarith
      ·have hT_le_R:normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY <=
         normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset (t^2)) (wd R wY) wY:=by
        change (wd T wY:ℤ)-wY-sumT<=(wd R wY:ℤ)-wY-sumR
        have hw2:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast hspace
        linarith
       rcases hNbound (t^2) htS with h1 | h2
       ·left;exact hT_le_R.trans h1
       ·right;exact hT_le_R.trans h2
     have hbT:=ih T.natDegree hTlt T hTi hTpos (2*q) (by omega)
      (by rw[<- hqh_eq,hdeg];ring) (by omega) hwt hF' hfull' hprofile'
      S' P' A' (fun t ht=> hP _ (hSq t ht)) hcurve' (fun t ht=> hcard _ (hSq t ht))
      hmatch' (fun t ht=> hbad _ (hSq t ht)) hNbound' rfl
     rwa [hScard] at hbT
    ·
     have hc:=unf.uAaG R hirr (by omega) hY hX (wd R wY)
      (uoN.u32 R wY) hF S P hcurve
     have hyz:=uAQ1.uAnb R hirr.ne_zero q d (by omega) hRyz
     have hm:S.card<=4*h_orig*d:=by nlinarith only[hc,hyz,hRle]
     have h1:(0:ℚ)<=C_per_d*(d:ℚ):=mul_nonneg (le_trans (by norm_num) hCd_1) (Nat.cast_nonneg _)
     have h2:(0:ℚ)<=C_per_h*(h_orig:ℚ):=mul_nonneg (le_trans (by positivity) hCh_ark) (Nat.cast_nonneg _)
     have hmQ:(S.card:ℚ)<=4*(h_orig:ℚ)*(d:ℚ):=by exact_mod_cast hm
     linarith only[hmQ,h1,h2]
   ·
    have hMh':2*N_eff<=M₀*R.natDegree:=hMh.trans (Nat.mul_le_mul_left M₀ hbig)
    have hc:=uDiy R hirr hh hY (wd R wY) q d Δ P₀ M₀ N_eff (by omega) le_rfl hRyz hF
     (linePow u₀ u₁ q) (ugF u₀ u₁ q) hM0 hM0pos hNeff hMh' hprofile hfull
     S P Aset hP hcurve hcard (fun z hz i=> by rw[udz];exact hmatch z hz i) hNbound
    have hM0Q:(0:ℚ)<(M₀:ℚ):=by exact_mod_cast hM0pos
    have hcQ:(M₀:ℚ)*(S.card:ℚ) <=
      (2*N_eff*N:ℕ)*(4*(d:ℚ)+2*(q:ℚ)*(R.natDegree:ℚ)+2) +
      (M₀:ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
     have hc':((M₀*S.card:ℕ):ℚ) <=
       ((2*N_eff*N*(4*d+2*q*R.natDegree+2)+M₀*(N*d+2*R.natDegree*d):ℕ):ℚ):=by
      exact_mod_cast hc
     push_cast at hc' ⊢;linarith only[hc']
    have hqh_q:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(h_orig:ℚ):=by exact_mod_cast hqh_eq
    have h1_le_h:(1:ℚ)<=(h_orig:ℚ):=by exact_mod_cast (le_trans hh hRle)
    have hRle_q:(R.natDegree:ℚ)<=(h_orig:ℚ):=by exact_mod_cast hRle
    have hdiv:(S.card:ℚ) <=
      (((2*N_eff*N*4:ℕ):ℚ)/(M₀:ℚ)+(N:ℚ))*(d:ℚ) +
      2*(R.natDegree:ℚ)*(d:ℚ) +
      (((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(M₀:ℚ))*(h_orig:ℚ):=by
     refine le_of_mul_le_mul_left ?_ hM0Q
     have hNE:(0:ℚ)<=2*((2*N_eff*N:ℕ):ℚ):=by positivity
     have h2h:=mul_le_mul_of_nonneg_left h1_le_h hNE
     field_simp[hM0Q.ne']
     push_cast at hcQ h2h ⊢
     rw[mul_assoc (2:ℚ) (q:ℚ) (R.natDegree:ℚ),hqh_q] at hcQ
     linarith only[hcQ,h2h]
    have hd_nn:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
    have hh_nn:(0:ℚ)<=(h_orig:ℚ):=Nat.cast_nonneg h_orig
    nlinarith only[hdiv,hCd_c7,hCh_c7,hRle_q,hd_nn,hh_nn]
theorem uAqF
  (u₀ u₁ : Idx -> Fld) (q₀ h_orig h₀ d Δ Δ_prof P₀ M₀ N_eff : ℕ)
  (hq₀ : 1 <= q₀) (hh₀ : 1 <= h₀) (hM0pos : 0 < M₀) (hΔ_le : Δ_prof <= Δ)
  (hM0 : (M₀ : ℤ) + P₀ = (A : ℤ) - wY)
  (hNeff : (N_eff : ℤ) = (A : ℤ) - wY + Δ)
  (hMhA : 2 * (A - wY) <= M₀ * (h₀ + 1))
  (R : Tri) (hirr : Irreducible R) (hh : 1 <= R.natDegree)
  (q pow2 : ℕ) (hq : 1 <= q) (hpow2 : 1 <= pow2)
  (hqh_eq : q * R.natDegree = q₀ * h_orig) (hRle : R.natDegree <= h_orig)
  (hRyz : WtLE 0 q 1 d R)
  (hF : 2 * R.natDegree * wd R wY < Fintype.card Fld)
  (hfull : (urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q)).card < A)
  (hprofile : (pow2 : ℤ) * (2 * (R.natDegree : ℤ) * wd R wY - R.natDegree ^ 2 * wY -
   (∑ i, (lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ) ^ 2)) <=
   (pow2 : ℤ) * P₀ * R.natDegree ^ 2 + 2 * (Δ_prof : ℤ) * R.natDegree)
  (S : Finset Fld) (P : Fld -> Fld[X]) (Aset : Fld -> Finset Idx)
  (hP : ∀ z ∈ S, (P z).natDegree <= wY)
  (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
  (hcard : ∀ z ∈ S, A <= (Aset z).card)
  (hmatch : ∀ z ∈ S, ∀ i, i ∈ Aset z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
  (hbad : ∀ z ∈ S, ufs u₀ u₁ (Aset z))
  (hNbound : ∀ z ∈ S,
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY <=
    ((Aset z).card : ℤ) - wY \/
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY <= N_eff)
  (hlow_def : Δ_prof = 0 \/ ∀ z ∈ S,
   (Δ_prof : ℤ) <= (pow2 : ℤ) * ((wd R wY : ℤ) -
    (∑ i ∈ Aset z, (lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
    ((Aset z).card - (A : ℤ))))
  (C_per_d C_per_h : ℚ)
  (hCd_ark : (2 * (h₀ : ℚ) - 1) + (((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ)) *
   (1 + (2 * (wY : ℚ) - 1) * (2 * (h₀ : ℚ) - 1) + 2 * ((h₀ - (2 * wY + 1) : ℕ) : ℚ)) <= C_per_d)
  (hCd_1 : (1 : ℚ) <= C_per_d)
  (hCd_c7 : ((2 * N_eff * N * 4 : ℕ) : ℚ) / (M₀ : ℚ) + (N : ℚ) <= C_per_d)
  (hCh_ark : (q₀ : ℚ) * ((((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ)) + ((N - wY - 1 : ℕ) : ℚ)) <= C_per_h)
  (hCh_c7 : ((2 * N_eff * N * (2 * q₀ + 2) : ℕ) : ℚ) / (M₀ : ℚ) <= C_per_h) :
  (S.card : ℚ) <= C_per_d * (d : ℚ) + 4 * (h_orig : ℚ) * (d : ℚ) + C_per_h * (h_orig : ℚ) := by
 classical
 generalize heq : R.natDegree = h
 induction h using Nat.strong_induction_on generalizing R q pow2 S P Aset with
 | ind h ih =>
  subst heq
  by_cases hsmall : R.natDegree <= h₀
  · have hH : ∀ j a, ((R.coeff j).coeff a).natDegree <= d :=
     uwg R q d hRyz
    have hark := un4 u₀ u₁ q hq R R.natDegree d hirr.ne_zero le_rfl hH
     S P Aset hP hcurve hcard (fun z hz i hi => (hmatch z hz i).mp hi) hbad
    have hmax_le : max (d : ℚ) (uhQ q R.natDegree d) <=
      C_per_d * (d : ℚ) + 4 * (h_orig : ℚ) * (d : ℚ) + C_per_h * (h_orig : ℚ) := by
     apply max_le
     · have h1 : (0 : ℚ) <= 4 * (h_orig : ℚ) * (d : ℚ) := by positivity
       have h2 : (0 : ℚ) <= C_per_h * (h_orig : ℚ) := by
        have : (0 : ℚ) <= C_per_h := le_trans (by positivity) hCh_ark
        positivity
       nlinarith only [hCd_1, h1, h2, show (0 : ℚ) <= (d : ℚ) by positivity]
     · unfold uhQ
       dsimp only
       have hqh_q : (q : ℚ) * (R.natDegree : ℚ) = (q₀ : ℚ) * (h_orig : ℚ) := by exact_mod_cast hqh_eq
       have hRle0 : (R.natDegree : ℚ) <= (h₀ : ℚ) := by exact_mod_cast hsmall
       have hsub_le : ((R.natDegree - (2 * wY + 1) : ℕ) : ℚ) <= ((h₀ - (2 * wY + 1) : ℕ) : ℚ) := by
        exact_mod_cast Nat.sub_le_sub_right hsmall (2 * wY + 1)
       have htheta_nn : (0 : ℚ) <= ((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ) := by positivity
       have hwY_ge1 : (1 : ℚ) <= 2 * (wY : ℚ) - 1 := by dsimp [wY]; norm_num
       have hpsi_le : 1 + (2 * (wY : ℚ) - 1) * (2 * (R.natDegree : ℚ) - 1) +
         2 * ((R.natDegree - (2 * wY + 1) : ℕ) : ℚ) <=
         1 + (2 * (wY : ℚ) - 1) * (2 * (h₀ : ℚ) - 1) + 2 * ((h₀ - (2 * wY + 1) : ℕ) : ℚ) := by
        nlinarith only [hRle0, hsub_le, hwY_ge1]
       have hd_nn : (0 : ℚ) <= (d : ℚ) := Nat.cast_nonneg d
       have hh_nn : (0 : ℚ) <= (h_orig : ℚ) := Nat.cast_nonneg h_orig
       have htdpsi := mul_le_mul_of_nonneg_left hpsi_le (mul_nonneg htheta_nn hd_nn)
       rw [hqh_q, mul_right_comm (q : ℚ) ((N - wY - 1 : ℕ) : ℚ) (R.natDegree : ℚ), hqh_q]
       nlinarith only [hCd_ark, hCh_ark, hRle0, htdpsi, hd_nn, hh_nn,
        show (0 : ℚ) <= 4 * (h_orig : ℚ) * (d : ℚ) by positivity]
    exact hark.trans hmax_le
  · have hbig : h₀ + 1 <= R.natDegree := by omega
    by_cases hY : Polynomial.derivative R = 0
    · by_cases hX : unf.dXPoly R = 0
      · let T := twistPoly R
        have hback : frobLift T = R := uATd R hY hX
        have hTi : Irreducible T := uAha R hirr hY hX
        have hdeg : R.natDegree = T.natDegree * 2 := by rw [<- hback, uAGc]
        have hTpos : 1 <= T.natDegree := by omega
        have hTlt : T.natDegree < R.natDegree := by omega
        have hspace : wd R wY = 2 * wd T wY := by
         rw [<- hback, uAmJ T hTi.ne_zero wY]
        let S' := S.image (sqrtF : Fld -> Fld)
        let P' : Fld -> Fld[X] := fun t => P (t ^ 2)
        let A' : Fld -> Finset Idx := fun t => Aset (t ^ 2)
        have hSq : ∀ t ∈ S', t ^ 2 ∈ S := by
         intro t ht; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht; simpa using hz
        have hScard : S'.card = S.card := Finset.card_image_of_injective S uAmT
        have hwt : WtLE 0 (2 * q) 1 d T := uAjY T q d (by rwa [hback])
        have hF' : 2 * T.natDegree * wd T wY < Fintype.card Fld :=
         (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
        have hexp : ∀ i, Polynomial.expand Fld 2 (linePow u₀ u₁ q i) = linePow u₀ u₁ (2 * q) i :=
         uATN u₀ u₁ q
        have hm : ∀ i, lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) =
          2 * lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) := by
         intro i; rw [<- hback, uAUg T hTi.ne_zero, hexp]
        have hfull' : (urs.fullLines T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q))).card < A := by
         have heq_fl : urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q) =
           urs.fullLines T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q)) := by
          rw [<- hback, uAoL.uAv1 T hTi.ne_zero]
          simp only [hexp]
         exact heq_fl ▸ hfull
        have hprofile' : ((2 * pow2 : ℕ) : ℤ) * (2 * (T.natDegree : ℤ) * wd T wY - T.natDegree ^ 2 * wY -
          (∑ i, (lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) : ℤ) ^ 2)) <=
          ((2 * pow2 : ℕ) : ℤ) * P₀ * T.natDegree ^ 2 + 2 * (Δ_prof : ℤ) * T.natDegree := by
         rw [hdeg, hspace] at hprofile
         simp_rw [hm, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at hprofile
         rw [<- Finset.mul_sum] at hprofile
         push_cast at hprofile ⊢
         linarith only [hprofile]
        have hcurve' : ∀ t ∈ S', triEval T t (P' t) = 0 := by
         intro t ht
         have hc := hcurve _ (hSq t ht)
         rw [<- hback] at hc
         exact eq_zero_of_pow_eq_zero ((uAm2 T t (P' t)).symm.trans hc)
        have hmatch' : ∀ t ∈ S', ∀ i, i ∈ A' t ↔
          (P' t).eval (BinaryIRSProfile.domain i) = u₀ i + t ^ (2 * q) * u₁ i := by
         intro t ht i
         have hm0 := hmatch _ (hSq t ht) i
         rwa [show (t ^ 2) ^ q = t ^ (2 * q) by rw [<- pow_mul]] at hm0
        have hNbound' : ∀ t ∈ S',
          normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q)) (A' t) (wd T wY) wY <=
           ((A' t).card : ℤ) - wY \/
          normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q)) (A' t) (wd T wY) wY <= N_eff := by
         intro t ht
         have htS := hSq t ht
         let sumT : ℤ := ∑ i ∈ A' t, ((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) - 1 : ℕ) : ℤ)
         let sumR : ℤ := ∑ i ∈ A' t, ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) - 1 : ℕ) : ℤ)
         have hsum_rel : sumR <= 2 * sumT + (A' t).card := by
          have hpt : ∀ i ∈ A' t,
            ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) - 1 : ℕ) : ℤ) <=
            2 * ((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) - 1 : ℕ) : ℤ) + 1 := by
           intro i _; rw [hm i]; omega
          calc
           sumR <= ∑ i ∈ A' t, (2 * ((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) - 1 : ℕ) : ℤ) + 1) :=
             Finset.sum_le_sum hpt
           _ = 2 * sumT + (A' t).card := by
             rw [Finset.sum_add_distrib, <- Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
         by_cases hcase : (wd T wY : ℤ) - sumT <= (A' t).card
         · left; change (wd T wY : ℤ) - wY - sumT <= _; linarith
         · have hT_le_R : normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q)) (A' t) (wd T wY) wY <=
            normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset (t ^ 2)) (wd R wY) wY := by
            change (wd T wY : ℤ) - wY - sumT <= (wd R wY : ℤ) - wY - sumR
            have hw2 : (wd R wY : ℤ) = 2 * (wd T wY : ℤ) := by exact_mod_cast hspace
            linarith
           rcases hNbound (t ^ 2) htS with h1 | h2
           · left; exact hT_le_R.trans h1
           · right; exact hT_le_R.trans h2
        have hlow_def' : Δ_prof = 0 \/ ∀ t ∈ S',
          (Δ_prof : ℤ) <= ((2 * pow2 : ℕ) : ℤ) * ((wd T wY : ℤ) -
           (∑ i ∈ A' t, (lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) : ℤ)) +
           ((A' t).card - (A : ℤ))) := by
         rcases hlow_def with rfl | hld
         · exact Or.inl rfl
         · right; intro t ht
           have hld0 := hld (t ^ 2) (hSq t ht)
           have hw2 : (wd R wY : ℤ) = 2 * (wd T wY : ℤ) := by exact_mod_cast hspace
           have hs2 : (∑ i ∈ A' t, (lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) =
             2 * (∑ i ∈ A' t, (lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) : ℤ)) := by
            simp_rw [hm, Nat.cast_mul, Nat.cast_ofNat]; rw [<- Finset.mul_sum]
           have hc_nn : (0 : ℤ) <= ((A' t).card : ℤ) - A := by
            have : (A : ℤ) <= (A' t).card := by exact_mod_cast hcard _ (hSq t ht)
            linarith
           have hpow_nn : (0 : ℤ) <= pow2 := Nat.cast_nonneg pow2
           change (Δ_prof : ℤ) <= (pow2 : ℤ) * ((wd R wY : ℤ) -
             (∑ i ∈ A' t, (lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
             ((A' t).card - (A : ℤ))) at hld0
           rw [hw2, hs2] at hld0
           push_cast
           nlinarith only [hld0, hc_nn, hpow_nn]
        have hbT := ih T.natDegree hTlt T hTi hTpos (2 * q) (2 * pow2) (by omega) (by omega)
         (by rw [<- hqh_eq, hdeg]; ring) (by omega) hwt hF' hfull' hprofile'
         S' P' A' (fun t ht => hP _ (hSq t ht)) hcurve' (fun t ht => hcard _ (hSq t ht))
         hmatch' (fun t ht => hbad _ (hSq t ht)) hNbound' hlow_def' rfl
        rwa [hScard] at hbT
      · have hc := unf.uAaG R hirr (by omega) hY hX (wd R wY)
         (uoN.u32 R wY) hF S P hcurve
        have hyz := uAQ1.uAnb R hirr.ne_zero q d (by omega) hRyz
        have hm : S.card <= 4 * h_orig * d := by nlinarith only [hc, hyz, hRle]
        have h1 : (0 : ℚ) <= C_per_d * (d : ℚ) := mul_nonneg (le_trans (by norm_num) hCd_1) (Nat.cast_nonneg _)
        have h2 : (0 : ℚ) <= C_per_h * (h_orig : ℚ) := mul_nonneg (le_trans (by positivity) hCh_ark) (Nat.cast_nonneg _)
        have hmQ : (S.card : ℚ) <= 4 * (h_orig : ℚ) * (d : ℚ) := by exact_mod_cast hm
        linarith only [hmQ, h1, h2]
    · have hh2 : 2 <= R.natDegree := by omega
      have hMhA' : 2 * (A - wY) <= M₀ * R.natDegree := hMhA.trans (Nat.mul_le_mul_left M₀ hbig)
      have hc := uDiz R hirr hh2 hY (wd R wY) q d Δ Δ_prof pow2 P₀ M₀ N_eff
       (by omega) hpow2 hΔ_le le_rfl hRyz hF (linePow u₀ u₁ q) (ugF u₀ u₁ q)
       hM0 hM0pos hNeff hMhA' hprofile hfull S P Aset hP hcurve hcard
       (fun z hz i => by rw [udz]; exact hmatch z hz i) hNbound hlow_def
      have hM0Q : (0 : ℚ) < (M₀ : ℚ) := by exact_mod_cast hM0pos
      have hcQ : (M₀ : ℚ) * (S.card : ℚ) <=
        (2 * N_eff * N : ℕ) * (4 * (d : ℚ) + 2 * (q : ℚ) * (R.natDegree : ℚ) + 2) +
        (M₀ : ℚ) * ((N : ℚ) * (d : ℚ) + 2 * (R.natDegree : ℚ) * (d : ℚ)) := by
       have hc' : ((M₀ * S.card : ℕ) : ℚ) <=
         ((2 * N_eff * N * (4 * d + 2 * q * R.natDegree + 2) + M₀ * (N * d + 2 * R.natDegree * d) : ℕ) : ℚ) := by
        exact_mod_cast hc
       push_cast at hc' ⊢; linarith only [hc']
      have hqh_q : (q : ℚ) * (R.natDegree : ℚ) = (q₀ : ℚ) * (h_orig : ℚ) := by exact_mod_cast hqh_eq
      have h1_le_h : (1 : ℚ) <= (h_orig : ℚ) := by exact_mod_cast (le_trans hh hRle)
      have hRle_q : (R.natDegree : ℚ) <= (h_orig : ℚ) := by exact_mod_cast hRle
      have hdiv : (S.card : ℚ) <=
        (((2 * N_eff * N * 4 : ℕ) : ℚ) / (M₀ : ℚ) + (N : ℚ)) * (d : ℚ) +
        2 * (R.natDegree : ℚ) * (d : ℚ) +
        (((2 * N_eff * N * (2 * q₀ + 2) : ℕ) : ℚ) / (M₀ : ℚ)) * (h_orig : ℚ) := by
       refine le_of_mul_le_mul_left ?_ hM0Q
       have hNE : (0 : ℚ) <= 2 * ((2 * N_eff * N : ℕ) : ℚ) := by positivity
       have h2h := mul_le_mul_of_nonneg_left h1_le_h hNE
       field_simp [hM0Q.ne']
       push_cast at hcQ h2h ⊢
       rw [mul_assoc (2 : ℚ) (q : ℚ) (R.natDegree : ℚ), hqh_q] at hcQ
       linarith only [hcQ, h2h]
      have hd_nn : (0 : ℚ) <= (d : ℚ) := Nat.cast_nonneg d
      have hh_nn : (0 : ℚ) <= (h_orig : ℚ) := Nat.cast_nonneg h_orig
      nlinarith only [hdiv, hCd_c7, hCh_c7, hRle_q, hd_nn, hh_nn]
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
theorem uBXW
  (u₀ u₁:Idx->Fld) (q₀ h_orig h₀ d Δ N_eff:ℕ)
  (hq₀:1<=q₀) (hh₀:1<=h₀)
  (hNeff:(N_eff:ℤ)=(A:ℤ)-wY+Δ)
  (R:Tri) (hirr:Irreducible R) (hh:1<=R.natDegree)
  (q:ℕ) (hq:1<=q) (hqh_eq:q*R.natDegree=q₀*h_orig) (hRle:R.natDegree<=h_orig)
  (hRyz:WtLE 0 q 1 d R)
  (hF:2*R.natDegree*wd R wY<Fintype.card Fld)
  (hβ:10000*R.natDegree<=R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
  (S:Finset Fld) (P:Fld->Fld[X]) (Aset:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hcard: ∀ z∈S,A<=(Aset z).card)
  (hmatch: ∀ z∈S,∀ i∈Aset z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (hbad: ∀ z∈S,ufs u₀ u₁ (Aset z))
  (hNbound: ∀ z∈S,
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY <=
    ((Aset z).card:ℤ)-wY \/
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset z) (wd R wY) wY<=N_eff)
  (C_per_d C_per_h:ℚ)
  (hCd_ark:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))<=C_per_d)
  (hCd_1:(1:ℚ)<=C_per_d)
  (hCd_c6:((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)<=C_per_d)
  (hCh_ark:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=C_per_h)
  (hCh_c6:((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)<=C_per_h):
  (S.card:ℚ)<=C_per_d*(d:ℚ)+4*(h_orig:ℚ)*(d:ℚ)+C_per_h*(h_orig:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q S P Aset with
 | ind h ih=>
  subst heq
  by_cases hsmall:R.natDegree<=h₀
  ·have hH: ∀ j a,((R.coeff j).coeff a).natDegree<=d:=
    uwg R q d hRyz
   have hark:=un4 u₀ u₁ q hq R R.natDegree d hirr.ne_zero le_rfl hH
    S P Aset hP hcurve hcard hmatch hbad
   have hmax_le:max (d:ℚ) (uhQ q R.natDegree d) <=
     C_per_d*(d:ℚ)+4*(h_orig:ℚ)*(d:ℚ)+C_per_h*(h_orig:ℚ):=by
    apply max_le
    ·have h1:(0:ℚ)<=4*(h_orig:ℚ)*(d:ℚ):=by positivity
     have h2:(0:ℚ)<=C_per_h*(h_orig:ℚ):=mul_nonneg (le_trans (by positivity) hCh_ark) (Nat.cast_nonneg _)
     nlinarith only[hCd_1,h1,h2,show (0:ℚ)<=(d:ℚ) by positivity]
    ·unfold uhQ
     dsimp only
     have hqh_q:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(h_orig:ℚ):=by exact_mod_cast hqh_eq
     have hRle0:(R.natDegree:ℚ)<=(h₀:ℚ):=by exact_mod_cast hsmall
     have hsub_le:((R.natDegree-(2*wY+1):ℕ):ℚ)<=((h₀-(2*wY+1):ℕ):ℚ):=by
      exact_mod_cast Nat.sub_le_sub_right hsmall (2*wY+1)
     have htheta_nn:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
     have hwY_ge1:(1:ℚ)<=2*(wY:ℚ)-1:=by dsimp[wY];norm_num
     have hpsi_le:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
       2*((R.natDegree-(2*wY+1):ℕ):ℚ) <=
       1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
      nlinarith only[hRle0,hsub_le,hwY_ge1]
     have hd_nn:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
     have hh_nn:(0:ℚ)<=(h_orig:ℚ):=Nat.cast_nonneg h_orig
     have htdpsi:=mul_le_mul_of_nonneg_left hpsi_le (mul_nonneg htheta_nn hd_nn)
     rw[hqh_q,mul_right_comm (q:ℚ) ((N-wY-1:ℕ):ℚ) (R.natDegree:ℚ),hqh_q]
     nlinarith only[hCd_ark,hCh_ark,hRle0,htdpsi,hd_nn,hh_nn,
      show (0:ℚ)<=4*(h_orig:ℚ)*(d:ℚ) by positivity]
   exact hark.trans hmax_le
  ·by_cases hY:Polynomial.derivative R=0
   ·by_cases hX:unf.dXPoly R=0
    ·let T:=twistPoly R
     have hback:frobLift T=R:=uATd R hY hX
     have hTi:Irreducible T:=uAha R hirr hY hX
     have hdeg:R.natDegree=T.natDegree*2:=by rw[<- hback,uAGc]
     have hTpos:1<=T.natDegree:=by omega
     have hTlt:T.natDegree<R.natDegree:=by omega
     have hspace:wd R wY=2*wd T wY:=by
      rw[<- hback,uAmJ T hTi.ne_zero wY]
     let S':=S.image (sqrtF:Fld->Fld)
     let P':Fld->Fld[X]:=fun t=> P (t^2)
     let A':Fld->Finset Idx:=fun t=> Aset (t^2)
     have hSq: ∀ t∈S',t^2∈S:=by
      intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
     have hScard:S'.card=S.card:=Finset.card_image_of_injective S uAmT
     have hwt:WtLE 0 (2*q) 1 d T:=uAjY T q d (by rwa [hback])
     have hF':2*T.natDegree*wd T wY<Fintype.card Fld:=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
     have hexp: ∀ i,Polynomial.expand Fld 2 (linePow u₀ u₁ q i)=linePow u₀ u₁ (2*q) i:=
      uATN u₀ u₁ q
     have hm: ∀ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) =
       2*lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
      intro i;rw[<- hback,uAUg T hTi.ne_zero,hexp]
     have hβ':10000*T.natDegree<=T.natDegree*A -
       ∑ i,lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
      simp_rw[hm] at hβ
      rw[<- Finset.mul_sum,hdeg,show T.natDegree*2*A=2*(T.natDegree*A) by ring,
       <- Nat.mul_sub_left_distrib] at hβ
      omega
     have hcurve': ∀ t∈S',triEval T t (P' t)=0:=by
      intro t ht;have hc:=hcurve _ (hSq t ht);rw[<- hback] at hc
      exact eq_zero_of_pow_eq_zero ((uAm2 T t (P' t)).symm.trans hc)
     have hmatch': ∀ t∈S',∀ i∈A' t,
       (P' t).eval (BinaryIRSProfile.domain i)=u₀ i+t^(2*q)*u₁ i:=by
      intro t ht i hi
      have hm0:=hmatch _ (hSq t ht) i hi
      rwa [show (t^2)^q=t^(2*q) by rw[<- pow_mul]] at hm0
     have hNbound': ∀ t∈S',
       normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY <=
        ((A' t).card:ℤ)-wY \/
       normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY<=N_eff:=by
      intro t ht
      have htS:=hSq t ht
      let sumT:ℤ:= ∑ i∈A' t,((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)
      let sumR:ℤ:= ∑ i∈A' t,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ)
      have hsum_rel:sumR<=2*sumT+(A' t).card:=by
       have hpt: ∀ i∈A' t,
         ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ) <=
         2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1:=by
        intro i _;rw[hm i];omega
       calc
        sumR <= ∑ i∈A' t,(2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1):=
          Finset.sum_le_sum hpt
        _=2*sumT+(A' t).card:=by
          rw[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
      by_cases hcase:(wd T wY:ℤ)-sumT<=(A' t).card
      ·left;change (wd T wY:ℤ)-wY-sumT<=_;linarith
      ·have hT_le_R:normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (A' t) (wd T wY) wY <=
         normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (Aset (t^2)) (wd R wY) wY:=by
        change (wd T wY:ℤ)-wY-sumT<=(wd R wY:ℤ)-wY-sumR
        have hw2:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast hspace
        linarith
       rcases hNbound (t^2) htS with h1 | h2
       ·left;exact hT_le_R.trans h1
       ·right;exact hT_le_R.trans h2
     have hbT:=ih T.natDegree hTlt T hTi hTpos (2*q) (by omega)
      (by rw[<- hqh_eq,hdeg];ring) (by omega) hwt hF' hβ'
      S' P' A' (fun t ht=> hP _ (hSq t ht)) hcurve' (fun t ht=> hcard _ (hSq t ht))
      hmatch' (fun t ht=> hbad _ (hSq t ht)) hNbound' rfl
     rwa [hScard] at hbT
    ·have hc:=unf.uAaG R hirr (by omega) hY hX (wd R wY)
      (uoN.u32 R wY) hF S P hcurve
     have hyz:=uAQ1.uAnb R hirr.ne_zero q d (by omega) hRyz
     have hm:S.card<=4*h_orig*d:=by nlinarith only[hc,hyz,hRle]
     have h1:(0:ℚ)<=C_per_d*(d:ℚ):=mul_nonneg (le_trans (by norm_num) hCd_1) (Nat.cast_nonneg _)
     have h2:(0:ℚ)<=C_per_h*(h_orig:ℚ):=mul_nonneg (le_trans (by positivity) hCh_ark) (Nat.cast_nonneg _)
     have hmQ:(S.card:ℚ)<=4*(h_orig:ℚ)*(d:ℚ):=by exact_mod_cast hm
     linarith only[hmQ,h1,h2]
   ·let β:=R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
    have hβpos:0<β:=by dsimp[β];omega
    have hβeq:(∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))+β=R.natDegree*A:=by
     dsimp[β] at hβpos ⊢;omega
    have hc:=uBWa R hirr hh hY (wd R wY) q d Δ N_eff β (by omega) le_rfl hRyz hF
     hNeff hβ (linePow u₀ u₁ q) (ugF u₀ u₁ q) hβeq S P Aset hP hcurve hcard
     (fun z hz i hi=> by rw[udz];exact hmatch z hz i hi) hNbound
    have hcQ:(10000^2:ℚ)*(S.card:ℚ) <=
      (2*N_eff:ℕ)*(8*(N:ℚ)*(d:ℚ)+10000*(4*(q:ℚ)*(R.natDegree:ℚ)+1)) +
      (10000^2:ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
     have hc':((10000^2*S.card:ℕ):ℚ) <=
       ((2*N_eff*(8*N*d+10000*(4*q*R.natDegree+1)) +
        10000^2*(N*d+2*R.natDegree*d):ℕ):ℚ):=by exact_mod_cast hc
     push_cast at hc' ⊢;linarith only[hc']
    have hqh_q:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(h_orig:ℚ):=by exact_mod_cast hqh_eq
    have h1_le_h:(1:ℚ)<=(h_orig:ℚ):=by exact_mod_cast (le_trans hh hRle)
    have hRle_q:(R.natDegree:ℚ)<=(h_orig:ℚ):=by exact_mod_cast hRle
    have hdiv:(S.card:ℚ) <=
      (((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ))*(d:ℚ) +
      2*(R.natDegree:ℚ)*(d:ℚ) +
      (((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ))*(h_orig:ℚ):=by
     have hpos10:(0:ℚ)<(10000^2:ℚ):=by norm_num
     refine le_of_mul_le_mul_left ?_ hpos10
     have hNE:(0:ℚ)<=(N_eff:ℚ):=Nat.cast_nonneg N_eff
     field_simp[hpos10.ne']
     push_cast at hcQ ⊢
     nlinarith only[hcQ,hqh_q,h1_le_h,hNE]
    have hd_nn:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
    have hh_nn:(0:ℚ)<=(h_orig:ℚ):=Nat.cast_nonneg h_orig
    nlinarith only[hdiv,hCd_c6,hCh_c6,hRle_q,hd_nn,hh_nn]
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
lemma uBXP (Φ:Tri) (hΦ:Φ≠0) (H:ℕ)
  (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H) (S:Finset Fld):
  (caseY0 Φ S).card<=H:=by
 classical
 have hj:Φ.coeff Φ.natDegree≠0:=leadingCoeff_ne_zero.mpr hΦ
 let j:=Φ.natDegree
 let a:=(Φ.coeff j).natDegree
 have ha:(Φ.coeff j).coeff a≠0:=leadingCoeff_ne_zero.mpr hj
 have hsub:caseY0 Φ S ⊆ ((Φ.coeff j).coeff a).roots.toFinset:=by
  intro z hz
  rw[caseY0,Finset.mem_filter] at hz
  rw[Multiset.mem_toFinset,mem_roots ha,IsRoot.def]
  have hc:=congrArg (fun p:Polynomial (Polynomial Fld)=> (p.coeff j).coeff a) hz.2
  simpa [specializeZ] using hc
 calc
  (caseY0 Φ S).card<=((Φ.coeff j).coeff a).roots.toFinset.card:=Finset.card_le_card hsub
  _<=((Φ.coeff j).coeff a).roots.card:=Multiset.toFinset_card_le _
  _<=((Φ.coeff j).coeff a).natDegree:=card_roots' _
  _<=H:=hH j a
lemma uD1y (R:Tri) (q₀:ℕ):WtLE 0 q₀ 1 (yzd R q₀) R:=by
 intro a b l hl
 have hb0:R.coeff b≠0:=fun h=> hl (by simp[c3,h])
 have ha0:(R.coeff b).coeff a≠0:=fun h=> hl (by simp[c3,h])
 have h1:l<=((R.coeff b).coeff a).natDegree:=le_natDegree_of_ne_zero (by simpa [c3] using hl)
 have h2:((R.coeff b).coeff a).natDegree<=Polynomial.Bivariate.degreeX (R.coeff b):=
  Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a
 have h3:=ucT.YZ.ukg R q₀ b hb0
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
theorem uBfn
  (Φ R:Tri) (hΦ:Φ≠0) (hR:R∈factors Φ) (q₀:ℕ) (u₀ u₁:Idx->Fld)
  (m Δ_max:ℕ) (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcard: ∀ z∈S,A<=(Az z).card)
  (hmatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hΦgap: ∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(A:ℤ))<=Δ_max)
  (ham: ∀ a Q'',Φ=R^a*Q'' -> ¬ R∣Q''->a<=2*m):
  ∀ z∈caseSingle Φ S P R,
   ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    ((Az z).card-(A:ℤ))<=Δ_max:=by
 classical
 intro z hz
 rw[caseSingle,Finset.mem_filter] at hz
 obtain ⟨hzS,_,hRz,hsingle⟩:=hz
 have hirr:Irreducible R:=
  (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp hR)).irreducible
 obtain ⟨a,Q'',hndvd,hΦeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) hΦ hirr
 have hR0:R≠0:=hirr.ne_zero
 have hQ''0:Q''≠0:=by rintro rfl;exact hΦ (by rw[hΦeq,mul_zero])
 have hapos:1<=a:=by
  by_contra h0;have ha0:a=0:=by omega
  subst ha0;rw[pow_zero,one_mul] at hΦeq
  exact hndvd (hΦeq ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hR))
 have ha_le:a<=2*m:=ham a Q'' hΦeq hndvd
 have hQ''ne:triEval Q'' z (P z)≠0:=by
  intro h0
  obtain ⟨R',hR'mem,hR'0⟩:=uAud Q'' hQ''0 z (P z) h0
  have hR'irr:Irreducible R':=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R' hR'mem).irreducible
  have hd1:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri) hR'mem
  obtain ⟨q',hq'mem,hR'q'⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (α:=Tri)
   hΦ hR'irr (hΦeq ▸ dvd_mul_of_dvd_right hd1 (R^a))
  have hq'0:triEval q' z (P z)=0:=by
   obtain ⟨u,hu⟩:=hR'q'
   rw[<- hu]
   exact (uiw.u89 z (P z) R' u).trans (by rw[hR'0,zero_mul])
  have heqR:=hsingle q' (Multiset.mem_toFinset.mpr hq'mem) hq'0
  subst heqR
  exact hndvd (hR'q'.symm.dvd.trans hd1)
 have hmult: ∀ i∈Az z,
   lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) <=
    (triEval Q'' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=fun i hi=>
  uAF2 Q'' (BinaryIRSProfile.domain i) z (linePow u₀ u₁ q₀ i) (P z) _
   ((ordGE_iff hQ''0 _ _ _).mpr le_rfl) (by rw[udz];exact hmatch z hzS i hi) hQ''ne
 have hsumQ'': ∑ i∈Az z,lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)<=wd Q'' wY:=
  (Finset.sum_le_sum hmult).trans ((uzU _ _ (Az z)).trans
   (uA9S Q'' z (P z) wY (hP z hzS)))
 have hw_add:wd Φ wY=a*wd R wY+wd Q'' wY:=by
  rw[hΦeq,ucT.Weighted.uwM _ _ _ (pow_ne_zero a hR0) hQ''0,
   uAnY R hR0]
 have hord_add: ∀ i,lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) =
   a*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) +
    lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):=by
  intro i;rw[hΦeq,u7g (pow_ne_zero a hR0) hQ''0,uAF7 hR0]
 have hgap:=hΦgap z hzS
 simp_rw[hord_add,Nat.cast_add,Nat.cast_mul] at hgap
 rw[Finset.sum_add_distrib,<- Finset.mul_sum] at hgap
 have hwZ:(wd Φ wY:ℤ)=a*wd R wY+wd Q'' wY:=by exact_mod_cast hw_add
 have hQ''Z:(∑ i∈Az z,(lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ))<=wd Q'' wY:=by
  exact_mod_cast hsumQ''
 have hAcard:(A:ℤ)<=(Az z).card:=by exact_mod_cast hcard z hzS
 have haZ1:(1:ℤ)<=a:=by exact_mod_cast hapos
 have haZ2:(a:ℤ)<=2*m:=by exact_mod_cast ha_le
 have hterm:(a:ℤ)*(((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
   ((Az z).card-(A:ℤ)))<=Δ_max:=by
  nlinarith only[hgap,hwZ,hQ''Z,hAcard,haZ2]
 have hΔnn:(0:ℤ)<=Δ_max:=Nat.cast_nonneg Δ_max
 nlinarith only[hterm,haZ1,hΔnn]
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
theorem uAz3
  (u₀ u₁:Idx->Fld) (q₀:ℕ) (hq₀:q₀=1\/q₀=2)
  (Φ:Tri) (B H W_Φ m Δ_max:ℕ)
  (hΦ:Φ≠0) (hB:Φ.natDegree<=B)
  (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (hWΦ:wd Φ wY<=W_Φ)
  (hFΦ:2*B*W_Φ<Fintype.card Fld)
  (hFaux:(4*W_Φ/wY+B)*(4*W_Φ)<Fintype.card Fld)
  (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hcurve: ∀ z∈S,triEval Φ z (P z)=0)
  (hcard: ∀ z∈S,A<=(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hΦgap: ∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(A:ℤ))<=Δ_max)
  (h₀ q_aux slack P₀ M₀ N_eff:ℕ)
  (hh₀:1<=h₀) (hq_aux:1<=q_aux) (hM0pos:0<M₀)
  (hB_mul:B<=2*m*(h₀+1))
  (hC0_h:A+4*Δ_max+1<=4*(h₀+1)*wY)
  (h4B_q:4*B<=q_aux)
  (hslack:(4*W_Φ/wY)*(8*N)<=q_aux*slack)
  (hP₀:8*(wY:ℤ)*slack*(h₀+1:ℤ)^2 +
   16*(wY:ℤ)*((A:ℤ)-wY+10000)*(h₀+1:ℤ)+((wY:ℤ)+2)^2 <=
   64*(wY:ℤ)*P₀*(h₀+1:ℤ)^2)
  (hM0:(M₀:ℤ)+P₀=(A:ℤ)-wY)
  (hNeff:(N_eff:ℤ)=(A:ℤ)-wY+Δ_max)
  (C_per_d C_per_h:ℚ)
  (hMh:2*N_eff<=M₀*(h₀+1) \/
   (2*(A-wY)<=M₀*(h₀+1) /\
    (2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
     (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ)) +
     ((max (4*W_Φ/wY) (4*B):ℕ):ℚ)<=C_per_d /\
    (1:ℚ)+((max (4*W_Φ/wY) (4*B):ℕ):ℚ)<=C_per_d /\
    ((2*N_eff*N*4:ℕ):ℚ)/(M₀:ℚ)+(N:ℚ)+((max (4*W_Φ/wY) (4*B):ℕ):ℚ)<=C_per_d /\
    (q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ)) +
     (q₀:ℚ)*((q_aux:ℚ)+(4*W_Φ/wY:ℕ))<=C_per_h /\
    ((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(M₀:ℚ)+(q₀:ℚ)*((q_aux:ℚ)+(4*W_Φ/wY:ℕ))<=C_per_h))
  (hCd_ark:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))<=C_per_d)
  (hCd_light:(208984:ℚ)<=C_per_d)
  (hCd_c7:((2*N_eff*N*4:ℕ):ℚ)/(M₀:ℚ)+(N:ℚ)<=C_per_d)
  (hCd_c6:((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)<=C_per_d)
  (hCh_aux:(q₀:ℚ)*((q_aux:ℚ)+(4*W_Φ/wY:ℕ))<=C_per_h)
  (hCh_ark:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=C_per_h)
  (hCh_c7:((2*N_eff*N*(2*q₀+2):ℕ):ℚ)/(M₀:ℚ)<=C_per_h)
  (hCh_c6:((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)<=C_per_h):
  let D_tot:ℚ:=(H:ℚ)+(q₀:ℚ)*(B:ℚ)
  (S.card:ℚ)<=C_per_d*D_tot +
   (max (4*W_Φ/wY:ℕ) (4*B)+B:ℚ)*D_tot+C_per_h*(B:ℚ)+(H:ℚ):=by
 classical
 have hq₀pos:1<=q₀:=by rcases hq₀ with rfl | rfl<;>omega
 have hCd_1:(1:ℚ)<=C_per_d:=le_trans (by norm_num) hCd_light
 have hcover:=uBXV Φ hΦ S P hcurve
 have hY0:=uBXP Φ hΦ H hH S
 have hΦ_yz:yzd Φ q₀<=H+q₀*B:=by
  unfold ucT.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have hjB:j<=B:=(Polynomial.le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans hB
  have hdX:Polynomial.Bivariate.degreeX (Φ.coeff j)<=H:=by
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le;intro a _;exact hH j a
  have hqj:=Nat.mul_le_mul_left q₀ hjB
  omega
 have hΦ_yz1:yzd Φ 1<=H+q₀*B:=by
  have hle:yzd Φ 1<=yzd Φ q₀:=by
   change Φ.support.sup _<=yzd Φ q₀
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (Φ.coeff j)+1*j
     <= Polynomial.Bivariate.degreeX (Φ.coeff j)+q₀*j:=by rcases hq₀ with rfl | rfl<;>omega
    _<=yzd Φ q₀:=ucT.YZ.ukg Φ q₀ j (mem_support_iff.mp hj)
  exact hle.trans hΦ_yz
 have hpair:(casePair Φ S P).card<=B*(H+q₀*B):=by
  have hF':2*Φ.natDegree*wd Φ wY<Fintype.card Fld:=
   (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB) hWΦ).trans_lt hFΦ
  exact (uoN.uBXO Φ hΦ wY hF' S P).trans
   (Nat.mul_le_mul hB hΦ_yz1)
 let M_B:ℕ:=max (4*W_Φ/wY) (4*B)
 have hfac: ∀ R∈factors Φ,
   ((caseSingle Φ S P R).card:ℚ) <=
    C_per_d*(yzd R q₀:ℚ)+(M_B:ℚ)*(yzd R q₀:ℚ)+C_per_h*(R.natDegree:ℚ):=by
  intro R hR
  have hirr:Irreducible R:=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp hR)).irreducible
  have hR0:R≠0:=hirr.ne_zero
  have hdvd:R∣Φ:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hR)
  by_cases hdeg0:R.natDegree=0
  ·rw[uBXf Φ S P R hR hdeg0];simp
   have:(0:ℚ)<=C_per_d:=le_trans (by norm_num) hCd_1
   have:(0:ℚ)<=C_per_h:=le_trans (by positivity) hCh_ark
   positivity
  have hRpos:1<=R.natDegree:=by omega
  have hRleB:R.natDegree<=B:=(Polynomial.natDegree_le_of_dvd hdvd hΦ).trans hB
  have hRw_le:wd R wY<=W_Φ:=by
   obtain ⟨C,hC⟩:=hdvd
   have hC0:C≠0:=by rintro rfl;exact hΦ (by simpa using hC)
   have hmul:=ucT.Weighted.uwM R C wY hR0 hC0
   rw[<- hC] at hmul
   omega
  have hRyz:WtLE 0 q₀ 1 (yzd R q₀) R:=uD1y R q₀
  have h1d:yzd R 1<=yzd R q₀:=by
   change R.support.sup _<=yzd R q₀
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (R.coeff j)+1*j
     <= Polynomial.Bivariate.degreeX (R.coeff j)+q₀*j:=by rcases hq₀ with rfl | rfl<;>omega
    _<=yzd R q₀:=ucT.YZ.ukg R q₀ j (mem_support_iff.mp hj)
  let Vs:=caseSingle Φ S P R
  have hVsS: ∀ z∈Vs,z∈S:=fun z hz=> (Finset.mem_filter.mp hz).1
  have hVsR: ∀ z∈Vs,triEval R z (P z)=0:=fun z hz=> (Finset.mem_filter.mp hz).2.2.1
  by_cases hsmall:R.natDegree<=h₀
  ·
   have hHR: ∀ j a,((R.coeff j).coeff a).natDegree<=yzd R q₀:=
    uwg R q₀ (yzd R q₀) hRyz
   have hark:=un4 u₀ u₁ q₀ hq₀pos R R.natDegree (yzd R q₀) hR0 le_rfl hHR
    Vs P Az (fun z hz=> hP z (hVsS z hz)) hVsR (fun z hz=> hcard z (hVsS z hz))
    (fun z hz i hi=> (hmatch z (hVsS z hz) i).mp hi) (fun z hz=> hbad z (hVsS z hz))
   refine hark.trans (max_le ?_ ?_)
   ·have h1:(0:ℚ)<=(M_B:ℚ)*(yzd R q₀:ℚ):=by positivity
    have h2:(0:ℚ)<=C_per_h*(R.natDegree:ℚ):=
     mul_nonneg (le_trans (by positivity) hCh_ark) (Nat.cast_nonneg _)
    nlinarith only[hCd_1,h1,h2,show (0:ℚ)<=(yzd R q₀:ℚ) by positivity]
   ·unfold uhQ
    dsimp only
    have hRle0:(R.natDegree:ℚ)<=(h₀:ℚ):=by exact_mod_cast hsmall
    have hsub_le:((R.natDegree-(2*wY+1):ℕ):ℚ)<=((h₀-(2*wY+1):ℕ):ℚ):=by
     exact_mod_cast Nat.sub_le_sub_right hsmall (2*wY+1)
    have htheta_nn:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
    have hwY_ge1:(1:ℚ)<=2*(wY:ℚ)-1:=by dsimp[wY];norm_num
    have hpsi_le:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
      2*((R.natDegree-(2*wY+1):ℕ):ℚ) <=
      1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
     nlinarith only[hRle0,hsub_le,hwY_ge1]
    have hd_nn:(0:ℚ)<=(yzd R q₀:ℚ):=Nat.cast_nonneg _
    have hh_nn:(0:ℚ)<=(R.natDegree:ℚ):=Nat.cast_nonneg _
    have htdpsi:=mul_le_mul_of_nonneg_left hpsi_le (mul_nonneg htheta_nn hd_nn)
    nlinarith only[hCd_ark,hCh_ark,hRle0,htdpsi,hd_nn,hh_nn,
     show (0:ℚ)<=(M_B:ℚ)*(yzd R q₀:ℚ) by positivity]
  ·
   have hbig:h₀+1<=R.natDegree:=by omega
   by_cases hlight:wY+1<=(urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q₀)).card
   ·have hl:=uCHP hirr hRpos q₀ (yzd R q₀) hq₀ hRyz u₀ u₁ Vs P Az
     (fun z hz=> hP z (hVsS z hz)) hVsR
     (fun z hz=> hmatch z (hVsS z hz)) (fun z hz=> hbad z (hVsS z hz)) hlight
    have hlQ:(Vs.card:ℚ)<=(N:ℚ)*(yzd R q₀:ℚ):=by exact_mod_cast hl
    have boundN:(N:ℚ)<=C_per_d:=(le_add_of_nonneg_left (by positivity)).trans hCd_c7
    have nn:(0:ℚ)<=C_per_h:=le_trans (by positivity) hCh_ark
    exact (hlQ.trans (mul_le_mul_of_nonneg_right boundN (Nat.cast_nonneg _))).trans
     ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
   ·have hfull_lt:(urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q₀)).card<A:=
     lt_of_lt_of_le (lt_of_not_ge hlight) (by norm_num[A,wY])
    have hdef_R: ∀ z∈Vs,
      ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)) +
       ((Az z).card-(A:ℤ))<=Δ_max:=
     uBfn Φ R hΦ hR q₀ u₀ u₁ m Δ_max S P Az hP hcard
      (fun z hz i hi=> (hmatch z hz i).mp hi) hΦgap (fun a Q'' hΦeq _=> by
       have hQ''0:Q''≠0:=by rintro rfl;exact hΦ (by rw[hΦeq,mul_zero])
       have hd:a*R.natDegree<=Φ.natDegree:=by
        rw[hΦeq,natDegree_mul (pow_ne_zero a hR0) hQ''0,natDegree_pow];omega
       have:a*(h₀+1)<=2*m*(h₀+1):=
        (Nat.mul_le_mul_left a hbig).trans (hd.trans (hB.trans hB_mul))
       exact Nat.le_of_mul_le_mul_right this (by omega))
    have hNbound: ∀ z∈Vs,
      normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q₀) (Az z) (wd R wY) wY <=
       ((Az z).card:ℤ)-wY \/
      normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q₀) (Az z) (wd R wY) wY<=N_eff:=by
     intro z hz
     right
     have hsum_ge: ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)-(Az z).card <=
       ∑ i∈Az z,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1:ℕ):ℤ):=by
      have hpt: ∀ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)-1 <=
        ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1:ℕ):ℤ):=fun i _=> by omega
      calc
       _ = ∑ i∈Az z,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i):ℤ)-1):=by
          rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
       _<=_:=Finset.sum_le_sum hpt
     have hd0:=hdef_R z hz
     change (wd R wY:ℤ)-wY-_<=_
     linarith only[hsum_ge,hd0,hNeff]
    have hFR:2*R.natDegree*wd R wY<Fintype.card Fld:=
     (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hRleB) hRw_le).trans_lt hFΦ
    by_cases hbias:10000*R.natDegree <=
      R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
    ·
     have hc6:=uBXW u₀ u₁ q₀ R.natDegree h₀ (yzd R q₀) Δ_max N_eff
      hq₀pos hh₀ hNeff R hirr hRpos q₀ hq₀pos rfl le_rfl hRyz hFR hbias Vs P Az
      (fun z hz=> hP z (hVsS z hz)) hVsR (fun z hz=> hcard z (hVsS z hz))
      (fun z hz i hi=> (hmatch z (hVsS z hz) i).mp hi) (fun z hz=> hbad z (hVsS z hz))
      hNbound C_per_d C_per_h hCd_ark hCd_1 hCd_c6 hCh_ark hCh_c6
     have h4le:(4*R.natDegree:ℚ)<=(M_B:ℚ):=by
      exact_mod_cast (Nat.mul_le_mul_left 4 hRleB).trans (le_max_right _ _)
     nlinarith only[hc6,h4le,show (0:ℚ)<=(yzd R q₀:ℚ) by positivity]
    ·
     let W:=4*wd R wY-(A+4*Δ_max+1)
     let J:=W/wY
     let c4:= ∑ i,(4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1) *
      (4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1+1)/2
     have hw_low:R.natDegree*wY<=wd R wY:=by
      have:=uA9R R hR0 wY;rwa [mul_comm] at this
     have hC0:A+4*Δ_max+1<=4*wd R wY:=by
      have:4*(h₀+1)*wY<=4*wd R wY:=by nlinarith only[hbig,hw_low]
      omega
     have hφ: ∀ i,4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1<=q_aux+J:=by
      intro i
      have hμh:=uy0 hirr hRpos (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
      calc
       4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)-1
        <= 4*B:=by omega
       _<=q_aux:=h4B_q
       _<=q_aux+J:=Nat.le_add_right _ _
     have hJ_le:J<=4*W_Φ/wY:=Nat.div_le_div_right (by dsimp[W];omega)
     by_cases hcrit:(q_aux+J)*c4<q_aux*unz.Mbox W
     ·
      have hFR_aux:(J+R.natDegree)*(4*wd R wY)<Fintype.card Fld:=
       (Nat.mul_le_mul (Nat.add_le_add hJ_le hRleB) (Nat.mul_le_mul_left 4 hRw_le)).trans_lt hFaux
      have haux:=uApf u₀ u₁ q₀ hq₀ hirr hRpos
       (fun z hz=> hP z (hVsS z hz)) hVsR (fun z hz=> hcard z (hVsS z hz))
       (fun z hz i hi=> (hmatch z (hVsS z hz) i).mp hi) Δ_max hdef_R q_aux hq_aux hC0 hφ hcrit hFR_aux
      have hJ_MB:J<=M_B:=hJ_le.trans (le_max_left _ _)
      have haux2:Vs.card<=M_B*yzd R q₀+R.natDegree*(q₀*(q_aux+4*W_Φ/wY)):=by
       have h1:=Nat.mul_le_mul hJ_MB h1d
       have h2:q₀*(q_aux+J-1)<=q₀*(q_aux+4*W_Φ/wY):=
        Nat.mul_le_mul_left q₀ ((Nat.sub_le _ _).trans (Nat.add_le_add_left hJ_le q_aux))
       have h3:=Nat.mul_le_mul_left R.natDegree h2
       exact haux.trans (Nat.add_le_add h1 h3)
      have hauxQ:(Vs.card:ℚ)<=(M_B:ℚ)*(yzd R q₀:ℚ) +
        (R.natDegree:ℚ)*((q₀:ℚ)*((q_aux:ℚ)+(4*W_Φ/wY:ℕ))):=by
       exact_mod_cast haux2
      have hCd_nn:(0:ℚ)<=C_per_d*(yzd R q₀:ℚ):=
       mul_nonneg (le_trans (by norm_num) hCd_1) (Nat.cast_nonneg _)
      nlinarith only[hauxQ,hCh_aux,hCd_nn,show (0:ℚ)<=(R.natDegree:ℚ) by positivity]
     ·
      push_neg at hcrit
      let μ:Idx->ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
      have hc4_eq:(c4:ℤ)=8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)):=by
       dsimp[c4,μ];rw[Nat.cast_sum];simp_rw[uAY5.con_term]
       rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.mul_sum]
      have hS₂:(∑ i,(μ i:ℤ)^2)<=(R.natDegree:ℤ)^2*N:=by
       calc
        _ <= ∑ _:Idx,(R.natDegree:ℤ)^2:=Finset.sum_le_sum fun i _=>
          by exact_mod_cast Nat.pow_le_pow_left (uy0 hirr hRpos _ _) 2
        _=(R.natDegree:ℤ)^2*N:=by
          rw[Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
          change ((2097152:ℕ):ℤ)*_=_;dsimp only[N];push_cast;ring
      have hS₁nn:(0:ℤ) <= ∑ i,(μ i:ℤ):=Finset.sum_nonneg (fun _ _=> Nat.cast_nonneg _)
      have hc4_le:c4<=8*R.natDegree^2*N:=by
       exact_mod_cast (show (c4:ℤ)<=8*R.natDegree^2*N by nlinarith only[hc4_eq,hS₂,hS₁nn])
      have hJc:J*c4<=q_aux*(slack*R.natDegree^2):=by
       have h1:=Nat.mul_le_mul hJ_le hc4_le
       calc
        J*c4<=(4*W_Φ/wY)*(8*R.natDegree^2*N):=h1
        _=((4*W_Φ/wY)*(8*N))*R.natDegree^2:=by ring
        _<=(q_aux*slack)*R.natDegree^2:=Nat.mul_le_mul_right _ hslack
        _=q_aux*(slack*R.natDegree^2):=by ring
      have hM:=uAsY R.natDegree J c4 (unz.Mbox W) q_aux slack (by omega) hJc hcrit
      have hM':(unz.Mbox W:ℤ)<=8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)) +
        slack*R.natDegree^2:=by
       have:(unz.Mbox W:ℤ)<=c4+slack*R.natDegree^2:=by exact_mod_cast hM
       rwa [hc4_eq] at this
      have hWcast:(W:ℤ)=4*wd R wY-((A:ℤ)+4*Δ_max+1):=by
       dsimp[W];rw[Nat.cast_sub hC0];push_cast;ring
      have hm_low:=uAY5.uA8w W
      rw[hWcast] at hm_low
      have hcount:(4*(wd R wY:ℤ)-((A:ℤ)+4*Δ_max+1))^2 +
        ((wY:ℤ)+2)*(4*(wd R wY:ℤ)-((A:ℤ)+4*Δ_max+1)) <=
        2*(wY:ℤ)*(8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ))+slack*R.natDegree^2):=by
       have h2wY:(2*(wY:ℤ))=2097150:=by dsimp[wY]
       have hwY2:((wY:ℤ)+2)=1048577:=by dsimp[wY]
       rw[h2wY,hwY2]
       exact hm_low.trans (mul_le_mul_of_nonneg_left hM' (by norm_num))
      have hS₁:(R.natDegree:ℤ)*((A:ℤ)-10000) <= ∑ i,(μ i:ℤ):=by
       have:R.natDegree*(A-10000) <= ∑ i,μ i:=by
        have:R.natDegree*A - ∑ i,μ i<10000*R.natDegree:=by dsimp only[μ];omega
        have:R.natDegree*A=R.natDegree*(A-10000)+10000*R.natDegree:=by
         dsimp[A];ring
        omega
       have hsubA:((A-10000:ℕ):ℤ)=(A:ℤ)-10000:=by dsimp[A]
       rw[<- hsubA];exact_mod_cast this
      have h4le:(4*R.natDegree:ℚ)<=(M_B:ℚ):=by
       exact_mod_cast (Nat.mul_le_mul_left 4 hRleB).trans (le_max_right _ _)
      rcases hMh with hMh_old | ⟨hMhA, hCd_ark_b, hCd_1_b, hCd_c7_b, hCh_ark_b, hCh_c7_b⟩
      · have hprof:=uBCL R.natDegree (wd R wY) (∑ i,(μ i:ℤ)) (∑ i,(μ i:ℤ)^2)
         Δ_max slack 10000 (h₀+1) P₀ (by exact_mod_cast hbig) (by omega) (Nat.cast_nonneg _)
         (by norm_num) hS₁ hP₀ hcount
        have hc7:=uBXX u₀ u₁ q₀ R.natDegree h₀ (yzd R q₀) Δ_max P₀ M₀ N_eff
         hq₀pos hh₀ hM0pos hM0 hNeff hMh_old R hirr hRpos q₀ hq₀pos rfl le_rfl hRyz hFR hfull_lt hprof
         Vs P Az (fun z hz=> hP z (hVsS z hz)) hVsR (fun z hz=> hcard z (hVsS z hz))
         (fun z hz=> hmatch z (hVsS z hz)) (fun z hz=> hbad z (hVsS z hz)) hNbound
         C_per_d C_per_h hCd_ark hCd_1 hCd_c7 hCh_ark hCh_c7
        nlinarith only[hc7,h4le,show (0:ℚ)<=(yzd R q₀:ℚ) by positivity]
      · let Wf : ℕ -> ℕ := fun d' => 4 * wd R wY - (A + 4 * d' + 1)
        let Jf : ℕ -> ℕ := fun d' => Wf d' / wY
        have hprof_of_ge : ∀ d' ≤ Δ_max, q_aux * unz.Mbox (Wf d') <= (q_aux + Jf d') * c4 ->
          ((1 : ℕ) : ℤ) * (2 * (R.natDegree : ℤ) * wd R wY - R.natDegree ^ 2 * wY - (∑ i, (μ i : ℤ) ^ 2)) <=
          ((1 : ℕ) : ℤ) * P₀ * R.natDegree ^ 2 + 2 * (d' : ℤ) * R.natDegree := by
         intro d' hd' hge
         have hC0' : A + 4 * d' + 1 <= 4 * wd R wY := by omega
         have hJ' : Jf d' <= 4 * W_Φ / wY := Nat.div_le_div_right (by dsimp [Wf]; omega)
         have hJc' : Jf d' * c4 <= q_aux * (slack * R.natDegree ^ 2) := by
          have h1 := Nat.mul_le_mul hJ' hc4_le
          calc Jf d' * c4 <= (4 * W_Φ / wY) * (8 * R.natDegree ^ 2 * N) := h1
           _ = ((4 * W_Φ / wY) * (8 * N)) * R.natDegree ^ 2 := by ring
           _ <= (q_aux * slack) * R.natDegree ^ 2 := Nat.mul_le_mul_right _ hslack
           _ = q_aux * (slack * R.natDegree ^ 2) := by ring
         have hM_d := uAsY R.natDegree (Jf d') c4 (unz.Mbox (Wf d')) q_aux slack (by omega) hJc' hge
         have hM_d' : (unz.Mbox (Wf d') : ℤ) <= 8 * (∑ i, (μ i : ℤ) ^ 2) - 2 * (∑ i, (μ i : ℤ)) +
           slack * R.natDegree ^ 2 := by
          have : (unz.Mbox (Wf d') : ℤ) <= c4 + slack * R.natDegree ^ 2 := by exact_mod_cast hM_d
          rwa [hc4_eq] at this
         have hWcast' : (Wf d' : ℤ) = 4 * wd R wY - ((A : ℤ) + 4 * d' + 1) := by
          dsimp [Wf]; rw [Nat.cast_sub hC0']; push_cast; ring
         have hm_low' := uAY5.uA8w (Wf d')
         rw [hWcast'] at hm_low'
         have hcount' : (4 * (wd R wY : ℤ) - ((A : ℤ) + 4 * d' + 1)) ^ 2 +
           ((wY : ℤ) + 2) * (4 * (wd R wY : ℤ) - ((A : ℤ) + 4 * d' + 1)) <=
           2 * (wY : ℤ) * (8 * (∑ i, (μ i : ℤ) ^ 2) - 2 * (∑ i, (μ i : ℤ)) + slack * R.natDegree ^ 2) := by
          have h2wY : (2 * (wY : ℤ)) = 2097150 := by dsimp [wY]
          have hwY2 : ((wY : ℤ) + 2) = 1048577 := by dsimp [wY]
          rw [h2wY, hwY2]
          exact hm_low'.trans (mul_le_mul_of_nonneg_left hM_d' (by norm_num))
         have hp := uBCL R.natDegree (wd R wY) (∑ i, (μ i : ℤ)) (∑ i, (μ i : ℤ) ^ 2)
          d' slack 10000 (h₀ + 1) P₀ (by exact_mod_cast hbig) (by omega) (Nat.cast_nonneg _)
          (by norm_num) hS₁ hP₀ hcount'
         simpa using hp
        let Scrit := (Finset.range (Δ_max + 1)).filter fun d' => (q_aux + Jf d') * c4 < q_aux * unz.Mbox (Wf d')
        by_cases hSc : Scrit.Nonempty
        · let d1 := Scrit.max' hSc
          have hd1_mem : d1 ∈ Scrit := Finset.max'_mem Scrit hSc
          have hd1_le : d1 <= Δ_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd1_mem).1)
          have hd1_crit : (q_aux + Jf d1) * c4 < q_aux * unz.Mbox (Wf d1) := (Finset.mem_filter.mp hd1_mem).2
          have hd1_ne : d1 ≠ Δ_max := by
           intro hd1_eq
           rw [hd1_eq] at hd1_crit
           change (q_aux + J) * c4 < q_aux * unz.Mbox W at hd1_crit
           omega
          have hd1_succ_le : d1 + 1 <= Δ_max := by omega
          have hd1_succ_ge : q_aux * unz.Mbox (Wf (d1 + 1)) <= (q_aux + Jf (d1 + 1)) * c4 := by
           by_contra hlt; push_neg at hlt
           have hmem : d1 + 1 ∈ Scrit :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
           have hle := Finset.le_max' Scrit (d1 + 1) hmem
           change d1 + 1 <= d1 at hle; omega
          let Vs_lo := Vs.filter fun z =>
           ((wd R wY : ℤ) - ∑ i ∈ Az z, (μ i : ℤ)) + ((Az z).card - (A : ℤ)) <= d1
          let Vs_hi := Vs.filter fun z =>
           ((d1 + 1 : ℕ) : ℤ) <= ((wd R wY : ℤ) - ∑ i ∈ Az z, (μ i : ℤ)) + ((Az z).card - (A : ℤ))
          have hVs_cov : Vs ⊆ Vs_lo ∪ Vs_hi := by
           intro z hz
           by_cases hle : ((wd R wY : ℤ) - ∑ i ∈ Az z, (μ i : ℤ)) + ((Az z).card - (A : ℤ)) <= d1
           · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hle⟩)
           · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, by omega⟩)
          have hVs_card : (Vs.card : ℚ) <= (Vs_lo.card : ℚ) + (Vs_hi.card : ℚ) := by
           exact_mod_cast (Finset.card_le_card hVs_cov).trans (Finset.card_union_le _ _)
          have hJ1_le : Jf d1 <= 4 * W_Φ / wY := Nat.div_le_div_right (by dsimp [Wf]; omega)
          have hC0_1 : A + 4 * d1 + 1 <= 4 * wd R wY := by omega
          have hφ_1 : ∀ i, 4 * μ i - 1 <= q_aux + Jf d1 := fun i => by
           have hμh : μ i <= R.natDegree := uy0 hirr hRpos (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i)
           have hμB : μ i <= B := hμh.trans hRleB
           calc 4 * μ i - 1 <= 4 * B := by omega
            _ <= q_aux := h4B_q
            _ <= q_aux + Jf d1 := Nat.le_add_right _ _
          have hFR_1 : (Jf d1 + R.natDegree) * (4 * wd R wY) < Fintype.card Fld :=
           (Nat.mul_le_mul (Nat.add_le_add hJ1_le hRleB) (Nat.mul_le_mul_left 4 hRw_le)).trans_lt hFaux
          have haux_lo := uApf u₀ u₁ q₀ hq₀ hirr hRpos
           (fun z hz => hP z (hVsS z (Finset.mem_filter.mp hz).1))
           (fun z hz => hVsR z (Finset.mem_filter.mp hz).1)
           (fun z hz => hcard z (hVsS z (Finset.mem_filter.mp hz).1))
           (fun z hz i hi => (hmatch z (hVsS z (Finset.mem_filter.mp hz).1) i).mp hi)
           d1 (fun z hz => (Finset.mem_filter.mp hz).2) q_aux hq_aux hC0_1 hφ_1 hd1_crit hFR_1
          have hJ1_MB : Jf d1 <= M_B := hJ1_le.trans (le_max_left _ _)
          have hlo_nat : Vs_lo.card <= M_B * yzd R q₀ + R.natDegree * (q₀ * (q_aux + 4 * W_Φ / wY)) := by
           have h1 := Nat.mul_le_mul hJ1_MB h1d
           have h2 : q₀ * (q_aux + Jf d1 - 1) <= q₀ * (q_aux + 4 * W_Φ / wY) :=
            Nat.mul_le_mul_left q₀ ((Nat.sub_le _ _).trans (Nat.add_le_add_left hJ1_le q_aux))
           exact haux_lo.trans (Nat.add_le_add h1 (Nat.mul_le_mul_left R.natDegree h2))
          have hloQ : (Vs_lo.card : ℚ) <= (M_B : ℚ) * (yzd R q₀ : ℚ) +
            ((q₀ : ℚ) * ((q_aux : ℚ) + (4 * W_Φ / wY : ℕ))) * (R.natDegree : ℚ) := by
           have : (Vs_lo.card : ℚ) <= (M_B : ℚ) * (yzd R q₀ : ℚ) +
             (R.natDegree : ℚ) * ((q₀ : ℚ) * ((q_aux : ℚ) + (4 * W_Φ / wY : ℕ))) := by exact_mod_cast hlo_nat
           linarith only [this]
          have hprof_hi := hprof_of_ge (d1 + 1) hd1_succ_le hd1_succ_ge
          have hhiQ := uAqF u₀ u₁ q₀ R.natDegree h₀ (yzd R q₀) Δ_max (d1 + 1) P₀ M₀ N_eff
           hq₀pos hh₀ hM0pos hd1_succ_le hM0 hNeff hMhA R hirr hRpos q₀ 1 hq₀pos le_rfl rfl le_rfl hRyz hFR hfull_lt
           hprof_hi Vs_hi P Az
           (fun z hz => hP z (hVsS z (Finset.mem_filter.mp hz).1))
           (fun z hz => hVsR z (Finset.mem_filter.mp hz).1)
           (fun z hz => hcard z (hVsS z (Finset.mem_filter.mp hz).1))
           (fun z hz => hmatch z (hVsS z (Finset.mem_filter.mp hz).1))
           (fun z hz => hbad z (hVsS z (Finset.mem_filter.mp hz).1))
           (fun z hz => hNbound z (Finset.mem_filter.mp hz).1)
           (Or.inr fun z hz => by simpa using (Finset.mem_filter.mp hz).2)
           (C_per_d - (M_B : ℚ)) (C_per_h - (q₀ : ℚ) * ((q_aux : ℚ) + (4 * W_Φ / wY : ℕ)))
           (by dsimp only [M_B]; linarith only [hCd_ark_b])
           (by dsimp only [M_B]; linarith only [hCd_1_b])
           (by dsimp only [M_B]; linarith only [hCd_c7_b])
           (by linarith only [hCh_ark_b])
           (by linarith only [hCh_c7_b])
          nlinarith only [hVs_card, hloQ, hhiQ, h4le, show (0 : ℚ) <= (yzd R q₀ : ℚ) by positivity]
        · have h0_ge : q_aux * unz.Mbox (Wf 0) <= (q_aux + Jf 0) * c4 := by
           by_contra hlt; push_neg at hlt
           exact hSc ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hlt⟩⟩
          have hprof0 := hprof_of_ge 0 (Nat.zero_le _) h0_ge
          have hc7 := uAqF u₀ u₁ q₀ R.natDegree h₀ (yzd R q₀) Δ_max 0 P₀ M₀ N_eff
           hq₀pos hh₀ hM0pos (Nat.zero_le _) hM0 hNeff hMhA R hirr hRpos q₀ 1 hq₀pos le_rfl rfl le_rfl hRyz hFR hfull_lt
           hprof0 Vs P Az
           (fun z hz => hP z (hVsS z hz)) hVsR (fun z hz => hcard z (hVsS z hz))
           (fun z hz => hmatch z (hVsS z hz)) (fun z hz => hbad z (hVsS z hz)) hNbound
           (Or.inl rfl) C_per_d C_per_h hCd_ark hCd_1 hCd_c7 hCh_ark hCh_c7
          nlinarith only [hc7, h4le, show (0 : ℚ) <= (yzd R q₀ : ℚ) by positivity]
 have hsum_d: ∑ R∈factors Φ,yzd R q₀<=H+q₀*B:=
  (sum_yz_le Φ hΦ q₀).trans hΦ_yz
 have hsum_h: ∑ R∈factors Φ,R.natDegree<=B:=(uAmb Φ hΦ).trans hB
 have hsum_fac:(∑ R∈factors Φ,((caseSingle Φ S P R).card:ℚ)) <=
   (C_per_d+(M_B:ℚ))*((H:ℚ)+(q₀:ℚ)*(B:ℚ))+C_per_h*(B:ℚ):=by
  calc
   _ <= ∑ R∈factors Φ,(C_per_d*(yzd R q₀:ℚ)+(M_B:ℚ)*(yzd R q₀:ℚ) +
       C_per_h*(R.natDegree:ℚ)):=Finset.sum_le_sum hfac
   _=(C_per_d+(M_B:ℚ))*(∑ R∈factors Φ,(yzd R q₀:ℚ)) +
     C_per_h*(∑ R∈factors Φ,(R.natDegree:ℚ)):=by
      simp_rw[<- add_mul,Finset.sum_add_distrib,<- Finset.mul_sum]
   _<=(C_per_d+(M_B:ℚ))*((H:ℚ)+(q₀:ℚ)*(B:ℚ))+C_per_h*(B:ℚ):=by
      have hdQ:(∑ R∈factors Φ,(yzd R q₀:ℚ))<=(H:ℚ)+(q₀:ℚ)*(B:ℚ):=by
       exact_mod_cast hsum_d
      have hhQ:(∑ R∈factors Φ,(R.natDegree:ℚ))<=(B:ℚ):=by exact_mod_cast hsum_h
      have h1:(0:ℚ)<=C_per_d+(M_B:ℚ):=by
       have:=le_trans (by norm_num:(0:ℚ)<=1) hCd_1;positivity
      have h2:(0:ℚ)<=C_per_h:=le_trans (by positivity) hCh_ark
      nlinarith only[hdQ,hhQ,h1,h2]
 have hcovQ:(S.card:ℚ)<=(caseY0 Φ S).card+(casePair Φ S P).card +
   ∑ R∈factors Φ,((caseSingle Φ S P R).card:ℚ):=by exact_mod_cast hcover
 have hY0Q:((caseY0 Φ S).card:ℚ)<=(H:ℚ):=by exact_mod_cast hY0
 have hpairQ:((casePair Φ S P).card:ℚ)<=(B:ℚ)*((H:ℚ)+(q₀:ℚ)*(B:ℚ)):=by
  exact_mod_cast hpair
 have hM_B_cast:(M_B:ℚ)=max ((4*W_Φ/wY:ℕ):ℚ) (4*(B:ℚ)):=by
  dsimp only[M_B];rw[Nat.cast_max];push_cast;rfl
 nlinarith only[hcovQ,hY0Q,hpairQ,hsum_fac,hM_B_cast]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
end
end UnitBinary6407Hybrid12
end
section
section UnitGroupOfBinary6407T4Rows
section
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace ProximityPrize.SubmissionBinaryLower
namespace udo
open ubl ubi umb usf ubx
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
def uAP9 (wY s:ℕ) (Wnum Wden:ℤ):ℤ:=
 (List.range (s+1)).foldl (fun acc k=>
  (List.range 2).foldl (fun acc2 r=>
   if k+r<=s then
    let uN:ℤ:=Wnum-((k*(wY-1)+r*wY:ℕ):ℤ)*Wden
    let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
    let u0N:ℤ:=max 0 uN
    acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
   else acc2) acc) 0
private lemma uA3O {α:Type*} (l:List α) (f:α->ℤ) (init:ℤ):
  l.foldl (fun acc x=> acc+f x) init=init+(l.map f).sum:=by
 induction l generalizing init with
 | nil=> simp
 | cons a t ih=>
   simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih]
   ring
private lemma uA3Q (n:ℕ) (f:ℕ->ℤ):
  ((List.range n).map f).sum = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=> simp
 | succ k ih=>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
   simp
lemma uBP4 (wY s:ℕ) (hwY:0<wY) (Wnum Wden:ℤ) (hden:0<Wden):
  (uAP9 wY s Wnum Wden:ℚ)/((8*(wY:ℤ)*Wden*Wden:ℤ):ℚ) =
   uqX wY ((Wnum:ℚ)/(Wden:ℚ)) s:=by
 have hwQ:(0:ℚ)<(wY:ℚ):=by exact_mod_cast hwY
 have hdQ:(0:ℚ)<(Wden:ℚ):=by exact_mod_cast hden
 let term (k r:ℕ):ℤ:=
  if k+r<=s then
   let uN:ℤ:=Wnum-((k*(wY-1)+r*wY:ℕ):ℤ)*Wden
   let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
   let u0N:ℤ:=max 0 uN
   u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden
  else 0
 have hfold:uAP9 wY s Wnum Wden =
   ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,term k r:=by
  unfold uAP9
  have hinner: ∀ (acc:ℤ) (k:ℕ),
    (List.range 2).foldl (fun acc2 r=>
     if k+r<=s then
      let uN:ℤ:=Wnum-((k*(wY-1)+r*wY:ℕ):ℤ)*Wden
      let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
      let u0N:ℤ:=max 0 uN
      acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
     else acc2) acc =
    acc + ∑ r∈Finset.range 2,term k r:=by
   intro acc k
   have hite: ∀ (acc2:ℤ) (r:ℕ),
     (if k+r<=s then
      let uN:ℤ:=Wnum-((k*(wY-1)+r*wY:ℕ):ℤ)*Wden
      let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
      let u0N:ℤ:=max 0 uN
      acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
     else acc2)=acc2+term k r:=fun acc2 r=> by dsimp[term];split_ifs<;>ring
   simp_rw[hite]
   rw[uA3O,uA3Q]
  simp_rw[hinner]
  rw[uA3O,uA3Q,zero_add]
 rw[hfold,Int.cast_sum,Finset.sum_div]
 unfold uqX
 apply Finset.sum_congr rfl;intro k _
 rw[Int.cast_sum,Finset.sum_div]
 apply Finset.sum_congr rfl;intro r _
 dsimp only[term]
 split_ifs with hkr
 ·set c:ℕ:=k*(wY-1)+r*wY
  have hu:(Wnum:ℚ)/(Wden:ℚ)-(c:ℚ)=((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=by
   push_cast;field_simp[hdQ.ne']
  have hu1:max (0:ℚ) (((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)+(wY:ℚ)) =
    ((max (0:ℤ) (Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden):ℤ):ℚ)/(Wden:ℚ):=by
   have hadd:((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)+(wY:ℚ) =
     ((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=by
    push_cast;field_simp[hdQ.ne']
   rw[hadd,Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)<=((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)
   ·have h0d:(0:ℚ)<=((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=
     div_nonneg h0 hdQ.le
    rw[max_eq_right h0,max_eq_right h0d]
   ·have h0':((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)<=0:=le_of_not_ge h0
    have h0d:((Wnum-(c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)<=0:=
     div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
    rw[max_eq_left h0',max_eq_left h0d,zero_div]
  have hu0:max (0:ℚ) (((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)) =
    ((max (0:ℤ) (Wnum-(c:ℤ)*Wden):ℤ):ℚ)/(Wden:ℚ):=by
   rw[Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)<=((Wnum-(c:ℤ)*Wden:ℤ):ℚ)
   ·have h0d:(0:ℚ)<=((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=
     div_nonneg h0 hdQ.le
    rw[max_eq_right h0,max_eq_right h0d]
   ·have h0':((Wnum-(c:ℤ)*Wden:ℤ):ℚ)<=0:=le_of_not_ge h0
    have h0d:((Wnum-(c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)<=0:=
     div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
    rw[max_eq_left h0',max_eq_left h0d,zero_div]
  rw[hu,hu1,hu0]
  push_cast
  field_simp[hwQ.ne',hdQ.ne']
  ring
 ·simp
def vquotDen (m:ℕ) (cDen:ℤ):ℤ:=
 (N:ℤ)*(m:ℤ)*(m:ℤ)*(8*(wY:ℤ)*cDen*cDen)
def ceilDivNat (p q:ℕ):ℕ:=(p+q-1)/q
structure CapWitness where
 useP64:Bool
 h0:ℕ
 q_aux:ℕ
 slack:ℕ
 P0:ℕ
 M0:ℕ
 Cd:ℕ
 Ch:ℕ
 c1Bkt:ℕ
 c0Bkt:ℕ
 deriving Repr
def uASY (d m B W_Phi DeltaMax q₀:ℕ) (w:CapWitness):Bool:=
 let M_W:ℕ:=(4*W_Phi)/wY
 let mb:ℕ:=max M_W (4*B)
 let N_eff:ℕ:=(ubx.A-wY)+DeltaMax
 let tNum:ℕ:=N-wY
 let tDen:ℕ:=ubx.A-wY
 let psi0:ℕ:=1+(2*wY-1)*(2*w.h0-1)+2*(w.h0-(2*wY+1))
 (d == 1) && (q₀ == 1 || q₀ == 2) &&
 (2*B*W_Phi<2^64) &&
 ((M_W+B)*(4*W_Phi)<2^64) &&
 (1<=w.h0) && (1<=w.q_aux) && (0<w.M0) &&
 (B<=2*m*(w.h0+1)) &&
 (ubx.A+4*DeltaMax+1<=4*(w.h0+1)*wY) &&
 (4*B<=w.q_aux) &&
 (M_W*(8*N)<=w.q_aux*w.slack) &&
 (8*wY*w.slack*(w.h0+1)^2 +
  16*wY*(ubx.A-wY+10000)*(w.h0+1)+(wY+2)^2 <=
  64*wY*w.P0*(w.h0+1)^2) &&
 (w.M0+w.P0 == ubx.A-wY) &&
 ((2*N_eff<=w.M0*(w.h0+1)) ||
  ((2*(ubx.A-wY)<=w.M0*(w.h0+1)) &&
   ((2*w.h0-1)*tDen+tNum*psi0+mb*tDen<=w.Cd*tDen) &&
   (1+mb<=w.Cd) &&
   (2*N_eff*N*4+(N+mb)*w.M0<=w.Cd*w.M0) &&
   (q₀*(tNum+(N-wY-1)*tDen)+q₀*(w.q_aux+M_W)*tDen<=w.Ch*tDen) &&
   (2*N_eff*N*(2*q₀+2)+q₀*(w.q_aux+M_W)*w.M0<=w.Ch*w.M0))) &&
 ((2*w.h0-1)*tDen+tNum*psi0<=w.Cd*tDen) &&
 (208984<=w.Cd) &&
 (2*N_eff*N*4+N*w.M0<=w.Cd*w.M0) &&
 (16*N_eff*N+N*10000^2<=w.Cd*10000^2) &&
 (q₀*(w.q_aux+M_W)<=w.Ch) &&
 (q₀*(tNum+(N-wY-1)*tDen)<=w.Ch*tDen) &&
 (2*N_eff*N*(2*q₀+2)<=w.Ch*w.M0) &&
 (2*N_eff*(4*q₀+1)<=w.Ch*10000)
structure SparseRow where
 entries:List (Nat × Int)
 rhsNum:Int
 rhsDen:Int
 deriving Repr
def rankDiffQ (d m s k:ℕ):ℚ:=
 ((rankKerD m s-rankKerD (m-k) (s-d):ℕ):ℚ)/((m:ℚ)*(m:ℚ))
end udo
end ProximityPrize.SubmissionBinaryLower
end
section
open ProximityPrize.SubmissionBinaryLower udo
namespace uhe
def allowance (m B W D q H cap:ℕ) (c:CapWitness):Bool:=
 if c.useP64 then
  let mb:=max (4*W/1048575) (4*B)
  uASY 1 m B W D q c &&
  decide ((c.Cd+mb+B+1)*H+(c.Cd+mb+B)*q*B+c.Ch*B<= cap)
 else
  let den:=1476820-1048575
  let num:=2097152-1048575
  let psi:=1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1))
  decide (1<= B/\(((2*B-1)*den+num*psi)*H+num*q*B+q*(2097152-1048575-1)*B*den<=cap*den))
end uhe
end
namespace ProximityPrize.SubmissionBinaryLower
namespace u3W
open ubl
open ubx (A)
open udo
inductive T4ABranch where
 | det
 | p0Zero
 | p0 (m21Nz rGt p0M10D4 q2M21M10:Bool)
 | b1c1 (rGt r4g4:Bool) (bCase:Nat)
 deriving Repr,DecidableEq
structure T4BBranch where
 rGt:Bool
 vCancel:Bool
 q1Case:Nat
 odeCase:Nat
 deriving Repr,DecidableEq
end u3W
end ProximityPrize.SubmissionBinaryLower
end
end UnitGroupOfBinary6407T4Rows
end
section
section
set_option maxHeartbeats 600000
set_option maxRecDepth 1024
namespace ProximityPrize.SubmissionBinaryLower
namespace ubY
open Polynomial ubi ubw umb
open ubl
open ubx (A)
open ucn udo u3W
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
noncomputable def sqrtPoly (p:Fld[X]):Fld[X]:=
 p.map (frobEquiv Fld).symm.toRingHom
lemma uAPp (p:Fld[X]):(sqrtPoly p)^2=p.comp (X^2):=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>
   have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
   unfold sqrtPoly at ha hb ⊢
   rw[Polynomial.map_add,add_comp,<- ha,<- hb]
   calc
    (a.map _+b.map _)^2=a.map _^2+2*a.map _*b.map _+b.map _^2:=by ring
    _=a.map _^2+b.map _^2:=by rw[h2];ring
 | monomial n c=>
   unfold sqrtPoly
   rw[map_monomial,monomial_comp,monomial_pow]
   change (monomial (n*2)) (((frobEquiv Fld).symm c)^2)=C c*(X^2)^n
   rw[uAFI,<- pow_mul,mul_comm 2 n,C_mul_X_pow_eq_monomial]
lemma uBOM (p:Fld[X]):sqrtPoly p=0↔p=0:=by
 unfold sqrtPoly
 exact Polynomial.map_eq_zero_iff (frobEquiv Fld).symm.injective
lemma uCZM (p:Fld[X]):(sqrtPoly p).natDegree=p.natDegree:=by
 unfold sqrtPoly
 exact Polynomial.natDegree_map_eq_of_injective (frobEquiv Fld).symm.injective p
lemma utY {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n)=p.coeff n:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw[add_comp,coeff_add,coeff_add,ha,hb]
 | monomial m c=>
   rw[monomial_comp,<- pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
   by_cases h:m=n
   ·subst h;simp
   ·have h2:2*m≠2*n:=by omega
    simp[h,h2]
lemma uvd {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n+1)=0:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw[add_comp,coeff_add,ha,hb,add_zero]
 | monomial m c=>
   rw[monomial_comp,<- pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
   have h:2*m≠2*n+1:=by omega
   simp[h]
lemma uhb {R:Type*} [CommRing R] (p:R[X]):p.comp (X^2)=0↔p=0:=by
 constructor
 ·intro h;ext n
  have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
  rw[utY,coeff_zero] at this
  exact this
 ·rintro rfl;simp
lemma ujX {R:Type*} [CommRing R] [IsDomain R] (p:R[X]):
  (p.comp (X^2)).natDegree=2*p.natDegree:=by
 rw[natDegree_comp,natDegree_X_pow,mul_comm]
lemma u6U {R:Type*} [CommRing R] (A B:R[X]) (n:ℕ):
  (A.comp (X^2)+X*B.comp (X^2)).coeff n =
   if n % 2=0 then A.coeff (n/2) else B.coeff (n/2):=by
 rw[coeff_add]
 by_cases h:n % 2=0
 ·simp only[h, ↓reduceIte]
  have hn:n=2*(n/2):=by omega
  conv_lhs=> rw[hn]
  rw[utY]
  cases h0:n/2 with
  | zero=> simp
  | succ m=>
    have h1:2*(m+1)=(2*m+1)+1:=by omega
    rw[h1,coeff_X_mul,uvd,add_zero]
 ·simp only[h, ↓reduceIte]
  have hn:n=2*(n/2)+1:=by omega
  conv_lhs=> rw[hn]
  rw[uvd,zero_add,coeff_X_mul,utY]
lemma uCBH {R:Type*} [CommRing R] (A B:R[X]):
  A.comp (X^2)+X*B.comp (X^2)=0↔A=0/\B=0:=by
 constructor
 ·intro h
  constructor<;>ext n
  ·have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
   rw[u6U,coeff_zero] at this
   have hm:(2*n) % 2=0:=by omega
   have hd:(2*n)/2=n:=by omega
   simpa [hm,hd] using this
  ·have:=congrArg (fun q:R[X]=> q.coeff (2*n+1)) h
   rw[u6U,coeff_zero] at this
   have hm: ¬ (2*n+1) % 2=0:=by omega
   have hd:(2*n+1)/2=n:=by omega
   simpa [hm,hd] using this
 ·rintro ⟨rfl,rfl⟩;simp
lemma uDzC {R:Type*} [CommRing R] (A B:R[X]) (hB:B≠0):
  2*B.natDegree+1<=(A.comp (X^2)+X*B.comp (X^2)).natDegree:=by
 apply le_natDegree_of_ne_zero
 rw[u6U]
 have hm: ¬ (2*B.natDegree+1) % 2=0:=by omega
 have hd:(2*B.natDegree+1)/2=B.natDegree:=by omega
 simp only[hm,hd, ↓reduceIte]
 exact leadingCoeff_ne_zero.mpr hB
open Classical in
lemma uAVZ {R:Type*} [CommRing R] [IsDomain R] (A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).natDegree <=
   max (2*A.natDegree) (if B=0 then 0 else 2*B.natDegree+1):=by
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·rw[ujX];exact le_max_left _ _
 ·by_cases hB:B=0
  ·simp[hB]
  ·simp only[hB, ↓reduceIte]
   have hne:B.comp (X^2)≠0:=mt (uhb B).mp hB
   rw[natDegree_X_mul hne,ujX];exact le_max_right _ _
lemma uwl {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p.comp (X^2)).derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_zero]
 by_cases h:(n+1) % 2=0
 ·have hcast:((n:R)+1)=0:=by
   have hdiv:n+1=2*((n+1)/2):=by omega
   have h2:(2:R)=0:=CharTwo.two_eq_zero
   calc
    (n:R)+1=((n+1:ℕ):R):=by push_cast;rfl
    _=((2*((n+1)/2):ℕ):R):=congrArg Nat.cast hdiv
    _=(2:R)*(((n+1)/2:ℕ):R):=by push_cast;rfl
    _=0:=by rw[h2,zero_mul]
  rw[hcast,mul_zero]
 ·have hn:n+1=2*((n+1)/2)+1:=by omega
  rw[hn,uvd,zero_mul]
lemma uAcx {R:Type*} [CommRing R] [CharP R 2] (A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).derivative=B.comp (X^2):=by
 rw[derivative_add,uwl,zero_add,derivative_mul,derivative_X,one_mul,
  uwl,mul_zero,add_zero]
noncomputable def evenPart {F:Type*} [Semiring F] (p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k))
noncomputable def oddPart {F:Type*} [Semiring F] (p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k+1))
lemma uBeA {F:Type*} [Semiring F] (p:F[X]) (k:ℕ):
  (evenPart p).coeff k=p.coeff (2*k):=by
 unfold evenPart;rw[udi]
 by_cases hk:k<p.natDegree/2+1
 ·rw[Finset.sum_eq_single k]
  ·simp
  ·intro m _ hne;simp[coeff_monomial,hne]
  ·intro hnot;exact absurd (Finset.mem_range.mpr hk) hnot
 ·rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m hm
  have:=Finset.mem_range.mp hm
  simp[coeff_monomial,show m≠k by omega]
lemma uBeF {F:Type*} [Semiring F] (p:F[X]) (k:ℕ):
  (oddPart p).coeff k=p.coeff (2*k+1):=by
 unfold oddPart;rw[udi]
 by_cases hk:k<p.natDegree/2+1
 ·rw[Finset.sum_eq_single k]
  ·simp
  ·intro m _ hne;simp[coeff_monomial,hne]
  ·intro hnot;exact absurd (Finset.mem_range.mpr hk) hnot
 ·rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m hm
  have:=Finset.mem_range.mp hm
  simp[coeff_monomial,show m≠k by omega]
lemma uAuV {R:Type*} [CommRing R] (p:R[X]):
  (evenPart p).comp (X^2)+X*(oddPart p).comp (X^2)=p:=by
 ext n
 rw[u6U,uBeA,uBeF]
 split_ifs with h
 ·rw[show 2*(n/2)=n by omega]
 ·rw[show 2*(n/2)+1=n by omega]
lemma uiP (p:Fld[X]):p.derivative=0↔∃ q:Fld[X],p=q^2:=by
 constructor
 ·intro hd
  have hodd:oddPart p=0:=by
   have h1:=congrArg Polynomial.derivative (uAuV p)
   rw[uAcx,hd] at h1
   exact (uhb (oddPart p)).mp h1
  refine ⟨sqrtPoly (evenPart p), ?_⟩
  rw[uAPp]
  have h2:=uAuV p
  rw[hodd,zero_comp,mul_zero,add_zero] at h2
  exact h2.symm
 ·rintro ⟨q,rfl⟩
  rw[sq,derivative_mul,show q.derivative*q+q*q.derivative=q.derivative*q+q.derivative*q by ring]
  exact CharTwo.add_self_eq_zero _
end
section
theorem utE {ι:Type*} {F:Type*} [Field F]
  (S:Finset ι) (f:ι->F) (hf:Function.Injective f)
  (p:F[X]) (hp:p≠0) (m:ι->ℕ)
  (hdvd: ∀ i∈S,(X-C (f i))^m i∣p):
  ∑ i∈S,m i<=p.natDegree:=by
 have hprod:(∏ i∈S,(X-C (f i))^m i)∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ hij
   apply IsCoprime.pow
   have hne:f j-f i≠0:=sub_ne_zero.mpr (fun h=> hij (hf h.symm))
   refine ⟨C (f j-f i)⁻¹,-C (f j-f i)⁻¹, ?_⟩
   calc
    C (f j-f i)⁻¹*(X-C (f i)) + -C (f j-f i)⁻¹*(X-C (f j))
     = C (f j-f i)⁻¹*C (f j-f i):=by rw[map_sub];ring
    _=1:=by rw[<- map_mul,inv_mul_cancel₀ hne,map_one]
  ·exact hdvd
 have hdeg:(∏ i∈S,(X-C (f i))^m i).natDegree = ∑ i∈S,m i:=by
  rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))]
  apply Finset.sum_congr rfl;intro i _
  rw[natDegree_pow (X-C (f i)) (m i),natDegree_X_sub_C,mul_one]
 rw[<- hdeg]
 exact natDegree_le_of_dvd hprod hp
lemma uAtb:Function.Injective (fun i:Idx=> BinaryIRSProfile.domain i^2):=by
 intro i j h
 have hfrob:frobenius Fld 2 (BinaryIRSProfile.domain i)=frobenius Fld 2 (BinaryIRSProfile.domain j):=by
  simpa [frobenius_def] using h
 exact BinaryIRSProfile.domain.injective (frobenius_inj Fld 2 hfrob)
lemma u03 (p:Fld[X]) (x:Fld) (m:ℕ):
  (X-C x)^(2*m)∣p.comp (X^2)↔(X-C (x^2))^m∣p:=by
 have hsq:(X-C x:Fld[X])^2=X^2-C (x^2):=by
  have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
  calc
   (X-C x:Fld[X])^2=X^2-2*X*C x+C x^2:=by ring
   _=X^2+C (x^2):=by rw[h2,map_pow];ring
   _=X^2-C (x^2):=by rw[sub_eq_add_neg,CharTwo.neg_eq]
 constructor
 ·rintro ⟨q,hq⟩
  have hsqrt:(X-C x)^m∣sqrtPoly p:=by
   by_cases hp:p=0
   ·simp[hp,sqrtPoly]
   ·have hsne:sqrtPoly p≠0:=mt (uBOM p).mp hp
    rw[<- le_rootMultiplicity_iff hsne]
    have hrm:=(le_rootMultiplicity_iff (pow_ne_zero 2 hsne)).mpr
     (by rw[uAPp];exact ⟨q,hq⟩)
    rw[sq,rootMultiplicity_mul (mul_ne_zero hsne hsne)] at hrm
    omega
  rcases hsqrt with ⟨r,hr⟩
  have hsq_eq:=congrArg (· ^ 2) hr
  rw[uAPp,mul_pow,<- pow_mul,mul_comm m 2,pow_mul,hsq] at hsq_eq
  have h2r: ∀ r0:Fld[X],r0^2=(r0.map (frobenius Fld 2)).comp (X^2):=fun r0=> by
   induction r0 using Polynomial.induction_on' with
   | add a b ha hb=>
     have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
     rw[Polynomial.map_add,add_comp,<- ha,<- hb]
     calc
      (a+b)^2=a^2+2*a*b+b^2:=by ring
      _=a^2+b^2:=by rw[h2];ring
   | monomial k c=>
     rw[map_monomial,monomial_comp,monomial_pow,<- pow_mul,mul_comm 2 k,
      C_mul_X_pow_eq_monomial,frobenius_def]
  rw[h2r r] at hsq_eq
  refine ⟨r.map (frobenius Fld 2), ?_⟩
  have hcomp:p.comp (X^2)=((X-C (x^2))^m*r.map (frobenius Fld 2)).comp (X^2):=by
   rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp];exact hsq_eq
  exact sub_eq_zero.mp ((uhb _).mp (by rw[sub_comp,hcomp,sub_self]))
 ·rintro ⟨q,rfl⟩
  refine ⟨q.comp (X^2), ?_⟩
  rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,<- hsq,<- pow_mul]
lemma uum {F:Type*} [Field F] (p:F[X]) (a:F) (m:ℕ)
  (h: ∀ i < m,(p.comp (C a+X)).coeff i=0):
  (X-C a)^m∣p:=by
 have hx:X^m∣p.comp (C a+X):=X_pow_dvd_iff.mpr h
 rcases hx with ⟨q,hq⟩
 refine ⟨q.comp (X-C a), ?_⟩
 have hb:=congrArg (fun f:F[X]=> f.comp (X-C a)) hq
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,X_comp,C_comp,add_sub_cancel,comp_X] at hb
 exact hb
lemma u5V {F:Type*} [Field F] (p:F[X]) (a:F) (m:ℕ)
  (h:(X-C a)^m∣p):
  ∀ i < m,(p.comp (C a+X)).coeff i=0:=by
 rcases h with ⟨q,rfl⟩
 rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_left]
 exact X_pow_dvd_iff.mp (dvd_mul_right _ _)
section QuadResultant
variable {K:Type*} [Field K] [CharP K 2]
lemma uBCW (g0 g1 g2:K) (hg2:g2≠0):
  let L:=AlgebraicClosure K
  let ι:K →+* L:=algebraMap K L
  ∃ (r1 r2 α β:L),
   α^2=r1/\β^2=r2 /\
   r1+r2=ι g1/ι g2/\r1*r2=ι g0/ι g2 /\
   (C g0+C g1*X+C g2*X^2).map ι=C (ι g2)*(X-C r1)*(X-C r2) /\
   ((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι =
    C (ι g2)*((X-C α)^2*(X-C β)^2):=by
 intro L ι
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have h2L:(2:L)=0:=CharTwo.two_eq_zero
 have hnegL: ∀ u:L,-u=u:=CharTwo.neg_eq
 have hg2L:ι g2≠0:=(map_ne_zero ι).mpr hg2
 set G:L[X]:=(C g0+C g1*X+C g2*X^2).map ι
 have hGeq:G=C (ι g0)+C (ι g1)*X+C (ι g2)*X^2:=by
  simp[G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have hGdeg:G.degree≠0:=by
  have hnd:G.natDegree=2:=by
   apply le_antisymm
   ·rw[hGeq]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
     (natDegree_C_mul_le _ _ |>.trans (by simp)))) (natDegree_C_mul_le _ _ |>.trans (by simp)))
   ·apply le_natDegree_of_ne_zero
    rw[hGeq];simp[coeff_C,coeff_X,coeff_X_pow,hg2L]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at hnd;omega),hnd]
  norm_num
 obtain ⟨r1,hr1⟩:=IsAlgClosed.exists_root G hGdeg
 have hr1_eq:ι g0+ι g1*r1+ι g2*r1^2=0:=by
  have h:=hr1;rw[IsRoot.def,hGeq] at h;simpa using h
 set r2:L:=ι g1/ι g2+r1
 have hr_sum:r1+r2=ι g1/ι g2:=by
  dsimp[r2]
  calc
   r1+(ι g1/ι g2+r1)=ι g1/ι g2+(r1+r1):=by ring
   _=ι g1/ι g2:=by rw[CharTwo.add_self_eq_zero,add_zero]
 have hr_prod:r1*r2=ι g0/ι g2:=by
  have h1:ι g2*(r1*r2)=ι g1*r1+ι g2*r1^2:=by
   dsimp[r2];field_simp[hg2L]
  have h2:ι g1*r1+ι g2*r1^2=ι g0:=by
   have:=congrArg (·+ι g0) hr1_eq
   calc
    ι g1*r1+ι g2*r1^2
     = (ι g0+ι g1*r1+ι g2*r1^2)+ι g0:=by
      rw[show (ι g0+ι g1*r1+ι g2*r1^2)+ι g0=(ι g0+ι g0)+(ι g1*r1+ι g2*r1^2) by ring,
       CharTwo.add_self_eq_zero,zero_add]
    _=0+ι g0:=by rw[hr1_eq]
    _=ι g0:=zero_add _
  rw[eq_div_iff hg2L,mul_comm,h1,h2]
 have hα_deg:(X^2-C r1:L[X]).degree≠0:=by
  have hnd:(X^2-C r1:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at hnd;omega),hnd];norm_num
 have hβ_deg:(X^2-C r2:L[X]).degree≠0:=by
  have hnd:(X^2-C r2:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at hnd;omega),hnd];norm_num
 obtain ⟨α,hα⟩:=IsAlgClosed.exists_root (X^2-C r1:L[X]) hα_deg
 obtain ⟨β,hβ⟩:=IsAlgClosed.exists_root (X^2-C r2:L[X]) hβ_deg
 have hα2:α^2=r1:=sub_eq_zero.mp (by simpa [IsRoot.def] using hα)
 have hβ2:β^2=r2:=sub_eq_zero.mp (by simpa [IsRoot.def] using hβ)
 have hGfac:G=C (ι g2)*(X-C r1)*(X-C r2):=by
  rw[hGeq]
  have h1:ι g2*(r1+r2)=ι g1:=by rw[hr_sum,mul_div_cancel₀ _ hg2L]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[hr_prod,mul_div_cancel₀ _ hg2L]
  calc
   C (ι g0)+C (ι g1)*X+C (ι g2)*X^2
    = C (ι g2*(r1*r2))+C (ι g2*(r1+r2))*X+C (ι g2)*X^2:=by rw[h1,h2]
   _=C (ι g2)*(X^2+C (r1+r2)*X+C (r1*r2)):=by simp only[map_mul,map_add];ring
   _=C (ι g2)*(X-C r1)*(X-C r2):=by
     have hneg: ∀ p:L[X],-p=p:=CharTwo.neg_eq
     simp only[sub_eq_add_neg,hneg,map_add,map_mul];ring
 have hG2fac:((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι =
   C (ι g2)*((X-C α)^2*(X-C β)^2):=by
  have hcomp:((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι=G.comp (X^2):=by
   simp[G,Polynomial.map_comp]
  rw[hcomp,hGfac]
  simp only[mul_comp,C_comp,sub_comp,X_comp]
  have hsq: ∀ u:L,(X-C u:L[X])^2=X^2-C (u^2):=fun u=> by
   have h2p:(2:L[X])=0:=CharTwo.two_eq_zero
   have hnegp: ∀ p:L[X],-p=p:=CharTwo.neg_eq
   simp only[sub_eq_add_neg,hnegp]
   calc
    (X+C u:L[X])^2=X^2+2*X*C u+C u^2:=by ring
    _=X^2+C (u^2):=by rw[h2p,map_pow];ring
  rw[<- hα2,<- hβ2,<- hsq α,<- hsq β];ring
 exact ⟨r1,r2,α,β,hα2,hβ2,hr_sum,hr_prod,hGfac,hG2fac⟩
theorem uBb2 (E O:K[X]) (g0 g1 g2 s:K) (hg2:g2≠0)
  (hE:E.natDegree<=2) (hO:O.natDegree<=2):
  let G:K[X]:=C g0+C g1*X+C g2*X^2
  s^4*Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4 =
   Polynomial.resultant (C (s^2)*E^2+X*(G+C s*O)^2) G 5 2:=by
 intro G
 let L:=AlgebraicClosure K
 let ι:K →+* L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have hneg1:(-1:L)=1:=by rw[CharTwo.neg_eq]
 obtain ⟨r1,r2,α,β,hα2,hβ2,_,_,hGfac,hG2fac⟩:=uBCW g0 g1 g2 hg2
 apply ι.injective
 rw[map_mul,map_pow,<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 set f0L:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 set ΨL:L[X]:=(C (s^2)*E^2+X*(G+C s*O)^2).map ι
 have hf0deg:f0L.natDegree<=5:=by
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·rw[ujX];omega
  ·refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 have hΨdeg:ΨL.natDegree<=5:=by
  have hGdeg:G.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  have hGO:(G+C s*O).natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le hGdeg ((natDegree_C_mul_le _ _).trans hO))
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  ·have hx1:(X:K[X]).natDegree<=1:=natDegree_X_le
   have hsq4:((G+C s*O)^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
 rw[show (G.comp (X^2)).map ι=C (ι g2)*((X-C α)^2*(X-C β)^2) from hG2fac]
 rw[show G.map ι=C (ι g2)*((X-C r1)*(X-C r2)) by rw[hGfac];ring]
 have hdegα:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have hdegβ:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have hdegr1:(X-C r1:L[X]).natDegree=1:=natDegree_X_sub_C r1
 have hdegr2:(X-C r2:L[X]).natDegree=1:=natDegree_X_sub_C r2
 rw[Polynomial.resultant_C_mul_right,Polynomial.resultant_C_mul_right]
 conv_lhs=>
  rw[show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 hf0deg]
 conv_rhs=>
  rw[show (2:ℕ)=(X-C r1:L[X]).natDegree+(X-C r2:L[X]).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 hΨdeg]
 rw[hdegα,hdegβ,hdegr1,hdegr2,
  Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 hf0deg,
  Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 hf0deg,
  Polynomial.resultant_X_sub_C_right ΨL 5 r1 hΨdeg,
  Polynomial.resultant_X_sub_C_right ΨL 5 r2 hΨdeg,hneg1]
 simp only[one_pow,one_mul]
 have heval_pt: ∀ (u r:L),u^2=r->(G.map ι).eval r=0 ->
   (ι s)^2*(f0L.eval u)^2=ΨL.eval r:=by
  intro u r hu hr
  have hf0u:f0L.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
   simp only[f0L,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
    Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,hu]
  have hΨr:ΨL.eval r=(ι s)^2*((E.map ι).eval r)^2+r*((G.map ι).eval r+ι s*(O.map ι).eval r)^2:=by
   simp only[ΨL,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_pow]
  rw[hf0u,hΨr,hr,zero_add]
  have h2L:(2:L)=0:=CharTwo.two_eq_zero
  calc
   (ι s)^2*((E.map ι).eval r+u*(O.map ι).eval r)^2
    = (ι s)^2*(((E.map ι).eval r)^2+2*(E.map ι).eval r*(u*(O.map ι).eval r) +
      u^2*((O.map ι).eval r)^2):=by ring
   _=(ι s)^2*((E.map ι).eval r)^2+r*(ι s*(O.map ι).eval r)^2:=by
     rw[h2L,hu];ring
 have hr1_0:(G.map ι).eval r1=0:=by rw[hGfac];simp
 have hr2_0:(G.map ι).eval r2=0:=by rw[hGfac];simp
 have h1:=heval_pt α r1 hα2 hr1_0
 have h2:=heval_pt β r2 hβ2 hr2_0
 calc
  ι s^4*(ι g2^5*(f0L.eval α^2*f0L.eval β^2))
   = ι g2^5*((ι s^2*f0L.eval α^2)*(ι s^2*f0L.eval β^2)):=by ring
  _=ι g2^5*(ΨL.eval r1*ΨL.eval r2):=by rw[h1,h2]
theorem uBb3
  (P0 P1 P2 C0 C1 C2 B0 B1 B2 p c b xVar M21 M20 M10:K)
  (hp:p≠0) (hg2:C2+xVar*B2≠0)
  (hsyz0:p*P0+c*C0+b*B0=0)
  (hsyz1:p*P1+c*C1+b*B1=0)
  (hsyz2:p*P2+c*C2+b*B2=0)
  (hM21:p*M21=C2*B1+C1*B2)
  (hM20:p*M20=C2*B0+C0*B2)
  (hM10:p*M10=C1*B0+C0*B1):
  let g0:=C0+xVar*B0
  let g1:=C1+xVar*B1
  let g2:=C2+xVar*B2
  let rVal:=b+xVar*c
  let E:K[X]:=C P0+C P1*X+C P2*X^2
  let O:K[X]:=C B0+C B1*X+C B2*X^2
  let G:K[X]:=C g0+C g1*X+C g2*X^2
  Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4 =
   (p^4*g0+p^2*rVal^2*g1+rVal^4*g2)*(M20^2+M21*M10)^2:=by
 intro g0 g1 g2 rVal E O G
 let L:=AlgebraicClosure K
 let ι:K →+* L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have h2L:(2:L)=0:=CharTwo.two_eq_zero
 have hneg1:(-1:L)=1:=by rw[CharTwo.neg_eq]
 have hpL:ι p≠0:=by simp[hp]
 have hg2L:ι g2≠0:=(map_ne_zero ι).mpr hg2
 obtain ⟨r1,r2,α,β,hα2,hβ2,hr_sum,hr_prod,hGfac,hG2fac⟩:=uBCW g0 g1 g2 hg2
 apply ι.injective
 rw[<- Polynomial.resultant_map_map]
 set f0L:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 have hf0deg:f0L.natDegree<=5:=by
  have hE:E.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  have hO:O.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·rw[ujX];omega
  ·refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 rw[show (G.comp (X^2)).map ι=C (ι g2)*((X-C α)^2*(X-C β)^2) from hG2fac]
 have hdegα:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have hdegβ:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 rw[Polynomial.resultant_C_mul_right,
  show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
  Polynomial.resultant_mul_right _ _ _ 5 hf0deg,hdegα,hdegβ,
  Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 hf0deg,
  Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 hf0deg,hneg1]
 simp only[one_pow,one_mul]
 have hroot_sq: ∀ (u r:L),u^2=r->(G.map ι).eval r=0 ->
   (ι p)^2*(f0L.eval u)^2=((ι p)^2*r+(ι rVal)^2)*((O.map ι).eval r)^2:=by
  intro u r hu hr
  have hGr:ι g0+ι g1*r+ι g2*r^2=0:=by
   simpa [G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using hr
  have hE_eq:ι p*(E.map ι).eval r=ι c*(ι g0+ι g1*r+ι g2*r^2)+ι rVal*(O.map ι).eval r:=by
   have hs0:ι p*ι P0=ι c*ι C0+ι b*ι B0:=by
    have:=congrArg ι hsyz0;simp only[map_add,map_mul,map_zero] at this
    have hadd:=congrArg (·+(ι c*ι C0+ι b*ι B0)) this
    have hca:(ι c*ι C0+ι b*ι B0)+(ι c*ι C0+ι b*ι B0)=0:=CharTwo.add_self_eq_zero _
    linear_combination hadd-hca
   have hs1:ι p*ι P1=ι c*ι C1+ι b*ι B1:=by
    have:=congrArg ι hsyz1;simp only[map_add,map_mul,map_zero] at this
    have hadd:=congrArg (·+(ι c*ι C1+ι b*ι B1)) this
    have hca:(ι c*ι C1+ι b*ι B1)+(ι c*ι C1+ι b*ι B1)=0:=CharTwo.add_self_eq_zero _
    linear_combination hadd-hca
   have hs2:ι p*ι P2=ι c*ι C2+ι b*ι B2:=by
    have:=congrArg ι hsyz2;simp only[map_add,map_mul,map_zero] at this
    have hadd:=congrArg (·+(ι c*ι C2+ι b*ι B2)) this
    have hca:(ι c*ι C2+ι b*ι B2)+(ι c*ι C2+ι b*ι B2)=0:=CharTwo.add_self_eq_zero _
    linear_combination hadd-hca
   simp only[E,O,g0,g1,g2,rVal,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_add,map_mul]
   have h2x: ∀ t:L,t+t=0:=CharTwo.add_self_eq_zero
   have hz0:ι c*ι xVar*ι B0+ι c*ι xVar*ι B0=0:=h2x _
   have hz1:ι c*ι xVar*ι B1*r+ι c*ι xVar*ι B1*r=0:=h2x _
   have hz2:ι c*ι xVar*ι B2*r^2+ι c*ι xVar*ι B2*r^2=0:=h2x _
   linear_combination hs0+r*hs1+r^2*hs2-hz0-hz1-hz2
  have hpf0:ι p*f0L.eval u=(ι p*u+ι rVal)*(O.map ι).eval r:=by
   have hf0u:f0L.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
    simp only[f0L,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
     Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,hu]
   rw[hf0u,mul_add,hE_eq,hGr,mul_zero,zero_add];ring
  have hsq:(ι p*u+ι rVal)^2=(ι p)^2*r+(ι rVal)^2:=by
   calc
    (ι p*u+ι rVal)^2=(ι p)^2*u^2+2*(ι p*u)*ι rVal+(ι rVal)^2:=by ring
    _=(ι p)^2*r+(ι rVal)^2:=by rw[h2L,hu];ring
  calc
   (ι p)^2*(f0L.eval u)^2=(ι p*f0L.eval u)^2:=by ring
   _=((ι p*u+ι rVal)*(O.map ι).eval r)^2:=by rw[hpf0]
   _=((ι p)^2*r+(ι rVal)^2)*((O.map ι).eval r)^2:=by rw[mul_pow,hsq]
 have hr1_0:(G.map ι).eval r1=0:=by rw[hGfac];simp
 have hr2_0:(G.map ι).eval r2=0:=by rw[hGfac];simp
 have hsq1:=hroot_sq α r1 hα2 hr1_0
 have hsq2:=hroot_sq β r2 hβ2 hr2_0
 have hV1:ι g2*((ι p)^2*r1+(ι rVal)^2)*((ι p)^2*r2+(ι rVal)^2) =
   (ι p)^4*ι g0+(ι p)^2*(ι rVal)^2*ι g1+(ι rVal)^4*ι g2:=by
  have h1:ι g2*(r1+r2)=ι g1:=by rw[hr_sum,mul_div_cancel₀ _ hg2L]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[hr_prod,mul_div_cancel₀ _ hg2L]
  linear_combination (ι p)^4*h2+(ι p)^2*(ι rVal)^2*h1
 have hV2:(ι g2)^2*(O.map ι).eval r1*(O.map ι).eval r2 =
   (ι p)^2*((ι M20)^2+ι M21*ι M10):=by
  have h1:ι g2*(r1+r2)=ι g1:=by rw[hr_sum,mul_div_cancel₀ _ hg2L]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[hr_prod,mul_div_cancel₀ _ hg2L]
  have hsq_sum:(ι g2)^2*(r1^2+r2^2)=(ι g1)^2:=by
   have:(r1+r2)^2=r1^2+r2^2:=by
    calc
     (r1+r2)^2=r1^2+2*r1*r2+r2^2:=by ring
     _=r1^2+r2^2:=by rw[h2L];ring
   calc
    (ι g2)^2*(r1^2+r2^2)=(ι g2*(r1+r2))^2:=by rw[mul_pow,this]
    _=(ι g1)^2:=by rw[h1]
  have hO1:(O.map ι).eval r1=ι B0+ι B1*r1+ι B2*r1^2:=by
   simp[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have hO2:(O.map ι).eval r2=ι B0+ι B1*r2+ι B2*r2^2:=by
   simp[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have hM21L:ι g2*ι B1+ι g1*ι B2=ι p*ι M21:=by
   have:=congrArg ι hM21;simp only[map_add,map_mul] at this
   simp only[g1,g2,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B2*ι B1)
   linear_combination -this+hz
  have hM20L:ι g2*ι B0+ι g0*ι B2=ι p*ι M20:=by
   have:=congrArg ι hM20;simp only[map_add,map_mul] at this
   simp only[g0,g2,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B2*ι B0)
   linear_combination -this+hz
  have hM10L:ι g1*ι B0+ι g0*ι B1=ι p*ι M10:=by
   have:=congrArg ι hM10;simp only[map_add,map_mul] at this
   simp only[g0,g1,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B1*ι B0)
   linear_combination -this+hz
  rw[hO1,hO2]
  have hexp:(ι g2)^2*(ι B0+ι B1*r1+ι B2*r1^2)*(ι B0+ι B1*r2+ι B2*r2^2) =
    (ι g2*ι B0+ι g0*ι B2)^2+(ι g2*ι B1+ι g1*ι B2)*(ι g1*ι B0+ι g0*ι B1):=by
   have h2m: ∀ t:L,2*t=0:=fun t=> by rw[h2L,zero_mul]
   have hz1:=h2m (ι g2*ι g0*ι B0*ι B2)
   have hz2:=h2m (ι g2*ι g1*ι g0*ι B1*ι B2)
   have hr12_cube:(ι g2)^2*(r1*r2*(r1+r2))=ι g0*ι g1:=by
    calc
     (ι g2)^2*(r1*r2*(r1+r2))=(ι g2*(r1*r2))*(ι g2*(r1+r2)):=by ring
     _=ι g0*ι g1:=by rw[h2,h1]
   have hr12_sq:(ι g2)^2*(r1*r2)^2=(ι g0)^2:=by
    calc
     (ι g2)^2*(r1*r2)^2=(ι g2*(r1*r2))^2:=by ring
     _=(ι g0)^2:=by rw[h2]
   have hmid:(ι g2)^2*(ι B0+ι B1*r1+ι B2*r1^2)*(ι B0+ι B1*r2+ι B2*r2^2) =
     (ι g2)^2*(ι B0)^2+ι g2*ι B0*ι B1*(ι g2*(r1+r2)) +
     ι B0*ι B2*((ι g2)^2*(r1^2+r2^2))+ι g2*(ι B1)^2*(ι g2*(r1*r2)) +
     ι B1*ι B2*((ι g2)^2*(r1*r2*(r1+r2)))+(ι B2)^2*((ι g2)^2*(r1*r2)^2):=by ring
   rw[hmid,h1,h2,hsq_sum,hr12_cube,hr12_sq]
   linear_combination -hz1
  rw[hexp,hM20L,hM21L,hM10L];ring
 apply mul_left_cancel₀ (pow_ne_zero 4 hpL)
 simp only[map_mul,map_add,map_pow]
 calc
  ι p^4*(ι g2^5*(f0L.eval α^2*f0L.eval β^2))
   = ι g2^5*((ι p^2*f0L.eval α^2)*(ι p^2*f0L.eval β^2)):=by ring
  _=ι g2^5*((((ι p)^2*r1+(ι rVal)^2)*((O.map ι).eval r1)^2) *
     (((ι p)^2*r2+(ι rVal)^2)*((O.map ι).eval r2)^2)):=by rw[hsq1,hsq2]
  _=(ι g2*((ι p)^2*r1+(ι rVal)^2)*((ι p)^2*r2+(ι rVal)^2)) *
     ((ι g2)^2*(O.map ι).eval r1*(O.map ι).eval r2)^2:=by ring
  _=((ι p)^4*ι g0+(ι p)^2*(ι rVal)^2*ι g1+(ι rVal)^4*ι g2) *
     ((ι p)^2*((ι M20)^2+ι M21*ι M10))^2:=by rw[hV1,hV2]
  _=ι p^4*(((ι p)^4*ι g0+(ι p)^2*(ι rVal)^2*ι g1+(ι rVal)^4*ι g2) *
     ((ι M20)^2+ι M21*ι M10)^2):=by ring
end QuadResultant
lemma uDHX {K:Type*} [Field K] [CharP K 2]
  (ι:Fld[X] →+* K) (hι:Function.Injective ι)
  (Esh Osh A1s Gsh Ψ:BiPoly Fld)
  (hEdeg:Esh.natDegree<=2) (hOdeg:Osh.natDegree<=2) (hGdeg:Gsh.natDegree<=2)
  (hg2_sh_ne:Gsh.coeff 2≠0)
  (hG_add:Gsh+C X*Osh=A1s)
  (hΨ_eq:Ψ=C (X^2)*Esh^2+X*A1s^2):
  X^4*Polynomial.resultant (Esh.comp (X^2)+X*Osh.comp (X^2)) (Gsh.comp (X^2)) 5 4 =
   Polynomial.resultant Ψ Gsh 5 2:=by
 apply hι
 rw[map_mul,map_pow,<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 have hG_exp:Gsh=C (Gsh.coeff 0)+C (Gsh.coeff 1)*X+C (Gsh.coeff 2)*X^2:=by
  ext m;cases m with
  | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
  | succ m'=> cases m' with
   | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
   | succ m''=> cases m'' with
    | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
    | succ m'''=>
      rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hGdeg (by omega))]
      simp[coeff_C,coeff_X,coeff_X_pow]
 have hid:=uBb2 (Esh.map ι) (Osh.map ι)
  (ι (Gsh.coeff 0)) (ι (Gsh.coeff 1)) (ι (Gsh.coeff 2)) (ι X)
  (by intro h0;exact hg2_sh_ne (hι (by rw[map_zero];exact h0)))
  (natDegree_map_le.trans hEdeg) (natDegree_map_le.trans hOdeg)
 have hGmap:Gsh.map ι=C (ι (Gsh.coeff 0))+C (ι (Gsh.coeff 1))*X+C (ι (Gsh.coeff 2))*X^2:=by
  conv_lhs=> rw[hG_exp]
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have hf0map:(Esh.comp (X^2)+X*Osh.comp (X^2)).map ι =
   (Esh.map ι).comp (X^2)+X*(Osh.map ι).comp (X^2):=by
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow]
 have hf1map:(Gsh.comp (X^2)).map ι=(Gsh.map ι).comp (X^2):=by
  simp[Polynomial.map_comp,Polynomial.map_pow]
 have hΨmap:Ψ.map ι=C ((ι X)^2)*(Esh.map ι)^2+X*(Gsh.map ι+C (ι X)*Osh.map ι)^2:=by
  have hA1map:A1s.map ι=Gsh.map ι+C (ι X)*Osh.map ι:=by
   rw[<- hG_add];simp[Polynomial.map_add,Polynomial.map_mul]
  rw[hΨ_eq,<- hA1map];simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 rw[hf0map,hf1map,hΨmap,hGmap]
 exact hid
lemma uCBm {K:Type*} [Field K]
  (ι:Fld[X] →+* K) (hι:Function.Injective ι)
  (hsurj: ∀ x:K,∃ n d:Fld[X],d≠0/\x*ι d=ι n)
  (M:Matrix (Fin 3) (Fin 3) Fld[X]) (hdet0:M.det=0):
  ∃ p0 c0 b0:Fld[X],
   (p0≠0\/c0≠0\/b0≠0) /\
   ∀ j:Fin 3,p0*M j 0+c0*M j 1+b0*M j 2=0:=by
 let MK:Matrix (Fin 3) (Fin 3) K:=M.map ι
 have hdetK:MK.det=0:=by
  change (ι.mapMatrix M).det=0
  rw[<- RingHom.map_det,hdet0,map_zero]
 obtain ⟨v,hv_ne,hv_mul⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
 obtain ⟨n0,d0,hd0_ne,hd0⟩:=hsurj (v 0)
 obtain ⟨n1,d1,hd1_ne,hd1⟩:=hsurj (v 1)
 obtain ⟨n2,d2,hd2_ne,hd2⟩:=hsurj (v 2)
 set p0:Fld[X]:=n0*d1*d2
 set c0:Fld[X]:=d0*n1*d2
 set b0:Fld[X]:=d0*d1*n2
 refine ⟨p0,c0,b0, ?_, ?_⟩
 ·by_contra hall;push Not at hall
  rcases hall with ⟨hp0,hc0,hb0⟩
  apply hv_ne;ext r;fin_cases r
  ·have hn0:n0=0:=by
    rcases mul_eq_zero.mp hp0 with h | h
    ·exact (mul_eq_zero.mp h).resolve_right hd1_ne
    ·exact absurd h hd2_ne
   rw[hn0,map_zero] at hd0
   exact (mul_eq_zero.mp hd0).resolve_right (fun h=> hd0_ne (hι (by rw[map_zero];exact h)))
  ·have hn1:n1=0:=by
    rcases mul_eq_zero.mp hc0 with h | h
    ·exact (mul_eq_zero.mp h).resolve_left hd0_ne
    ·exact absurd h hd2_ne
   rw[hn1,map_zero] at hd1
   exact (mul_eq_zero.mp hd1).resolve_right (fun h=> hd1_ne (hι (by rw[map_zero];exact h)))
  ·have hn2:n2=0:=by
    rcases mul_eq_zero.mp hb0 with h | h
    ·exact absurd h (mul_ne_zero hd0_ne hd1_ne)
    ·exact h
   rw[hn2,map_zero] at hd2
   exact (mul_eq_zero.mp hd2).resolve_right (fun h=> hd2_ne (hι (by rw[map_zero];exact h)))
 ·intro j
  apply hι;rw[map_zero,map_add,map_add,map_mul ι p0,map_mul ι c0,map_mul ι b0]
  have hrow:=congrFun hv_mul j
  simp only[Matrix.mulVec,dotProduct,Fin.sum_univ_three,MK,Matrix.map_apply,Pi.zero_apply] at hrow
  have hm:=congrArg (· * (ι d0*ι d1*ι d2)) hrow
  rw[zero_mul] at hm
  have h0':ι p0=v 0*(ι d0*ι d1*ι d2):=by dsimp[p0];simp only[map_mul];rw[<- hd0];ring
  have h1':ι c0=v 1*(ι d0*ι d1*ι d2):=by dsimp[c0];simp only[map_mul];rw[<- hd1];ring
  have h2':ι b0=v 2*(ι d0*ι d1*ι d2):=by dsimp[b0];simp only[map_mul];rw[<- hd2];ring
  rw[h0',h1',h2']
  linear_combination hm
lemma uAUT {K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]} (h: ∀ d:K[X],d∣a->d∣b->IsUnit d):IsCoprime a b:=by
 have hu:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain ⟨u,hu'⟩:=hu
 have hbez:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw[<- hu'] at hbez
 refine ⟨EuclideanDomain.gcdA a b*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:K[X]ˣ), ?_⟩
 calc
  EuclideanDomain.gcdA a b * ↑u⁻¹*a+EuclideanDomain.gcdB a b * ↑u⁻¹*b
   = (a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b) * ↑u⁻¹:=by ring
  _=↑u * ↑u⁻¹:=by rw[<- hbez]
  _=1:=Units.mul_inv u
end
section
lemma uBht {K:Type*} [Field K] [DecidableEq K]
  {p0 c0 b0:K[X]} (hne0:p0≠0\/c0≠0\/b0≠0):
  ∃ g p c b:K[X],
   g≠0/\p0=g*p/\c0=g*c/\b0=g*b /\
   (p≠0\/c≠0\/b≠0)/\(∀ d:K[X],d∣p->d∣c->d∣b->IsUnit d):=by
 obtain ⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd p0 (EuclideanDomain.gcd c0 b0):=⟨_,rfl⟩
 have hg_ne:g≠0:=by
  intro hg0
  rw[hg_eq] at hg0
  have h1:=EuclideanDomain.gcd_eq_zero_iff.mp hg0
  have h2:=EuclideanDomain.gcd_eq_zero_iff.mp h1.2
  rcases hne0 with h | h | h
  ·exact h h1.1
  ·exact h h2.1
  ·exact h h2.2
 have hg_p:g∣p0:=by rw[hg_eq];exact EuclideanDomain.gcd_dvd_left p0 (EuclideanDomain.gcd c0 b0)
 have hg_c:g∣c0:=by rw[hg_eq];exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd c0 b0)).trans (EuclideanDomain.gcd_dvd_left c0 b0)
 have hg_b:g∣b0:=by rw[hg_eq];exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd c0 b0)).trans (EuclideanDomain.gcd_dvd_right c0 b0)
 rcases hg_p with ⟨p,hp⟩
 rcases hg_c with ⟨c,hc⟩
 rcases hg_b with ⟨b,hb⟩
 refine ⟨g,p,c,b,hg_ne,hp,hc,hb, ?_, ?_⟩
 ·rcases hne0 with h | h | h
  ·left;intro hp0;rw[hp0,mul_zero] at hp;exact h hp
  ·right;left;intro hc0;rw[hc0,mul_zero] at hc;exact h hc
  ·right;right;intro hb0;rw[hb0,mul_zero] at hb;exact h hb
 ·intro d hdp hdc hdb
  have hd_all:g*d∣g:=by
   conv_rhs=> rw[hg_eq]
   apply EuclideanDomain.dvd_gcd
   ·rw[hp];exact mul_dvd_mul_left g hdp
   ·apply EuclideanDomain.dvd_gcd
    ·rw[hc];exact mul_dvd_mul_left g hdc
    ·rw[hb];exact mul_dvd_mul_left g hdb
  rcases hd_all with ⟨u,hu⟩
  have hdu:d*u=1:=mul_left_cancel₀ hg_ne (by
   calc
    g*(d*u)=g*d*u:=by ring
    _=g:=hu.symm
    _=g*1:=(mul_one g).symm)
  exact isUnit_iff_exists_inv.mpr ⟨u,hdu⟩
lemma uB7p {K:Type*} [Field K] [DecidableEq K]
  {p c b N X1 X2:K[X]} (hp:p≠0)
  (hcop: ∀ d:K[X],d∣p->d∣c->d∣b->IsUnit d)
  (hpc:p*X1=c*N) (hpb:p*X2=b*N):p∣N:=by
 obtain ⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd p N:=⟨_,rfl⟩
 have hg_ne:g≠0:=fun h0=> hp (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
 rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left p N) with ⟨p',hp'⟩
 rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right p N) with ⟨N',hN'⟩
 have hp'_cop:IsCoprime p' N':=by
  have hbez:g=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=
   hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab p N)
  refine ⟨EuclideanDomain.gcdA p N,EuclideanDomain.gcdB p N, ?_⟩
  apply mul_left_cancel₀ hg_ne
  calc
   g*(EuclideanDomain.gcdA p N*p'+EuclideanDomain.gcdB p N*N')
    = (g*p')*EuclideanDomain.gcdA p N+(g*N')*EuclideanDomain.gcdB p N:=by ring
   _=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=by rw[<- hp',<- hN']
   _=g:=hbez.symm
   _=g*1:=(mul_one g).symm
 have hp'_c:p'∣c:=by
  have hd:p'∣c*N':=by
   refine ⟨X1, ?_⟩
   apply mul_left_cancel₀ hg_ne
   calc
    g*(c*N')=c*(g*N'):=by ring
    _=c*N:=by rw[<- hN']
    _=p*X1:=hpc.symm
    _=g*(p'*X1):=by rw[hp'];ring
  exact hp'_cop.dvd_of_dvd_mul_right hd
 have hp'_b:p'∣b:=by
  have hd:p'∣b*N':=by
   refine ⟨X2, ?_⟩
   apply mul_left_cancel₀ hg_ne
   calc
    g*(b*N')=b*(g*N'):=by ring
    _=b*N:=by rw[<- hN']
    _=p*X2:=hpb.symm
    _=g*(p'*X2):=by rw[hp'];ring
  exact hp'_cop.dvd_of_dvd_mul_right hd
 have hp'_u:IsUnit p':=hcop p' ⟨g,by rw[hp',mul_comm]⟩ hp'_c hp'_b
 obtain ⟨u,hu⟩:=hp'_u
 refine ⟨(u⁻¹:K[X]ˣ)*N', ?_⟩
 calc
  N=g*N':=hN'
  _=g*(↑u * ↑u⁻¹)*N':=by rw[Units.mul_inv,mul_one]
  _=(g * ↑u)*(↑u⁻¹*N'):=by ring
  _=p*(↑u⁻¹*N'):=by rw[hu,<- hp']
lemma uB7o {K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]} (h:a^2∣b^2):a∣b:=by
 by_cases ha:a=0
 ·subst ha;simp at h;rw[h]
 ·obtain ⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd a b:=⟨_,rfl⟩
  have hg_ne:g≠0:=fun h0=> ha (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left a b) with ⟨a',ha'⟩
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right a b) with ⟨b',hb'⟩
  have hcop:IsCoprime a' b':=by
   have hbez:g=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=
    hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab a b)
   refine ⟨EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b, ?_⟩
   apply mul_left_cancel₀ hg_ne
   calc
    g*(EuclideanDomain.gcdA a b*a'+EuclideanDomain.gcdB a b*b')
     = (g*a')*EuclideanDomain.gcdA a b+(g*b')*EuclideanDomain.gcdB a b:=by ring
    _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by rw[<- ha',<- hb']
    _=g:=hbez.symm
    _=g*1:=(mul_one g).symm
  have hd2:a'^2∣b'^2:=by
   rcases h with ⟨w,hw⟩
   refine ⟨w,mul_left_cancel₀ (pow_ne_zero 2 hg_ne) ?_⟩
   calc
    g^2*b'^2=(g*b')^2:=by ring
    _=b^2:=by rw[<- hb']
    _=a^2*w:=hw
    _=(g*a')^2*w:=by rw[ha']
    _=g^2*(a'^2*w):=by ring
  have hu:IsUnit a':=hcop.pow_right.isUnit_of_dvd' dvd_rfl ((dvd_pow_self a' (by norm_num)).trans hd2)
  obtain ⟨u,hu'⟩:=hu
  refine ⟨(u⁻¹:K[X]ˣ)*b', ?_⟩
  calc
   b=g*b':=hb'
   _=g*(↑u * ↑u⁻¹)*b':=by rw[Units.mul_inv,mul_one]
   _=(g * ↑u)*(↑u⁻¹*b'):=by ring
   _=a*(↑u⁻¹*b'):=by rw[hu',<- ha']
lemma uDhU {K:Type*} [Field K] [CharP K 2]
  (ι:Fld[X] →+* K) (hι:Function.Injective ι)
  (P0 P1 P2 C0 C1 C2 B0 B1 B2 p c b M21 M20 M10:Fld[X])
  (hp:p≠0) (hg2:C2.comp (X^2)+X*B2.comp (X^2)≠0)
  (hsyz0:p*P0+c*C0+b*B0=0)
  (hsyz1:p*P1+c*C1+b*B1=0)
  (hsyz2:p*P2+c*C2+b*B2=0)
  (hM21:p*M21=C2*B1+C1*B2)
  (hM20:p*M20=C2*B0+C0*B2)
  (hM10:p*M10=C1*B0+C0*B1):
  let g0:=C0.comp (X^2)+X*B0.comp (X^2)
  let g1:=C1.comp (X^2)+X*B1.comp (X^2)
  let g2:=C2.comp (X^2)+X*B2.comp (X^2)
  let R:=b.comp (X^2)+X*c.comp (X^2)
  let f0:BiPoly Fld:=
   (C (P0.comp (X^2))+C (P1.comp (X^2))*X+C (P2.comp (X^2))*X^2).comp (X^2) +
   X*(C (B0.comp (X^2))+C (B1.comp (X^2))*X+C (B2.comp (X^2))*X^2).comp (X^2)
  let f1:BiPoly Fld:=(C g0+C g1*X+C g2*X^2).comp (X^2)
  Polynomial.resultant f0 f1 5 4 =
   (p.comp (X^2)^4*g0+p.comp (X^2)^2*R^2*g1+R^4*g2) *
   ((M20^2+M21*M10).comp (X^2))^2:=by
 intro g0 g1 g2 R f0 f1
 apply hι
 rw[<- Polynomial.resultant_map_map]
 have hp_ne:ι (p.comp (X^2))≠0:=fun h0=>
  hp ((uhb p).mp (hι (by rw[map_zero];exact h0)))
 have hg2_ne:ι (C2.comp (X^2))+ι X*ι (B2.comp (X^2))≠0:=by
  intro h0;apply hg2;apply hι
  rw[map_add,map_mul,map_zero];exact h0
 have hsyz_lift: ∀ Pj Cj Bj:Fld[X],p*Pj+c*Cj+b*Bj=0 ->
   ι (p.comp (X^2))*ι (Pj.comp (X^2))+ι (c.comp (X^2))*ι (Cj.comp (X^2)) +
   ι (b.comp (X^2))*ι (Bj.comp (X^2))=0:=fun Pj Cj Bj h=> by
  rw[<- map_mul,<- map_mul,<- map_mul,<- map_add,<- map_add,<- mul_comp,<- mul_comp,<- mul_comp,
   <- add_comp,<- add_comp,h,zero_comp,map_zero]
 have hM_lift: ∀ Ca Ba Cb Bb M:Fld[X],p*M=Ca*Bb+Cb*Ba ->
   ι (p.comp (X^2))*ι (M.comp (X^2)) =
   ι (Ca.comp (X^2))*ι (Bb.comp (X^2))+ι (Cb.comp (X^2))*ι (Ba.comp (X^2)):=fun Ca Ba Cb Bb M hM=> by
  rw[<- map_mul,<- map_mul,<- map_mul,<- map_add,<- mul_comp,<- mul_comp,<- mul_comp,<- add_comp,hM]
 have hid:=uBb3
  (ι (P0.comp (X^2))) (ι (P1.comp (X^2))) (ι (P2.comp (X^2)))
  (ι (C0.comp (X^2))) (ι (C1.comp (X^2))) (ι (C2.comp (X^2)))
  (ι (B0.comp (X^2))) (ι (B1.comp (X^2))) (ι (B2.comp (X^2)))
  (ι (p.comp (X^2))) (ι (c.comp (X^2))) (ι (b.comp (X^2))) (ι X)
  (ι (M21.comp (X^2))) (ι (M20.comp (X^2))) (ι (M10.comp (X^2)))
  hp_ne hg2_ne
  (hsyz_lift P0 C0 B0 hsyz0) (hsyz_lift P1 C1 B1 hsyz1) (hsyz_lift P2 C2 B2 hsyz2)
  (hM_lift C2 B2 C1 B1 M21 hM21) (hM_lift C2 B2 C0 B0 M20 hM20) (hM_lift C1 B1 C0 B0 M10 hM10)
 have hf0m:f0.map ι =
   (C (ι (P0.comp (X^2)))+C (ι (P1.comp (X^2)))*X+C (ι (P2.comp (X^2)))*X^2).comp (X^2) +
   X*(C (ι (B0.comp (X^2)))+C (ι (B1.comp (X^2)))*X+C (ι (B2.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[f0]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
 have hf1m:f1.map ι =
   (C (ι (C0.comp (X^2))+ι X*ι (B0.comp (X^2))) +
    C (ι (C1.comp (X^2))+ι X*ι (B1.comp (X^2)))*X +
    C (ι (C2.comp (X^2))+ι X*ι (B2.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[f1,g0,g1,g2]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X,map_add,map_mul]
 rw[hf0m,hf1m,hid]
 simp only[g0,g1,g2,R,add_comp,mul_comp,pow_comp,map_add,map_mul,map_pow]
lemma uDLm {R:Type*} [CommRing R] [CharP R 2]
  (p c b x y y2 y4 P0 P1 P2 C0 C1 C2 B0 B1 B2 M21 M20 M10:R)
  (hp21:p*M21=C2*B1+C1*B2) (hc21:c*M21=P2*B1+P1*B2) (hb21:b*M21=P2*C1+P1*C2)
  (hp20:p*M20=C2*B0+C0*B2) (hc20:c*M20=P2*B0+P0*B2) (hb20:b*M20=P2*C0+P0*C2)
  (hp10:p*M10=C1*B0+C0*B1) (hc10:c*M10=P1*B0+P0*B1) (hb10:b*M10=P1*C0+P0*C1):
  let Bsh0:=B0+y2*B1+y4*B2
  let A0sh0:=P0+y2*P1+y4*P2+y*Bsh0
  let A0sh1:=P1+y*B1
  let A0sh2:=P2+y*B2
  let A1sh0:=C0+y2*C1+y4*C2+x*Bsh0
  let A1sh1:=C1+x*B1
  let A1sh2:=C2+x*B2
  let Ush:=b+x*c+y*p
  let M20sh:=M20+y2*M21
  let M10sh:=M10+y4*M21
  (p*M21=A1sh2*B1+A1sh1*B2 /\
   c*M21=A0sh2*B1+A0sh1*B2 /\
   Ush*M21=A0sh2*A1sh1+A0sh1*A1sh2) /\
  (p*M20sh=A1sh2*Bsh0+A1sh0*B2 /\
   c*M20sh=A0sh2*Bsh0+A0sh0*B2 /\
   Ush*M20sh=A0sh2*A1sh0+A0sh0*A1sh2) /\
  (p*M10sh=A1sh1*Bsh0+A1sh0*B1 /\
   c*M10sh=A0sh1*Bsh0+A0sh0*B1 /\
   Ush*M10sh=A0sh1*A1sh0+A0sh0*A1sh1):=by
 intro Bsh0 A0sh0 A0sh1 A0sh2 A1sh0 A1sh1 A1sh2 Ush M20sh M10sh
 have h2z: ∀ f:R,f+f=0:=CharTwo.add_self_eq_zero
 dsimp only[Bsh0,A0sh0,A0sh1,A0sh2,A1sh0,A1sh1,A1sh2,Ush,M20sh,M10sh]
 refine ⟨⟨?_, ?_, ?_⟩,⟨?_, ?_, ?_⟩,⟨?_, ?_, ?_⟩⟩
 ·linear_combination hp21-h2z (x*B2*B1)
 ·linear_combination hc21-h2z (y*B2*B1)
 ·linear_combination hb21+x*hc21+y*hp21-h2z (x*y*B2*B1)
 ·linear_combination hp20+y2*hp21-h2z (y4*C2*B2)-h2z (x*B2*(B0+y2*B1+y4*B2))
 ·linear_combination hc20+y2*hc21-h2z (y4*P2*B2)-h2z (y*B2*(B0+y2*B1+y4*B2))
 ·linear_combination hb20+x*hc20+y*hp20+y2*(hb21+x*hc21+y*hp21) -
   h2z (y4*P2*C2)-h2z (x*y4*P2*B2)-h2z (y*y4*C2*B2) -
   h2z (x*y*B2*(B0+y2*B1+y4*B2))
 ·have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination hp10+y4*hp21 -
   (y2*C1*B1+x*B1*(B0+y2*B1+y4*B2))*h2
 ·have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination hc10+y4*hc21 -
   (y2*P1*B1+y*B1*(B0+y2*B1+y4*B2))*h2
 ·have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination hb10+x*hc10+y*hp10 +
   y4*(hb21+x*hc21+y*hp21) -
   (y2*P1*C1+x*y2*P1*B1+y*y2*C1*B1 +
    x*y*B1*(B0+y2*B1+y4*B2))*h2
structure ubN where
 W_F:ℕ
 hWF_lo:5*wY<=W_F+1
 hWF_hi:W_F+1<6*wY
 f_coord:KerDIdx wY W_F 1->Fld
 y:Idx->Fld
 k:Idx->ℕ
 hvan: ∀ i:Idx,
  twOrdGE (∑ e:KerDIdx wY W_F 1,locC (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i)
 P:Fld[X]
 hPdeg:P.natDegree<=wY
 Az:Finset Idx
 hAz_card:A<=Az.card
 hagree: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i
 hFvan:evalContact (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1) P=0
 hf1_deg:((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree=4
 hRes_ne:Polynomial.resultant
   ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0)
   ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1) 5 4≠0
namespace ubN
variable (D:ubN)
noncomputable def F:ContactPoly Fld:=
 ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1
noncomputable def f0:BiPoly Fld:=D.F.coeff 0
noncomputable def f1:BiPoly Fld:=D.F.coeff 1
noncomputable def ResY:Fld[X]:=Polynomial.resultant D.f0 D.f1 5 4
lemma hwY_pos (_:ubN):0<wY:=by norm_num[wY]
noncomputable def Pj (j:Fin 3):Fld[X]:=
 ∑ e:KerDIdx wY D.W_F 1,
  if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def Cj (j:Fin 3):Fld[X]:=
 ∑ e:KerDIdx wY D.W_F 1,
  if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def Bj (j:Fin 3):Fld[X]:=
 ∑ e:KerDIdx wY D.W_F 1,
  if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def gj (j:Fin 3):Fld[X]:=
 (D.Cj j).comp (X^2)+X*(D.Bj j).comp (X^2)
lemma uATB (e:KerDIdx wY D.W_F 1):e.1.2.2.1<3:=by
 have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 have hhi:=D.hWF_hi
 have hw:1<=wY:=by norm_num[wY]
 have h2e:2*e.1.2.2.1*wY<=D.W_F:=by omega
 nlinarith only[h2e,hhi,hw]
lemma coeff_Pj (j:Fin 3) (a:ℕ):
  (D.Pj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Pj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
lemma coeff_Cj (j:Fin 3) (a:ℕ):
  (D.Cj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Cj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
lemma coeff_Bj (j:Fin 3) (a:ℕ):
  (D.Bj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Bj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
attribute [irreducible] Pj Cj Bj
lemma ulA (j:Fin 3):2*(D.Pj j).natDegree<=D.W_F-2*j.val*wY:=by
 by_cases h0:D.Pj j=0
 ·simp[h0]
 ·have hnz:(D.Pj j).coeff (D.Pj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[coeff_Pj] at hnz
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at he with hc
  ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   simp only[zero_mul,zero_add] at hm
   omega
  ·exact absurd rfl he
lemma uu1 (j:Fin 3):
  2*(D.Cj j).natDegree<=D.W_F+1-(2*j.val+1)*wY:=by
 by_cases h0:D.Cj j=0
 ·simp[h0]
 ·have hnz:(D.Cj j).coeff (D.Cj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[coeff_Cj] at hnz
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at he with hc
  ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   have hw:1<=wY:=by norm_num[wY]
   have h1w:1<=(2*j.val+1)*wY:=by nlinarith only[hw]
   have hcost:1*(wY-1)+0*wY+2*j.val*wY=(2*j.val+1)*wY-1:=by
    zify [hw,h1w];ring
   omega
  ·exact absurd rfl he
lemma utJ (j:Fin 3):
  2*(D.Bj j).natDegree<=D.W_F-(2*j.val+1)*wY:=by
 by_cases h0:D.Bj j=0
 ·simp[h0]
 ·have hnz:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[coeff_Bj] at hnz
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at he with hc
  ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   simp only[zero_mul,zero_add] at hm
   have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
   omega
  ·exact absurd rfl he
lemma uATV (hB2:D.Bj 2≠0):5*wY<=D.W_F:=by
 have hnz:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr hB2
 rw[coeff_Bj] at hnz
 obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
 split_ifs at he with hc
 ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases hc with ⟨h1,h2,h3,h4⟩
  rw[h1,h2,h3,h4] at hm
  simp only[Fin.val_two,zero_mul,zero_add] at hm
  omega
 ·exact absurd rfl he
lemma uh3 (j:Fin 3):
  (D.gj j).natDegree<=D.W_F+1-(2*j.val+1)*wY:=by
 have h1:=D.uu1 j
 have h2:=D.utJ j
 have h3:=uAVZ (D.Cj j) (D.Bj j)
 change (D.gj j).natDegree<=_ at h3
 have hle:(2*j.val+1)*wY<=D.W_F+1:=by
  have hlo:=D.hWF_lo;have hlt:=j.isLt;nlinarith only[hlo,hlt]
 by_cases hB:D.Bj j=0
 ·simp only[hB, ↓reduceIte] at h3;omega
 ·simp only[hB, ↓reduceIte] at h3
  have hleB:(2*j.val+1)*wY<=D.W_F:=by
   have hnz:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr hB
   rw[coeff_Bj] at hnz
   obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   split_ifs at he with hc
   ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1,h2,h3,h4⟩
    rw[h1,h2,h3,h4] at hm
    simp only[zero_mul,zero_add] at hm
    have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
    omega
   ·exact absurd rfl he
  omega
lemma uwq:
  D.f0 = ∑ j:Fin 3,(C ((D.Pj j).comp (X^2))*X^(2*j.val) +
   C ((D.Bj j).comp (X^2))*X^(2*j.val+1)):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have hL:(D.f0.coeff m).coeff i=((D.F.coeff 0).coeff m).coeff i:=rfl
 rw[hL,show D.F = ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1 from rfl,
  uha D.hwY_pos]
 rw[udi,udi]
 simp_rw[coeff_add,coeff_C_mul_X_pow]
 by_cases h00:m % 2=0/\i % 2=0
 ·simp only[h00,and_self, ↓reduceIte]
  have hRHS:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i +
    (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i)) =
    if hm3:m/2<3 then (D.Pj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
   by_cases hm3:m/2<3
   ·rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
    ·have hm2:m=2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
     have hmne:m≠2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
     rw[if_pos hm2,if_neg hmne,coeff_zero,add_zero]
     have hi2:i=2*(i/2):=by omega
     conv_lhs=> rw[hi2]
     rw[utY]
    ·intro j _ hne
     have h1:m≠2*j.val:=by intro h;apply hne;ext;dsimp;have:=h00.1;omega
     have h2:m≠2*j.val+1:=by have:=h00.1;omega
     rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
    ·intro h;exact absurd (Finset.mem_univ _) h
   ·rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
    have h1:m≠2*j.val:=by have:=j.isLt;omega
    have h2:m≠2*j.val+1:=by have:=h00.1;omega
    rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
  rw[hRHS]
  split_ifs with hmem hm3
  ·rw[coeff_Pj,Finset.sum_eq_single ⟨(0,0,m/2,i/2),hmem⟩]
   ·simp
   ·intro e _ hne
    split_ifs with hc
    ·exfalso;apply hne;apply Subtype.ext
     rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
    ·rfl
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·exfalso;exact hm3 (D.uATB ⟨(0,0,m/2,i/2),hmem⟩)
  ·rw[coeff_Pj];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with hc
   ·exfalso;apply hmem
    rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
   ·rfl
  ·rfl
 ·simp only[h00, ↓reduceIte]
  by_cases h10:m % 2=1/\i % 2=0
  ·simp only[h10,and_self, ↓reduceIte]
   have hRHS:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i +
     (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i)) =
     if hm3:m/2<3 then (D.Bj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
    by_cases hm3:m/2<3
    ·rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
     ·have hm2:m=2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
      have hmne:m≠2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
      rw[if_neg hmne,if_pos hm2,coeff_zero,zero_add]
      have hi2:i=2*(i/2):=by omega
      conv_lhs=> rw[hi2]
      rw[utY]
     ·intro j _ hne
      have h1:m≠2*j.val:=by have:=h10.1;omega
      have h2:m≠2*j.val+1:=by intro h;apply hne;ext;dsimp;have:=h10.1;omega
      rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
     ·intro h;exact absurd (Finset.mem_univ _) h
    ·rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
     have h1:m≠2*j.val:=by have:=h10.1;omega
     have h2:m≠2*j.val+1:=by have:=j.isLt;omega
     rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
   rw[hRHS]
   split_ifs with hmem hm3
   ·rw[coeff_Bj,Finset.sum_eq_single ⟨(0,1,m/2,i/2),hmem⟩]
    ·simp
    ·intro e _ hne
     split_ifs with hc
     ·exfalso;apply hne;apply Subtype.ext
      rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
     ·rfl
    ·intro h;exact absurd (Finset.mem_univ _) h
   ·exfalso;exact hm3 (D.uATB ⟨(0,1,m/2,i/2),hmem⟩)
   ·rw[coeff_Bj];symm;apply Finset.sum_eq_zero;intro e _
    split_ifs with hc
    ·exfalso;apply hmem
     rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
    ·rfl
   ·rfl
  ·simp only[h10, ↓reduceIte]
   have hi_odd:i % 2=1:=by omega
   have h0_lt: ¬ (0<(0:ℕ)):=by omega
   simp only[h0_lt,and_false, ↓reduceIte]
   symm;apply Finset.sum_eq_zero;intro j _
   have hA:(if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    ·rw[show i=2*(i/2)+1 by omega,uvd]
    ·simp
   have hB:(if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    ·rw[show i=2*(i/2)+1 by omega,uvd]
    ·simp
   rw[hA,hB,add_zero]
lemma umE:D.f1 = ∑ j:Fin 3,C (D.gj j)*X^(2*j.val):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have hL:(D.f1.coeff m).coeff i=((D.F.coeff 1).coeff m).coeff i:=rfl
 rw[hL,show D.F = ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1 from rfl,
  uha D.hwY_pos]
 rw[udi,udi]
 simp_rw[coeff_C_mul_X_pow]
 have hRHS:(∑ j:Fin 3,(if m=2*j.val then D.gj j else 0).coeff i) =
   if hm:m % 2=0/\m/2<3 then
    (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
   else 0:=by
  by_cases hm:m % 2=0/\m/2<3
  ·rw[dif_pos hm,Finset.sum_eq_single ⟨m/2,hm.2⟩]
   ·have hm2:m=2*(⟨m/2,hm.2⟩:Fin 3).val:=by dsimp;omega
    rw[if_pos hm2]
    exact u6U (D.Cj ⟨m/2,hm.2⟩) (D.Bj ⟨m/2,hm.2⟩) i
   ·intro j _ hne
    have h1:m≠2*j.val:=by intro h;apply hne;ext;dsimp;have:=hm.1;omega
    rw[if_neg h1,coeff_zero]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·rw[dif_neg hm];apply Finset.sum_eq_zero;intro j _
   have h1:m≠2*j.val:=by have:=j.isLt;omega
   rw[if_neg h1,coeff_zero]
 rw[hRHS]
 by_cases h00:m % 2=0/\i % 2=0
 ·simp only[h00,and_self, ↓reduceIte]
  split_ifs with hmem hm
  ·rw[coeff_Cj,Finset.sum_eq_single ⟨(1,0,m/2,i/2),hmem⟩]
   ·simp
   ·intro e _ hne
    split_ifs with hc
    ·exfalso;apply hne;apply Subtype.ext
     rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
    ·rfl
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·exfalso;exact hm ⟨trivial,D.uATB ⟨(1,0,m/2,i/2),hmem⟩⟩
  ·rw[coeff_Cj];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with hc
   ·exfalso;apply hmem
    rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
   ·rfl
  ·rfl
 ·simp only[h00, ↓reduceIte]
  by_cases h10:m % 2=1/\i % 2=0
  ·have hnotm: ¬ (m % 2=0/\m/2<3):=by omega
   rw[dif_neg hnotm]
   simp only[h10,and_self, ↓reduceIte]
   split_ifs with hmem
   ·exfalso
    have hm:=(uew wY D.W_F 1 D.hwY_pos 1 1 (m/2) (i/2)).mp hmem
    omega
   ·rfl
  ·simp only[h10, ↓reduceIte]
   by_cases h01:m % 2=0/\i % 2=1/\0<(1:ℕ)
   ·have hi0:i % 2≠0:=by omega
    have hif_rhs:(if hm:m % 2=0/\m/2<3 then
      (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
      else 0)=if hm:m % 2=0/\m/2<3 then (D.Bj ⟨m/2,hm.2⟩).coeff (i/2) else 0:=by
     split_ifs<;>first | exact absurd ‹_› hi0 | rfl
    rw[hif_rhs]
    simp only[h01,and_self, ↓reduceIte,Nat.sub_self]
    split_ifs with hmem hm
    ·rw[coeff_Bj,Finset.sum_eq_single ⟨(0,1,m/2,i/2),hmem⟩]
     ·simp
     ·intro e _ hne
      split_ifs with hc
      ·exfalso;apply hne;apply Subtype.ext
       rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
      ·rfl
     ·intro h;exact absurd (Finset.mem_univ _) h
    ·exfalso;exact hm ⟨trivial,D.uATB ⟨(0,1,m/2,i/2),hmem⟩⟩
    ·rw[coeff_Bj];symm;apply Finset.sum_eq_zero;intro e _
     split_ifs with hc
     ·exfalso;apply hmem
      rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
     ·rfl
    ·rfl
   ·have hnotm: ¬ (m % 2=0/\m/2<3):=by omega
    rw[dif_neg hnotm]
    simp only[h01, ↓reduceIte]
lemma uvp (j:Fin 3):D.f0.coeff (2*j.val)=(D.Pj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
 ·intro m _ hne
  have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
  have h2:2*j.val≠2*m.val+1:=by omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma uqE (j:Fin 3):D.f0.coeff (2*j.val+1)=(D.Bj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
 ·intro m _ hne
  have h1:2*j.val+1≠2*m.val:=by omega
  have h2:2*j.val+1≠2*m.val+1:=by intro h;apply hne;ext;omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma ukh (j:Fin 3):D.f1.coeff (2*j.val)=D.gj j:=by
 rw[D.umE,udi,Finset.sum_eq_single j]
 ·rw[coeff_C_mul_X_pow,if_pos rfl]
 ·intro m _ hne
  have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
  rw[coeff_C_mul_X_pow,if_neg h1]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma uAAj (m:ℕ) (hm:m % 2=1):D.f1.coeff m=0:=by
 rw[D.umE,udi]
 apply Finset.sum_eq_zero;intro j _
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
lemma uj0:D.f0.natDegree<=5:=by
 rw[D.uwq]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply]
 have hj:=j.isLt
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
 ·exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
lemma uhq:D.f1.natDegree=4:=D.hf1_deg
lemma ucc:D.gj 2≠0:=by
 have h4:=D.ukh 2
 change D.f1.coeff 4=D.gj 2 at h4
 rw[<- h4,<- D.uhq]
 exact leadingCoeff_ne_zero.mpr (by intro h0;have hd:=D.uhq;rw[h0,natDegree_zero] at hd;omega)
lemma u0K:D.f1.eval D.P≠0:=by
 intro hf10
 have hF0:D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
  have hFdeg:D.F.natDegree<=1:=by
   unfold F
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
   dsimp only[Function.comp_apply]
   have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   refine natDegree_mul_le.trans ?_
   have h1:(cC (D.f_coord e)).natDegree=0:=by unfold cC;simp
   have h2:(ucS (A:=Fld) e.1).natDegree<=e.1.1+e.1.2.1:=by
    unfold ucS cR cY cX
    refine natDegree_mul_le.trans ?_
    have hb:((C X^2:ContactPoly Fld)^e.1.2.2.1).natDegree=0:=by
     rw[<- map_pow,<- map_pow,natDegree_C]
    rw[hb,add_zero]
    refine natDegree_mul_le.trans ?_
    have ha:((C (C X)^2:ContactPoly Fld)^e.1.2.2.2).natDegree=0:=by
     rw[<- map_pow,<- map_pow,natDegree_C]
    rw[ha,add_zero]
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
    refine natDegree_pow_le.trans ?_
    have hlin:(C X+C (C X)*X:ContactPoly Fld).natDegree<=1:=
     (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    nlinarith
   omega
  have hFexp:D.F=C D.f0+C D.f1*X:=by
   apply Polynomial.ext;intro m;cases m with
   | zero=> simp[f0,f1]
   | succ m'=> cases m' with
    | zero=> simp[f0,f1]
    | succ m''=>
      rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hFdeg (by omega))]
      simp[coeff_C,coeff_mul_X]
  have hv:=D.hFvan
  change evalContact D.F D.P=0 at hv
  rw[hFexp] at hv
  simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
  simpa [mul_comm] using hv
 rw[hf10,mul_zero,add_zero] at hF0
 let ι:Fld[X] →+* RatFunc Fld:=algebraMap Fld[X] (RatFunc Fld)
 have hRes0':ι D.ResY=0:=by
  unfold ResY;rw[<- Polynomial.resultant_map_map]
  exact uoN.u7K
   (natDegree_map_le.trans D.uj0)
   (natDegree_map_le.trans (le_of_eq D.uhq))
   (by omega)
   (by rw[Polynomial.eval_map_apply,hF0,map_zero])
   (by rw[Polynomial.eval_map_apply,hf10,map_zero])
 exact D.hRes_ne (IsFractionRing.injective Fld[X] (RatFunc Fld) (by change ι D.ResY=ι 0;rw[hRes0',map_zero]))
lemma ResY_ne_zero:D.ResY≠0:=D.hRes_ne
lemma unm (i:Idx):
  biMultGE (BinaryIRSProfile.domain i) (D.y i) D.f0 (2*D.k i-1) /\
  biMultGE (BinaryIRSProfile.domain i) (D.y i) D.f1 (2*D.k i-1):=
 uAF0 D.hwY_pos (BinaryIRSProfile.domain i) (D.y i) D.f_coord (D.hvan i)
attribute [irreducible] F f0 f1
end ubN
end
namespace ubN
variable (D:ubN)
section
lemma uAGb:(D.f1.eval D.P).natDegree<=D.W_F-wY+1:=by
 have hev_sum:D.f1.eval D.P = ∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
  rw[D.umE];exact map_sum (Polynomial.evalRingHom D.P) _ _
 rw[hev_sum]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply]
 rw[eval_mul,eval_C,eval_pow,eval_X]
 have hmul:(D.gj j*D.P^(2*j.val)).natDegree<=(D.gj j).natDegree+(D.P^(2*j.val)).natDegree:=
  natDegree_mul_le
 have hpow:(D.P^(2*j.val)).natDegree<=(2*j.val)*D.P.natDegree:=natDegree_pow_le
 have hgj:=D.uh3 j
 have:=D.hPdeg;have:=D.hWF_lo;have:=j.isLt
 have:(2*j.val+1)*wY=2*j.val*wY+wY:=by ring
 have h1:2*j.val*D.P.natDegree<=2*j.val*wY:=Nat.mul_le_mul_left _ D.hPdeg
 have h5:(2*j.val+1)*wY<=5*wY:=Nat.mul_le_mul_right wY (by omega)
 have hw1:1<=wY:=by norm_num[wY]
 omega
theorem uAGZ:
  D.ResY.natDegree<=8*D.W_F-20*wY+4+(D.gj 2).natDegree:=by
 classical
 have hWF5:5*wY<=D.W_F+1:=D.hWF_lo
 have hf0_deg: ∀ m,D.f0.coeff m≠0->(D.f0.coeff m).natDegree+m*wY<=D.W_F:=by
  intro m hm
  have hm6:m<6:=by
   by_contra h;exact hm (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt D.uj0 (by omega)))
  have hcase:m=0\/m=1\/m=2\/m=3\/m=4\/m=5:=by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  ·have:=D.uvp 0;simp at this;rw[this,ujX]
   have:=D.ulA 0;simp at this;omega
  ·have:=D.uqE 0;simp at this;rw[this,ujX]
   have:=D.utJ 0;simp at this
   have:wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  ·have:=D.uvp 1;simp at this;rw[this,ujX]
   have:=D.ulA 1;simp at this
   have:2*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  ·have:=D.uqE 1;simp at this;rw[this,ujX]
   have:=D.utJ 1;simp at this
   have:3*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  ·have:=D.uvp 2;simp at this;rw[this,ujX]
   have:=D.ulA 2;simp at this
   have:4*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  ·have:=D.uqE 2;simp at this;rw[this,ujX]
   have hB2:D.Bj 2≠0:=by rw[this] at hm;exact mt (uhb _).mpr hm
   have hnz:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr hB2
   rw[coeff_Bj] at hnz
   obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   split_ifs at he with hc
   ·have hmem:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1,h2,h3,h4⟩
    rw[h1,h2,h3,h4] at hmem
    simp only[Fin.val_two,zero_mul,zero_add,one_mul] at hmem
    omega
   ·exact absurd rfl he
 have hf1_deg: ∀ m,D.f1.coeff m≠0->(D.f1.coeff m).natDegree+(m+1)*wY<=D.W_F+1:=by
  intro m hm
  have hm5:m<5:=by
   by_contra h;exact hm (coeff_eq_zero_of_natDegree_lt (by rw[D.uhq];omega))
  have hcase:m=0\/m=1\/m=2\/m=3\/m=4:=by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  ·have:=D.ukh 0;simp at this;rw[this];have:=D.uh3 0;simp at this;omega
  ·exact absurd (D.uAAj 1 rfl) hm
  ·have:=D.ukh 1;simp at this;rw[this];have:=D.uh3 1;simp at this;omega
  ·exact absurd (D.uAAj 3 rfl) hm
  ·have:=D.ukh 2;simp at this;rw[this];have:=D.uh3 2;simp at this;omega
 have hB2_le_g2:D.f0.coeff 5≠0->(D.f0.coeff 5).natDegree+1<=(D.gj 2).natDegree:=by
  intro h5
  have h5eq:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
  rw[h5eq] at h5 ⊢
  have hBne:D.Bj 2≠0:=mt (uhb _).mpr h5
  rw[ujX]
  exact uDzC (D.Cj 2) (D.Bj 2) hBne
 unfold ResY;rw[Polynomial.resultant,Matrix.det_apply]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
 dsimp only[Function.comp_apply]
 have hzsmul: ∀ (u:ℤˣ) (p:Fld[X]),(u • p).natDegree<=p.natDegree:=fun u p=> by
  rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
 refine (hzsmul _ _).trans ?_
 by_cases hzero: ∃ j:Fin 9,Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j=0
 ·obtain ⟨j,hj⟩:=hzero
  rw[Finset.prod_eq_zero (f:=fun i=> Polynomial.sylvester D.f0 D.f1 5 4 (σ i) i) (Finset.mem_univ j) hj,
   natDegree_zero];exact Nat.zero_le _
 ·push Not at hzero
  let jr:Fin 5->ℕ:=fun r'=> (σ (Fin.castAdd 4 r')).val-r'.val
  let ir:Fin 4->ℕ:=fun r=> (σ (Fin.natAdd 5 r)).val-r.val
  have hbounds:
   (∀ r':Fin 5,r'.val<=(σ (Fin.castAdd 4 r')).val /\
    (σ (Fin.castAdd 4 r')).val<=r'.val+4 /\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.castAdd 4 r')) (Fin.castAdd 4 r')=D.f1.coeff (jr r')) /\
   (∀ r:Fin 4,r.val<=(σ (Fin.natAdd 5 r)).val /\
    (σ (Fin.natAdd 5 r)).val<=r.val+5 /\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.natAdd 5 r)) (Fin.natAdd 5 r)=D.f0.coeff (ir r)):=by
   constructor
   ·intro r';have hne:=hzero (Fin.castAdd 4 r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at hne ⊢
    split_ifs at hne ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl hne
   ·intro r;have hne:=hzero (Fin.natAdd 5 r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at hne ⊢
    split_ifs at hne ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl hne
  have hsum:(∑ r:Fin 4,ir r)+(∑ r':Fin 5,jr r')=20:=by
   have hperm:=Equiv.sum_comp σ (fun k:Fin 9=> k.val)
   have hsp1: ∑ k:Fin (5+4),(σ k).val =
     (∑ r':Fin 5,(σ (Fin.castAdd 4 r')).val)+(∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val):=
    Fin.sum_univ_add (fun k:Fin (5+4)=> (σ k).val)
   have hsp2: ∑ k:Fin (5+4),k.val =
     (∑ r':Fin 5,r'.val)+(∑ r:Fin 4,(5+r.val)):=by
    rw[Fin.sum_univ_add (fun k:Fin (5+4)=> k.val)];rfl
   have hG:(∑ r':Fin 5,jr r')+(∑ r':Fin 5,r'.val) = ∑ r':Fin 5,(σ (Fin.castAdd 4 r')).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r' _
    have:=(hbounds.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin 4,ir r)+(∑ r:Fin 4,r.val) = ∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have:=(hbounds.2 r).1;dsimp[ir];omega
   have h5: ∑ r:Fin 4,(5+r.val)=20 + ∑ r:Fin 4,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin];simp
   omega
  have hprod_deg:(∏ j:Fin (5+4),Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j).natDegree <=
    (∑ r':Fin 5,(D.f1.coeff (jr r')).natDegree)+(∑ r:Fin 4,(D.f0.coeff (ir r)).natDegree):=by
   rw[Fin.prod_univ_add (f:=fun j:Fin (5+4)=> Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j)]
   refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
   ·refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r' _;rw[(hbounds.1 r').2.2]
   ·refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(hbounds.2 r).2.2]
  let j8:Fin (5+4):=σ.symm ⟨8,by omega⟩
  have hj8_val:(σ j8).val=8:=by simp[j8]
  have h8_cases:j8=Fin.castAdd 4 ⟨4,by omega⟩\/j8=Fin.natAdd 5 ⟨3,by omega⟩:=by
   generalize hj8_def:j8=k at hj8_val
   induction k using Fin.addCases with
   | left r'=>
     left;congr 1;ext;dsimp only
     have h2:=(hbounds.1 r').2.1;rw[hj8_val] at h2;have:=r'.isLt;omega
   | right r=>
     right;congr 1;ext;dsimp only
     have h2:=(hbounds.2 r).2.1;rw[hj8_val] at h2;have:=r.isLt;omega
  have hne_f1: ∀ r':Fin 5,D.f1.coeff (jr r')≠0:=fun r'=> by
   rw[<- (hbounds.1 r').2.2];exact hzero (Fin.castAdd 4 r')
  have hne_f0: ∀ r:Fin 4,D.f0.coeff (ir r)≠0:=fun r=> by
   rw[<- (hbounds.2 r).2.2];exact hzero (Fin.natAdd 5 r)
  rcases h8_cases with hj8L | hj8R
  ·
   have hjr4:jr ⟨4,by omega⟩=4:=by
    show (σ (Fin.castAdd 4 ⟨4,by omega⟩)).val-4=4
    rw[<- hj8L,hj8_val]
   have hg2_entry:(D.f1.coeff (jr ⟨4,by omega⟩)).natDegree=(D.gj 2).natDegree:=by
    have h4:D.f1.coeff 4=D.gj 2:=D.ukh 2
    rw[hjr4,h4]
   have hS1:(∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),((D.f1.coeff (jr r')).natDegree+(jr r'+1)*wY)) <=
     4*(D.W_F+1):=by
    calc
     _ <= ∑ _r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.W_F+1):=
       Finset.sum_le_sum fun r' _=> hf1_deg (jr r') (hne_f1 r')
     _=4*(D.W_F+1):=by simp
   have hS0:(∑ r:Fin 4,((D.f0.coeff (ir r)).natDegree+ir r*wY))<=4*D.W_F:=by
    calc
     _ <= ∑ _r:Fin 4,D.W_F:=Finset.sum_le_sum fun r _=> hf0_deg (ir r) (hne_f0 r)
     _=4*D.W_F:=by simp
   rw[Finset.sum_add_distrib] at hS1 hS0
   have hsum_er1: ∑ r':Fin 5,(D.f1.coeff (jr r')).natDegree =
     (D.gj 2).natDegree + ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.f1.coeff (jr r')).natDegree:=by
    rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),hg2_entry]
   have hsum_jr_er: ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(jr r'+1)*wY =
     ((∑ r':Fin 5,jr r')-4+4)*wY:=by
    rw[<- Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
     Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have htot: ∑ r':Fin 5,jr r'=4 + ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),jr r':=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),hjr4]
    congr 1;omega
   rw[<- Finset.sum_mul] at hS0
   have htot_w:((∑ r':Fin 5,jr r')-4+4)*wY+(∑ r:Fin 4,ir r)*wY=20*wY:=by
    have h4le:4 <= ∑ r':Fin 5,jr r':=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),hjr4];omega
    rw[<- Nat.add_mul];congr 1;omega
   omega
  ·
   have hir3:ir ⟨3,by omega⟩=5:=by
    show (σ (Fin.natAdd 5 ⟨3,by omega⟩)).val-3=5
    rw[<- hj8R,hj8_val]
   have hB2_entry:(D.f0.coeff (ir ⟨3,by omega⟩)).natDegree+1<=(D.gj 2).natDegree:=by
    rw[hir3];exact hB2_le_g2 (by rw[<- hir3];exact hne_f0 ⟨3,by omega⟩)
   have hS1:(∑ r':Fin 5,((D.f1.coeff (jr r')).natDegree+(jr r'+1)*wY))<=5*(D.W_F+1):=by
    calc
     _ <= ∑ _r':Fin 5,(D.W_F+1):=Finset.sum_le_sum fun r' _=> hf1_deg (jr r') (hne_f1 r')
     _=5*(D.W_F+1):=by simp
   have hS0:(∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),((D.f0.coeff (ir r)).natDegree+ir r*wY)) <=
     3*D.W_F:=by
    calc
     _ <= ∑ _r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),D.W_F:=
       Finset.sum_le_sum fun r _=> hf0_deg (ir r) (hne_f0 r)
     _=3*D.W_F:=by simp
   rw[Finset.sum_add_distrib] at hS1 hS0
   have hsum_er0: ∑ r:Fin 4,(D.f0.coeff (ir r)).natDegree =
     (D.f0.coeff (ir ⟨3,by omega⟩)).natDegree +
      ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),(D.f0.coeff (ir r)).natDegree:=by
    rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4))]
   have hsum_jr: ∑ r':Fin 5,(jr r'+1)*wY=((∑ r':Fin 5,jr r')+5)*wY:=by
    rw[<- Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    simp
   have hsum_ir_er: ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),ir r*wY =
     ((∑ r:Fin 4,ir r)-5)*wY:=by
    rw[<- Finset.sum_mul]
    have htot: ∑ r:Fin 4,ir r=5 + ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),ir r:=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),hir3]
    congr 1;omega
   have htot_w:((∑ r':Fin 5,jr r')+5)*wY+((∑ r:Fin 4,ir r)-5)*wY=20*wY:=by
    have h5le:5 <= ∑ r:Fin 4,ir r:=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),hir3];omega
    rw[<- Nat.add_mul];congr 1;omega
   omega
theorem uABI:D.ResY.natDegree<=9*D.W_F-25*wY+5:=by
 have h1:=D.uAGZ
 have h2:=D.uh3 2
 have h5:=D.hWF_lo
 omega
noncomputable def Bsh (y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Bj 0+C (y0^2)*D.Bj 1+C (y0^4)*D.Bj 2
 | 1=> D.Bj 1
 | _=> D.Bj 2
noncomputable def A0sh (y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Pj 0+C (y0^2)*D.Pj 1+C (y0^4)*D.Pj 2+C y0*D.Bsh y0 0
 | 1=> D.Pj 1+C y0*D.Bsh y0 1
 | _=> D.Pj 2+C y0*D.Bsh y0 2
noncomputable def A1sh (x0 y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Cj 0+C (y0^2)*D.Cj 1+C (y0^4)*D.Cj 2+C x0*D.Bsh y0 0
 | 1=> D.Cj 1+C x0*D.Bsh y0 1
 | _=> D.Cj 2+C x0*D.Bsh y0 2
lemma uwD (x0 y0:Fld):
  shiftBi x0 y0 D.f0 =
   ∑ j:Fin 3,(C (((D.A0sh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val) +
    C (((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val+1)):=by
 have h2F:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have h2B:(2:BiPoly Fld)=0:=CharTwo.two_eq_zero
 have hsqX:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[h2F,map_pow];ring
 have hcompX: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,hsqX,add_comp,C_comp,X_comp]
 have hsqY:(C (C y0)+X:BiPoly Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:BiPoly Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[h2B,map_pow,map_pow];ring
 have hpow4Y:(C (C y0)+X:BiPoly Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:BiPoly Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[hsqY]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[h2B,<- map_pow,<- map_pow];ring_nf
 rw[D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
  uwC,ukZ,shiftBi_C,uoE,shiftBi_X,hcompX]
 simp only[A0sh,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[show (C (C y0)+X:BiPoly Fld)^3=(C (C y0)+X)*(C (C y0)+X)^2 by ring,
   show (C (C y0)+X:BiPoly Fld)^5=(C (C y0)+X)*(C (C y0)+X)^4 by ring,
   hsqY,hpow4Y]
 generalize C (((D.Pj 0).comp (C (x0^2)+X)).comp (X^2))=p0
 generalize C (((D.Pj 1).comp (C (x0^2)+X)).comp (X^2))=p1
 generalize C (((D.Pj 2).comp (C (x0^2)+X)).comp (X^2))=p2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
lemma u22 (x0 y0:Fld):
  shiftBi x0 y0 D.f1 =
   ∑ j:Fin 3,C (((D.A1sh x0 y0 j).comp (C (x0^2)+X)).comp (X^2) +
    X*((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val):=by
 have h2F:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have h2B:(2:BiPoly Fld)=0:=CharTwo.two_eq_zero
 have hsqX:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[h2F,map_pow];ring
 have hcompX: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,hsqX,add_comp,C_comp,X_comp]
 have hsqY:(C (C y0)+X:BiPoly Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:BiPoly Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[h2B,map_pow,map_pow];ring
 have hpow4Y:(C (C y0)+X:BiPoly Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:BiPoly Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[hsqY]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[h2B,<- map_pow,<- map_pow];ring_nf
 rw[D.umE,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[gj,Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
  uwC,ukZ,shiftBi_C,uoE,shiftBi_X,
  add_comp,mul_comp,X_comp,hcompX,map_add,map_mul]
 simp only[A1sh,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[hsqY,hpow4Y]
 generalize C (((D.Cj 0).comp (C (x0^2)+X)).comp (X^2))=c0
 generalize C (((D.Cj 1).comp (C (x0^2)+X)).comp (X^2))=c1
 generalize C (((D.Cj 2).comp (C (x0^2)+X)).comp (X^2))=c2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
theorem upQ (i:Idx) (j:Fin 3):
  let t0:Fld:=BinaryIRSProfile.domain i^2
  (X-C t0)^(D.k i-j.val)∣D.A0sh (D.y i) j /\
  (X-C t0)^(D.k i-j.val)∣D.A1sh (BinaryIRSProfile.domain i) (D.y i) j /\
  (X-C t0)^(D.k i-1-j.val)∣D.Bsh (D.y i) j:=by
 intro t0
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have ⟨hm0,hm1⟩:=D.unm i
 have hcoeff0_ev: ∀ a,((shiftBi x0 y0 D.f0).coeff (2*j.val)).coeff (2*a) =
   ((D.A0sh y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.uwD x0 y0,udi,Finset.sum_eq_single j]
  ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
   exact utY _ a
  ·intro m _ hne
   have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
   have h2:2*j.val≠2*m.val+1:=by omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
  ·intro h;exact absurd (Finset.mem_univ _) h
 have hcoeff0_od: ∀ a,((shiftBi x0 y0 D.f0).coeff (2*j.val+1)).coeff (2*a) =
   ((D.Bsh y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.uwD x0 y0,udi,Finset.sum_eq_single j]
  ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
   exact utY _ a
  ·intro m _ hne
   have h1:2*j.val+1≠2*m.val:=by omega
   have h2:2*j.val+1≠2*m.val+1:=by intro h;apply hne;ext;omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
  ·intro h;exact absurd (Finset.mem_univ _) h
 have hcoeff1_ev: ∀ a,((shiftBi x0 y0 D.f1).coeff (2*j.val)).coeff (2*a) =
   ((D.A1sh x0 y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.u22 x0 y0,udi,Finset.sum_eq_single j]
  ·rw[coeff_C_mul_X_pow,if_pos rfl,u6U]
   have hm:(2*a) % 2=0:=by omega
   have hd:(2*a)/2=a:=by omega
   simp only[hm,hd, ↓reduceIte]
   rfl
  ·intro m _ hne
   have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
   rw[coeff_C_mul_X_pow,if_neg h1]
  ·intro h;exact absurd (Finset.mem_univ _) h
 refine ⟨uum _ t0 _ fun a ha=> ?_,
     uum _ t0 _ fun a ha=> ?_,
     uum _ t0 _ fun a ha=> ?_⟩
 ·rw[<- hcoeff0_ev a];exact hm0 (2*a) (2*j.val) (by omega)
 ·rw[<- hcoeff1_ev a];exact hm1 (2*a) (2*j.val) (by omega)
 ·rw[<- hcoeff0_od a];exact hm0 (2*a) (2*j.val+1) (by omega)
lemma utB (i:Idx):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-5)∣D.gj 2:=by
 have ⟨_,hA1,hB⟩:=D.upQ i 2
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have hg:D.gj 2=(D.A1sh x0 y0 2).comp (X^2)+(X-C x0)*(D.Bsh y0 2).comp (X^2):=by
  simp only[gj,A1sh,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,sub_eq_add_neg,CharTwo.neg_eq]
  have hx:C x0*(D.Bj 2).comp (X^2)+C x0*(D.Bj 2).comp (X^2)=0:=CharTwo.add_self_eq_zero _
  linear_combination -hx
 rw[hg]
 apply dvd_add
 ·refine (pow_dvd_pow (X-C x0) (show 2*D.k i-5<=2*(D.k i-2) by omega)).trans ?_
  exact (u03 _ x0 _).mpr hA1
 ·by_cases hk3:3<=D.k i
  ·have hexp:2*D.k i-5=1+2*(D.k i-1-2):=by omega
   rw[hexp,pow_add,pow_one]
   exact mul_dvd_mul dvd_rfl ((u03 _ x0 _).mpr hB)
  ·have:2*D.k i-5=0:=by omega
   rw[this,pow_zero];exact one_dvd _
lemma uABc (i:Idx) (hi:i∈D.Az):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval D.P:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have hP0:D.P.eval x0=y0:=D.hagree i hi
 have ⟨_,hm1⟩:=D.unm i
 apply uum _ x0 _
 have hsh:(D.f1.eval D.P).comp (C x0+X) =
   (shiftBi x0 y0 D.f1).eval (D.P.comp (C x0+X)-C y0):=by
  unfold shiftBi
  rw[Polynomial.eval_comp,eval_add,eval_C,eval_X,add_sub_cancel]
  exact (Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C x0+X)) (x:=D.P) (p:=D.f1)).symm
 rw[hsh]
 have hPsh_dvd:X∣(D.P.comp (C x0+X)-C y0):=by
  rw[X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,
   coeff_C_zero,hP0,sub_self]
 set Q:=D.P.comp (C x0+X)-C y0
 have hdvd_tot:X^(2*D.k i-1)∣(shiftBi x0 y0 D.f1).eval Q:=by
  rw[eval_eq_sum_range]
  apply Finset.dvd_sum;intro j _
  have hcj:X^(2*D.k i-1-j)∣(shiftBi x0 y0 D.f1).coeff j:=by
   simpa only [one_mul] using (u6K x0 y0 D.f1 (2*D.k i-1)).mp hm1 j
  have hQj:X^j∣Q^j:=pow_dvd_pow_of_dvd hPsh_dvd j
  exact (pow_dvd_pow X (show 2*D.k i-1<=(2*D.k i-1-j)+j by omega)).trans
   (by rw[pow_add];exact mul_dvd_mul hcj hQj)
 exact X_pow_dvd_iff.mp hdvd_tot
def u05 (k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 1 else if k=2 then 11 else 29+18*(k-3)
def uABp (k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 4 else if k=2 then 16 else 34+18*(k-3)
theorem uC8f (i:Idx) (uBonus:ℕ) (hu:uBonus<=1)
  (hB_ext: ∀ j:Fin 3,(X-C (BinaryIRSProfile.domain i^2))^(D.k i-(1-uBonus)-j.val)∣D.Bsh (D.y i) j):
  (X-C (BinaryIRSProfile.domain i))^(if uBonus=0 then u05 (D.k i) else uABp (D.k i))∣D.ResY:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 set k:=D.k i
 by_cases hk0:k=0
 ·simp[hk0,u05,uABp]
 have hshift_res:Polynomial.resultant (shiftBi x0 y0 D.f0) (shiftBi x0 y0 D.f1) 5 4 =
   D.ResY.comp (C x0+X):=
  u8a x0 y0 D.f0 D.f1 5 4 D.uj0 (le_of_eq D.uhq)
 suffices hX:X^(if uBonus=0 then u05 k else uABp k) ∣
   Polynomial.resultant (shiftBi x0 y0 D.f0) (shiftBi x0 y0 D.f1) 5 4 by
  rw[hshift_res] at hX
  exact uum D.ResY x0 _ (X_pow_dvd_iff.mp hX)
 by_cases hk1:k=1
 ·
  have h1:ug0 5 (1+uBonus) 4 (1+uBonus)=if uBonus=0 then 1 else 4:=by
   rcases (show uBonus=0\/uBonus=1 by omega) with rfl | rfl<;>decide
  have hm0:biMultGE x0 y0 D.f0 (1+uBonus):=by
   intro a b hab
   rw[D.uwD x0 y0,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
   have hA:(if b=2*j.val then ((D.A0sh y0 j).comp (C t0+X)).comp (X^2) else 0).coeff a=0:=by
    split_ifs with hb
    ·by_cases ha:a % 2=0
     ·rw[show a=2*(a/2) by omega,utY]
      exact u5V _ t0 _ (D.upQ i j).1 (a/2) (by omega)
     ·rw[show a=2*(a/2)+1 by omega,uvd]
    ·simp
   have hB:(if b=2*j.val+1 then ((D.Bsh y0 j).comp (C t0+X)).comp (X^2) else 0).coeff a=0:=by
    split_ifs with hb
    ·by_cases ha:a % 2=0
     ·rw[show a=2*(a/2) by omega,utY]
      exact u5V _ t0 _ (hB_ext j) (a/2) (by omega)
     ·rw[show a=2*(a/2)+1 by omega,uvd]
    ·simp
   rw[hA,hB,add_zero]
  have hm1:biMultGE x0 y0 D.f1 (1+uBonus):=by
   intro a b hab
   rw[D.u22 x0 y0,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_C_mul_X_pow]
   split_ifs with hb
   ·rw[u6U]
    split_ifs with ha
    ·exact u5V _ t0 _ (D.upQ i j).2.1 (a/2) (by omega)
    ·exact u5V _ t0 _ (hB_ext j) (a/2) (by omega)
   ·simp
  have hd:=uAHM x0 y0 D.f0 D.f1 5 (1+uBonus) 4 (1+uBonus)
   hm0 hm1 D.uj0 (le_of_eq D.uhq)
  rw[h1] at hd
  simpa [hk1,u05,uABp] using hd
 ·
  have hk2:2<=k:=by omega
  let Esh:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.A0sh y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let Osh:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.Bsh y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let A1s:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let Gsh:BiPoly Fld:=A1s+C X*Osh
  have hf0_sh:shiftBi x0 y0 D.f0=Esh.comp (X^2)+X*Osh.comp (X^2):=by
   rw[D.uwD x0 y0]
   simp only[Esh,Osh,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,zero_add]
   ring
  have hf1_sh:shiftBi x0 y0 D.f1=Gsh.comp (X^2):=by
   rw[D.u22 x0 y0]
   simp only[Gsh,A1s,Osh,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,map_add,map_mul]
   ring
  have hEdeg:Esh.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have hOdeg:Osh.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have hA1deg:A1s.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have hGdeg:Gsh.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le hA1deg ((natDegree_C_mul_le _ _).trans hOdeg))
  let Ψ:BiPoly Fld:=C (X^2)*Esh^2+X*A1s^2
  have hG_add:Gsh+C X*Osh=A1s:=by
   dsimp only[Gsh]
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hres_eq:X^4*Polynomial.resultant (shiftBi x0 y0 D.f0) (shiftBi x0 y0 D.f1) 5 4 =
    Polynomial.resultant Ψ Gsh 5 2:=by
   have hg2_sh_ne:Gsh.coeff 2≠0:=by
    have h2:Gsh.coeff 2=(D.gj 2).comp (C x0+X):=by
     have h:=congrArg (fun p:BiPoly Fld=> p.coeff 4) hf1_sh
     have hL:(shiftBi x0 y0 D.f1).coeff 4=(D.gj 2).comp (C x0+X):=by
      rw[D.u22 x0 y0,udi,Finset.sum_eq_single (2:Fin 3)]
      ·simp only[coeff_C_mul_X_pow,Fin.val_two, ↓reduceIte]
       have h2F:(2:Fld[X])=0:=CharTwo.two_eq_zero
       have hsqX:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
        calc
         (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
         _=C (x0^2)+X^2:=by rw[h2F,map_pow];ring
       have hcompX: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
        rw[comp_assoc,comp_assoc,pow_comp,X_comp,hsqX,add_comp,C_comp,X_comp]
       simp only[gj,A1sh,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,X_comp,hcompX,t0]
       ring
      ·intro j _ hne;have:4≠2*j.val:=by have:=j.isLt;intro he;apply hne;ext;omega
       rw[coeff_C_mul_X_pow,if_neg this]
      ·intro h;exact absurd (Finset.mem_univ _) h
     rw[hL] at h
     have hR:(Gsh.comp (X^2)).coeff 4=Gsh.coeff 2:=utY Gsh 2
     rw[hR] at h;exact h.symm
    rw[h2];intro h0;apply D.ucc
    have hb:=congrArg (fun p:Fld[X]=> p.comp (X-C x0)) h0
    simp only[comp_assoc,add_comp,X_comp,C_comp,add_sub_cancel,comp_X,zero_comp] at hb
    exact hb
   haveI:CharP (RatFunc Fld) 2:=
    charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
   rw[hf0_sh,hf1_sh]
   exact uDHX (algebraMap Fld[X] (RatFunc Fld))
    (IsFractionRing.injective Fld[X] (RatFunc Fld)) Esh Osh A1s Gsh Ψ hEdeg hOdeg hGdeg hg2_sh_ne hG_add rfl
  have hΨ_ord: ∀ r,X^(4*k+2-2*r)∣Ψ.coeff r:=by
   intro r
   have h2B:(2:BiPoly Fld)=0:=CharTwo.two_eq_zero
   have hsq_sum: ∀ (p:BiPoly Fld),p.natDegree<=2 ->
     p^2 = ∑ j:Fin 3,C ((p.coeff j.val)^2)*X^(2*j.val):=by
    intro p hp
    have hexp:p=C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2:=by
     ext m;cases m with
     | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
     | succ m'=> cases m' with
      | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
      | succ m''=> cases m'' with
       | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
       | succ m'''=>
         rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
         simp[coeff_C,coeff_X,coeff_X_pow]
    rw[Fin.sum_univ_three]
    conv_lhs=> rw[hexp]
    simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,map_pow]
    calc
     (C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2)^2
      = C (p.coeff 0)^2+C (p.coeff 1)^2*X^2+C (p.coeff 2)^2*X^4 +
       2*(C (p.coeff 0)*C (p.coeff 1)*X+C (p.coeff 0)*C (p.coeff 2)*X^2 +
          C (p.coeff 1)*C (p.coeff 2)*X^3):=by ring
     _=C (p.coeff 0)^2+C (p.coeff 1)^2*X^2+C (p.coeff 2)^2*X^4:=by rw[h2B];ring
   have hEcoeff: ∀ j:Fin 3,Esh.coeff j.val=((D.A0sh y0 j).comp (C t0+X)).comp (X^2):=by
    intro j;dsimp only[Esh];rw[udi,Finset.sum_eq_single j]
    ·simp[coeff_C_mul_X_pow]
    ·intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
    ·intro h;exact absurd (Finset.mem_univ _) h
   have hA1coeff: ∀ j:Fin 3,A1s.coeff j.val=((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
    intro j;dsimp only[A1s];rw[udi,Finset.sum_eq_single j]
    ·simp[coeff_C_mul_X_pow]
    ·intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
    ·intro h;exact absurd (Finset.mem_univ _) h
   dsimp only[Ψ]
   rw[hsq_sum Esh hEdeg,hsq_sum A1s hA1deg,coeff_add,coeff_C_mul,udi,Finset.mul_sum]
   apply dvd_add
   ·apply Finset.dvd_sum;intro j _
    rw[coeff_C_mul_X_pow]
    split_ifs with hr
    ·subst hr
     have hd:=(D.upQ i j).1
     have hx:X^(k-j.val)∣(D.A0sh y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ hd)
     have hx2:X^(2*(k-j.val))∣((D.A0sh y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2), ?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
     have hx4:X^(4*(k-j.val))∣(((D.A0sh y0 j).comp (C t0+X)).comp (X^2))^2:=by
      rw[show 4*(k-j.val)=2*(k-j.val)*2 by ring,pow_mul]
      exact pow_dvd_pow_of_dvd hx2 2
     rw[hEcoeff j]
     exact (pow_dvd_pow X (show 4*k+2-2*(2*j.val)<=2+4*(k-j.val) by omega)).trans
      (by rw[pow_add];exact mul_dvd_mul dvd_rfl hx4)
    ·rw[mul_zero];exact dvd_zero _
   ·cases r with
    | zero=> simp
    | succ r'=>
      rw[coeff_X_mul,udi]
      apply Finset.dvd_sum;intro j _
      rw[coeff_C_mul_X_pow]
      split_ifs with hr
      ·subst hr
       have hd:=(D.upQ i j).2.1
       have hx:X^(k-j.val)∣(D.A1sh x0 y0 j).comp (C t0+X):=
        X_pow_dvd_iff.mpr (u5V _ t0 _ hd)
       have hx2:X^(2*(k-j.val))∣((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
        rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2), ?_⟩
        rw[hq,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
       have hx4:X^(4*(k-j.val))∣(((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2))^2:=by
        rw[show 4*(k-j.val)=2*(k-j.val)*2 by ring,pow_mul]
        exact pow_dvd_pow_of_dvd hx2 2
       rw[hA1coeff j]
       exact (pow_dvd_pow X (show 4*k+2-2*(2*j.val+1)<=4*(k-j.val) by omega)).trans hx4
      ·exact dvd_zero _
  have hG_ord: ∀ r,X^(2*k-1+uBonus-2*r)∣Gsh.coeff r:=by
   intro r
   by_cases hr3:r<3
   ·let j:Fin 3:=⟨r,hr3⟩
    have hGj:Gsh.coeff r=((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2) +
      X*((D.Bsh y0 j).comp (C t0+X)).comp (X^2):=by
     dsimp only[Gsh,A1s,Osh];rw[coeff_add,coeff_C_mul,udi,udi,
      Finset.sum_eq_single j,Finset.sum_eq_single j]
     ·simp[coeff_C_mul_X_pow,j]
     ·intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
     ·intro h;exact absurd (Finset.mem_univ _) h
     ·intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
     ·intro h;exact absurd (Finset.mem_univ _) h
    rw[hGj]
    apply dvd_add
    ·have hx:X^(k-r)∣(D.A1sh x0 y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ (D.upQ i j).2.1)
     have hx2:X^(2*(k-r))∣((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2), ?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
     exact (pow_dvd_pow X (show 2*k-1+uBonus-2*r<=2*(k-r) by omega)).trans hx2
    ·have hx:X^(k-(1-uBonus)-r)∣(D.Bsh y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ (hB_ext j))
     have hx2:X^(2*(k-(1-uBonus)-r))∣((D.Bsh y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2), ?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
     exact (pow_dvd_pow X (show 2*k-1+uBonus-2*r<=1+2*(k-(1-uBonus)-r) by omega)).trans
      (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hx2)
   ·rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hGdeg (by omega))];exact dvd_zero _
  have hΨdeg:Ψ.natDegree<=5:=by
   refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))) ?_)
   have hx1:(X:BiPoly Fld).natDegree<=1:=natDegree_X_le
   have hsq4:(A1s^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
  have hdvd_w:=uAWO (X:Fld[X]) Ψ Gsh 5 (4*k+2) 2 (2*k-1+uBonus) 2
   hΨdeg hGdeg hΨ_ord hG_ord
  rw[<- hres_eq] at hdvd_w
  have htake_le:((u3n 5 (4*k+2) 2 (2*k-1+uBonus) 2).take (5*2)).sum<=20:=by
   have hall2: ∀ x∈u3n 5 (4*k+2) 2 (2*k-1+uBonus) 2,x<=2:=by
    intro x hx
    unfold u3n at hx
    have hmem:=(List.mergeSort_perm _ (fun a b:ℕ=> decide (a>=b))).mem_iff.mp hx
    simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at hmem
    rcases hmem with ⟨i',_,_,rfl⟩ | ⟨j',_,_,rfl⟩<;>unfold stepGain<;>omega
   have hsub: ∀ (l:List ℕ) (n:ℕ),(∀ x∈l,x<=2)->(l.take n).sum<=2*n:=by
    intro l;induction l with
    | nil=> intro n _;simp
    | cons a t ih=>
      intro n h
      cases n with
      | zero=> simp
      | succ n'=>
        simp only[List.take_succ_cons,List.sum_cons]
        have ha:=h a (by simp)
        have ht:=ih n' (fun y hy=> h y (by simp[hy]))
        omega
   exact hsub _ 10 hall2
  have hge:4+(if uBonus=0 then u05 k else uABp k) <=
    uk7 5 (4*k+2) 2 (2*k-1+uBonus) 2:=by
   unfold uk7
   simp only[show (5:ℕ)≠0 by omega,show (2:ℕ)≠0 by omega, ↓reduceIte]
   rcases (show uBonus=0\/uBonus=1 by omega) with rfl | rfl <;>
    (simp only[u05,uABp,hk0,hk1, ↓reduceIte];split_ifs<;>omega)
  have hdvd2:=(pow_dvd_pow (X:Fld[X]) hge).trans hdvd_w
  rw[pow_add] at hdvd2
  exact (mul_dvd_mul_iff_left (pow_ne_zero 4 X_ne_zero)).mp hdvd2
end
section
theorem uAkS (i:Idx):
  (X-C (BinaryIRSProfile.domain i))^u05 (D.k i)∣D.ResY:=by
 simpa using D.uC8f i 0 (by omega) fun j=> (D.upQ i j).2.2
noncomputable def n0 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=0).card
noncomputable def n1 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=1).card
noncomputable def n2 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=2).card
noncomputable def n3 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> 3<=D.k i).card
noncomputable def nt (D:ubN):ℕ:= ∑ i:Idx,(D.k i-3)
noncomputable def a0 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=0).card
noncomputable def a1 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=1).card
noncomputable def a2 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=2).card
noncomputable def a3 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> 3<=D.k i).card
attribute [irreducible] n0 n1 n2 n3 nt a0 a1 a2 a3
end
section
lemma n_sum_eq_N:D.n0+D.n1+D.n2+D.n3=N:=by
 have hgen: ∀ S:Finset Idx,
   (S.filter fun i=> D.k i=0).card+(S.filter fun i=> D.k i=1).card +
   (S.filter fun i=> D.k i=2).card+(S.filter fun i=> 3<=D.k i).card=S.card:=by
  intro S
  have h1: ∑ _i∈S,(1:ℕ) =
    (∑ i∈S,if D.k i=0 then 1 else 0)+(∑ i∈S,if D.k i=1 then 1 else 0) +
    (∑ i∈S,if D.k i=2 then 1 else 0)+(∑ i∈S,if 3<=D.k i then 1 else 0):=by
   rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  simp only[Finset.sum_const,smul_eq_mul,mul_one,<- Finset.card_filter] at h1
  exact h1.symm
 unfold n0 n1 n2 n3
 exact (hgen Finset.univ).trans BinaryIRSProfile.card_index
lemma u9z:D.a0+D.a1+D.a2+D.a3=D.Az.card:=by
 have h1: ∑ i∈D.Az,(1:ℕ) =
   (∑ i∈D.Az,if D.k i=0 then 1 else 0)+(∑ i∈D.Az,if D.k i=1 then 1 else 0) +
   (∑ i∈D.Az,if D.k i=2 then 1 else 0)+(∑ i∈D.Az,if 3<=D.k i then 1 else 0):=by
  rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
 simp only[Finset.sum_const,smul_eq_mul,mul_one,<- Finset.card_filter] at h1
 unfold a0 a1 a2 a3;exact h1.symm
lemma a_le_n:D.a0<=D.n0/\D.a1<=D.n1/\D.a2<=D.n2/\D.a3<=D.n3:=by
 unfold a0 a1 a2 a3 n0 n1 n2 n3
 refine ⟨Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))⟩
lemma uAZT:D.a1+3*D.a2+5*D.a3<=D.W_F-wY+1:=by
 have hsum:D.a1+3*D.a2+5*D.a3 <= ∑ i∈D.Az,(2*D.k i-1):=by
  have hrew:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3<=D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[hrew];apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 exact hsum.trans ((utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.f1.eval D.P) D.u0K _ D.uABc).trans D.uAGb)
lemma uA9K:D.n3+2*D.nt<=D.W_F+1-5*wY:=by
 have hsum:D.n3+2*D.nt = ∑ i:Idx,(2*D.k i-5):=by
  have hgen: ∀ S:Finset Idx,
    (S.filter fun i=> 3<=D.k i).card+2 * ∑ i∈S,(D.k i-3) = ∑ i∈S,(2*D.k i-5):=by
   intro S
   have hrew:(S.filter fun i=> 3<=D.k i).card+2 * ∑ i∈S,(D.k i-3) =
     ∑ i∈S,((if 3<=D.k i then 1 else 0)+2*(D.k i-3)):=by
    rw[Finset.sum_add_distrib,<- Finset.mul_sum]
    simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   rw[hrew];apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  unfold n3 nt;exact hgen Finset.univ
 rw[hsum]
 exact (utE Finset.univ BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.gj 2) D.ucc _ (fun i _=> D.utB i)).trans (D.uh3 2)
end
section
noncomputable def coeffMat:Matrix (Fin 3) (Fin 3) Fld[X]:=
 Matrix.of fun j c=> match c.val with | 0=> D.Pj j | 1=> D.Cj j | _=> D.Bj j
noncomputable def detM:Fld[X]:=D.coeffMat.det
end
section
lemma uDzD:2*D.detM.natDegree<=3*D.W_F-8*wY+1:=by
 have hdet:D.detM =
   D.Pj 0*D.Cj 1*D.Bj 2+D.Cj 0*D.Bj 1*D.Pj 2+D.Bj 0*D.Pj 1*D.Cj 2 +
   D.Pj 2*D.Cj 1*D.Bj 0+D.Cj 2*D.Bj 1*D.Pj 0+D.Bj 2*D.Pj 1*D.Cj 0:=by
  unfold detM coeffMat;rw[Matrix.det_fin_three]
  simp only[Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring
 have h5:=D.hWF_lo
 have hterm: ∀ (j0 j1 j2:Fin 3),j0.val+j1.val+j2.val=3 ->
   2*(D.Pj j0*D.Cj j1*D.Bj j2).natDegree<=3*D.W_F-8*wY+1:=by
  intro j0 j1 j2 hsum
  have hp:=D.ulA j0
  have hc:=D.uu1 j1
  have hb:=D.utJ j2
  have hnd:(D.Pj j0*D.Cj j1*D.Bj j2).natDegree<=(D.Pj j0).natDegree+(D.Cj j1).natDegree+(D.Bj j2).natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have hlt0:=j0.isLt;have hlt1:=j1.isLt;have hlt2:=j2.isLt
  have hsumw:2*j0.val*wY+(2*j1.val+1)*wY+(2*j2.val+1)*wY=8*wY:=by
   have h8:2*j0.val+(2*j1.val+1)+(2*j2.val+1)=8:=by omega
   calc
    2*j0.val*wY+(2*j1.val+1)*wY+(2*j2.val+1)*wY
     = (2*j0.val+(2*j1.val+1)+(2*j2.val+1))*wY:=by ring
    _=8*wY:=by rw[h8]
  have hle0:2*j0.val*wY<=D.W_F:=by
   have h4:2*j0.val*wY<=4*wY:=Nat.mul_le_mul_right wY (by omega)
   have hw1:1<=wY:=by norm_num[wY]
   omega
  have hle1:(2*j1.val+1)*wY<=D.W_F+1:=
   (Nat.mul_le_mul_right wY (show 2*j1.val+1<=5 by omega)).trans h5
  by_cases hB0:D.Bj j2=0
  ·simp[hB0]
  ·have hle2:(2*j2.val+1)*wY<=D.W_F:=by
    have hnz:(D.Bj j2).coeff (D.Bj j2).natDegree≠0:=leadingCoeff_ne_zero.mpr hB0
    rw[coeff_Bj] at hnz
    obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
    split_ifs at he with hc'
    ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
     rcases hc' with ⟨h1,h2,h3,h4⟩
     rw[h1,h2,h3,h4] at hm
     simp only[zero_mul,zero_add] at hm
     have:1*wY+2*j2.val*wY=(2*j2.val+1)*wY:=by ring
     omega
    ·exact absurd rfl he
   omega
 rw[hdet]
 have hmax: ∀ a b:Fld[X],2*a.natDegree<=3*D.W_F-8*wY+1 ->
   2*b.natDegree<=3*D.W_F-8*wY+1->2*(a+b).natDegree<=3*D.W_F-8*wY+1:=fun a b ha hb=> by
  have:=natDegree_add_le a b;omega
 apply hmax; apply hmax; apply hmax; apply hmax; apply hmax
 ·exact hterm 0 1 2 rfl
 ·rw[show D.Cj 0*D.Bj 1*D.Pj 2=D.Pj 2*D.Cj 0*D.Bj 1 by ring];exact hterm 2 0 1 rfl
 ·rw[show D.Bj 0*D.Pj 1*D.Cj 2=D.Pj 1*D.Cj 2*D.Bj 0 by ring];exact hterm 1 2 0 rfl
 ·exact hterm 2 1 0 rfl
 ·rw[show D.Cj 2*D.Bj 1*D.Pj 0=D.Pj 0*D.Cj 2*D.Bj 1 by ring];exact hterm 0 2 1 rfl
 ·rw[show D.Bj 2*D.Pj 1*D.Cj 0=D.Pj 1*D.Cj 0*D.Bj 2 by ring];exact hterm 1 0 2 rfl
def detOrd (k:ℕ):ℕ:=
 if k<=1 then 0 else if k=2 then 2 else 5+3*(k-3)
end
section
lemma uC8g (i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^detOrd (D.k i)∣D.detM:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 have hdet_sh:D.detM =
   D.A0sh y0 0*D.A1sh x0 y0 1*D.Bsh y0 2+D.A1sh x0 y0 0*D.Bsh y0 1*D.A0sh y0 2 +
   D.Bsh y0 0*D.A0sh y0 1*D.A1sh x0 y0 2+D.A0sh y0 2*D.A1sh x0 y0 1*D.Bsh y0 0 +
   D.A1sh x0 y0 2*D.Bsh y0 1*D.A0sh y0 0+D.Bsh y0 2*D.A0sh y0 1*D.A1sh x0 y0 0:=by
  let L:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun r c=>
    match r.val,c.val with
    | 0,0=> 1 | 0,1=> C (y0^2) | 0,2=> C (y0^4)
    | 1,1=> 1 | 2,2=> 1 | _,_=> 0
  let R:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun r c=>
    match r.val,c.val with
    | 0,0=> 1 | 1,1=> 1 | 2,0=> C y0 | 2,1=> C x0 | 2,2=> 1 | _,_=> 0
  let M1:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun j c=>
    match c.val with
    | 0=> D.Pj j+C y0*D.Bj j
    | 1=> D.Cj j+C x0*D.Bj j
    | _=> D.Bj j
  let Msh:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun j c=> match c.val with | 0=> D.A0sh y0 j | 1=> D.A1sh x0 y0 j | _=> D.Bsh y0 j
  have hM1:M1=D.coeffMat*R:=by
   ext j c;rw[Matrix.mul_apply,Fin.sum_univ_three]
   fin_cases c <;>
    (simp only[M1,R,coeffMat,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
     mul_one,mul_zero,add_zero,zero_add];try ring)
  have hMsh:Msh=L*M1:=by
   ext j c;rw[Matrix.mul_apply,Fin.sum_univ_three]
   fin_cases j<;>fin_cases c <;>
    (simp only[Msh,L,M1,A0sh,A1sh,Bsh,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
     mul_one,mul_zero,add_zero,zero_add,one_mul,zero_mul];try ring)
  have hdetL:L.det=1:=by
   rw[Matrix.det_fin_three]
   simp only[L,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two];ring
  have hdetR:R.det=1:=by
   rw[Matrix.det_fin_three]
   simp only[R,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two];ring
  have hdetEq:D.detM=Msh.det:=by
   rw[hMsh,hM1,Matrix.det_mul,Matrix.det_mul,hdetL,hdetR,one_mul,mul_one];rfl
  rw[hdetEq,Matrix.det_fin_three]
  simp only[Msh,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring
 rw[hdet_sh]
 have hterm: ∀ (j0 j1 j2:Fin 3),j0.val+j1.val+j2.val=3 ->
   (X-C t0)^detOrd (D.k i)∣D.A0sh y0 j0*D.A1sh x0 y0 j1*D.Bsh y0 j2:=by
  intro j0 j1 j2 hsum
  have h0:=(D.upQ i j0).1
  have h1:=(D.upQ i j1).2.1
  have h2:=(D.upQ i j2).2.2
  have hle:detOrd (D.k i)<=(D.k i-j0.val)+(D.k i-j1.val)+(D.k i-1-j2.val):=by
   unfold detOrd;split_ifs<;>omega
  exact (pow_dvd_pow (X-C t0) hle).trans (by rw[pow_add,pow_add];exact mul_dvd_mul (mul_dvd_mul h0 h1) h2)
 apply dvd_add; apply dvd_add; apply dvd_add; apply dvd_add; apply dvd_add
 ·exact hterm 0 1 2 rfl
 ·rw[show D.A1sh x0 y0 0*D.Bsh y0 1*D.A0sh y0 2=D.A0sh y0 2*D.A1sh x0 y0 0*D.Bsh y0 1 by ring]
  exact hterm 2 0 1 rfl
 ·rw[show D.Bsh y0 0*D.A0sh y0 1*D.A1sh x0 y0 2=D.A0sh y0 1*D.A1sh x0 y0 2*D.Bsh y0 0 by ring]
  exact hterm 1 2 0 rfl
 ·exact hterm 2 1 0 rfl
 ·rw[show D.A1sh x0 y0 2*D.Bsh y0 1*D.A0sh y0 0=D.A0sh y0 0*D.A1sh x0 y0 2*D.Bsh y0 1 by ring]
  exact hterm 0 2 1 rfl
 ·rw[show D.Bsh y0 2*D.A0sh y0 1*D.A1sh x0 y0 0=D.A0sh y0 1*D.A1sh x0 y0 0*D.Bsh y0 2 by ring]
  exact hterm 1 0 2 rfl
end
section
lemma uCBc (hdet0:D.detM=0):
  ∃ p c b:Fld[X],
   (p≠0\/c≠0\/b≠0) /\
   (∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d) /\
   (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0):=by
 obtain ⟨p0,c0,b0,hne0,hsyzM⟩:=uCBm
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (fun x=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors Fld[X]) x
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩)
  D.coeffMat hdet0
 have hsyz0: ∀ j:Fin 3,p0*D.Pj j+c0*D.Cj j+b0*D.Bj j=0:=fun j=> by
  simpa [coeffMat] using hsyzM j
 obtain ⟨g,p,c,b,hg_ne,hp,hc,hb,hne,hcop⟩:=uBht hne0
 refine ⟨p,c,b,hne,hcop,fun j=> ?_⟩
 apply mul_left_cancel₀ hg_ne
 rw[mul_zero]
 calc
  g*(p*D.Pj j+c*D.Cj j+b*D.Bj j)
   = (g*p)*D.Pj j+(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
  _=p0*D.Pj j+c0*D.Cj j+b0*D.Bj j:=by rw[<- hp,<- hc,<- hb]
  _=0:=hsyz0 j
end
end ubN
namespace ubN
variable (D:ubN)
end ubN
def EscapeUZero (D:ubN):Prop:=
 ∃ p c b:Fld[X],
  p≠0/\(∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d) /\
  (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) /\
  p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
structure ubh (D:ubN) where
 p:Fld[X]
 c:Fld[X]
 b:Fld[X]
 hp:p≠0
 hcop: ∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d
 hsyz: ∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0
 hUP_ne:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)≠0
namespace ubh
variable {D:ubN} (S:ubh D)
noncomputable def R:Fld[X]:=S.b.comp (X^2)+X*S.c.comp (X^2)
noncomputable def q:Fld[X]:=S.b^2+X*S.c^2
noncomputable def UP:Fld[X]:=S.p.comp (X^2)*D.P+S.R
lemma UP_eq:S.UP=S.p.comp (X^2)*D.P+S.b.comp (X^2)+X*S.c.comp (X^2):=by
 unfold UP R;ring
lemma UP_ne_zero:S.UP≠0:=by rw[S.UP_eq];exact S.hUP_ne
lemma uABh:S.q.comp (X^2)=S.R^2:=by
 unfold q R
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 rw[add_comp,pow_comp,mul_comp,X_comp,pow_comp]
 calc
  S.b.comp (X^2)^2+X^2*S.c.comp (X^2)^2
   = S.b.comp (X^2)^2+2*S.b.comp (X^2)*(X*S.c.comp (X^2))+(X*S.c.comp (X^2))^2:=by
    rw[h2];ring
  _=(S.b.comp (X^2)+X*S.c.comp (X^2))^2:=by ring
lemma uCZF:S.UP.natDegree<=max (2*S.p.natDegree+wY) S.R.natDegree:=by
 unfold UP
 refine (natDegree_add_le _ _).trans (max_le_max ?_ le_rfl)
 refine natDegree_mul_le.trans ?_
 rw[ujX]
 have:=D.hPdeg
 omega
lemma minorExists (a b:Fin 3):
  ∃ M:Fld[X],
   S.p*M=D.Cj a*D.Bj b+D.Cj b*D.Bj a /\
   S.c*M=D.Pj a*D.Bj b+D.Pj b*D.Bj a /\
   S.b*M=D.Pj a*D.Cj b+D.Pj b*D.Cj a:=by
 have hsyz_a:=S.hsyz a
 have hsyz_b:=S.hsyz b
 set N:Fld[X]:=D.Cj a*D.Bj b+D.Cj b*D.Bj a
 have hpc:S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a)=S.c*N:=by
  have h1:=congrArg (· * D.Bj b) hsyz_a
  have h2:=congrArg (· * D.Bj a) hsyz_b
  have hadd:=congrArg₂ (· + ·) h1 h2
  simp only[zero_mul,add_zero] at hadd
  have hz1:=CharTwo.add_self_eq_zero (S.b*D.Bj a*D.Bj b)
  have hz2:=CharTwo.add_self_eq_zero (S.c*N)
  dsimp[N] at hz2 ⊢
  have hadd':=congrArg (·+S.c*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) hadd
  rw[zero_add] at hadd'
  linear_combination hadd' - hz1-hz2
 have hpb:S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a)=S.b*N:=by
  have h1:=congrArg (· * D.Cj b) hsyz_a
  have h2:=congrArg (· * D.Cj a) hsyz_b
  have hadd:=congrArg₂ (· + ·) h1 h2
  simp only[zero_mul,add_zero] at hadd
  have hz1:=CharTwo.add_self_eq_zero (S.c*D.Cj a*D.Cj b)
  have hz2:=CharTwo.add_self_eq_zero (S.b*N)
  dsimp[N] at hz2 ⊢
  have hadd':=congrArg (·+S.b*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) hadd
  rw[zero_add] at hadd'
  linear_combination hadd' - hz1-hz2
 have hp_dvd:S.p∣N:=uB7p S.hp S.hcop hpc hpb
 rcases hp_dvd with ⟨M,hM⟩
 refine ⟨M,hM.symm, ?_, ?_⟩
 ·apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.c*M)=S.c*(S.p*M):=by ring
   _=S.c*N:=by rw[<- hM]
   _=S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a):=hpc.symm
 ·apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.b*M)=S.b*(S.p*M):=by ring
   _=S.b*N:=by rw[<- hM]
   _=S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a):=hpb.symm
noncomputable def M21:Fld[X]:=Classical.choose (S.minorExists 2 1)
noncomputable def M20:Fld[X]:=Classical.choose (S.minorExists 2 0)
noncomputable def M10:Fld[X]:=Classical.choose (S.minorExists 1 0)
lemma u2d:S.p*S.M21=D.Cj 2*D.Bj 1+D.Cj 1*D.Bj 2:=(Classical.choose_spec (S.minorExists 2 1)).1
lemma uASL:S.c*S.M21=D.Pj 2*D.Bj 1+D.Pj 1*D.Bj 2:=(Classical.choose_spec (S.minorExists 2 1)).2.1
lemma uAR9:S.b*S.M21=D.Pj 2*D.Cj 1+D.Pj 1*D.Cj 2:=(Classical.choose_spec (S.minorExists 2 1)).2.2
lemma u5B:S.p*S.M20=D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2:=(Classical.choose_spec (S.minorExists 2 0)).1
lemma uAaD:S.c*S.M20=D.Pj 2*D.Bj 0+D.Pj 0*D.Bj 2:=(Classical.choose_spec (S.minorExists 2 0)).2.1
lemma uAZu:S.b*S.M20=D.Pj 2*D.Cj 0+D.Pj 0*D.Cj 2:=(Classical.choose_spec (S.minorExists 2 0)).2.2
lemma u5A:S.p*S.M10=D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1:=(Classical.choose_spec (S.minorExists 1 0)).1
lemma uASK:S.c*S.M10=D.Pj 1*D.Bj 0+D.Pj 0*D.Bj 1:=(Classical.choose_spec (S.minorExists 1 0)).2.1
lemma uAR8:S.b*S.M10=D.Pj 1*D.Cj 0+D.Pj 0*D.Cj 1:=(Classical.choose_spec (S.minorExists 1 0)).2.2
lemma uDzG:2*(S.p*S.M21).natDegree<=2*D.W_F-8*wY+1:=by
 rw[S.u2d]
 have hC2:=D.uu1 2;have hB1:=D.utJ 1
 have hC1:=D.uu1 1;have hB2:=D.utJ 2
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have ht1:2*(D.Cj 2*D.Bj 1).natDegree<=2*D.W_F-8*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 1);omega
 have ht2:2*(D.Cj 1*D.Bj 2).natDegree<=2*D.W_F-8*wY+1:=by
  by_cases hB2z:D.Bj 2=0
  ·simp[hB2z]
  ·have h5le:=D.uATV hB2z
   have:=natDegree_mul_le (p:=D.Cj 1) (q:=D.Bj 2);omega
 have hadd:=natDegree_add_le (D.Cj 2*D.Bj 1) (D.Cj 1*D.Bj 2)
 omega
lemma uDzF:2*(S.p*S.M20).natDegree<=2*D.W_F-6*wY+1:=by
 rw[S.u5B]
 have hC2:=D.uu1 2;have hB0:=D.utJ 0
 have hC0:=D.uu1 0;have hB2:=D.utJ 2
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have ht1:2*(D.Cj 2*D.Bj 0).natDegree<=2*D.W_F-6*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 0);omega
 have ht2:2*(D.Cj 0*D.Bj 2).natDegree<=2*D.W_F-6*wY+1:=by
  by_cases hB2z:D.Bj 2=0
  ·simp[hB2z]
  ·have h5le:=D.uATV hB2z
   have:=natDegree_mul_le (p:=D.Cj 0) (q:=D.Bj 2);omega
 have hadd:=natDegree_add_le (D.Cj 2*D.Bj 0) (D.Cj 0*D.Bj 2)
 omega
lemma uDzE:2*(S.p*S.M10).natDegree<=2*D.W_F-4*wY+1:=by
 rw[S.u5A]
 have hC1:=D.uu1 1;have hB0:=D.utJ 0
 have hC0:=D.uu1 0;have hB1:=D.utJ 1
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have h1:(D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1).natDegree <=
   max ((D.Cj 1).natDegree+(D.Bj 0).natDegree) ((D.Cj 0).natDegree+(D.Bj 1).natDegree):=
  (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have hle:(D.Cj 1).natDegree+(D.Bj 0).natDegree<=D.W_F-2*wY /\
   (D.Cj 0).natDegree+(D.Bj 1).natDegree<=D.W_F-2*wY:=by omega
 omega
lemma uCZD:(S.R*S.M21.comp (X^2)).natDegree<=2*D.W_F-7*wY+1:=by
 have hrew:S.R*S.M21.comp (X^2) =
   (S.b*S.M21).comp (X^2)+X*(S.c*S.M21).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[hrew]
 have hP2:=D.ulA 2;have hP1:=D.ulA 1
 have hC1:=D.uu1 1;have hC2:=D.uu1 2
 have hB1:=D.utJ 1;have hB2:=D.utJ 2
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have hbM:2*(S.b*S.M21).natDegree<=2*D.W_F-7*wY+1:=by
  rw[S.uAR9]
  have h1:=(natDegree_add_le (D.Pj 2*D.Cj 1) (D.Pj 1*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have hcM:2*(S.c*S.M21).natDegree<=2*D.W_F-7*wY:=by
  rw[S.uASL]
  have ht1:2*(D.Pj 2*D.Bj 1).natDegree<=2*D.W_F-7*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 1);omega
  have ht2:2*(D.Pj 1*D.Bj 2).natDegree<=2*D.W_F-7*wY:=by
   by_cases hB2z:D.Bj 2=0
   ·simp[hB2z]
   ·have h5le:=D.uATV hB2z
    have:=natDegree_mul_le (p:=D.Pj 1) (q:=D.Bj 2);omega
  have hadd:=natDegree_add_le (D.Pj 2*D.Bj 1) (D.Pj 1*D.Bj 2)
  omega
 have hle:=uAVZ (S.b*S.M21) (S.c*S.M21)
 split_ifs at hle<;>omega
lemma uCZC:(S.R*S.M20.comp (X^2)).natDegree<=2*D.W_F-5*wY+1:=by
 have hrew:S.R*S.M20.comp (X^2) =
   (S.b*S.M20).comp (X^2)+X*(S.c*S.M20).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[hrew]
 have hP2:=D.ulA 2;have hP0:=D.ulA 0
 have hC0:=D.uu1 0;have hC2:=D.uu1 2
 have hB0:=D.utJ 0;have hB2:=D.utJ 2
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have hbM:2*(S.b*S.M20).natDegree<=2*D.W_F-5*wY+1:=by
  rw[S.uAZu]
  have h1:=(natDegree_add_le (D.Pj 2*D.Cj 0) (D.Pj 0*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have hcM:2*(S.c*S.M20).natDegree<=2*D.W_F-5*wY:=by
  rw[S.uAaD]
  have ht1:2*(D.Pj 2*D.Bj 0).natDegree<=2*D.W_F-5*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 0);omega
  have ht2:2*(D.Pj 0*D.Bj 2).natDegree<=2*D.W_F-5*wY:=by
   by_cases hB2z:D.Bj 2=0
   ·simp[hB2z]
   ·have h5le:=D.uATV hB2z
    have:=natDegree_mul_le (p:=D.Pj 0) (q:=D.Bj 2);omega
  have hadd:=natDegree_add_le (D.Pj 2*D.Bj 0) (D.Pj 0*D.Bj 2)
  omega
 have hle:=uAVZ (S.b*S.M20) (S.c*S.M20)
 split_ifs at hle<;>omega
lemma uCZB:(S.R*S.M10.comp (X^2)).natDegree<=2*D.W_F-3*wY+1:=by
 have hrew:S.R*S.M10.comp (X^2) =
   (S.b*S.M10).comp (X^2)+X*(S.c*S.M10).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[hrew]
 have hP1:=D.ulA 1;have hP0:=D.ulA 0
 have hC0:=D.uu1 0;have hC1:=D.uu1 1
 have hB0:=D.utJ 0;have hB1:=D.utJ 1
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have hbM:2*(S.b*S.M10).natDegree<=2*D.W_F-3*wY+1:=by
  rw[S.uAR8]
  have h1:=(natDegree_add_le (D.Pj 1*D.Cj 0) (D.Pj 0*D.Cj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have hcM:2*(S.c*S.M10).natDegree<=2*D.W_F-3*wY:=by
  rw[S.uASK]
  have h1:=(natDegree_add_le (D.Pj 1*D.Bj 0) (D.Pj 0*D.Bj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have hle:=uAVZ (S.b*S.M10) (S.c*S.M10)
 split_ifs at hle<;>omega
noncomputable def H1:Fld[X]:=
 S.p.comp (X^2)^4*D.gj 0+S.p.comp (X^2)^2*S.R^2*D.gj 1+S.R^4*D.gj 2
noncomputable def Q2:Fld[X]:=S.M20^2+S.M21*S.M10
noncomputable def P0:Fld[X]:=S.p^4*S.M10+S.q^2*S.M21
theorem uARD:D.ResY=S.H1*(S.Q2.comp (X^2))^2:=by
 have hf0_eq:D.f0 =
   (C ((D.Pj 0).comp (X^2))+C ((D.Pj 1).comp (X^2))*X+C ((D.Pj 2).comp (X^2))*X^2).comp (X^2) +
   X*(C ((D.Bj 0).comp (X^2))+C ((D.Bj 1).comp (X^2))*X+C ((D.Bj 2).comp (X^2))*X^2).comp (X^2):=by
  rw[D.uwq,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
   add_comp,mul_comp,C_comp,X_comp,pow_comp]
  ring
 have hf1_eq:D.f1=(C (D.gj 0)+C (D.gj 1)*X+C (D.gj 2)*X^2).comp (X^2):=by
  rw[D.umE,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
   add_comp,mul_comp,C_comp,X_comp,pow_comp]
  ring
 haveI:CharP (RatFunc Fld) 2:=
  charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
 have hid:=uDhU
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.p S.c S.b S.M21 S.M20 S.M10 S.hp D.ucc
  (S.hsyz 0) (S.hsyz 1) (S.hsyz 2) S.u2d S.u5B S.u5A
 unfold ubN.ResY H1 Q2 R
 rw[hf0_eq,hf1_eq]
 exact hid
lemma uBRp:S.H1≠0:=by
 intro h0;apply D.ResY_ne_zero;rw[S.uARD,h0,zero_mul]
lemma ut9:S.Q2≠0:=by
 intro h0;apply D.ResY_ne_zero;rw[S.uARD,h0,zero_comp,zero_pow (by norm_num),mul_zero]
lemma uAnA:2*S.p.natDegree+S.Q2.natDegree<=2*D.W_F-6*wY:=by
 have heq:S.p^2*S.Q2=(S.p*S.M20)^2+(S.p*S.M21)*(S.p*S.M10):=by unfold Q2;ring
 have hdeg:(S.p^2*S.Q2).natDegree=2*S.p.natDegree+S.Q2.natDegree:=by
  rw[natDegree_mul (pow_ne_zero 2 S.hp) S.ut9,natDegree_pow]
 rw[<- hdeg,heq]
 have h20:=S.uDzF
 have h21:=S.uDzG
 have h10:=S.uDzE
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 refine (natDegree_add_le _ _).trans (max_le (natDegree_pow_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
noncomputable def D2:Fld[X]:=EuclideanDomain.gcd S.p S.q
noncomputable def D1:Fld[X]:=sqrtPoly S.D2
lemma uAnz:S.D2∣S.p:=EuclideanDomain.gcd_dvd_left S.p S.q
lemma uAQn:S.D2∣S.q:=EuclideanDomain.gcd_dvd_right S.p S.q
lemma uzu:S.D2≠0:=fun h0=> S.hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
lemma uAC8:S.D1≠0:=mt (uBOM S.D2).mp S.uzu
lemma D1_sq:S.D1^2=S.D2.comp (X^2):=uAPp S.D2
lemma uBRE:S.D1.natDegree=S.D2.natDegree:=uCZM S.D2
lemma uDAy:S.q.derivative=S.c^2:=by
 unfold q
 have hsq: ∀ f:Fld[X],(f^2).derivative=0:=fun f=> (uiP (f^2)).mpr ⟨f,rfl⟩
 rw[derivative_add,hsq S.b,zero_add,derivative_mul,derivative_X,one_mul,hsq S.c,mul_zero,add_zero]
lemma uAYg:IsCoprime S.D2 S.c:=by
 refine uAUT fun d hd_D2 hd_c=> ?_
 by_contra hnu
 have hd0:d≠0:=fun h0=> S.uzu (zero_dvd_iff.mp (h0 ▸ hd_D2))
 obtain ⟨π,hπ_irr,hπ_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnu hd0
 have hπ_p:π∣S.p:=hπ_dvd.trans (hd_D2.trans S.uAnz)
 have hπ_c:π∣S.c:=hπ_dvd.trans hd_c
 have hπ_q:π∣S.q:=hπ_dvd.trans (hd_D2.trans S.uAQn)
 have hπ_b2:π∣S.b^2:=by
  have hb2:S.b^2=S.q+X*S.c^2:=by
   unfold q;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[hb2]
  exact dvd_add hπ_q (dvd_mul_of_dvd_right (dvd_pow hπ_c (by norm_num)) X)
 have hπ_b:π∣S.b:=hπ_irr.prime.dvd_of_dvd_pow hπ_b2
 exact hπ_irr.not_isUnit (S.hcop π hπ_p hπ_c hπ_b)
lemma uBRF:IsCoprime S.D2 S.q.derivative:=by
 rw[S.uDAy];exact S.uAYg.pow_right
end ubh
namespace ubh
variable {D:ubN} (S:ubh D)
section
lemma uBRG:IsCoprime S.D2 (S.q/S.D2):=by
 refine uAUT fun d hd_D2 hd_qdiv=> ?_
 have hd_q':d∣S.q.derivative:=by
  have hd2_q:d^2∣S.q:=by
   rw[sq,<- EuclideanDomain.mul_div_cancel' S.uzu S.uAQn]
   exact mul_dvd_mul hd_D2 hd_qdiv
  rcases hd2_q with ⟨w,hw⟩
  have hsq:(d^2).derivative=0:=(uiP (d^2)).mpr ⟨d,rfl⟩
  rw[hw,derivative_mul,hsq,zero_mul,zero_add]
  exact dvd_mul_of_dvd_left ⟨d,sq d⟩ w.derivative
 exact S.uBRF.isUnit_of_dvd' hd_D2 hd_q'
lemma uB7n {a b:Fld[X]} (h:a^2∣b^2):a∣b:=
 uB7o h
lemma uAYf:S.D1∣S.R:=by
 apply uB7n
 rw[S.D1_sq,<- S.uABh]
 rcases S.uAQn with ⟨w,hw⟩
 exact ⟨w.comp (X^2),by rw[hw,mul_comp]⟩
lemma uBRD:IsCoprime S.D1 (S.c.comp (X^2)):=by
 rcases S.uAYg with ⟨u,v,huv⟩
 refine ⟨u.comp (X^2)*S.D1,v.comp (X^2), ?_⟩
 have hc:=congrArg (fun f:Fld[X]=> f.comp (X^2)) huv
 simp only[add_comp,mul_comp,one_comp] at hc
 rw[<- S.D1_sq] at hc
 calc
  u.comp (X^2)*S.D1*S.D1+v.comp (X^2)*S.c.comp (X^2)
   = u.comp (X^2)*S.D1^2+v.comp (X^2)*S.c.comp (X^2):=by ring
  _=1:=hc
noncomputable def U_eval (i:Idx):Fld:=
 S.p.eval (BinaryIRSProfile.domain i^2)*D.y i+S.R.eval (BinaryIRSProfile.domain i)
def isU0 (i:Idx):Prop:=S.U_eval i=0
lemma UP_eval_eq (i:Idx) (hi:i∈D.Az):
  S.UP.eval (BinaryIRSProfile.domain i)=S.U_eval i:=by
 unfold UP U_eval
 rw[eval_add,eval_mul,eval_comp,eval_pow,eval_X,D.hagree i hi]
lemma uAt9 (i:Idx) (hi:i∈D.Az) (hU:S.isU0 i):
  X-C (BinaryIRSProfile.domain i)∣S.UP:=by
 rw[dvd_iff_isRoot,IsRoot,S.UP_eval_eq i hi];exact hU
noncomputable def Ush (x0 y0:Fld):Fld[X]:=S.b+C x0*S.c+C y0*S.p
lemma Ush_eval (x0 y0:Fld):
  (S.Ush x0 y0).eval (x0^2)=S.p.eval (x0^2)*y0+S.R.eval x0:=by
 unfold Ush R
 simp only[eval_add,eval_mul,eval_C,eval_comp,eval_pow,eval_X]
 ring
noncomputable def M20sh (y0:Fld):Fld[X]:=S.M20+C (y0^2)*S.M21
noncomputable def M10sh (y0:Fld):Fld[X]:=S.M10+C (y0^4)*S.M21
lemma uBGC (x0 y0:Fld):
  (S.p*S.M21=D.A1sh x0 y0 2*D.Bsh y0 1+D.A1sh x0 y0 1*D.Bsh y0 2 /\
   S.c*S.M21=D.A0sh y0 2*D.Bsh y0 1+D.A0sh y0 1*D.Bsh y0 2 /\
   S.Ush x0 y0*S.M21=D.A0sh y0 2*D.A1sh x0 y0 1+D.A0sh y0 1*D.A1sh x0 y0 2) /\
  (S.p*S.M20sh y0=D.A1sh x0 y0 2*D.Bsh y0 0+D.A1sh x0 y0 0*D.Bsh y0 2 /\
   S.c*S.M20sh y0=D.A0sh y0 2*D.Bsh y0 0+D.A0sh y0 0*D.Bsh y0 2 /\
   S.Ush x0 y0*S.M20sh y0=D.A0sh y0 2*D.A1sh x0 y0 0+D.A0sh y0 0*D.A1sh x0 y0 2) /\
  (S.p*S.M10sh y0=D.A1sh x0 y0 1*D.Bsh y0 0+D.A1sh x0 y0 0*D.Bsh y0 1 /\
   S.c*S.M10sh y0=D.A0sh y0 1*D.Bsh y0 0+D.A0sh y0 0*D.Bsh y0 1 /\
   S.Ush x0 y0*S.M10sh y0=D.A0sh y0 1*D.A1sh x0 y0 0+D.A0sh y0 0*D.A1sh x0 y0 1):=
 uDLm S.p S.c S.b (C x0) (C y0) (C (y0^2)) (C (y0^4))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.M21 S.M20 S.M10
  S.u2d S.uASL S.uAR9 S.u5B S.uAaD S.uAZu S.u5A S.uASK S.uAR8
lemma uAkT {x0 y0 t0:Fld} {m:ℕ} {M:Fld[X]}
  (hp:(X-C t0)^m∣S.p*M) (hc:(X-C t0)^m∣S.c*M)
  (hu:(X-C t0)^m∣S.Ush x0 y0*M):(X-C t0)^m∣M:=by
 have hne:S.p.eval t0≠0\/S.c.eval t0≠0\/(S.Ush x0 y0).eval t0≠0:=by
  by_contra hall;push Not at hall
  have hdp:X-C t0∣S.p:=dvd_iff_isRoot.mpr hall.1
  have hdc:X-C t0∣S.c:=dvd_iff_isRoot.mpr hall.2.1
  have hdu:X-C t0∣S.Ush x0 y0:=dvd_iff_isRoot.mpr hall.2.2
  have hdb:X-C t0∣S.b:=by
   have hb_eq:S.b=S.Ush x0 y0+C x0*S.c+C y0*S.p:=by
    unfold Ush
    have z1:=CharTwo.add_self_eq_zero (C x0*S.c)
    have z2:=CharTwo.add_self_eq_zero (C y0*S.p)
    linear_combination -z1-z2
   rw[hb_eq];exact dvd_add (dvd_add hdu (dvd_mul_of_dvd_right hdc _)) (dvd_mul_of_dvd_right hdp _)
  have hu1:=S.hcop (X-C t0) hdp hdc hdb
  have hdeg:=natDegree_eq_zero_of_isUnit hu1
  rw[natDegree_X_sub_C] at hdeg;omega
 rcases hne with h | h | h
 ·exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hp
 ·exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hc
 ·exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hu
theorem uAUp (i:Idx):
  let t0:Fld:=BinaryIRSProfile.domain i^2
  let k:=D.k i
  ((X-C t0)^(2*k-4)∣S.M21 /\
   (X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.M20sh (D.y i) /\
   (X-C t0)^(if k<=1 then 0 else 2*k-2)∣S.M10sh (D.y i)) /\
  (¬ S.isU0 i ->
   (X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.M21 /\
   (X-C t0)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.M20sh (D.y i) /\
   (X-C t0)^(if k=0 then 0 else 2*k-1)∣S.M10sh (D.y i)):=by
 intro t0 k
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have hloc0:=D.upQ i 0
 have hloc1:=D.upQ i 1
 have hloc2:=D.upQ i 2
 have ⟨⟨hp21,hc21,hu21⟩,⟨hp20,hc20,hu20⟩,⟨hp10,hc10,hu10⟩⟩:=S.uBGC x0 y0
 have hU_cop: ¬ S.isU0 i -> ∀ m:ℕ,IsCoprime ((X-C t0)^m) (S.Ush x0 y0):=fun hU m=> by
  apply IsCoprime.pow_left
  have hne:(S.Ush x0 y0).eval t0≠0:=by rw[S.Ush_eval];exact hU
  exact (Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hne)
 have hmul_ord: ∀ {a b m:ℕ} {f g:Fld[X]},m<=a+b ->
   (X-C t0)^a∣f->(X-C t0)^b∣g->(X-C t0)^m∣f*g:=fun hle hf hg=>
  (pow_dvd_pow (X-C t0) hle).trans (by rw[pow_add];exact mul_dvd_mul hf hg)
 have hu21_d:(X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.Ush x0 y0*S.M21:=by
  rw[hu21];exact dvd_add (hmul_ord (by split_ifs<;>omega) hloc2.1 hloc1.2.1)
   (hmul_ord (by split_ifs<;>omega) hloc1.1 hloc2.2.1)
 have hu20_d:(X-C t0)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.Ush x0 y0*S.M20sh y0:=by
  rw[hu20];exact dvd_add (hmul_ord (by split_ifs<;>omega) hloc2.1 hloc0.2.1)
   (hmul_ord (by split_ifs<;>omega) hloc0.1 hloc2.2.1)
 have hu10_d:(X-C t0)^(if k=0 then 0 else 2*k-1)∣S.Ush x0 y0*S.M10sh y0:=by
  rw[hu10];exact dvd_add (hmul_ord (by split_ifs<;>omega) hloc1.1 hloc0.2.1)
   (hmul_ord (by split_ifs<;>omega) hloc0.1 hloc1.2.1)
 refine ⟨⟨?_, ?_, ?_⟩,fun hU=> ⟨(hU_cop hU _).dvd_of_dvd_mul_left hu21_d,
  (hU_cop hU _).dvd_of_dvd_mul_left hu20_d,(hU_cop hU _).dvd_of_dvd_mul_left hu10_d⟩⟩
 ·apply S.uAkT (x0:=x0) (y0:=y0)
  ·rw[hp21];exact dvd_add (hmul_ord (by omega) hloc2.2.1 hloc1.2.2) (hmul_ord (by omega) hloc1.2.1 hloc2.2.2)
  ·rw[hc21];exact dvd_add (hmul_ord (by omega) hloc2.1 hloc1.2.2) (hmul_ord (by omega) hloc1.1 hloc2.2.2)
  ·exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans hu21_d
 ·apply S.uAkT (x0:=x0) (y0:=y0)
  ·rw[hp20];exact dvd_add (hmul_ord (by split_ifs<;>omega) hloc2.2.1 hloc0.2.2)
    (hmul_ord (by split_ifs<;>omega) hloc0.2.1 hloc2.2.2)
  ·rw[hc20];exact dvd_add (hmul_ord (by split_ifs<;>omega) hloc2.1 hloc0.2.2)
    (hmul_ord (by split_ifs<;>omega) hloc0.1 hloc2.2.2)
  ·exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans hu20_d
 ·apply S.uAkT (x0:=x0) (y0:=y0)
  ·rw[hp10];exact dvd_add (hmul_ord (by split_ifs<;>omega) hloc1.2.1 hloc0.2.2)
    (hmul_ord (by split_ifs<;>omega) hloc0.2.1 hloc1.2.2)
  ·rw[hc10];exact dvd_add (hmul_ord (by split_ifs<;>omega) hloc1.1 hloc0.2.2)
    (hmul_ord (by split_ifs<;>omega) hloc0.1 hloc1.2.2)
  ·exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans hu10_d
lemma uAoh (y0:Fld):S.Q2=(S.M20sh y0)^2+S.M21*S.M10sh y0:=by
 unfold Q2 M20sh M10sh
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have hz:=CharTwo.add_self_eq_zero (C (y0^4)*S.M21^2)
 have hsq:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<- map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.M20^2+S.M21*S.M10
   = S.M20^2+2*S.M20*(C (y0^2)*S.M21)+C (y0^2)^2*S.M21^2 +
    S.M21*S.M10+C (y0^4)*S.M21^2:=by rw[h2,hsq];linear_combination -hz
  _=(S.M20+C (y0^2)*S.M21)^2+S.M21*(S.M10+C (y0^4)*S.M21):=by ring
lemma uAoG (y0:Fld):
  S.P0=S.p^4*S.M10sh y0+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by
 unfold P0 M10sh
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have hz:=CharTwo.add_self_eq_zero (C (y0^4)*S.p^4*S.M21)
 have hsq:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<- map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.p^4*S.M10+S.q^2*S.M21
   = S.p^4*S.M10+C (y0^4)*S.p^4*S.M21 +
    (S.q^2+2*S.q*(C (y0^2)*S.p^2)+C (y0^2)^2*S.p^4)*S.M21:=by
     rw[h2,hsq];linear_combination -hz
  _=S.p^4*(S.M10+C (y0^4)*S.M21)+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by ring
lemma uAkR (i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 4*D.k i-6)∣S.Q2:=by
 rw[S.uAoh (D.y i)]
 have ⟨h21,h20,h10⟩:=(S.uAUp i).1
 apply dvd_add
 ·refine (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6) <=
    2*(if D.k i<=1 then 0 else 2*D.k i-3) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i<=1 then 0 else 2*D.k i-3)=(if D.k i<=1 then 0 else 2*D.k i-3)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd h20 2
 ·refine (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6) <=
    (2*D.k i-4)+(if D.k i<=1 then 0 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul h21 h10
lemma uAWN (i:Idx) (hU: ¬ S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2)) ^
   (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)∣S.Q2:=by
 rw[S.uAoh (D.y i)]
 have ⟨h21,h20,h10⟩:=(S.uAUp i).2 hU
 apply dvd_add
 ·refine (pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4) <=
    2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) =
    (if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd h20 2
 ·refine (pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4) <=
    (if D.k i<=1 then 0 else 2*D.k i-3)+(if D.k i=0 then 0 else 2*D.k i-1) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul h21 h10
lemma uC8d (i:Idx) (hU:S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-2)∣S.P0:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 rw[S.uAoG y0]
 have ⟨h21,_,h10⟩:=(S.uAUp i).1
 have hqsh:X-C t0∣S.q+C (y0^2)*S.p^2:=by
  rw[dvd_iff_isRoot,IsRoot,eval_add,eval_mul,eval_C,eval_pow]
  have hqval:S.q.eval t0=S.R.eval x0^2:=by
   have h:=congrArg (Polynomial.eval x0) S.uABh
   simpa [eval_comp,eval_pow,eval_X] using h
  rw[hqval]
  have h2:(2:Fld)=0:=CharTwo.two_eq_zero
  calc
   S.R.eval x0^2+y0^2*S.p.eval t0^2
    = (S.p.eval t0*y0+S.R.eval x0)^2-2*(S.p.eval t0*y0)*S.R.eval x0:=by ring
   _=S.U_eval i^2:=by rw[h2];unfold U_eval;ring
   _=0:=by rw[hU];ring
 apply dvd_add
 ·exact dvd_mul_of_dvd_right h10 _
 ·exact (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 2*D.k i-2)<=2+(2*D.k i-4) by split_ifs<;>omega)).trans
   (by rw[pow_add];exact mul_dvd_mul (pow_dvd_pow_of_dvd hqsh 2) h21)
lemma uC8e (i:Idx) (hU: ¬ S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-3)∣S.P0:=by
 rw[S.uAoG (D.y i)]
 have ⟨h21,_,h10⟩:=(S.uAUp i).2 hU
 apply dvd_add
 ·exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by split_ifs<;>omega)).trans h10) _
 ·exact dvd_mul_of_dvd_right h21 _
noncomputable def n1U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=> D.k i=1/\S.isU0 i).card
noncomputable def n2U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=> D.k i=2/\S.isU0 i).card
noncomputable def n3U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=> 3<=D.k i/\S.isU0 i).card
noncomputable def ntU:ℕ:=by
 classical exact ∑ i:Idx,if S.isU0 i then D.k i-3 else 0
noncomputable def a1U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=> D.k i=1/\S.isU0 i).card
noncomputable def a2U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=> D.k i=2/\S.isU0 i).card
noncomputable def a3U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=> 3<=D.k i/\S.isU0 i).card
attribute [irreducible] n1U n2U n3U ntU a1U a2U a3U
lemma U_counts_ineqs:
  S.n1U<=D.n1/\S.n2U<=D.n2/\S.n3U<=D.n3/\S.ntU<=D.nt /\
  S.a1U<=S.n1U/\S.a2U<=S.n2U/\S.a3U<=S.n3U /\
  S.a1U<=D.a1/\S.a2U<=D.a2/\S.a3U<=D.a3 /\
  D.a1+S.n1U<=D.n1+S.a1U/\D.a2+S.n2U<=D.n2+S.a2U/\D.a3+S.n3U<=D.n3+S.a3U:=by
 classical
 have hsub: ∀ (U:Finset Idx) (hAU:D.Az ⊆ U) (p q:Idx->Prop) [DecidablePred p] [DecidablePred q],
   (D.Az.filter fun i=> p i/\q i).card<=(U.filter fun i=> p i/\q i).card /\
   (D.Az.filter fun i=> p i/\q i).card<=(D.Az.filter p).card /\
   (U.filter fun i=> p i/\q i).card<=(U.filter p).card /\
   (D.Az.filter p).card+(U.filter fun i=> p i/\q i).card <=
    (U.filter p).card+(D.Az.filter fun i=> p i/\q i).card:=by
  intro U hAU p q _ _
  have h1:(D.Az.filter fun i=> p i/\q i) ⊆ (U.filter fun i=> p i/\q i):=
   Finset.filter_subset_filter _ hAU
  have h2:(D.Az.filter fun i=> p i/\q i) ⊆ (D.Az.filter p):=fun i hi=> by
   simp only[Finset.mem_filter] at hi ⊢;exact ⟨hi.1,hi.2.1⟩
  have h3:(U.filter fun i=> p i/\q i) ⊆ (U.filter p):=fun i hi=> by
   simp only[Finset.mem_filter] at hi ⊢;exact ⟨hi.1,hi.2.1⟩
  have h4:(D.Az.filter p).card-(D.Az.filter fun i=> p i/\q i).card <=
    (U.filter p).card-(U.filter fun i=> p i/\q i).card:=by
   have hs1:(D.Az.filter p) \ (D.Az.filter fun i=> p i/\q i) ⊆
     (U.filter p) \ (U.filter fun i=> p i/\q i):=fun i hi=> by
    simp only[Finset.mem_sdiff,Finset.mem_filter] at hi ⊢
    exact ⟨⟨hAU hi.1.1,hi.1.2⟩,fun h=> hi.2 ⟨hi.1.1,h.2⟩⟩
   have hc:=Finset.card_le_card hs1
   rw[Finset.card_sdiff_of_subset h2,Finset.card_sdiff_of_subset h3] at hc
   exact hc
  have hc2:=Finset.card_le_card h2
  have hc3:=Finset.card_le_card h3
  exact ⟨Finset.card_le_card h1,hc2,hc3,by omega⟩
 have s1:=hsub Finset.univ (Finset.subset_univ _) (fun i=> D.k i=1) S.isU0
 have s2:=hsub Finset.univ (Finset.subset_univ _) (fun i=> D.k i=2) S.isU0
 have s3:=hsub Finset.univ (Finset.subset_univ _) (fun i=> 3<=D.k i) S.isU0
 have hnt:S.ntU<=D.nt:=by
  unfold ntU ubN.nt
  apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 unfold n1U n2U n3U a1U a2U a3U ubN.n1 ubN.n2 ubN.n3 ubN.a1 ubN.a2 ubN.a3
 refine ⟨?_, ?_, ?_,hnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·exact s1.2.2.1
 ·exact s2.2.2.1
 ·exact s3.2.2.1
 ·exact s1.1
 ·exact s2.1
 ·exact s3.1
 ·exact s1.2.1
 ·exact s2.2.1
 ·exact s3.2.1
 ·exact s1.2.2.2
 ·exact s2.2.2.2
 ·exact s3.2.2.2
end
section
lemma uARA:
  (D.n1-S.n1U)+(4*D.n2-2*S.n2U)+(8*D.n3-2*S.n3U)+4*D.nt<=S.Q2.natDegree:=by
 classical
 have hdvd: ∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i^2)) ^
    (if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))∣S.Q2:=fun i _=> by
  by_cases hU:S.isU0 i
  ·simp only[hU, ↓reduceIte];exact S.uAkR i
  ·simp only[hU, ↓reduceIte];exact S.uAWN i hU
 have hle:=utE Finset.univ (fun i:Idx=> BinaryIRSProfile.domain i^2)
  uAtb S.Q2 S.ut9 _ hdvd
 have hgen: ∀ S0:Finset Idx,
   (S0.filter fun i=> D.k i=1).card+4*(S0.filter fun i=> D.k i=2).card +
   8*(S0.filter fun i=> 3<=D.k i).card+4 * ∑ i∈S0,(D.k i-3) =
   (∑ i∈S0,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
   (S0.filter fun i=> D.k i=1/\S.isU0 i).card +
   2*(S0.filter fun i=> D.k i=2/\S.isU0 i).card +
   2*(S0.filter fun i=> 3<=D.k i/\S.isU0 i).card:=by
  intro S0
  have hL:(S0.filter fun i=> D.k i=1).card+4*(S0.filter fun i=> D.k i=2).card +
    8*(S0.filter fun i=> 3<=D.k i).card+4 * ∑ i∈S0,(D.k i-3) =
    ∑ i∈S0,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 4 else 0) +
     (if 3<=D.k i then 8 else 0)+4*(D.k i-3)):=by
   simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  have hR:(∑ i∈S0,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
    (S0.filter fun i=> D.k i=1/\S.isU0 i).card +
    2*(S0.filter fun i=> D.k i=2/\S.isU0 i).card +
    2*(S0.filter fun i=> 3<=D.k i/\S.isU0 i).card =
    ∑ i∈S0,((if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
      else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)) +
     (if D.k i=1/\S.isU0 i then 1 else 0)+(if D.k i=2/\S.isU0 i then 2 else 0) +
     (if 3<=D.k i/\S.isU0 i then 2 else 0)):=by
   simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  rw[hL,hR];apply Finset.sum_congr rfl;intro i _
  by_cases hU:S.isU0 i<;>simp only[hU,and_true,and_false, ↓reduceIte]<;>split_ifs<;>omega
 have heq:D.n1+4*D.n2+8*D.n3+4*D.nt =
   (∑ i:Idx,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
   S.n1U+2*S.n2U+2*S.n3U:=by
  unfold n1U n2U n3U ubN.n1 ubN.n2 ubN.n3 ubN.nt
  exact hgen Finset.univ
 have hi:=S.U_counts_ineqs
 have:=hi.1;have:=hi.2.1;have:=hi.2.2.1
 omega
end
end ubh
end ubY
end ProximityPrize.SubmissionBinaryLower
end
end
