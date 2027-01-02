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
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
private lemma lPr (d b:Idx->Fld) (q:ℕ) (M:q=1\/q=2)
    (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
    (I: ∀ z∈S,(P z).natDegree<=wY)
    (l: ∀ z∈S, ∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=d i+z^q*b i)
    (G: ∀ z∈S,ufs d b (Az z))
    (L:Finset Idx) (r:L.card=wY+1):
    (S.filter fun z=>L⊆Az z).card<=1048576:=by
 classical
 let x:=BinaryIRSProfile.domain
 let c:=Lagrange.interpolate L x d
 let a:=Lagrange.interpolate L x b
 have n:Set.InjOn x L:=x.injective.injOn
 have j:c.natDegree<=wY:=uzz.u4u
   (Lagrange.degree_interpolate_lt d n) r.le
 have k:a.natDegree<=wY:=uzz.u4u
   (Lagrange.degree_interpolate_lt b n) r.le
 have u: ∀ i∈L,c.eval (x i)=d i:=fun _ h=>Lagrange.eval_interpolate_at_node _ n h
 have w: ∀ i∈L,a.eval (x i)=b i:=fun _ h=>Lagrange.eval_interpolate_at_node _ n h
 let T:=S.filter fun z=>L⊆Az z
 let f (i:Idx):=T.filter fun z=>i∈Az z /\ ¬(c.eval (x i)=d i/\a.eval (x i)=b i)
 have A:T⊆(Finset.univ \ L).biUnion f:=by
   intro z t
   have J:=(Finset.mem_filter.mp t).1
   by_contra K
   apply G z J
   refine⟨c,a,j,k,?_⟩
   intro i B
   by_cases h:i∈L
   ·exact⟨u i h,w i h⟩
   by_contra E
   exact K (Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,h⟩,
     Finset.mem_filter.mpr ⟨t,B,E⟩⟩)
 have m (z:Fld) (t:z∈T):P z=c + Polynomial.C (z^q)*a:=by
   obtain⟨mem,sub⟩ := Finset.mem_filter.mp t
   apply sub_eq_zero.mp
   apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s:=L) (v:=x) n
   · have h:=natDegree_sub_le_of_le (I z mem)
       ((natDegree_add_le _ _).trans (max_le j ((natDegree_C_mul_le (z^q) a).trans k)))
     exact lt_of_le_of_lt (degree_le_natDegree (p:=P z-(c+Polynomial.C (z^q)*a))) (by exact_mod_cast h.trans_lt (by omega:wY < L.card))
   intro i B
   rw[eval_sub,eval_add,eval_mul,eval_C,u i B,w i B]
   exact sub_eq_zero.mpr ((l z mem i).mp (sub B))
 have g (i:Idx) (z:Fld) (t:z∈f i):
     z^q * (a.eval (x i)-b i)=d i-c.eval (x i)/\a.eval (x i)-b i≠0:=by
   obtain⟨ht,B,jR⟩ := Finset.mem_filter.mp t
   have e:=(l z (Finset.mem_filter.mp ht).1 i).mp B
   change (P z).eval (x i)=_ at e
   rw[m z ht,eval_add,eval_mul,eval_C] at e
   have H:z^q * (a.eval (x i)-b i)=d i-c.eval (x i):=by
     linear_combination e
   refine⟨H,fun h=>jR ⟨?_,sub_eq_zero.mp h⟩⟩
   rw[h,mul_zero] at H
   exact(sub_eq_zero.mp H.symm).symm
 have D (i:Idx):(f i).card<=1:=by
   apply Finset.card_le_one.mpr
   intro z t y N
   have h:=g i z t
   have o:=mul_right_cancel₀ h.2 (h.1.trans (g i y N).1.symm)
   rcases M with rfl | rfl
   ·simpa using o
   exact frobenius_inj Fld 2 (by simpa [frobenius_def] using o)
 refine(Finset.card_le_card A).trans (Finset.card_biUnion_le.trans
   ((Finset.sum_le_sum (fun i _=>D i)).trans ?_))
 rw[Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ _),
     Finset.card_univ,BinaryIRSProfile.card_index,r]
 decide
lemma lRZ {R:Tri} (p:Irreducible R) (u:1<=R.natDegree)
  (b d:ℕ) (k:b=1\/b=2) (o:ah1 0 b 1 d R)
  (c e:Idx->Fld) (f:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (D: ∀ z∈f,(P z).natDegree<=wY)
  (n: ∀ z∈f,triEval R z (P z)=0)
  (g: ∀ z∈f,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=c i+z^b*e i)
  (t: ∀ z∈f,ufs c e (Az z))
  (G:wY+1<=(urs.bsx R BinaryIRSProfile.domain (linePow c e b)).card):
  f.card<=N*d:=by
 classical
 have w:yzd R 1<=d:=by
  unfold Fe.YZ.uiM
  apply Finset.sup_le
  intro j H
  have A:R.coeff j≠0:=mem_support_iff.mp H
  have x:Polynomial.Bivariate.degreeX (R.coeff j)+b*j<=d:=by
   unfold Polynomial.Bivariate.degreeX
   obtain⟨a₀,ha₀⟩:=Polynomial.support_nonempty.mpr A
   have I:b*j<=d:=by
    have B:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha₀)
    have J:=o a₀ j ((R.coeff j).coeff a₀).natDegree B
    omega
   have C:(R.coeff j).support.sup (fun a=>((R.coeff j).coeff a).natDegree)<=d-b*j:=by
    apply Finset.sup_le
    intro a E
    have B:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp E)
    have J:=o a j ((R.coeff j).coeff a).natDegree B
    omega
   omega
  rcases k with rfl | rfl<;>omega
 have K:1<=d:=by
  have L:=Fe.YZ.ukg R 1 R.natDegree (leadingCoeff_ne_zero.mpr p.ne_zero)
  omega
 obtain⟨Λs,hΛsub,hΛcard⟩:=Finset.exists_subset_card_eq G
 have m:f⊆Λs.biUnion (fun i=>f.filter fun z=>i ∉ Az z) ∪
   f.filter fun z=>Λs⊆Az z:=by
  intro z v
  by_cases l:Λs⊆Az z
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨v,l⟩)
  ·apply Finset.mem_union_left
   rw[Finset.not_subset] at l
   obtain⟨i,y,hiA⟩:=l
   exact Finset.mem_biUnion.mpr ⟨i,y,Finset.mem_filter.mpr ⟨v,hiA⟩⟩
 have s: ∀ i∈Λs,(f.filter fun z=>i ∉ Az z).card<=d:=by
  intro i y
  have r:Da R (BinaryIRSProfile.domain i) (linePow c e b i)=R.natDegree:=
   (Finset.mem_filter.mp (hΛsub y)).2
  exact(lkB BinaryIRSProfile.domain (linePow c e b) p u i
   r f P Az n (fun z v h=>(g z v i).mpr (by rwa [udz] at h))).trans w
 have q:=lPr c e b k f P Az D g t Λs hΛcard
 calc
  f.card<=_:=Finset.card_le_card m
  _<=(Λs.biUnion (fun i=>f.filter fun z=>i ∉ Az z)).card +
     (f.filter fun z=>Λs⊆Az z).card:=Finset.card_union_le _ _
  _<=(∑ i∈Λs,(f.filter fun z=>i ∉ Az z).card)+1048576:=
     Nat.add_le_add Finset.card_biUnion_le q
  _<=(∑ _i∈Λs,d)+1048576:=Nat.add_le_add_right (Finset.sum_le_sum s) _
  _<=N*d:=by rw[Finset.sum_const,smul_eq_mul,hΛcard];unfold wY N;omega
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma ley (h w g e Δ c β₀ a d:ℤ)
  (J:a<=h) (t:1<=a) (K:0<=Δ) (B:0<=β₀)
  (s:h*(A-β₀)<=g)
  (r:8*(wY:ℤ)*c*a^2 +
   16*(wY:ℤ)*((A:ℤ)-wY+β₀)*a+((wY:ℤ)+2)^2 <=
   64*(wY:ℤ)*d*a^2)
  (C:(4*w-((A:ℤ)+4*Δ+1))^2+((wY:ℤ)+2)*(4*w-((A:ℤ)+4*Δ+1)) <=
   2*(wY:ℤ)*(8*e-2*g+c*h^2)):
  2*h*w-h^2*(wY:ℤ)-e<=d*h^2+2*Δ*h:=by
 let D:ℤ:=(wY:ℤ)
 let b:ℤ:=(A:ℤ)+4*Δ+1
 have H:0<=(8*(w-h*D)-(2*b-D-2))^2:=sq_nonneg _
 have G:4*((4*w-b)^2+(D+2)*(4*w-b)) =
   64*D*(2*h*w-h^2*D)+(8*(w-h*D)-(2*b-D-2))^2 -
    (D+2)^2-16*D*(2*b-D-2)*h:=by ring
 have E:(0:ℤ)<D:=by dsimp[D,wY];norm_num
 have l:64*D*(2*h*w-h^2*D-e) <=
   8*D*c*h^2+16*D*((A:ℤ)-D+β₀+8*Δ)*h+(D+2)^2:=by
  have I:4*((4*w-b)^2+(D+2)*(4*w-b)) <=
    8*D*(8*e-2*g+c*h^2):=by
   dsimp[D,b];linarith
  have p:2*b-D-2=2*(A:ℤ)-D+8*Δ:=by dsimp[b];ring
  have u:16*D*(h*(A-β₀))<=16*D*g:=
   mul_le_mul_of_nonneg_left s (by positivity)
  nlinarith only[G,H,I,p,u]
 have f:0<a:=by omega
 have k:0<h:=by omega
 have y:a*h<=h^2:=by nlinarith
 have j:a^2<=h^2:=by nlinarith
 have q:8*D*c*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2 <=
   64*D*d*h^2:=by
  have x:(8*D*c*a^2+16*D*((A:ℤ)-D+β₀)*a+(D+2)^2)*h^2 <=
    (64*D*d*a^2)*h^2:=
   mul_le_mul_of_nonneg_right r (sq_nonneg h)
  have o:0<=16*D*((A:ℤ)-D+β₀):=by
   have:(0:ℤ)<=(A:ℤ)-D:=by dsimp[D,A,wY];norm_num
   nlinarith
  have m:(16*D*((A:ℤ)-D+β₀)*h)*a^2 <=
    (16*D*((A:ℤ)-D+β₀)*a)*h^2:=by
   calc
    (16*D*((A:ℤ)-D+β₀)*h)*a^2
     = (16*D*((A:ℤ)-D+β₀))*(a*h)*a:=by ring
    _<=(16*D*((A:ℤ)-D+β₀))*(a*h)*h:=
      mul_le_mul_of_nonneg_left J (mul_nonneg o (mul_nonneg f.le k.le))
    _=(16*D*((A:ℤ)-D+β₀)*a)*h^2:=by ring
  have n:(D+2)^2*a^2<=(D+2)^2*h^2:=
   mul_le_mul_of_nonneg_left j (sq_nonneg _)
  have z:(8*D*c*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2)*a^2 <=
    (64*D*d*h^2)*a^2:=by nlinarith only[x,m,n]
  exact le_of_mul_le_mul_right z (pow_pos f 2)
 have v:64*D*(2*h*w-h^2*D-e)<=64*D*(d*h^2+2*Δ*h):=by
  nlinarith only[l,q]
 exact le_of_mul_le_mul_left v (by positivity)
lemma hHS (h J c m a b:ℕ) (e:0<a)
  (f:J*c<=a*(b*h^2))
  (d:a*m<=(a+J)*c):m<=c+b*h^2:=by
 by_contra k
 have j:c+b*h^2+1<=m:=by omega
 have g:=Nat.mul_le_mul_left a j
 nlinarith only[d,f,g,e]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma hE6 (e f:Idx->Fld) (d:ℕ) (t:d=1\/d=2)
  {R:Tri} (s:Irreducible R) (wt:1<=R.natDegree)
  {x:Finset Fld} {P:Fld->Fld[X]} {Az:Fld->Finset Idx}
  (hP: ∀ z∈x,(P z).natDegree<=wY)
  (D: ∀ z∈x,triEval R z (P z)=0)
  (I: ∀ z∈x,A<=(Az z).card)
  (E: ∀ z∈x,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=e i+z^d*f i)
  (Δ_max:ℕ)
  (r: ∀ z∈x,
   ((wd R wY:ℤ) - ∑ i∈Az z,(Da R (BinaryIRSProfile.domain i) (linePow e f d i):ℤ)) +
    ((Az z).card-(A:ℤ))<=Δ_max)
  (c:ℕ) (n:1<=c)
  (wx:A+4*Δ_max+1<=4*wd R wY)
  (wf: ∀ i,4*Da R (BinaryIRSProfile.domain i) (linePow e f d i)-1 <=
   c+(4*wd R wY-(A+4*Δ_max+1))/wY)
  (wl:(c+(4*wd R wY-(A+4*Δ_max+1))/wY) *
   (∑ i,(4*Da R (BinaryIRSProfile.domain i) (linePow e f d i)-1) *
      (4*Da R (BinaryIRSProfile.domain i) (linePow e f d i)-1+1)/2) <
   c*unz.aPH (4*wd R wY-(A+4*Δ_max+1)))
  (hF:((4*wd R wY-(A+4*Δ_max+1))/wY+R.natDegree)*(4*wd R wY) <
   Fintype.card Fld):
  let J:=(4*wd R wY-(A+4*Δ_max+1))/wY
  x.card<=J*yzd R 1+R.natDegree*(d*(c+J-1)):=by
 classical
 let w:=wd R wY
 let m:=A+4*Δ_max+1
 let W:=4*w-m
 let J:=W/wY
 let μ:Idx->ℕ:=fun i=>Da R (BinaryIRSProfile.domain i) (linePow e f d i)
 have G:R≠0:=s.ne_zero
 let p:=dhg.fQa (fun i=>4*μ i-1) W c wf n
 have o:Fintype.card (cyN.bGi p)<Fintype.card (cyN.VarIndex p):=by
  have q:=dhg.lkz p
  have h2:c*unz.aPH W<=Fintype.card (cyN.VarIndex p):=
   dhg.lkI (fun i=>4*μ i-1) W c wf n
  change Fintype.card (cyN.bGi p)<=(c+J)*(∑ i,(4*μ i-1)*(4*μ i-1+1)/2) at q
  dsimp only[J,W,m,w,μ] at q h2
  omega
 obtain⟨Ψ₀,hΨ₀0,hvan₀,hcaps₀⟩:=cyN.lNs o BinaryIRSProfile.domain e f
 change ∀ j a,((Ψ₀.coeff j).coeff a)≠0 ->
  j<J+1/\a+wY*j<W+1/\((Ψ₀.coeff j).coeff a).natDegree+j<c+J at hcaps₀
 let Ψ:Tri:=if d=1 then Ψ₀ else bse Ψ₀
 have h:Function.Injective ((Polynomial.expand Fld 2).toRingHom:Fld[X]->Fld[X]):=
  Polynomial.expand_injective (by norm_num)
 have u:Ψ≠0:=by
  dsimp[Ψ];split_ifs
  ·exact hΨ₀0
  ·exact(Polynomial.map_ne_zero_iff (Polynomial.map_injective _ h)).mpr hΨ₀0
 have U: ∀ i,ahY Ψ (BinaryIRSProfile.domain i) (linePow e f d i) (4*μ i-1):=by
  intro i
  rcases t with rfl | rfl
  ·simp only[Ψ, ↓reduceIte,hyZ]
   exact fun a b H=>hvan₀ i a b H
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num, ↓reduceIte]
   have q:ahY Ψ₀ (BinaryIRSProfile.domain i) (u3e.ceG e f i) (4*μ i-1):=
    fun a b H=>hvan₀ i a b H
   have S:bse Ψ₀≠0:=by simpa [Ψ] using u
   rw[aOZ S]
   rw[aOZ hΨ₀0] at q
   have wn:(ad8 Ψ₀ (BinaryIRSProfile.domain i) (u3e.ceG e f i)).map
     (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom) =
     ad8 (bse Ψ₀) (BinaryIRSProfile.domain i) (linePow e f 2 i):=by
    change (Polynomial.Bivariate.shift Ψ₀ (Polynomial.C (BinaryIRSProfile.domain i))
     (u3e.ceG e f i)).map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)=_
    rw[fRb]
    have hx:(Polynomial.expand Fld 2).toRingHom (Polynomial.C (BinaryIRSProfile.domain i)) =
      Polynomial.C (BinaryIRSProfile.domain i):=by simp
    have hy:(Polynomial.expand Fld 2).toRingHom (u3e.ceG e f i)=linePow e f 2 i:=by
     simpa [hyZ] using flA e f 1 i
    rw[hx,hy];rfl
   have ht:=fUq (Polynomial.expand Fld 2).toRingHom h
    (ad8 Ψ₀ (BinaryIRSProfile.domain i) (u3e.ceG e f i))
    ((u4k _ _ _).not.mpr hΨ₀0)
   rw[wn] at ht
   change 4*μ i-1<=Da (bse Ψ₀) _ _
   change Da (bse Ψ₀) _ _=Da Ψ₀ _ _ at ht
   rw[ht];exact q
 have wu:wd Ψ wY<=W:=by
  have v:wd Ψ₀ wY<=W:=by
   have:=Fe.Gl.mfA Ψ₀ wY (W+1) hΨ₀0
    (fun j a ha=>(hcaps₀ j a ha).2.1)
   omega
  dsimp[Ψ];split_ifs
  ·exact v
  ·change wd (Ψ₀.map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)) wY<=W
   rwa [hUt _ h]
 have wg:Ψ.natDegree<=J:=by
  have v:Ψ₀.natDegree<=J:=by
   rw[natDegree_le_iff_coeff_eq_zero]
   intro j hj;by_contra N
   have ha:=(hcaps₀ j (Ψ₀.coeff j).natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr N)).1
   omega
  dsimp[Ψ];split_ifs
  ·exact v
  ·exact natDegree_map_le.trans v
 have we: ∀ j a,((Ψ.coeff j).coeff a).natDegree<=d*(c+J-1):=by
  intro j a
  rcases t with rfl | rfl
  ·simp only[Ψ, ↓reduceIte,one_mul]
   by_cases v:(Ψ₀.coeff j).coeff a=0
   ·simp[v]
   ·have:=(hcaps₀ j a v).2.2;omega
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num, ↓reduceIte]
   have B:((bse Ψ₀).coeff j).coeff a=Polynomial.expand Fld 2 ((Ψ₀.coeff j).coeff a):=by
    simp[bse,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
   rw[B]
   by_cases v:(Ψ₀.coeff j).coeff a=0
   ·simp[v]
   ·rw[Polynomial.natDegree_expand]
    have:=(hcaps₀ j a v).2.2
    omega
 obtain⟨a,Ψ',hndvd,hΨeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) u s
 have y:R^a≠0:=pow_ne_zero a G
 have k:Ψ'≠0:=by rintro rfl;exact u (by rw[hΨeq,mul_zero])
 have wr:wd Ψ wY=a*w+wd Ψ' wY:=by
  rw[hΨeq,Fe.Gl.uwM _ _ _ y k,
   fwS R G]
 have wk:a<4:=by
  have wv:0<4*w:=by omega
  have:a*w<4*w:=by omega
  exact Nat.lt_of_mul_lt_mul_right this
 have O:wd Ψ' wY+a*w+m<=4*w:=by omega
 have K:Ψ'.natDegree<=J:=by
  have:Ψ.natDegree=(R^a).natDegree+Ψ'.natDegree:=by rw[hΨeq,natDegree_mul y k]
  omega
 have wa: ∀ j g,((Ψ'.coeff j).coeff g).natDegree<=d*(c+J-1):=by
  have wc:yzd Ψ 0<=d*(c+J-1):=by
   unfold Fe.YZ.uiM
   apply Finset.sup_le
   intro j _
   simp only[Nat.zero_mul,add_zero]
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le
   intro g _
   exact we j g
  have wb:yzd Ψ 0=yzd (R^a) 0+yzd Ψ' 0:=by
   rw[hΨeq,Fe.YZ.hUD _ _ 0 y k]
  intro j g
  by_cases hj:Ψ'.coeff j=0
  ·simp[hj]
  ·have q:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (Ψ'.coeff j) g
   have h2:=Fe.YZ.ukg Ψ' 0 j hj
   omega
 have L: ∀ z∈x,triEval Ψ' z (P z)=0:=by
  intro z Q
  by_contra N
  have M: ∀ i∈Az z,4*μ i-1-a*μ i <=
    (triEval Ψ' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro i hi
   have q:=l7R y k (BinaryIRSProfile.domain i) (linePow e f d i) _
    (hΨeq ▸ U i)
   rw[dig G] at q
   exact dh9 Ψ' (BinaryIRSProfile.domain i) z (linePow e f d i) (P z) _
    q (by rw[udz];exact E z Q i hi) N
  have V: ∑ i∈Az z,(4*μ i-1-a*μ i)<=wd Ψ' wY:=
   (Finset.sum_le_sum M).trans ((uzU _ _ (Az z)).trans
    (hBN Ψ' z (P z) wY (hP z Q)))
  have l: ∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i)<=wd Ψ' wY:=by
   have q: ∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i) <=
     ∑ i∈Az z,((4*μ i-1-a*μ i:ℕ):ℤ):=
    Finset.sum_le_sum fun i _=>by
     have:=dhg.mKf (4*μ i) (a*μ i);push_cast at this;exact this
   exact q.trans (by exact_mod_cast V)
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib] at l
  simp only[Finset.sum_const,nsmul_eq_mul,mul_one,<- Finset.mul_sum] at l
  have ww:(A:ℤ)<=(Az z).card:=by exact_mod_cast I z Q
  have F:((wd Ψ' wY:ℕ):ℤ)+a*w+(A+4*Δ_max+1)<=4*w:=by
   exact_mod_cast O
  have ws:(a:ℤ)+1<=4:=by exact_mod_cast wk
  have wm:=r z Q
  have wo:0<=(3-(a:ℤ))*((Az z).card-(A:ℤ)):=
   mul_nonneg (by omega) (by linarith)
  have wp:0<=(4-(a:ℤ))*((Δ_max:ℤ)-((w:ℤ) - ∑ i∈Az z,(μ i:ℤ)+((Az z).card-(A:ℤ)))):=
   mul_nonneg (by omega) (by linarith)
  have wq:0<=(a:ℤ)*(Δ_max:ℤ):=by positivity
  linarith only[l,F,wo,wp,wq]
 have wj: ∀ j,(R.coeff j).natDegree<=4*w:=fun j=>
  (uoN.u32 R wY j).trans (by dsimp only[w];omega)
 have wi: ∀ j,(Ψ'.coeff j).natDegree<=4*w:=fun j=>
  (uoN.u32 Ψ' wY j).trans (by omega)
 have wh:(Ψ'.natDegree+R.natDegree)*(4*w)<Fintype.card Fld:=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by dsimp only[J,W,m,w] at K;omega)) hF
 have T:=uoN.ed5 R Ψ' s (by omega) hndvd
  (yzd R 1) (d*(c+J-1)) (4*w)
  (fun j g=>uoN.eek R j g) wa wj wi wh x P
  (fun z Q=>⟨D z Q,L z Q⟩)
 calc
  x.card<=Ψ'.natDegree*yzd R 1+R.natDegree*(d*(c+J-1)):=T
  _<=J*yzd R 1+R.natDegree*(d*(c+J-1)):=by gcongr
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma mLc (R:Tri) (c:Irreducible R) (x:1<=R.natDegree)
  (w q d C:ℕ) (s:q*R.natDegree<=d) (A:0<C)
  (p:wd R wY<=w) (n:ah1 0 q 1 d R)
  (y:Idx->Fld[X]) (i:Idx) (H:(y i).natDegree<=q)
  (S:Finset Fld) (P:Fld->Fld[X]) (a:Fld->Finset Idx) (τ:Fld->ℕ)
  (B: ∀ z∈S,(P z).natDegree<=wY)
  (f: ∀ z∈S,triEval R z (P z)=0)
  (g: ∀ z∈S,axs R (P z) z≠0)
  (t: ∀ z∈S,∀ j∈a z,1<=Da R (BinaryIRSProfile.domain j) (y j))
  (k: ∀ z∈S,∀ j∈a z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (m: ∀ z∈S,(P z).eval (BinaryIRSProfile.domain i)≠(y i).eval z)
  (u: ∀ z∈S,2*(τ z:ℤ)*axu R BinaryIRSProfile.domain y (a z) w wY<=C):
  ∑ z∈S,τ z*Da R (BinaryIRSProfile.domain i) (y i)^2 <=
   C*R.natDegree^2*(2*d+1):=by
 classical
 let h:=R.natDegree
 let μ:=Da R (BinaryIRSProfile.domain i) (y i)
 change∑z∈S,τ z*μ^2<=C*h^2*(2*d+1)
 by_cases l:μ=0
 ·simp[l]
 have b:0<μ:=Nat.pos_of_ne_zero l
 have e:μ<=h:=uy0 c x (BinaryIRSProfile.domain i) (y i)
 have r:q*μ<=d:=(Nat.mul_le_mul_left q e).trans s
 obtain⟨ν,R'',_,hR0,hu⟩:=hEe.lNw R c x (BinaryIRSProfile.domain i) (y i)
 let E:=u9o.ccP h d μ
 have D:=u9o.cpz R c wY w q d (2*h-μ) E (2*h) (C*μ) ν
  p n BinaryIRSProfile.domain y i H R'' hR0 hu e r (by omega) (Nat.succ_pos _)
  (Nat.mul_pos A b) (by omega) (u9o.leading h d μ (by omega) b e)
  S P a (fun z=>τ z*μ^2) B f g t k m (fun z I=> ?_)
 ·have o:μ*E<=2*h*d+h:=by
   have v:=Nat.mul_div_le (2*h*d) μ
   unfold E u9o.ccP
   rw[Nat.mul_add,Nat.mul_one]
   omega
  calc
   ∑ z∈S,τ z*μ^2<=h*(C*μ)*E:=D
   _=C*h*(μ*E):=by ring
   _<=C*h*(2*h*d+h):=Nat.mul_le_mul_left _ o
   _=C*h^2*(2*d+1):=by ring
 ·have v:((2*h:ℕ):ℤ)-(2*h-μ:ℕ)=μ:=by
   rw[Nat.cast_sub (by omega:μ<=2*h)];omega
  rw[v]
  have G:=mul_le_mul_of_nonneg_right (u z I) (show 0<=(μ:ℤ)^2 by positivity)
  push_cast;nlinarith only[G]
set_option maxHeartbeats 1600000
lemma iWY (R:Tri) (k:Irreducible R) (O:1<=R.natDegree)
  (w q d C:ℕ) (x:q*R.natDegree<=d) (K:0<C)
  (u:wd R wY<=w) (p:ah1 0 q 1 d R)
  (y:Idx->Fld[X]) (V: ∀ j,(y j).natDegree<=q) (i:Idx)
  (S:Finset Fld) (P:Fld->Fld[X]) (b:Fld->Finset Idx) (τ:Fld->ℕ)
  (M: ∀ z∈S,(P z).natDegree<=wY)
  (e: ∀ z∈S,triEval R z (P z)=0)
  (f: ∀ z∈S,axs R (P z) z≠0)
  (D: ∀ z∈S,∀ j∈b z,1<=Da R (BinaryIRSProfile.domain j) (y j))
  (g: ∀ z∈S,∀ j∈b z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (Q: ∀ z∈S,i∈b z)
  (H: ∀ z∈S,2*(τ z:ℤ)*axu R BinaryIRSProfile.domain y (b z) w wY<=C):
  ∑ z∈S,τ z*(R.natDegree-Da R (BinaryIRSProfile.domain i) (y i))^2 <=
   C*R.natDegree^2*(2*d+1):=by
 classical
 let h:=R.natDegree
 let μ:=Da R (BinaryIRSProfile.domain i) (y i)
 change∑z∈S,τ z*(h-μ)^2<=C*h^2*(2*d+1)
 have r:μ<=h:=uy0 k O (BinaryIRSProfile.domain i) (y i)
 by_cases m:μ=h
 ·simp[m]
 have c:μ<h:=by omega
 let σ:Idx->ℕ:=fun j=>if j=i then 2*h else 0
 let U:=h+μ
 let E:=2*h*d/(h-μ)+1
 have l:2*h*d<(h-μ)*E:=Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt c)
 have v:q*(2*h)<E:=by
  have J:0<h-μ:=by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=h-μ)
  calc
   (h-μ)*(q*(2*h))<=h*(q*(2*h)):=Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   _=2*h*(q*h):=by ring
   _<=2*h*d:=Nat.mul_le_mul_left _ x
   _ < (h-μ)*E:=l
 have G: ∀ j,q*σ j<E:=by
  intro j;by_cases t:j=i
  ·simpa [σ,t] using v
  ·simp only[σ,if_neg t,Nat.mul_zero];exact Nat.succ_pos _
 have n:(∑ j,urO.aBG q d E (σ j) (Da R (BinaryIRSProfile.domain j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have s:(∑ j,urO.aBG q d E (σ j) (Da R (BinaryIRSProfile.domain j) (y j))) =
    urO.aBG q d E (2*h) μ:=by
   have B: ∀ j,urO.aBG q d E (σ j) (Da R (BinaryIRSProfile.domain j) (y j)) =
     if j=i then urO.aBG q d E (2*h) μ else 0:=by
    intro j;by_cases t:j=i<;>simp[σ,t,μ,urO.aBG]
   simp_rw[B];simp
  rw[s]
  have s:2*(h:ℤ)*d<((h:ℤ)-μ)*E:=by exact_mod_cast (show 2*(h:ℤ)*d<((h:ℤ)-μ)*E from by
    zify [c.le] at l
    exact l)
  unfold urO.aBG
  have J:0<(h:ℤ):=by omega
  unfold U
  push_cast
  nlinarith only[mul_lt_mul_of_pos_left s J,show 0<=(q:ℤ)*μ*h^2 by positivity]
 have I: ∀ z∈S,umQ.a66 σ (b z) U=(h-μ:ℕ):=by
  intro z o
  have T: ∑ j∈b z,σ j=2*h:=by simp[σ,Q z o]
  have A: ∑ j∈b z,(σ j:ℤ)=2*h:=by exact_mod_cast T
  unfold umQ.a66
  rw[A,Nat.cast_sub r];dsimp[U];push_cast;ring
 have N:=umQ.cpz R k wY w q d U E (C*(h-μ)) u p
  BinaryIRSProfile.domain y V σ (by dsimp[U,h];omega) (Nat.succ_pos _)
  (Nat.mul_pos K (Nat.sub_pos_of_lt c)) G n S P b
  (fun z=>τ z*(h-μ)^2) M e f D g (fun z o=> ?_) (fun z o=> ?_)
 ·have L:(h-μ)*E<=2*h*d+h:=by
   have s:=Nat.mul_div_le (2*h*d) (h-μ)
   unfold E
   rw[Nat.mul_add,Nat.mul_one]
   omega
  calc
   ∑ z∈S,τ z*(h-μ)^2<=h*(C*(h-μ))*E:=N
   _=C*h*((h-μ)*E):=by ring
   _<=C*h*(2*h*d+h):=Nat.mul_le_mul_left _ L
   _=C*h^2*(2*d+1):=by ring
 ·rw[I z o];exact_mod_cast Nat.sub_pos_of_lt c
 ·rw[I z o]
  have B:=mul_le_mul_of_nonneg_right (H z o)
   (show 0<=((h-μ:ℕ):ℤ)^2 by positivity)
  push_cast;nlinarith only[B]
lemma iO9 (R:Tri) (o:Irreducible R) (J:1<=R.natDegree)
  (w q d C:ℕ) (N:0<d) (L:q*R.natDegree<=d) (G:0<C)
  (s:wd R wY<=w) (n:ah1 0 q 1 d R)
  (y:Idx->Fld[X]) (M: ∀ j,(y j).natDegree<=q)
  (S:Finset Fld) (P:Fld->Fld[X]) (a:Fld->Finset Idx) (τ:Fld->ℕ)
  (H: ∀ z∈S,(P z).natDegree<=wY)
  (b: ∀ z∈S,triEval R z (P z)=0)
  (e: ∀ z∈S,axs R (P z) z≠0)
  (t: ∀ z∈S,∀ j∈a z,1<=Da R (BinaryIRSProfile.domain j) (y j))
  (f: ∀ z∈S,∀ j,j∈a z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (u: ∀ z∈S,2*(τ z:ℤ)*axu R BinaryIRSProfile.domain y (a z) w wY<=C)
  (l:∀z∈S,A<=(a z).card)
  (g:(∑i,Da R (BinaryIRSProfile.domain i) (y i))<=1474372*R.natDegree):
  (∑ z∈S,τ z)<=C*d:=by
 classical
 let h:=R.natDegree
 let μ:Idx->ℕ:=fun i=>Da R (BinaryIRSProfile.domain i) (y i)
 let σ:Idx->ℕ:=fun _=>h
 let U:=1475421*h
 let E:=1000*d
 have O:0<h:=J
 have m:(∑ j,urO.aBG q d E (σ j) (Da R (BinaryIRSProfile.domain j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have v:(∑ i,(μ i:ℤ))<=1474372*(h:ℤ):=by exact_mod_cast g
  calc
   _ <= ∑ j:Idx,(6*(μ j:ℤ)*h*E + 3*(d:ℤ)*h^2):=by
    apply Finset.sum_le_sum
    intro i _
    change urO.aBG q d E h (μ i)<=_
    unfold urO.aBG
    nlinarith only[show 0<=(q:ℤ)*μ i*h^2 by positivity]
   _ < _:=by
    simp only[Finset.sum_add_distrib,<-Finset.sum_mul,<-Finset.mul_sum,Finset.sum_const,
     Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
    dsimp only[E,U]
    push_cast
    have r:=mul_le_mul_of_nonneg_right v (show (0:ℤ)<=h*d by positivity)
    have p:(0:ℤ)<(h:ℤ)^2*d:=by positivity
    nlinarith only[r,p]
 have r: ∀ z∈S,(1000:ℤ)*h<=umQ.a66 σ (a z) U:=by
  intro z k
  have I:(1476421:ℤ)<=(a z).card:=by
   exact_mod_cast ((by decide:1476421<=A).trans (l z k))
  simp only[umQ.a66,σ,U,Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only[mul_le_mul_of_nonneg_right I (Nat.cast_nonneg (α:=ℤ) h)]
 have x:=umQ.cpz R o wY w q d U E C s n
  BinaryIRSProfile.domain y M σ (by unfold U;positivity) (by unfold E;positivity)
  G (fun i=>by dsimp[σ,E,h];omega) m S P a
  (fun z=>τ z*(1000*h)) H b e t
  (fun z k i K=>(f z k i).mp K) (fun z k=>(by positivity:(0:ℤ)<1000*h).trans_le (r z k))
  (fun z k=> ?_)
 ·rw[<- Finset.sum_mul] at x
  apply Nat.le_of_mul_le_mul_right (c:=1000*h) _ (by positivity)
  exact x.trans_eq (by dsimp only[E,h];ring)
 ·push_cast
  have B:=mul_le_mul_of_nonneg_right (u z k) (show (0:ℤ)<=1000*h by positivity)
  have D:=mul_le_mul_of_nonneg_left (r z k) (Nat.cast_nonneg (α:=ℤ) C)
  nlinarith only[B,D]
lemma iiH (R:Tri) (o:Irreducible R) (J:1<=R.natDegree)
  (w q d C:ℕ) (N:0<d) (L:q*R.natDegree<=d) (G:0<C)
  (s:wd R wY<=w) (n:ah1 0 q 1 d R)
  (y:Idx->Fld[X]) (M: ∀ j,(y j).natDegree<=q)
  (S:Finset Fld) (P:Fld->Fld[X]) (a:Fld->Finset Idx) (τ:Fld->ℕ)
  (H: ∀ z∈S,(P z).natDegree<=wY)
  (b: ∀ z∈S,triEval R z (P z)=0)
  (e: ∀ z∈S,axs R (P z) z≠0)
  (t: ∀ z∈S,∀ j∈a z,1<=Da R (BinaryIRSProfile.domain j) (y j))
  (f: ∀ z∈S,∀ j,j∈a z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (u: ∀ z∈S,2*(τ z:ℤ)*axu R BinaryIRSProfile.domain y (a z) w wY<=C)
  (l:∀z∈S,A<=(a z).card)
  (g:(∑i,Da R (BinaryIRSProfile.domain i) (y i))<=1475902*R.natDegree):
  256*(∑ z∈S,τ z)<=4000*C*d:=by
 classical
 let h:=R.natDegree
 let μ:Idx->ℕ:=fun i=>Da R (BinaryIRSProfile.domain i) (y i)
 let σ:Idx->ℕ:=fun _=>h
 let U:=1476165*h
 let E:=4000*d
 have O:0<h:=J
 have m:(∑ j,urO.aBG q d E (σ j) (Da R (BinaryIRSProfile.domain j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have v:(∑ i,(μ i:ℤ))<=1475902*(h:ℤ):=by exact_mod_cast g
  calc
   _ <= ∑ j:Idx,(6*(μ j:ℤ)*h*E + 3*(d:ℤ)*h^2):=by
    apply Finset.sum_le_sum
    intro i _
    change urO.aBG q d E h (μ i)<=_
    unfold urO.aBG
    nlinarith only[show 0<=(q:ℤ)*μ i*h^2 by positivity]
   _ < _:=by
    simp only[Finset.sum_add_distrib,<-Finset.sum_mul,<-Finset.mul_sum,Finset.sum_const,
     Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
    dsimp only[E,U]
    push_cast
    have r:=mul_le_mul_of_nonneg_right v (show (0:ℤ)<=h*d by positivity)
    have p:(0:ℤ)<(h:ℤ)^2*d:=by positivity
    nlinarith only[r,p]
 have r: ∀ z∈S,(256:ℤ)*h<=umQ.a66 σ (a z) U:=by
  intro z k
  have I:(1476421:ℤ)<=(a z).card:=by
   exact_mod_cast ((by decide:1476421<=A).trans (l z k))
  simp only[umQ.a66,σ,U,Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only[mul_le_mul_of_nonneg_right I (Nat.cast_nonneg (α:=ℤ) h)]
 have x:=umQ.cpz R o wY w q d U E C s n
  BinaryIRSProfile.domain y M σ (by unfold U;positivity) (by unfold E;positivity)
  G (fun i=>by dsimp[σ,E,h];omega) m S P a
  (fun z=>τ z*(256*h)) H b e t
  (fun z k i K=>(f z k i).mp K) (fun z k=>(by positivity:(0:ℤ)<256*h).trans_le (r z k))
  (fun z k=> ?_)
 ·rw[<- Finset.sum_mul] at x
  apply Nat.le_of_mul_le_mul_right (c:=h) _ (by positivity)
  rw[mul_comm 256,mul_assoc]
  exact x.trans_eq (by dsimp only[E,h];ring)
 ·push_cast
  have B:=mul_le_mul_of_nonneg_right (u z k) (show (0:ℤ)<=256*h by positivity)
  have D:=mul_le_mul_of_nonneg_left (r z k) (Nat.cast_nonneg (α:=ℤ) C)
  nlinarith only[B,D]
lemma i9M (h w j Δ_prof b c:ℕ) (μ:Idx->ℕ) (a:Finset Idx)
  (H:80<=h) (I:c<=1500) (q:1<=b)
  (k: ∀ i,μ i<=h) (s: ∀ i∈a,1<=μ i)
  (m:A<=a.card)
  (B:(j:ℤ)=(w:ℤ)-wY - ∑ i∈a,((μ i-1:ℕ):ℤ))
  (g:Δ_prof=0\/(Δ_prof:ℤ)<=(b:ℤ) * ((j:ℤ)-((A:ℤ)-wY)))
  (d:(b:ℤ) * (2 * (h:ℤ) * w-h^2 * wY-(∑ i,(μ i:ℤ)^2)) <=
    (b:ℤ) * c * h^2 + 2 * (Δ_prof:ℤ) * h):
  415000 * h^2<=uoM.mass h μ a:=by
 have D:=u6A.ekM h μ a k
 have l:(j:ℤ)=(w:ℤ)-wY-(∑ i∈a,(μ i:ℤ)) + a.card:=
  B.trans (u6A.cN0 μ a w wY s)
 have C:(uoM.mass h μ a:ℤ) =
   ((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * j -
    (2 * h * w-h^2 * wY-(∑ i,(μ i:ℤ)^2)):=by
  nlinarith only[D,congrArg (fun t:ℤ=>2 * h * t) l]
 have z:(Δ_prof:ℤ)<=(b:ℤ) * j:=by
  have G:(wY:ℤ)<=A:=by decide
  rcases g with hz|hz
  ·rw[hz];positivity
  ·exact hz.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))
 have hz:=mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℤ) h)
 have r:(0:ℤ)<b:=by omega
 have u:((h:ℤ)^2-2*h)*((a.card:ℤ)-wY)-c*(h:ℤ)^2<=(uoM.mass h μ a:ℤ):=by
  apply le_of_mul_le_mul_left _ r
  have e:=congrArg (fun n:ℤ=>(b:ℤ)*n) C
  nlinarith only[e,hz,d]
 have o:(80:ℤ)<=h:=by omega
 have f:(427846:ℤ)<=(a.card:ℤ)-wY:=by
  have E:427846+wY<=A:=by decide
  omega
 have p:(c:ℤ)<=1500:=by omega
 have v:=mul_le_mul_of_nonneg_left o (Nat.cast_nonneg (α:=ℤ) h)
 have x:=mul_le_mul_of_nonneg_left f (show 0<=(h:ℤ)^2-2*h by nlinarith)
 have y:=mul_le_mul_of_nonneg_right p (sq_nonneg (h:ℤ))
 zify
 nlinarith only[u,v,x,y,sq_nonneg (h:ℤ)]
private lemma isT (h w g Δ_prof d c:ℕ) (μ:Idx->ℕ) (a:Finset Idx)
  (H:80<=h) (I:c<=1500) (v:1<=d)
  (q: ∀ i,μ i<=h) (y: ∀ i∈a,1<=μ i)
  (u:A<=a.card)
  (D:(g:ℤ)=(w:ℤ)-wY - ∑ i∈a,((μ i-1:ℕ):ℤ))
  (l:Δ_prof=0\/(Δ_prof:ℤ)<=(d:ℤ) * ((g:ℤ)-((A:ℤ)-wY)))
  (b:(d:ℤ) * (2 * (h:ℤ) * w-h^2 * wY-(∑ i,(μ i:ℤ)^2)) <=
    (d:ℤ) * c * h^2 + 2 * (Δ_prof:ℤ) * h)
  (m:ℕ) (jS:39058*m+40000*c<=39000*427846):
  39058*m*h^2<=39000*uoM.mass h μ a \/
  39058*m*h^2+1000*g*h^2<=40000*uoM.mass h μ a:=by
 have G:=u6A.ekM h μ a q
 have s:(g:ℤ)=(w:ℤ)-wY-(∑ i∈a,(μ i:ℤ)) + a.card:=
  D.trans (u6A.cN0 μ a w wY y)
 have E:(uoM.mass h μ a:ℤ) =
   ((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * g -
    (2 * h * w-h^2 * wY-(∑ i,(μ i:ℤ)^2)):=by
  nlinarith only[G,congrArg (fun t:ℤ=>2 * h * t) s]
 have o:(0:ℤ)<d:=by omega
 have C:(A:ℤ)-wY=427846:=by decide
 have z:=mul_le_mul_of_nonneg_left
   (show (427846:ℤ)<=(a.card:ℤ)-wY by omega)
   (show 0<=(h:ℤ)^2-2*h by nlinarith only[show (80:ℤ)<=h by omega,show (0:ℤ)<=h by positivity])
 have j:=mul_le_mul_of_nonneg_right
   (show 39058*(m:ℤ)+40000*c<=39000*427846 by omega) (sq_nonneg (h:ℤ))
 have e:=congrArg (fun n:ℤ=>(d:ℤ)*n) E
 by_cases k:(Δ_prof:ℤ)<=(d:ℤ)*((g:ℤ)-427846)
 · left
   have x:=mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℤ) h)
   have r:((h:ℤ)^2-2*h)*((a.card:ℤ)-wY)+2*h*427846-c*(h:ℤ)^2 <=
       (uoM.mass h μ a:ℤ):=by
    apply le_of_mul_le_mul_left _ o
    nlinarith only[e,x,b]
   zify
   nlinarith only[r,z,j,show (0:ℤ)<=c*(h:ℤ)^2 by positivity]
 · right
   have f:Δ_prof=0:=l.resolve_right (by rw[C];exact k)
   have x:(g:ℤ)<=427846:=by
    by_contra! B
    exact k (by rw[f];rw[Nat.cast_zero];exact mul_nonneg o.le (by omega))
   have r:((h:ℤ)^2-2*h)*((a.card:ℤ)-wY)+2*h*g-c*(h:ℤ)^2 <=
       (uoM.mass h μ a:ℤ):=by
    apply le_of_mul_le_mul_left _ o
    rw[f,Nat.cast_zero] at b
    nlinarith only[e,b]
   have p:=mul_nonneg (sub_nonneg.mpr x) (show 0<=(h:ℤ)^2-80*h by
    nlinarith only[show (80:ℤ)<=h by omega,show (0:ℤ)<=h by positivity])
   zify
   nlinarith only[r,z,j,p]
private lemma ntR (h w g Δ_prof d c:ℕ) (μ:Idx->ℕ) (a:Finset Idx)
  (H:840<=h) (I:c<=1500) (v:1<=d)
  (q: ∀ i,μ i<=h) (y: ∀ i∈a,1<=μ i)
  (u:A<=a.card)
  (D:(g:ℤ)=(w:ℤ)-wY - ∑ i∈a,((μ i-1:ℕ):ℤ))
  (l:Δ_prof=0\/(Δ_prof:ℤ)<=(d:ℤ) * ((g:ℤ)-((A:ℤ)-wY)))
  (b:(d:ℤ) * (2 * (h:ℤ) * w-h^2 * wY-(∑ i,(μ i:ℤ)^2)) <=
    (d:ℤ) * c * h^2 + 2 * (Δ_prof:ℤ) * h)
  (m:ℕ) (jS:419058*m+420000*c<=419000*427846):
  419058*m*h^2<=419000*uoM.mass h μ a \/
  419058*m*h^2+1000*g*h^2<=420000*uoM.mass h μ a:=by
 have G:=u6A.ekM h μ a q
 have s:(g:ℤ)=(w:ℤ)-wY-(∑ i∈a,(μ i:ℤ)) + a.card:=
  D.trans (u6A.cN0 μ a w wY y)
 have E:(uoM.mass h μ a:ℤ) =
   ((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * g -
    (2 * h * w-h^2 * wY-(∑ i,(μ i:ℤ)^2)):=by
  nlinarith only[G,congrArg (fun t:ℤ=>2 * h * t) s]
 have o:(0:ℤ)<d:=by omega
 have C:(A:ℤ)-wY=427846:=by decide
 have z:=mul_le_mul_of_nonneg_left
   (show (427846:ℤ)<=(a.card:ℤ)-wY by omega)
   (show 0<=(h:ℤ)^2-2*h by nlinarith only[show (840:ℤ)<=h by omega,show (0:ℤ)<=h by positivity])
 have j:=mul_le_mul_of_nonneg_right
   (show 419058*(m:ℤ)+420000*c<=419000*427846 by omega) (sq_nonneg (h:ℤ))
 have e:=congrArg (fun n:ℤ=>(d:ℤ)*n) E
 by_cases k:(Δ_prof:ℤ)<=(d:ℤ)*((g:ℤ)-427846)
 · left
   have x:=mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℤ) h)
   have r:((h:ℤ)^2-2*h)*((a.card:ℤ)-wY)+2*h*427846-c*(h:ℤ)^2 <=
       (uoM.mass h μ a:ℤ):=by
    apply le_of_mul_le_mul_left _ o
    nlinarith only[e,x,b]
   zify
   nlinarith only[r,z,j,show (0:ℤ)<=c*(h:ℤ)^2 by positivity]
 · right
   have f:Δ_prof=0:=l.resolve_right (by rw[C];exact k)
   have x:(g:ℤ)<=427846:=by
    by_contra! B
    exact k (by rw[f];rw[Nat.cast_zero];exact mul_nonneg o.le (by omega))
   have r:((h:ℤ)^2-2*h)*((a.card:ℤ)-wY)+2*h*g-c*(h:ℤ)^2 <=
       (uoM.mass h μ a:ℤ):=by
    apply le_of_mul_le_mul_left _ o
    rw[f,Nat.cast_zero] at b
    nlinarith only[e,b]
   have p:=mul_nonneg (sub_nonneg.mpr x) (show 0<=(h:ℤ)^2-840*h by
    nlinarith only[show (840:ℤ)<=h by omega,show (0:ℤ)<=h by positivity])
   zify
   nlinarith only[r,z,j,p]
private lemma imU (k:ℕ) (l:k=39000\/k=419000) (m h b M F t C a:ℕ) (f:M<=F)
  (j:2*t*b=C) (d:M*h^2*b<=F*a)
  (g:(k+58)*m*h^2<=k*a\/(k+58)*m*h^2+1000*b*h^2<=(k+1000)*a):
  1000*(M*(C*h^2))+((k+58)*m*(2*F)*h^2)*t<=((k+1000)*(2*F))*(t*a):=by
 rcases l with rfl|rfl <;> (rw[<- j];rcases g with c | e)
 ·nlinarith only[Nat.mul_le_mul_left (2*F*t) c,Nat.mul_le_mul_left (2*t) d]
 ·nlinarith only[Nat.mul_le_mul_left (2*F*t) e,Nat.mul_le_mul_right (b*h^2*t) f]
 ·nlinarith only[Nat.mul_le_mul_left (2*F*t) c,Nat.mul_le_mul_left (2*t) d]
 ·nlinarith only[Nat.mul_le_mul_left (2*F*t) e,Nat.mul_le_mul_right (b*h^2*t) f]
private lemma iqz (k:ℕ) (f:k=39000\/k=419000) (m b F h r a B T:ℕ) (g:1684296<=T)
    (base:a<=1788000*B) (l:b<=F*a)
    (d:1000*b+(k+58)*m*F*h^2*r<=(k+1000)*F*a)
    (c:r*(m*h^2)<=a->a<=T*B):
    b<=F*(T*B):=by
 by_cases e:r*(m*h^2)<=a
 ·exact l.trans (Nat.mul_le_mul_left F (c e))
 · have j:=Nat.mul_le_mul_left F (le_of_not_ge e)
   rcases f with rfl|rfl <;> nlinarith only[j,d,Nat.mul_le_mul_left F base,Nat.mul_le_mul_right (F*B) g]
def aUY (B D:ℕ):Prop:= ∃ x y:ℕ,
 50000000<=x/\100000000000000 + D*x<=100000000*D /\
 2*B*y^3+D*100000000*y^2+2*B*100000000*x*y+1000000*100000000^2*x <=
  1000000*100000000^3+B*100000000*y^2+3*B*x*y^2+2*D*100000000*x*y /\
 2*B*100000000*y + 1000000*100000000^2<=3*B*y^2 + 2*D*100000000*y /\
 100000000*B<=B*x+2*B*y+100000000*D
lemma cVA (h m r a b K:ℕ) (G:0<h) (k:m<=h)
    (t:a*(h-m)^2<=K) (j:b*m^2<=K) (u:a+b=r)
    (B D:ℕ) (C:aUY B D) (l:1000000*r*h^2<=B*K):
    1000000*h*(a*(h-m)^2+b*m^2)+D*m*K<=(1000000+D)*h*K:=by
  obtain⟨x,y,x0,lo,c0,c1,c2⟩ := C
  by_cases w:100000000*m<=x*h
  · have d:1000000*h + D*m<=D*h:=by
      nlinarith only[Nat.mul_le_mul_left D w,Nat.mul_le_mul_right h lo]
    nlinarith only[Nat.mul_le_mul_left h t,Nat.mul_le_mul_left h j,
      Nat.mul_le_mul_right K d]
  have e:x*h<=100000000*m:=by omega
  have A:(h-m)^2<=m^2:=by
    apply Nat.pow_le_pow_left
    have v:=Nat.mul_le_mul_right h x0
    omega
  have mp:0<m:=by
    have v:=Nat.mul_le_mul_right h x0
    omega
  have E:B*m^2*(h-m)<=1000000*h^2*(h-m)+D*h*m^2:=by
    zify [k] at c0 c1 c2 e ⊢
    let z:ℤ:=100000000*m-y*h
    have q:=mul_le_mul_of_nonneg_right c0 (show 0<=(h:ℤ)^3 by positivity)
    have s:=mul_le_mul_of_nonneg_right c1
      (mul_nonneg (sub_nonneg.mpr e) (sq_nonneg (h:ℤ)))
    have f:=mul_le_mul_of_nonneg_right c2 (show 0<=z^2*(h:ℤ) by positivity)
    have g:=mul_le_mul_of_nonneg_right e (show 0<=(B:ℤ)*z^2 by positivity)
    dsimp[z] at f g
    nlinarith only[q,s,f,g]
  rw[<-u] at l
  refine Nat.le_of_mul_le_mul_left (c:=h*m^2) ?_ (by positivity)
  have n:=Nat.mul_le_mul_left (1000000*h^2*(m^2-(h-m)^2)) j
  have o:=Nat.mul_le_mul_right (m^2*(h-m)^2) l
  have p:=Nat.mul_le_mul_right ((h-m)*K) E
  zify [k,A] at n o p ⊢
  nlinarith only[n,o,p]
def cuK (B D:ℕ):Prop:= ∃ y:ℕ,
 1828620<=D /\
 2*B*y^3+D*100000000*y^2+2*B*100000000*52500000*y+950000*100000000^2*52500000 <=
  1050000*100000000^3+B*100000000*y^2+3*B*52500000*y^2+2*D*100000000*52500000*y /\
 2*B*100000000*y+950000*100000000^2<=3*B*y^2+2*D*100000000*y /\
 100000000*B<=B*52500000+2*B*y+100000000*D
lemma iAh (h m r a b K:ℕ) (E:0<h) (f:m<=h)
    (u:a*(h-m)^2<=K) (k:b*m^2<=K) (v:a+b=r)
    (B D:ℕ) (x:cuK B D) (l:1000000*r*h^2<=B*K):
    1000000*h*(a*(h-m)^2+b*m^2)+D*m*K<=(950000+D)*h*K+50000*b*h^3:=by
  obtain⟨y,lo,c0,c1,c2⟩ := x
  by_cases n:1000*m<=525*h
  · have d:1828620*475*h+1000*D*m<=1000*D*h:=by
      nlinarith only[Nat.mul_le_mul_left D n,Nat.mul_le_mul_right h lo]
    have C:=Nat.mul_le_mul_left (b*h) (Nat.pow_le_pow_left n 2)
    nlinarith only[Nat.mul_le_mul_left h u,Nat.mul_le_mul_left h k,
      Nat.mul_le_mul_right K d,C,show 0<=h*K by omega]
  have e:52500000*(h:ℤ)<=100000000*m:=by omega
  have mp:0<m:=by omega
  have A:B*m^2*(h-m)<=1000000*h^2*(h-m)+50000*h^2*(h+m)+D*h*m^2:=by
    zify [f] at c0 c1 c2 ⊢
    let z:ℤ:=100000000*m-y*h
    have s:=mul_le_mul_of_nonneg_right c0 (show 0<=(h:ℤ)^3 by positivity)
    have t:=mul_le_mul_of_nonneg_right c1 (mul_nonneg (sub_nonneg.mpr e) (sq_nonneg (h:ℤ)))
    have g:=mul_le_mul_of_nonneg_right c2 (show 0<=z^2*(h:ℤ) by positivity)
    have j:=mul_le_mul_of_nonneg_right e (show 0<=(B:ℤ)*z^2 by positivity)
    dsimp[z] at g j
    nlinarith only[s,t,g,j]
  rw[<-v] at l
  refine Nat.le_of_mul_le_mul_left (c:=h*m^2) ?_ (by positivity)
  have w:1000000*(h-m)^2+50000*h^2<=1000000*m^2:=by
    zify [f]
    nlinarith only[mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℤ) h)]
  have o:=Nat.mul_le_mul_left (h^2*(1000000*m^2-(1000000*(h-m)^2+50000*h^2))) k
  have p:=Nat.mul_le_mul_right (m^2*(h-m)^2) l
  have q:=Nat.mul_le_mul_right ((h-m)*K) A
  zify [w,f] at o p q ⊢
  nlinarith only[o,p,q]
lemma iFn (h K r:ℕ) (o:0<h) (μ L:Idx->ℕ)
    (p:1474372*h <= ∑ i,μ i)
    (a:r*(415000*h^2) <= ∑ i,L i)
    (q:(∑ i,L i)<=2097152*(2*K))
    (n: ∀ i, ∀ B D,aUY B D->1000000*r*h^2<=B*K ->
      1000000*h*L i + D*μ i*K<=(1000000+D)*h*K):
    (∑ i,L i)<=2*1788000*K:=by
  have b (B D:ℕ) (ok:aUY B D) (w:1000000*r*h^2<=B*K):
      1000000*(∑ i,L i)<=(2097152000000 + 622780*D)*K:=by
    have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>n i B D ok w)
    simp only[Finset.sum_add_distrib,<-Finset.sum_mul,<-Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at s
    refine Nat.le_of_mul_le_mul_left ?_ o
    nlinarith only[s,Nat.mul_le_mul_right (D*K) p]
  have c:0<=K:=by omega
  have d:=b 10106757 2766632 ⟨63854968,63854968,by decide⟩ (by nlinarith only[q,a,c])
  have e:=b 9205193 2548964 ⟨60768374,60768374,by decide⟩ (by nlinarith only[d,a,c])
  have f:=b 8878545 2456383 ⟨59289736,59289736,by decide⟩ (by nlinarith only[e,a,c])
  have g:=b 8739611 2413243 ⟨58561984,58561984,by decide⟩ (by nlinarith only[f,a,c])
  have j:=b 8674872 2392114 ⟨58195972,58195972,by decide⟩ (by nlinarith only[g,a,c])
  have k:=b 8643164 2381487 ⟨58009428,58009428,by decide⟩ (by nlinarith only[j,a,c])
  have l:=b 8627216 2376067 ⟨57913644,57913644,by decide⟩ (by nlinarith only[k,a,c])
  have m:=b 8619082 2373282 ⟨57864257,57864257,by decide⟩ (by nlinarith only[l,a,c])
  nlinarith only[m,c]
lemma idF (h K r:ℕ) (d:0<h) (μ L:Idx->ℕ)
    (e:1474372*h <= ∑ i,μ i)
    (f:1000000*r*h^2<=7812500*K)
    (c: ∀ i, ∀ B D,aUY B D->1000000*r*h^2<=B*K ->
      1000000*h*L i + D*μ i*K<=(1000000+D)*h*K):
    (∑ i,L i)<=2*1683000*K:=by
  have a (B D:ℕ) (ok:aUY B D) (w:1000000*r*h^2<=B*K):
      1000000*(∑ i,L i)<=(2097152000000 + 622780*D)*K:=by
    have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>c i B D ok w)
    simp only[Finset.sum_add_distrib,<-Finset.sum_mul,<-Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at s
    refine Nat.le_of_mul_le_mul_left ?_ d
    nlinarith only[s,Nat.mul_le_mul_right (D*K) e]
  have g:0<=K:=by omega
  have b:=a 7812500 2035981 ⟨50883628,56804151,by decide⟩ f
  nlinarith only[b,g]
lemma hXN (h K r:ℕ) (p:0<h) (μ L:Idx->ℕ)
    (q:1475902*h <= ∑ i,μ i)
    (a:r*(425670*h^2) <= ∑ i,L i)
    (M:(∑ i,L i)<=2097152*(2*K))
    (V:Idx->ℕ) (H:(∑ i,V i)<=620731*r)
    (J: ∀ i, ∀ B D,cuK B D->1000000*r*h^2<=B*K->1000000*h*L i+D*μ i*K<=(950000+D)*h*K+50000*V i*h^3)
    (I: ∀ i, ∀ B D,aUY B D->1000000*r*h^2<=B*K ->
      1000000*h*L i + D*μ i*K<=(1000000+D)*h*K):
    (∑ i,L i)<=2*1704700*K:=by
  have d (B D:ℕ) (ok:aUY B D) (w:1000000*r*h^2<=B*K):
      1000000*(∑ i,L i)<=(2097152000000 + 621250*D)*K:=by
    have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>I i B D ok w)
    simp only[Finset.sum_add_distrib,<-Finset.sum_mul,<-Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at s
    refine Nat.le_of_mul_le_mul_left ?_ p
    nlinarith only[s,Nat.mul_le_mul_right (D*K) q]
  have c:0<=K:=by omega
  have b (B D:ℕ) (ok:cuK B D) (w:1000000*r*h^2<=B*K):
      1000000*(∑ i,L i)<=(950000*2097152+621250*D+31037*B)*K:=by
    have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>J i B D ok w)
    simp only[Finset.sum_add_distrib,<-Finset.sum_mul,<-Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at s
    refine Nat.le_of_mul_le_mul_left ?_ p
    nlinarith only[s,Nat.mul_le_mul_right (D*K) q,Nat.mul_le_mul_right (h^3) H,
      Nat.mul_le_mul_right h w,show 0<=B*h*K by omega]
  have t:=d 9857354 2710387 ⟨63104899,63104899,by decide⟩ (by nlinarith only[M,a,c])
  have u:=d 8885970 2458614 ⟨59326677,59326677,by decide⟩ (by nlinarith only[t,a,c])
  have v:=d 8518369 2337550 ⟨57220166,57220166,by decide⟩ (by nlinarith only[u,a,c])
  have x:=d 8341610 2267368 ⟨55895999,55895999,by decide⟩ (by nlinarith only[v,a,c])
  have y:=b 8235851 1976649 ⟨57368549,by decide⟩ (by nlinarith only[x,a,c])
  have z:=b 8165724 1946804 ⟨57515129,by decide⟩ (by nlinarith only[y,a,c])
  have A:=b 8117054 1926152 ⟨57617792,by decide⟩ (by nlinarith only[z,a,c])
  have C:=b 8083364 1911885 ⟨57689310,by decide⟩ (by nlinarith only[A,a,c])
  have E:=b 8060085 1902042 ⟨57738947,by decide⟩ (by nlinarith only[C,a,c])
  have G:=b 8044023 1895256 ⟨57773300,by decide⟩ (by nlinarith only[E,a,c])
  have e:=b 8032947 1890581 ⟨57797040,by decide⟩ (by nlinarith only[G,a,c])
  have f:=b 8025317 1887361 ⟨57813417,by decide⟩ (by nlinarith only[e,a,c])
  have g:=b 8020061 1885144 ⟨57824710,by decide⟩ (by nlinarith only[f,a,c])
  have j:=b 8016442 1883618 ⟨57832492,by decide⟩ (by nlinarith only[g,a,c])
  have k:=b 8013951 1882568 ⟨57837850,by decide⟩ (by nlinarith only[j,a,c])
  have l:=b 8012237 1881845 ⟨57841538,by decide⟩ (by nlinarith only[k,a,c])
  have m:=b 8011057 1881348 ⟨57844078,by decide⟩ (by nlinarith only[l,a,c])
  have n:=b 8010246 1881006 ⟨57845824,by decide⟩ (by nlinarith only[m,a,c])
  have o:=b 8009687 1880770 ⟨57847027,by decide⟩ (by nlinarith only[n,a,c])
  nlinarith only[o,c]
lemma iiF (h K r:ℕ) (p:0<h) (μ L:Idx->ℕ)
    (q:1475902*h <= ∑ i,μ i)
    (a:r*(427625*h^2) <= ∑ i,L i)
    (M:(∑ i,L i)<=2097152*(2*K))
    (V:Idx->ℕ) (H:(∑ i,V i)<=620731*r)
    (J: ∀ i, ∀ B D,cuK B D->1000000*r*h^2<=B*K->1000000*h*L i+D*μ i*K<=(950000+D)*h*K+50000*V i*h^3)
    (I: ∀ i, ∀ B D,aUY B D->1000000*r*h^2<=B*K ->
      1000000*h*L i + D*μ i*K<=(1000000+D)*h*K):
    (∑ i,L i)<=2*1687800*K:=by
  have d (B D:ℕ) (ok:aUY B D) (w:1000000*r*h^2<=B*K):
      1000000*(∑ i,L i)<=(2097152000000 + 621250*D)*K:=by
    have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>I i B D ok w)
    simp only[Finset.sum_add_distrib,<-Finset.sum_mul,<-Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at s
    refine Nat.le_of_mul_le_mul_left ?_ p
    nlinarith only[s,Nat.mul_le_mul_right (D*K) q]
  have c:0<=K:=by omega
  have b (B D:ℕ) (ok:cuK B D) (w:1000000*r*h^2<=B*K):
      1000000*(∑ i,L i)<=(950000*2097152+621250*D+31037*B)*K:=by
    have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>J i B D ok w)
    simp only[Finset.sum_add_distrib,<-Finset.sum_mul,<-Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at s
    refine Nat.le_of_mul_le_mul_left ?_ p
    nlinarith only[s,Nat.mul_le_mul_right (D*K) q,Nat.mul_le_mul_right (h^3) H,
      Nat.mul_le_mul_right h w,show 0<=B*h*K by omega]
  have t:=d 9820657 2701898 ⟨62988980,62988980,by decide⟩ (by nlinarith only[M,a,c])
  have u:=d 8840540 2444851 ⟨59097711,59097711,by decide⟩ (by nlinarith only[t,a,c])
  have v:=d 8466637 2318153 ⟨56862208,56862208,by decide⟩ (by nlinarith only[u,a,c])
  have x:=d 8282340 2241237 ⟨55381782,55834515,by decide⟩ (by nlinarith only[v,a,c])
  have y:=b 8160235 1944473 ⟨57526668,by decide⟩ (by nlinarith only[x,a,c])
  have z:=b 8076159 1908837 ⟨57704654,by decide⟩ (by nlinarith only[y,a,c])
  have A:=b 8018286 1884396 ⟨57828526,by decide⟩ (by nlinarith only[z,a,c])
  have C:=b 7978577 1867667 ⟨57914171,by decide⟩ (by nlinarith only[A,a,c])
  have E:=b 7951392 1856234 ⟨57973113,by decide⟩ (by nlinarith only[C,a,c])
  have G:=b 7932809 1848428 ⟨58013551,by decide⟩ (by nlinarith only[E,a,c])
  have e:=b 7920120 1843102 ⟨58041231,by decide⟩ (by nlinarith only[G,a,c])
  have f:=b 7911461 1839469 ⟨58060152,by decide⟩ (by nlinarith only[e,a,c])
  have g:=b 7905555 1836993 ⟨58073072,by decide⟩ (by nlinarith only[f,a,c])
  have j:=b 7901529 1835305 ⟨58081886,by decide⟩ (by nlinarith only[g,a,c])
  have k:=b 7898784 1834154 ⟨58087899,by decide⟩ (by nlinarith only[j,a,c])
  have l:=b 7896913 1833370 ⟨58091999,by decide⟩ (by nlinarith only[k,a,c])
  have m:=b 7895638 1832836 ⟨58094794,by decide⟩ (by nlinarith only[l,a,c])
  have n:=b 7894770 1832472 ⟨58096697,by decide⟩ (by nlinarith only[m,a,c])
  have o:=b 7894178 1832224 ⟨58097995,by decide⟩ (by nlinarith only[n,a,c])
  nlinarith only[o,c]
lemma fSI (b m:ℕ) (R:Tri) (n:Irreducible R) (Q:1<=R.natDegree)
  (w q d C:ℕ) (hd:0<d) (x:q*R.natDegree<=d) (hC:0<C)
  (v:wd R wY<=w) (p:ah1 0 q 1 d R)
  (y:Idx->Fld[X]) (hy: ∀ j,(y j).natDegree<=q)
  (S:Finset Fld) (P:Fld->Fld[X]) (a:Fld->Finset Idx) (τ:Fld->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (k: ∀ z∈S,triEval R z (P z)=0)
  (l: ∀ z∈S,axs R (P z) z≠0)
  (E: ∀ z∈S,∀ j∈a z,1<=Da R (BinaryIRSProfile.domain j) (y j))
  (g: ∀ z∈S,∀ j,j∈a z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (G: ∀ z∈S,2*(τ z:ℤ)*axu R BinaryIRSProfile.domain y (a z) w wY<=C)
  (o:∀z∈S,A<=(a z).card)
  (F:(∑ z∈S,τ z)*((if 839<=b /\ m<=160 then 427625 else if 565<=b then 425670 else if 199<=b then 425670 else 415000:ℕ)*R.natDegree^2)<=∑ z∈S,τ z*uoM.mass R.natDegree
    (fun i=>Da R (BinaryIRSProfile.domain i) (y i)) (a z)):
  ∑ z∈S,τ z*uoM.mass R.natDegree
    (fun i=>Da R (BinaryIRSProfile.domain i) (y i)) (a z) <=
   C*R.natDegree^2*(if 839<=b /\ m<=160 then 1687800 else if 565<=b then 1704700 else if 199<=b then 1704700 else 1788000:ℕ)*(4*d+2*q*R.natDegree+2):=by
 classical
 let h:=R.natDegree
 let μ:Idx->ℕ:=fun i=>Da R (BinaryIRSProfile.domain i) (y i)
 let K:=C*h^2*(2*d+1)
 let r:=∑ z∈S,τ z
 let L:Idx->ℕ:=fun i=>∑ z∈S,τ z*(if i∈a z then (h-μ i)^2 else μ i^2)
 have hL:(∑ z∈S,τ z*uoM.mass h μ (a z))=∑i,L i:=by
  dsimp[L,uoM.mass]
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro z _;by_cases f:i∈a z<;>simp[f]
 have hN:Fintype.card Idx=2097152:=BinaryIRSProfile.card_index
 have M:0<h:=Q
 have t:∀i,μ i<=h:=fun i=>uy0 n Q _ _
 let V:Idx->ℕ:=fun i=>∑ z∈S.filter (fun z=>i∉a z),τ z
 have hV:(∑ i,V i)<=620731*r:=by
  dsimp only[V,r]
  simp only[Finset.sum_filter]
  rw[Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z f
  rw[<- Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  have hc:(Finset.univ.filter fun i=>i∉a z).card<=620731:=by
    have W:(Finset.univ.filter fun i=>i∉a z)=Finset.univ \ a z:=by
      ext i
      simp
    rw[W,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hN]
    have ha:1476421<=(a z).card:=(by decide:1476421<=A).trans (o z f)
    omega
  exact Nat.mul_le_mul_right _ hc
 have c:∀ i,L i<=2*K/\(∀ B D,aUY B D->1000000*r*h^2<=B*K->1000000*h*L i+D*μ i*K<=(1000000+D)*h*K)/\(∀ B D,cuK B D->1000000*r*h^2<=B*K->1000000*h*L i+D*μ i*K<=(950000+D)*h*K+50000*V i*h^3):=by
  intro i
  let N:=S.filter fun z=>i∈a z
  let O:=S.filter fun z=>i ∉ a z
  have T:=iWY R n Q w q d C x hC v p y hy i N P a τ
   (fun z f=>hP z (Finset.mem_filter.mp f).1)
   (fun z f=>k z (Finset.mem_filter.mp f).1)
   (fun z f=>l z (Finset.mem_filter.mp f).1)
   (fun z f=>E z (Finset.mem_filter.mp f).1)
   (fun z f j hj=>(g z (Finset.mem_filter.mp f).1 j).mp hj)
   (fun _ f=>(Finset.mem_filter.mp f).2)
   (fun z f=>G z (Finset.mem_filter.mp f).1)
  have hu:=mLc R n Q w q d C x hC v p y i (hy i) O P a τ
   (fun z f=>hP z (Finset.mem_filter.mp f).1)
   (fun z f=>k z (Finset.mem_filter.mp f).1)
   (fun z f=>l z (Finset.mem_filter.mp f).1)
   (fun z f=>E z (Finset.mem_filter.mp f).1)
   (fun z f j hj=>(g z (Finset.mem_filter.mp f).1 j).mp hj)
   (fun z f W=>(Finset.mem_filter.mp f).2 ((g z (Finset.mem_filter.mp f).1 i).mpr W))
   (fun z f=>G z (Finset.mem_filter.mp f).1)
  have W:(∑ z∈S,τ z*(if i∈a z then (R.natDegree-μ i)^2 else μ i^2)) =
    (∑ z∈N,τ z*(R.natDegree-μ i)^2)+(∑ z∈O,τ z*μ i^2):=by
   simp only[N,O,Finset.sum_filter,<- Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro z _;split_ifs<;>simp_all
  simp only[<-Finset.sum_mul] at T hu
  have hi:L i=(∑ z∈N,τ z)*(h-μ i)^2+(∑ z∈O,τ z)*μ i^2:=by
   simpa only[<-Finset.sum_mul] using W
  have U:(∑z∈N,τ z)+(∑z∈O,τ z)=r:=by
   simp only[N,O,r,Finset.sum_filter,<-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro z _
   split_ifs<;>simp_all
  rw[hi]
  exact⟨(Nat.add_le_add T hu).trans_eq (two_mul K).symm,
    cVA h (μ i) r _ _ K M (t i) T hu U,iAh h (μ i) r _ _ K M (t i) T hu U⟩
 change (∑ z∈S,τ z*uoM.mass h μ (a z))<=_
 rw[hL]
 suffices hx:(∑ i,L i)<=2*(if 839<=b /\ m<=160 then 1687800 else if 565<=b then 1704700 else if 199<=b then 1704700 else 1788000:ℕ)*K by
  apply hx.trans
  dsimp only[K,h]
  split_ifs<;>nlinarith only[show 0<=C*R.natDegree^2*q*R.natDegree by positivity]
 by_cases wb:(∑ i,μ i)<=1474372*h
 ·have U:r<=C*d:=iO9 R n Q w q d C hd x hC v p y hy S P a τ
   hP k l E g G o wb
  have wa:∀i,L i<=K:=by
   intro i
   calc
    _ <= ∑ z∈S,τ z*h^2:=by
     apply Finset.sum_le_sum
     intro z _
     apply Nat.mul_le_mul_left
     split_ifs
     ·exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
     ·exact Nat.pow_le_pow_left (t i) _
    _=r*h^2:=by rw[<-Finset.sum_mul]
    _<=K:=by dsimp only[K];nlinarith only[Nat.mul_le_mul_right (h^2) U,show 0<=C*h^2*d by omega,show 0<=C*h^2 by omega]
  have I:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>wa i)
  rw[Finset.sum_const,Finset.card_univ,hN,smul_eq_mul] at I
  exact I.trans (Nat.mul_le_mul_right _ (by split_ifs<;>decide))
 ·by_cases md:(∑ i,μ i)<=1475902*h
  ·have U:256*r<=4000*C*d:=iiH R n Q w q d C hd x hC v p y hy S P a τ
     hP k l E g G o md
   have hw:1000000*r*h^2<=7812500*K:=by
    dsimp only[K]
    nlinarith only[Nat.mul_le_mul_right (h^2) U,show 0<=C*h^2 by omega]
   have T:=idF h K r M μ L (by omega) hw (fun i=>(c i).2.1)
   exact T.trans (Nat.mul_le_mul_right _ (by split_ifs<;>decide))
  have ht:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(c i).1)
  rw[Finset.sum_const,Finset.card_univ,hN,smul_eq_mul] at ht
  have e:=F
  rw[hL] at e
  change r*((if 839<=b /\ m<=160 then 427625 else if 565<=b then 425670 else if 199<=b then 425670 else 415000:ℕ)*h^2)<=_ at e
  by_cases u:839<=b /\ m<=160
  ·rw[if_pos u] at e ⊢
   exact iiF h K r M μ L (by omega) e ht V hV (fun i=>(c i).2.2) (fun i=>(c i).2.1)
  rw[if_neg u] at e ⊢
  by_cases J:565<=b
  ·rw[if_pos J] at e ⊢
   exact hXN h K r M μ L (by omega) e ht V hV (fun i=>(c i).2.2) (fun i=>(c i).2.1)
  rw[if_neg J] at e ⊢
  by_cases H:199<=b
  ·rw[if_pos H] at e ⊢
   exact hXN h K r M μ L (by omega) e ht V hV (fun i=>(c i).2.2) (fun i=>(c i).2.1)
  ·rw[if_neg H] at e ⊢
   exact iFn h K r M μ L (by omega) e ht (fun i=>(c i).2.1)
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma l1Y (h w j Δ Δ_prof b f d c:ℕ) (μ:Idx->ℕ) (a:Finset Idx)
  (wk:2<=h) (W:1<=b) (O:Δ_prof<=Δ)
  (wh: ∀ i,μ i<=h) (wp: ∀ i∈a,1<=μ i)
  (U:A<=a.card)
  (hN:(j:ℤ)=(w:ℤ)-wY - ∑ i∈a,((μ i-1:ℕ):ℤ))
  (wq:(d:ℤ) + f=(A:ℤ)-wY)
  (I:(c:ℤ)=(A:ℤ)-wY + Δ)
  (wb:2 * (A-wY)<=d * h)
  (H:(j:ℤ)<=(a.card:ℤ)-wY\/(j:ℤ)<=c)
  (S:Δ_prof=0\/(Δ_prof:ℤ)<=(b:ℤ) * ((j:ℤ)-((A:ℤ)-wY)))
  (B:(b:ℤ) * (2 * (h:ℤ) * w-h^2 * wY-(∑ i,(μ i:ℤ)^2)) <=
    (b:ℤ) * f * h^2 + 2 * (Δ_prof:ℤ) * h):
  d * h^2 * j<=c * uoM.mass h μ a:=by
 have hm:=u6A.ekM h μ a wh
 have wj:(j:ℤ)=(w:ℤ)-wY-(∑ i∈a,(μ i:ℤ)) + a.card:=
  hN.trans (u6A.cN0 μ a w wY wp)
 have he:(uoM.mass h μ a:ℤ) =
   ((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * j -
    (2 * h * w-h^2 * wY-(∑ i,(μ i:ℤ)^2)):=by
  nlinarith only[hm,congrArg (fun t:ℤ=>2 * h * t) wj]
 have N:(1:ℤ)<=b:=by exact_mod_cast W
 have e:(0:ℤ) < b:=by omega
 have m:(2:ℤ)<=h:=by exact_mod_cast wk
 have l:(0:ℤ)<=(h:ℤ)^2-2 * h:=by nlinarith only[m]
 have wi:(A:ℤ)<=a.card:=by exact_mod_cast U
 have o:(0:ℤ)<=(a.card:ℤ)-A:=by linarith
 have g:(0:ℤ)<=c:=Nat.cast_nonneg c
 have k:(b:ℤ) * (uoM.mass h μ a:ℤ) >=
   (b:ℤ) * (((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * j-f * h^2) -
    2 * (Δ_prof:ℤ) * h:=by
  nlinarith only[he,B,e]
 have q:(b:ℤ) * ((d:ℤ) * h^2 * j) <=
   (b:ℤ) * ((c:ℤ) * uoM.mass h μ a):=by
  by_cases n:(j:ℤ)<=c
  · rcases S with wg | we
    · subst wg
      simp only[Nat.cast_zero,mul_zero,zero_mul,sub_zero] at k
      have x:((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * j-f * h^2 <=
        (uoM.mass h μ a:ℤ):=le_of_mul_le_mul_left k e
      have wf:((A-wY:ℕ):ℤ)=(A:ℤ)-wY:=Nat.cast_sub (by decide:wY<=A)
      have G:2 * ((A:ℤ)-wY)<=(d:ℤ) * h:=by
       have M:((2 * (A-wY):ℕ):ℤ)<=((d * h:ℕ):ℤ):=by exact_mod_cast wb
       push_cast [wf] at M;exact M
      by_cases wc:(A:ℤ)-wY<=j
      · have M:(d:ℤ) * h^2<=(uoM.mass h μ a:ℤ):=by
         have E:0<=((h:ℤ)^2-2 * h) * ((a.card:ℤ)-A):=mul_nonneg l o
         have Q:0<=2 * (h:ℤ) * ((j:ℤ)-((A:ℤ)-wY)):=by nlinarith only[m,wc]
         have r:((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * j-f * h^2 =
           (d:ℤ) * h^2 + ((h:ℤ)^2-2 * h) * ((a.card:ℤ)-A) +
            2 * (h:ℤ) * ((j:ℤ)-((A:ℤ)-wY)):=by
          have J:(f:ℤ)=(A:ℤ)-wY-d:=by linarith
          rw[J];ring
         linarith only[x,r,E,Q]
        have p:(0:ℤ)<=(d:ℤ) * h^2:=by positivity
        have P:(d:ℤ) * h^2 * j<=(c:ℤ) * uoM.mass h μ a:=by
         nlinarith only[M,n,p,g]
        exact mul_le_mul_of_nonneg_left P e.le
      · set u:ℤ:=((A:ℤ)-wY)-j
        have wa:0<=u:=by dsimp[u];linarith
        have F:u<=(A:ℤ)-wY:=by dsimp[u];linarith[Nat.cast_nonneg (α:=ℤ) j]
        have wn:0<=(Δ:ℤ) * ((d:ℤ) * h-2 * u):=
         mul_nonneg (Nat.cast_nonneg Δ) (by linarith only[G,F])
        have wo:0<=u * ((d:ℤ) * h-2 * ((A:ℤ)-wY)):=
         mul_nonneg wa (by linarith only[G])
        have E:0<=(c:ℤ) * (((h:ℤ)^2-2 * h) * ((a.card:ℤ)-A)):=
         mul_nonneg g (mul_nonneg l o)
        have r:(c:ℤ) * (((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * j-f * h^2) -
          (d:ℤ) * h^2 * j =
          (c:ℤ) * (((h:ℤ)^2-2 * h) * ((a.card:ℤ)-A)) +
           (h:ℤ) * ((Δ:ℤ) * ((d:ℤ) * h-2 * u) + u * ((d:ℤ) * h-2 * ((A:ℤ)-wY))):=by
         have J:(f:ℤ)=(A:ℤ)-wY-d:=by linarith
         rw[J,I];dsimp[u];ring
        have wl:=mul_le_mul_of_nonneg_left x g
        have P:(d:ℤ) * h^2 * j<=(c:ℤ) * uoM.mass h μ a:=by
         nlinarith only[wl,r,E,wn,wo,m]
        exact mul_le_mul_of_nonneg_left P e.le
    · have E:0<=(b:ℤ) * (((h:ℤ)^2-2 * h) * ((a.card:ℤ)-A)):=
       mul_nonneg e.le (mul_nonneg l o)
      have Q:0<=2 * (h:ℤ) * ((b:ℤ) * ((j:ℤ)-((A:ℤ)-wY))-(Δ_prof:ℤ)):=
       mul_nonneg (by linarith only[m]) (by linarith only[we])
      have r:(b:ℤ) * (((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * j-f * h^2) -
        2 * (Δ_prof:ℤ) * h =
        (b:ℤ) * ((d:ℤ) * h^2) +
         (b:ℤ) * (((h:ℤ)^2-2 * h) * ((a.card:ℤ)-A)) +
         2 * (h:ℤ) * ((b:ℤ) * ((j:ℤ)-((A:ℤ)-wY))-(Δ_prof:ℤ)):=by
       have J:(f:ℤ)=(A:ℤ)-wY-d:=by linarith
       rw[J];ring
      have z:(b:ℤ) * ((d:ℤ) * h^2)<=(b:ℤ) * (uoM.mass h μ a:ℤ):=by
       linarith only[k,r,E,Q]
      have p:(0:ℤ)<=(b:ℤ) * ((d:ℤ) * h^2):=by positivity
      have K:=mul_le_mul_of_nonneg_left z g
      nlinarith only[K,n,p]
  · have v:(c:ℤ) < j:=lt_of_not_ge n
    have T:(j:ℤ)<=(a.card:ℤ)-wY:=by
     rcases H with M | P
     ·exact M
     ·linarith
    have C:((h:ℤ)^2-2 * h) * j<=((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY):=
     mul_le_mul_of_nonneg_left T l
    have s:(b:ℤ) * ((h:ℤ)^2 * j-f * h^2)-2 * (Δ_prof:ℤ) * h <=
      (b:ℤ) * (uoM.mass h μ a:ℤ):=by
     have M:(b:ℤ) * (((h:ℤ)^2-2 * h) * j + 2 * h * j-f * h^2) <=
       (b:ℤ) * (((h:ℤ)^2-2 * h) * ((a.card:ℤ)-wY) + 2 * h * j-f * h^2):=
      mul_le_mul_of_nonneg_left (by linarith only[C]) e.le
     have P:((h:ℤ)^2-2 * h) * j + 2 * h * j-f * h^2=(h:ℤ)^2 * j-f * h^2:=by ring
     linarith only[k,M,P]
    have K:=mul_le_mul_of_nonneg_left s g
    have L:(Δ_prof:ℤ)<=Δ:=by exact_mod_cast O
    have y:0<=(b:ℤ) * f * h^2 * ((j:ℤ)-c):=by
     have:(0:ℤ)<=(b:ℤ) * f * h^2:=by positivity
     exact mul_nonneg this (by linarith only[v])
    have D:2 * (Δ_prof:ℤ) * c<=(b:ℤ) * Δ * h * j:=by
     have M:(Δ_prof:ℤ) * (2 * c)<=(Δ:ℤ) * (2 * c):=
      mul_le_mul_of_nonneg_right L (by linarith only[g])
     have P:2 * (c:ℤ)<=(b:ℤ) * h * j:=by
      have wm:(2:ℤ)<=(b:ℤ) * h:=by nlinarith only[N,m]
      nlinarith only[wm,v,g]
     have h3:(Δ:ℤ) * (2 * c)<=(Δ:ℤ) * ((b:ℤ) * h * j):=
      mul_le_mul_of_nonneg_left P (Nat.cast_nonneg Δ)
     linarith only[M,h3]
    have r:(c:ℤ) * ((b:ℤ) * ((h:ℤ)^2 * j-f * h^2)-2 * (Δ_prof:ℤ) * h) -
      (b:ℤ) * ((d:ℤ) * h^2 * j) =
      (b:ℤ) * f * h^2 * ((j:ℤ)-c) +
       (h:ℤ) * ((b:ℤ) * Δ * h * j-2 * (Δ_prof:ℤ) * c):=by
     have R:(d:ℤ)=(A:ℤ)-wY-f:=by linarith
     rw[R,I];ring
    nlinarith only[K,r,y,D,m]
 have V:(d:ℤ) * h^2 * j<=(c:ℤ) * uoM.mass h μ a:=
  le_of_mul_le_mul_left q e
 exact_mod_cast V
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma jd3 (e:ℕ) (R:Tri) (x:Irreducible R) (hh:2<=R.natDegree)
  (wG:Polynomial.derivative R≠0) (w q d Δ Δ_prof t f m l:ℕ)
  (wj:80<=R.natDegree) (wQ:e < R.natDegree) (Q:f<=1500) (hq:0 < q) (K:1<=t) (wp:Δ_prof<=Δ)
  (wm:wd R wY<=w) (G:ah1 0 q 1 d R)
  (hF:2 * R.natDegree * w < Fintype.card Fld)
  (y:Idx->Fld[X]) (hy: ∀ i,(y i).natDegree<=q)
  (wM:(m:ℤ) + f=(A:ℤ)-wY) (wL:0 < m)
  (wu:(l:ℤ)=(A:ℤ)-wY + Δ)
  (wC:2 * (A-wY)<=m * R.natDegree)
  (n:(t:ℤ) * (2 * (R.natDegree:ℤ) * w-R.natDegree^2 * wY -
   (∑ i,(Da R (BinaryIRSProfile.domain i) (y i):ℤ)^2)) <=
   (t:ℤ) * f * R.natDegree^2 + 2 * (Δ_prof:ℤ) * R.natDegree)
  (wx:(urs.bsx R BinaryIRSProfile.domain y).card < A)
  (S:Finset Fld) (P:Fld->Fld[X]) (a:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (r: ∀ z∈S,triEval R z (P z)=0)
  (o: ∀ z∈S,A<=(a z).card)
  (B: ∀ z∈S, ∀ i,i∈a z↔(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (wf: ∀ z∈S,
   axu R BinaryIRSProfile.domain y (a z) w wY<=((a z).card:ℤ)-wY \/
   axu R BinaryIRSProfile.domain y (a z) w wY<=l)
  (wa:Δ_prof=0 \/ ∀ z∈S,
   (Δ_prof:ℤ)<=(t:ℤ) * ((w:ℤ)-(∑ i∈a z,(Da R (BinaryIRSProfile.domain i) (y i):ℤ)) +
    ((a z).card-(A:ℤ)))):
  m * S.card<=2 * l * (if 839<=e /\ f<=160 then 1687800 else if 565<=e then 1704700 else if 199<=e then 1704700 else 1788000:ℕ) * (4 * d + 2 * q * R.natDegree + 2) +
   m * (N * d + 2 * R.natDegree * d):=by
 classical
 have wh:1<=R.natDegree:=by omega
 let c:=S.filter fun z=>a z⊆lam BinaryIRSProfile.domain y R/\axs R (P z) z≠0
 let E:=S.filter fun z => ¬ a z⊆lam BinaryIRSProfile.domain y R
 let we:=S.filter fun z=>axs R (P z) z=0
 have wA:=ecg.flD R x.ne_zero q d G
 have hd:1<=d:=by have:=Nat.mul_pos hq (by omega:0 < R.natDegree);omega
 have g: ∀ z∈c, ∀ i∈a z,1<=Da R (BinaryIRSProfile.domain i) (y i):=by
  intro z b i hi
  have wz:=(Finset.mem_filter.mp b).2.1 hi
  have hp:=(Finset.mem_filter.mp wz).2;omega
 have wi: ∀ z∈c, ∃ i∈a z,Da R (BinaryIRSProfile.domain i) (y i) < R.natDegree:=by
  intro z b;by_contra hn;push_neg at hn
  have wH:a z⊆urs.bsx R BinaryIRSProfile.domain y:=by
   intro i hi;apply Finset.mem_filter.mpr
   exact⟨Finset.mem_univ _,le_antisymm (uy0 x wh _ _) (hn i hi)⟩
  have:=(Finset.card_le_card wH).trans_lt wx
  have:=o z (Finset.mem_filter.mp b).1;omega
 have wy:m * c.card<=2 * l * (if 839<=e /\ f<=160 then 1687800 else if 565<=e then 1704700 else if 199<=e then 1704700 else 1788000:ℕ) * (4 * d + 2 * q * R.natDegree + 2):=by
  let h:=R.natDegree
  let μ:Idx->ℕ:=fun i=>Da R (BinaryIRSProfile.domain i) (y i)
  let H:Fld->ℕ:=fun z=>(axu R BinaryIRSProfile.domain y (a z) w wY).toNat
  have hN: ∀ z∈c,0 < axu R BinaryIRSProfile.domain y (a z) w wY:=by
   intro z b;obtain⟨i,hi,hin⟩ := wi z b
   exact uoM.les R x wh wY w q d hd wA wm G
    BinaryIRSProfile.domain y hy z (P z) (a z)
    (hP z (Finset.mem_filter.mp b).1) (r z (Finset.mem_filter.mp b).1)
    (Finset.mem_filter.mp b).2.2 (g z b)
    (fun j hj=>(B z (Finset.mem_filter.mp b).1 j).mp hj) i hi hin
  have v: ∀ z∈c,(H z:ℤ)=axu R BinaryIRSProfile.domain y (a z) w wY:=
   fun z b=>Int.toNat_of_nonneg (hN z b).le
  have wO: ∀ z∈c,0 < H z:=fun z b=>by have:=v z b;have:=hN z b;omega
  let C:= ∏ z∈c,(2 * H z)
  let τ:Fld->ℕ:=fun z=>C/(2 * H z)
  have hC:0 < C:=Finset.prod_pos (fun z b=>Nat.mul_pos (by norm_num) (wO z b))
  have T: ∀ z∈c,2 * τ z * H z=C:=by
   intro z b
   have wE:2 * H z∣C:=Finset.dvd_prod_of_mem (fun z=>2 * H z) b
   have he:=Nat.mul_div_cancel' wE
   change 2 * (C/(2 * H z)) * H z=C;nlinarith only[he]
  have wK: ∀ z∈c,2 * (τ z:ℤ) * axu R BinaryIRSProfile.domain y (a z) w wY<=C:=by
   intro z b;rw[<- v z b];exact_mod_cast (T z b).le
  have V: ∀ i,μ i<=h:=fun i=>uy0 x wh _ _
  let M:=(if 839<=e /\ f<=160 then 427625 else if 565<=e then 425670 else if 199<=e then 425670 else 415000:ℕ)
  let u:=(if 839<=e /\ f<=160 then 419000 else 39000:ℕ)
  have wq:u=39000\/u=419000:=by unfold u;split_ifs<;>simp
  have I:(u+58)*M+(u+1000)*f<=u*427846:=by
   dsimp only[u,M]
   split_ifs<;>omega
  have J: ∀ z∈c,
    415000*h^2<=uoM.mass h μ (a z) /\
    m * (C * h^2)<=2 * l * (τ z * uoM.mass h μ (a z)) /\
    1000*(m*(C*h^2))+((u+58)*M*(2*l)*h^2)*τ z <=
      ((u+1000)*(2*l))*(τ z*uoM.mass h μ (a z)):=by
   intro z b
   have wc:=(Finset.mem_filter.mp b).1
   have wN:(H z:ℤ)<=((a z).card:ℤ)-wY\/(H z:ℤ)<=l:=by
    rw[v z b];exact wf z wc
   have p:Δ_prof=0\/(Δ_prof:ℤ)<=(t:ℤ) * ((H z:ℤ)-((A:ℤ)-wY)):=by
    rcases wa with rfl | wP
    ·exact Or.inl rfl
    · right
      have wl:(H z:ℤ)=(w:ℤ)-wY-(∑ i∈a z,(μ i:ℤ)) + (a z).card:=
       (v z b).trans (u6A.cN0 μ (a z) w wY (g z b))
      have wR:=wP z wc
      have ww:(H z:ℤ)-((A:ℤ)-wY) =
        (w:ℤ)-(∑ i∈a z,(μ i:ℤ)) + ((a z).card-(A:ℤ)):=by
       linarith only[wl]
      rwa [ww]
   refine⟨?_, ?_⟩
   · exact i9M h w (H z) Δ_prof t f μ (a z)
      wj Q K V (g z b) (o z wc) (v z b) p n
   have hl:=l1Y h w (H z) Δ Δ_prof t f m l μ (a z)
    hh K wp V (g z b) (o z wc) (v z b) wM wu wC wN p n
   have hm:=Nat.mul_le_mul_left (2 * τ z) hl
   have he:=congrArg (fun k:ℕ=>m * k * h^2) (T z b)
   constructor
   ·nlinarith only[hm,he]
   · refine imU u wq M h (H z) m l (τ z) C _ (by omega) (T z b) hl ?_
     by_cases wr:839<=e /\ f<=160
     · rw[show u=419000 from if_pos wr] at I ⊢
       exact ntR h w (H z) Δ_prof t f μ (a z)
         (by omega) Q K V (g z b) (o z wc) (v z b) p n M I
     · rw[show u=39000 from if_neg wr] at I ⊢
       exact isT h w (H z) Δ_prof t f μ (a z)
         wj Q K V (g z b) (o z wc) (v z b) p n M I
  let O:= ∑ z∈c,τ z*uoM.mass h μ (a z)
  let ws:=2*l
  let F:=(if 839<=e /\ f<=160 then 1687800 else if 565<=e then 1704700 else if 199<=e then 1704700 else 1788000:ℕ)
  let W:=C*h^2*(4*d+2*q*h+2)
  have hs:=Finset.sum_le_sum (s:=c) (fun z b=>(J z b).2.1)
  have D:=Finset.sum_le_sum (s:=c) (fun z b=>(J z b).2.2)
  simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum] at hs D
  have wt:O<=1788000*W:=by
   have wg:=Finset.sum_le_sum (s:=c) (fun z b=>Nat.mul_le_mul_left (τ z) (J z b).1)
   rw[<-Finset.sum_mul] at wg
   have U:=fSI 0 f R x wh w q d C hd wA hC wm G y hy c P a τ
    (fun z b=>hP z (Finset.mem_filter.mp b).1)
    (fun z b=>r z (Finset.mem_filter.mp b).1)
    (fun _ b=>(Finset.mem_filter.mp b).2.2) g
    (fun z b=>B z (Finset.mem_filter.mp b).1) wK
    (fun z b=>o z (Finset.mem_filter.mp b).1) (by
     rw[if_neg (by omega: ¬(839<=(0:ℕ)/\f<=160)),
       if_neg (by decide: ¬(565<=(0:ℕ))),if_neg (by decide: ¬(199<=(0:ℕ)))]
     exact wg)
   change O<=C*h^2*1788000*(4*d+2*q*h+2) at U
   unfold W
   nlinarith only[U]
  have wk:(∑ z∈c,τ z)*(M*h^2)<=O->O<=F*W:=by
   intro wF
   have L:=fSI e f R x wh w q d C hd wA hC wm G y hy c P a τ
    (fun z b=>hP z (Finset.mem_filter.mp b).1)
    (fun z b=>r z (Finset.mem_filter.mp b).1)
    (fun _ b=>(Finset.mem_filter.mp b).2.2) g
    (fun z b=>B z (Finset.mem_filter.mp b).1) wK
    (fun z b=>o z (Finset.mem_filter.mp b).1) wF
   change O<=C*h^2*F*(4*d+2*q*h+2) at L
   unfold W
   nlinarith only[L]
  have wI:1684296<=F:=by unfold F;split_ifs<;>decide
  have wJ:(C * h^2) * (m * c.card) <=
    (C * h^2) * (2 * l * (if 839<=e /\ f<=160 then 1687800 else if 565<=e then 1704700 else if 199<=e then 1704700 else 1788000:ℕ) * (4 * d + 2 * q * h + 2)):=by
   have wB:=iqz u wq M (c.card*(m*(C*h^2))) ws h (∑ z∈c,τ z) O W F
    wI wt hs (by dsimp only[O,ws];nlinarith only[D]) wk
   dsimp only[ws,F,W] at wB
   nlinarith only[wB]
  exact Nat.le_of_mul_le_mul_left wJ (Nat.mul_pos hC (pow_pos (by dsimp[h];omega) 2))
 have wb:E.card<=N * d:=hCZ R x.ne_zero q d N G
  (by rw[BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P a r
  (fun z b i hi=>(B z b i).mp hi)
 have wv:we.card<=2 * R.natDegree * d:=
  hCX R x (by omega) wG wY w q d wm G hF S P r
 have wo:S⊆c∪E∪we:=by
  intro z b
  by_cases ha:a z⊆lam BinaryIRSProfile.domain y R
  · by_cases wD:axs R (P z) z=0
    ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨b,wD⟩)
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨b,ha,wD⟩))
  ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨b,ha⟩))
 have wn:S.card<=c.card + E.card + we.card:=
  (Finset.card_le_card wo).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_right (Finset.card_union_le _ _) _))
 nlinarith only[wn,wy,wb,wv]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma ljX (R:Tri) (j:Irreducible R) (hh:1<=R.natDegree)
  (wl:Polynomial.derivative R≠0) (w q d Δ c β:ℕ) (hq:0<q)
  (W:wd R wY<=w) (p:ah1 0 q 1 d R)
  (hF:2*R.natDegree*w<Fintype.card Fld)
  (T:(c:ℤ)=(A:ℤ)-wY+Δ)
  (wg:10000*R.natDegree<=β)
  (y:Idx->Fld[X]) (hy: ∀ i,(y i).natDegree<=q)
  (C:(∑ i,Da R (BinaryIRSProfile.domain i) (y i))+β=R.natDegree*A)
  (S:Finset Fld) (P:Fld->Fld[X]) (b:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (k: ∀ z∈S,triEval R z (P z)=0)
  (o: ∀ z∈S,A<=(b z).card)
  (r: ∀ z∈S,∀ i∈b z,(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (l: ∀ z∈S,
   axu R BinaryIRSProfile.domain y (b z) w wY<=((b z).card:ℤ)-wY \/
   axu R BinaryIRSProfile.domain y (b z) w wY<=c):
  10000^2*S.card<=2*c*(8*N*d+10000*(4*q*R.natDegree+1)) +
   10000^2*(N*d+2*R.natDegree*d):=by
 classical
 by_cases hS:S.Nonempty
 ·obtain⟨z₀,hz₀⟩:=hS
  let h:=R.natDegree
  let μ:Idx->ℕ:=fun i=>Da R (BinaryIRSProfile.domain i) (y i)
  let e:=S.filter fun z=>b z⊆lam BinaryIRSProfile.domain y R/\axs R (P z) z≠0
  let f:=S.filter fun z=> ¬ b z⊆lam BinaryIRSProfile.domain y R
  let u:=S.filter fun z=>axs R (P z) z=0
  have n: ∀ z∈e,∀ i∈b z,1<=μ i:=by
   intro z g i hi
   have wc:=(Finset.mem_filter.mp g).2.1 hi
   have hp:=(Finset.mem_filter.mp wc).2;dsimp only[μ];omega
  have wb:10000^2*e.card<=2*c*(8*N*d+10000*(4*q*h+1)):=by
   by_cases L:e.Nonempty
   ·obtain⟨zg,hzg⟩:=L
    have M:=(Finset.mem_filter.mp hzg).1
    have we:h*wY<=w:=by
     have:=hBM R j.ne_zero wY
     rw[mul_comm] at this
     exact this.trans W
    have m:axu R BinaryIRSProfile.domain y (b zg) w wY =
      (w:ℤ)-wY-(∑ i∈b zg,(μ i:ℤ))+(b zg).card:=
     u6A.cN0 μ (b zg) w wY (n zg hzg)
    have B: ∑ i∈b zg,μ i <= ∑ i,μ i:=
     Finset.sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)
    have O:(w:ℤ) - ∑ i∈b zg,(μ i:ℤ)<=Δ:=by
     rcases l zg M with h1 | h2
     ·rw[m] at h1;linarith
     ·rw[m] at h2;have:(A:ℤ)<=(b zg).card:=by exact_mod_cast o zg M
      linarith
    have wh:β<=4*h*c:=by
     have h1:(h:ℤ)*wY<=w:=by exact_mod_cast we
     have h2:(∑ i∈b zg,(μ i:ℤ)) <= ∑ i,(μ i:ℤ):=by exact_mod_cast B
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast C
     have wo:(1:ℤ)<=h:=by exact_mod_cast hh
     have wf:(0:ℤ)<=Δ:=Nat.cast_nonneg Δ
     have wm:(0:ℤ)<=(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     exact_mod_cast (show (β:ℤ)<=4*h*c by nlinarith only[h1,h2,h3,O,wo,wf,wm,T])
    let Q:= ∑ i,(d-q*μ i)
    let U:=4*(∑ i,μ i)+β
    let E:=u9k.parameter h q Q β
    have wr:q*h<=d:=ecg.flD R j.ne_zero q d p
    have wq: ∀ i,q*μ i<=d:=fun i=>
     (Nat.mul_le_mul_left q (uy0 j hh _ _)).trans wr
    have hQ:(Q:ℤ) = ∑ i,((d:ℤ)-q*μ i):=by
     dsimp only[Q];rw[Nat.cast_sum]
     apply Finset.sum_congr rfl;intro i _;rw[Nat.cast_sub (wq i),Nat.cast_mul]
    have wi:Q<=N*d:=by
     calc
      Q <= ∑ _:Idx,d:=Finset.sum_le_sum fun i _=>Nat.sub_le _ _
      _=Fintype.card Idx*d:=by simp
      _=N*d:=by rw[BinaryIRSProfile.card_index];rfl
    have s:0<β:=by clear*-hh wg;omega
    have hU:0<U:=by dsimp[U];omega
    have v: ∀ z∈e,(β:ℤ)+4*h*((b z).card-A:ℕ) <=
      umQ.a66 (fun _=>4*h) (b z) U:=by
     intro z g
     have J:=(Finset.mem_filter.mp g).1
     have F:=o z J
     unfold umQ.a66
     simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_sub F]
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast C
     dsimp[U];push_cast;linarith only[h3]
    have x: ∀ z∈e,
      axu R BinaryIRSProfile.domain y (b z) w wY <=
       c+((b z).card-A:ℕ):=by
     intro z g
     have J:=(Finset.mem_filter.mp g).1
     have F:=o z J
     rw[Nat.cast_sub F]
     rcases l z J with h1 | h2
     ·linarith
     ·linarith
    have hb: ∀ z∈e,0<umQ.a66 (fun _=>4*h) (b z) U:=fun z g=>by
     have wj:=v z g
     have hx:(0:ℤ)<=4*h*((b z).card-A:ℕ):=by positivity
     have ws:(0:ℤ)<β:=by exact_mod_cast s
     linarith
    have I: ∀ z∈e,2*(β:ℤ)*axu R BinaryIRSProfile.domain y (b z) w wY <=
      (2*c:ℕ)*umQ.a66 (fun _=>4*h) (b z) U:=by
     intro z g
     have wp:=x z g
     have wj:=v z g
     have K:(β:ℤ)<=4*h*c:=by exact_mod_cast wh
     have h1:=mul_le_mul_of_nonneg_left wp (show 0<=2*(β:ℤ) by positivity)
     have h2:=mul_le_mul_of_nonneg_right K (Nat.cast_nonneg ((b z).card-A))
     have h3:=mul_le_mul_of_nonneg_left wj (show 0<=2*(c:ℤ) by positivity)
     push_cast;linarith only[h1,h2,h3]
    have V:0<c:=by
     have:(0:ℤ)<(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     omega
    have hc:=umQ.cpz R j wY w q d U E (2*c) W p
     BinaryIRSProfile.domain y hy (fun _=>4*h) hU
     (u9k.l9K h q Q β) (by positivity)
     (fun _=>u9k.l9L h q Q β)
     (u9k.lZ2 h q d Q β μ (by omega) s hQ)
     e P b (fun _=>β)
     (fun z g=>hP z (Finset.mem_filter.mp g).1)
     (fun z g=>k z (Finset.mem_filter.mp g).1)
     (fun _ g=>(Finset.mem_filter.mp g).2.2) n
     (fun z g=>r z (Finset.mem_filter.mp g).1) hb I
    have wn:e.card*β<=h*(2*c)*E:=by simpa using hc
    have G:10000*e.card<=2*c*E:=by
     apply le_of_mul_le_mul_left (a:=h) ?_ (by omega)
     calc
      h*(10000*e.card)=e.card*(10000*h):=by ring
      _<=e.card*β:=Nat.mul_le_mul_left _ wg
      _<=h*(2*c)*E:=wn
      _=h*(2*c*E):=by ring
    have hk:10000*(8*h*Q/β)<=8*Q:=by
     apply le_of_mul_le_mul_left (a:=h) ?_ (by omega)
     calc
      h*(10000*(8*h*Q/β))=(10000*h)*(8*h*Q/β):=by ring
      _<=β*(8*h*Q/β):=Nat.mul_le_mul_right _ wg
      _<=8*h*Q:=Nat.mul_div_le _ _
      _=h*(8*Q):=by ring
    have hE:10000*E<=8*N*d+10000*(4*q*h+1):=by
     change 10000*(8*h*Q/β+4*q*h+1)<=_
     rw[Nat.add_assoc,Nat.mul_add]
     exact Nat.add_le_add_right (hk.trans (by
      simpa only[Nat.mul_assoc] using Nat.mul_le_mul_left 8 wi)) _
    calc
     10000^2*e.card=10000*(10000*e.card):=by ring
     _<=10000*(2*c*E):=Nat.mul_le_mul_left 10000 G
     _=2*c*(10000*E):=by ring
     _<=2*c*(8*N*d+10000*(4*q*h+1)):=Nat.mul_le_mul_left _ hE
   ·rw[Finset.not_nonempty_iff_eq_empty.mp L];simp
  have t:f.card<=N*d:=hCZ R j.ne_zero q d N p
   (by rw[BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P b k r
  have wa:u.card<=2*R.natDegree*d:=
   hCX R j (by omega) wl wY w q d W p hF S P k
  have H:S⊆e∪f∪u:=by
   intro z g
   by_cases ha:b z⊆lam BinaryIRSProfile.domain y R
   ·by_cases wk:axs R (P z) z=0
    ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨g,wk⟩)
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨g,ha,wk⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨g,ha⟩))
  have D:S.card<=e.card+f.card+u.card:=
   (Finset.card_le_card H).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  nlinarith only[D,wb,t,wa]
 ·rw[Finset.not_nonempty_iff_eq_empty.mp hS];simp
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma gb6
  (e f:Idx->Fld) (w b c d Δ Δ_prof r l m:ℕ)
  (w8:1<=w) (w3:1<=c) (xa:79<=c) (wI:r<=1500) (F:0 < l) (wB:Δ_prof<=Δ)
  (wX:(l:ℤ) + r=(A:ℤ)-wY)
  (wH:(m:ℤ)=(A:ℤ)-wY + Δ)
  (wP:2 * (A-wY)<=l * (c + 1))
  (R:Tri) (L:Irreducible R) (hh:1<=R.natDegree)
  (q p:ℕ) (hq:1<=q) (wM:1<=p)
  (E:q * R.natDegree=w * b) (wg:R.natDegree<=b)
  (wi:ah1 0 q 1 d R)
  (hF:2 * R.natDegree * wd R wY < Fintype.card Fld)
  (wk:(urs.bsx R BinaryIRSProfile.domain (linePow e f q)).card < A)
  (g:(p:ℤ) * (2 * (R.natDegree:ℤ) * wd R wY-R.natDegree^2 * wY -
   (∑ i,(Da R (BinaryIRSProfile.domain i) (linePow e f q i):ℤ)^2)) <=
   (p:ℤ) * r * R.natDegree^2 + 2 * (Δ_prof:ℤ) * R.natDegree)
  (S:Finset Fld) (P:Fld->Fld[X]) (n:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (u: ∀ z∈S,triEval R z (P z)=0)
  (B: ∀ z∈S,A<=(n z).card)
  (D: ∀ z∈S, ∀ i,i∈n z↔(P z).eval (BinaryIRSProfile.domain i)=e i + z^q * f i)
  (wD: ∀ z∈S,ufs e f (n z))
  (I: ∀ z∈S,
   axu R BinaryIRSProfile.domain (linePow e f q) (n z) (wd R wY) wY <=
    ((n z).card:ℤ)-wY \/
   axu R BinaryIRSProfile.domain (linePow e f q) (n z) (wd R wY) wY<=m)
  (y:Δ_prof=0 \/ ∀ z∈S,
   (Δ_prof:ℤ)<=(p:ℤ) * ((wd R wY:ℤ) -
    (∑ i∈n z,(Da R (BinaryIRSProfile.domain i) (linePow e f q i):ℤ)) +
    ((n z).card-(A:ℤ))))
  (o k:ℚ)
  (wf:(2 * (c:ℚ)-1) + (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1 + (2 * (wY:ℚ)-1) * (2 * (c:ℚ)-1) + 2 * ((c-(2 * wY + 1):ℕ):ℚ))<=o)
  (we:(1:ℚ)<=o)
  (wt:((2 * m * (if 839<=c /\ r<=160 then 1687800 else if 565<=c then 1704700 else if 199<=c then 1704700 else 1788000:ℕ) * 4:ℕ):ℚ)/(l:ℚ) + (N:ℚ)<=o)
  (v:(w:ℚ) * ((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) + ((N-wY-1:ℕ):ℚ))<=k)
  (wu:((2 * m * (if 839<=c /\ r<=160 then 1687800 else if 565<=c then 1704700 else if 199<=c then 1704700 else 1788000:ℕ) * (2 * w + 2):ℕ):ℚ)/(l:ℚ)<=k):
  (S.card:ℚ)<=o * (d:ℚ) + 4 * (b:ℚ) * (d:ℚ) + k * (b:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q p S P n with
 | ind h ih =>
  subst heq
  by_cases wa:R.natDegree<=c
  · have hH: ∀ j a,((R.coeff j).coeff a).natDegree<=d:=
     uwg R q d wi
    have wR:=un4 e f q hq R R.natDegree d L.ne_zero le_rfl hH
     S P n hP u B (fun z hz i hi=>(D z hz i).mp hi) wD
    have wn:max (d:ℚ) (uhQ q R.natDegree d) <=
      o * (d:ℚ) + 4 * (b:ℚ) * (d:ℚ) + k * (b:ℚ):=by
     apply max_le
     · have h1:(0:ℚ)<=4 * (b:ℚ) * (d:ℚ):=by positivity
       have h2:(0:ℚ)<=k * (b:ℚ):=by
        have:(0:ℚ)<=k:=le_trans (by positivity) v
        positivity
       nlinarith only[we,h1,h2,show (0:ℚ)<=(d:ℚ) by positivity]
     · unfold uhQ
       dsimp only
       have G:(q:ℚ) * (R.natDegree:ℚ)=(w:ℚ) * (b:ℚ):=by exact_mod_cast E
       have wh:(R.natDegree:ℚ)<=(c:ℚ):=by exact_mod_cast wa
       have wq:((R.natDegree-(2 * wY + 1):ℕ):ℚ)<=((c-(2 * wY + 1):ℕ):ℚ):=by
        exact_mod_cast Nat.sub_le_sub_right wa (2 * wY + 1)
       have W:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
       have wr:(1:ℚ)<=2 * (wY:ℚ)-1:=by dsimp[wY];norm_num
       have wp:1 + (2 * (wY:ℚ)-1) * (2 * (R.natDegree:ℚ)-1) +
         2 * ((R.natDegree-(2 * wY + 1):ℕ):ℚ) <=
         1 + (2 * (wY:ℚ)-1) * (2 * (c:ℚ)-1) + 2 * ((c-(2 * wY + 1):ℕ):ℚ):=by
        nlinarith only[wh,wq,wr]
       have C:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
       have Q:(0:ℚ)<=(b:ℚ):=Nat.cast_nonneg b
       have wA:=mul_le_mul_of_nonneg_left wp (mul_nonneg W C)
       rw[G,mul_right_comm (q:ℚ) ((N-wY-1:ℕ):ℚ) (R.natDegree:ℚ),G]
       nlinarith only[wf,v,wh,wA,C,Q,
        show (0:ℚ)<=4 * (b:ℚ) * (d:ℚ) by positivity]
    exact wR.trans wn
  · have wS:c + 1<=R.natDegree:=by omega
    by_cases hY:Polynomial.derivative R=0
    · by_cases hX:unf.aHn R=0
      · let T:=cQT R
        have s:aID T=R:=flB R hY hX
        have wx:Irreducible T:=hC9 R L hY hX
        have wE:R.natDegree=T.natDegree * 2:=by rw[<- s,ecq]
        have wJ:1<=T.natDegree:=by omega
        have wQ:T.natDegree < R.natDegree:=by omega
        have H:wd R wY=2 * wd T wY:=by
         rw[<- s,hDr T wx.ne_zero wY]
        let S':=S.image (bSN:Fld->Fld)
        let P':Fld->Fld[X]:=fun t=>P (t^2)
        let x:Fld->Finset Idx:=fun t=>n (t^2)
        have J: ∀ t∈S',t^2∈S:=by
         intro t O;obtain⟨z,hz,rfl⟩ := Finset.mem_image.mp O;simpa using hz
        have ww:S'.card=S.card:=Finset.card_image_of_injective S hDs
        have xc:ah1 0 (2 * q) 1 d T:=hDb T q d (by rwa [s])
        have wW:2 * T.natDegree * wd T wY < Fintype.card Fld:=
         (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
        have wF: ∀ i,Polynomial.expand Fld 2 (linePow e f q i)=linePow e f (2 * q) i:=
         flA e f q
        have hm: ∀ i,Da R (BinaryIRSProfile.domain i) (linePow e f q i) =
          2 * Da T (BinaryIRSProfile.domain i) (linePow e f (2 * q) i):=by
         intro i;rw[<- s,flC T wx.ne_zero,wF]
        have wz:(urs.bsx T BinaryIRSProfile.domain (linePow e f (2 * q))).card < A:=by
         have wy:urs.bsx R BinaryIRSProfile.domain (linePow e f q) =
           urs.bsx T BinaryIRSProfile.domain (linePow e f (2 * q)):=by
          rw[<- s,k4c.k4j T wx.ne_zero]
          simp only[wF]
         exact wy ▸ wk
        have V:((2 * p:ℕ):ℤ) * (2 * (T.natDegree:ℤ) * wd T wY-T.natDegree^2 * wY -
          (∑ i,(Da T (BinaryIRSProfile.domain i) (linePow e f (2 * q) i):ℤ)^2)) <=
          ((2 * p:ℕ):ℤ) * r * T.natDegree^2 + 2 * (Δ_prof:ℤ) * T.natDegree:=by
         rw[wE,H] at g
         simp_rw [hm,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at g
         rw[<- Finset.mul_sum] at g
         push_cast at g ⊢
         linarith only[g]
        have wj: ∀ t∈S',triEval T t (P' t)=0:=by
         intro t O
         have hc:=u _ (J t O)
         rw[<- s] at hc
         exact eq_zero_of_pow_eq_zero ((hDm T t (P' t)).symm.trans hc)
        have wm: ∀ t∈S', ∀ i,i∈x t ↔
          (P' t).eval (BinaryIRSProfile.domain i)=e i + t^(2 * q) * f i:=by
         intro t O i
         have w5:=D _ (J t O) i
         rwa [show (t^2)^q=t^(2 * q) by rw[<- pow_mul]] at w5
        have wb: ∀ t∈S',
          axu T BinaryIRSProfile.domain (linePow e f (2 * q)) (x t) (wd T wY) wY <=
           ((x t).card:ℤ)-wY \/
          axu T BinaryIRSProfile.domain (linePow e f (2 * q)) (x t) (wd T wY) wY<=m:=by
         intro t O
         have xb:=J t O
         let M:ℤ:= ∑ i∈x t,((Da T (BinaryIRSProfile.domain i) (linePow e f (2 * q) i)-1:ℕ):ℤ)
         let ws:ℤ:= ∑ i∈x t,((Da R (BinaryIRSProfile.domain i) (linePow e f q i)-1:ℕ):ℤ)
         have wN:ws<=2 * M + (x t).card:=by
          have w7: ∀ i∈x t,
            ((Da R (BinaryIRSProfile.domain i) (linePow e f q i)-1:ℕ):ℤ) <=
            2 * ((Da T (BinaryIRSProfile.domain i) (linePow e f (2 * q) i)-1:ℕ):ℤ) + 1:=by
           intro i _;rw[hm i];omega
          calc
           ws <= ∑ i∈x t,(2 * ((Da T (BinaryIRSProfile.domain i) (linePow e f (2 * q) i)-1:ℕ):ℤ) + 1):=
             Finset.sum_le_sum w7
           _=2 * M + (x t).card:=by
             rw[Finset.sum_add_distrib, <- Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
         by_cases w1:(wd T wY:ℤ)-M<=(x t).card
         ·left;change (wd T wY:ℤ)-wY-M<=_;linarith
         · have K:axu T BinaryIRSProfile.domain (linePow e f (2 * q)) (x t) (wd T wY) wY <=
            axu R BinaryIRSProfile.domain (linePow e f q) (n (t^2)) (wd R wY) wY:=by
            change (wd T wY:ℤ)-wY-M<=(wd R wY:ℤ)-wY-ws
            have wV:(wd R wY:ℤ)=2 * (wd T wY:ℤ):=by exact_mod_cast H
            linarith
           rcases I (t^2) xb with h1 | h2
           ·left;exact K.trans h1
           ·right;exact K.trans h2
        have U:Δ_prof=0 \/ ∀ t∈S',
          (Δ_prof:ℤ)<=((2 * p:ℕ):ℤ) * ((wd T wY:ℤ) -
           (∑ i∈x t,(Da T (BinaryIRSProfile.domain i) (linePow e f (2 * q) i):ℤ)) +
           ((x t).card-(A:ℤ))):=by
         rcases y with rfl | w4
         ·exact Or.inl rfl
         · right;intro t O
           have wl:=w4 (t^2) (J t O)
           have wV:(wd R wY:ℤ)=2 * (wd T wY:ℤ):=by exact_mod_cast H
           have w9:(∑ i∈x t,(Da R (BinaryIRSProfile.domain i) (linePow e f q i):ℤ)) =
             2 * (∑ i∈x t,(Da T (BinaryIRSProfile.domain i) (linePow e f (2 * q) i):ℤ)):=by
            simp_rw [hm,Nat.cast_mul,Nat.cast_ofNat];rw[<- Finset.mul_sum]
           have wL:(0:ℤ)<=((x t).card:ℤ)-A:=by
            have:(A:ℤ)<=(x t).card:=by exact_mod_cast B _ (J t O)
            linarith
           have wo:(0:ℤ)<=p:=Nat.cast_nonneg p
           change (Δ_prof:ℤ)<=(p:ℤ) * ((wd R wY:ℤ) -
             (∑ i∈x t,(Da R (BinaryIRSProfile.domain i) (linePow e f q i):ℤ)) +
             ((x t).card-(A:ℤ))) at wl
           rw[wV,w9] at wl
           push_cast
           nlinarith only[wl,wL,wo]
        have w0:=ih T.natDegree wQ T wx wJ (2 * q) (2 * p) (by omega) (by omega)
         (by rw[<- E,wE];ring) (by omega) xc wW wz V
         S' P' x (fun t O=>hP _ (J t O)) wj (fun t O=>B _ (J t O))
         wm (fun t O=>wD _ (J t O)) wb U rfl
        rwa [ww] at w0
      · have hc:=unf.hCY R L (by omega) hY hX (wd R wY)
         (uoN.u32 R wY) hF S P u
        have xd:=flq.hDE R L.ne_zero q d (by omega) wi
        have hm:S.card<=4 * b * d:=by nlinarith only[hc,xd,wg]
        have h1:(0:ℚ)<=o * (d:ℚ):=mul_nonneg (le_trans (by norm_num) we) (Nat.cast_nonneg _)
        have h2:(0:ℚ)<=k * (b:ℚ):=mul_nonneg (le_trans (by positivity) v) (Nat.cast_nonneg _)
        have w6:(S.card:ℚ)<=4 * (b:ℚ) * (d:ℚ):=by exact_mod_cast hm
        linarith only[w6,h1,h2]
    · have w2:2<=R.natDegree:=by omega
      have wG:2 * (A-wY)<=l * R.natDegree:=wP.trans (Nat.mul_le_mul_left l wS)
      have hc:=jd3 c R L w2 hY (wd R wY) q d Δ Δ_prof p r l m
       (by omega) (by omega) wI (by omega) wM wB le_rfl wi hF (linePow e f q) (ugF e f q)
       wX F wH wG g wk S P n hP u B
       (fun z hz i=>by rw[udz];exact D z hz i) I y
      have wC:(0:ℚ) < (l:ℚ):=by exact_mod_cast F
      have wK:(l:ℚ) * (S.card:ℚ) <=
        (2 * m * (if 839<=c /\ r<=160 then 1687800 else if 565<=c then 1704700 else if 199<=c then 1704700 else 1788000:ℕ):ℕ) * (4 * (d:ℚ) + 2 * (q:ℚ) * (R.natDegree:ℚ) + 2) +
        (l:ℚ) * ((N:ℚ) * (d:ℚ) + 2 * (R.natDegree:ℚ) * (d:ℚ)):=by
       have wT:((l * S.card:ℕ):ℚ) <=
         ((2 * m * (if 839<=c /\ r<=160 then 1687800 else if 565<=c then 1704700 else if 199<=c then 1704700 else 1788000:ℕ) * (4 * d + 2 * q * R.natDegree + 2) + l * (N * d + 2 * R.natDegree * d):ℕ):ℚ):=by
        exact_mod_cast hc
       push_cast at wT ⊢;linarith only[wT]
      have G:(q:ℚ) * (R.natDegree:ℚ)=(w:ℚ) * (b:ℚ):=by exact_mod_cast E
      have wc:(1:ℚ)<=(b:ℚ):=by exact_mod_cast (le_trans hh wg)
      have wv:(R.natDegree:ℚ)<=(b:ℚ):=by exact_mod_cast wg
      have wU:(S.card:ℚ) <=
        (((2 * m * (if 839<=c /\ r<=160 then 1687800 else if 565<=c then 1704700 else if 199<=c then 1704700 else 1788000:ℕ) * 4:ℕ):ℚ)/(l:ℚ) + (N:ℚ)) * (d:ℚ) +
        2 * (R.natDegree:ℚ) * (d:ℚ) +
        (((2 * m * (if 839<=c /\ r<=160 then 1687800 else if 565<=c then 1704700 else if 199<=c then 1704700 else 1788000:ℕ) * (2 * w + 2):ℕ):ℚ)/(l:ℚ)) * (b:ℚ):=by
       refine le_of_mul_le_mul_left ?_ wC
       have wZ:(0:ℚ)<=2 * ((2 * m * (if 839<=c /\ r<=160 then 1687800 else if 565<=c then 1704700 else if 199<=c then 1704700 else 1788000:ℕ):ℕ):ℚ):=by positivity
       have wO:=mul_le_mul_of_nonneg_left wc wZ
       field_simp [wC.ne']
       push_cast at wK wO ⊢
       rw[mul_assoc (2:ℚ) (q:ℚ) (R.natDegree:ℚ),G] at wK
       linarith only[wK,wO]
      have C:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
      have Q:(0:ℚ)<=(b:ℚ):=Nat.cast_nonneg b
      nlinarith only[wU,wt,wu,wv,C,Q]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma lkE
  (c e:Idx->Fld) (r b m d Δ f:ℕ)
  (wM:1<=r) (wI:1<=m)
  (wr:(f:ℤ)=(A:ℤ)-wY+Δ)
  (R:Tri) (B:Irreducible R) (hh:1<=R.natDegree)
  (q:ℕ) (hq:1<=q) (v:q*R.natDegree=r*b) (V:R.natDegree<=b)
  (F:ah1 0 q 1 d R)
  (hF:2*R.natDegree*wd R wY<Fintype.card Fld)
  (wu:10000*R.natDegree<=R.natDegree*A - ∑ i,Da R (BinaryIRSProfile.domain i) (linePow c e q i))
  (S:Finset Fld) (P:Fld->Fld[X]) (l:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (n: ∀ z∈S,triEval R z (P z)=0)
  (D: ∀ z∈S,A<=(l z).card)
  (u: ∀ z∈S,∀ i∈l z,(P z).eval (BinaryIRSProfile.domain i)=c i+z^q*e i)
  (wp: ∀ z∈S,ufs c e (l z))
  (x: ∀ z∈S,
   axu R BinaryIRSProfile.domain (linePow c e q) (l z) (wd R wY) wY <=
    ((l z).card:ℤ)-wY \/
   axu R BinaryIRSProfile.domain (linePow c e q) (l z) (wd R wY) wY<=f)
  (g k:ℚ)
  (U:(2*(m:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(m:ℚ)-1)+2*((m-(2*wY+1):ℕ):ℚ))<=g)
  (Q:(1:ℚ)<=g)
  (wi:((16*f*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)<=g)
  (o:(r:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=k)
  (wj:((2*f*(4*r+1):ℕ):ℚ)/(10000:ℚ)<=k):
  (S.card:ℚ)<=g*(d:ℚ)+4*(b:ℚ)*(d:ℚ)+k*(b:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q S P l with
 | ind h ih=>
  subst heq
  by_cases I:R.natDegree<=m
  ·have hH: ∀ j a,((R.coeff j).coeff a).natDegree<=d:=
    uwg R q d F
   have wy:=un4 c e q hq R R.natDegree d B.ne_zero le_rfl hH
    S P l hP n D u wp
   have wc:max (d:ℚ) (uhQ q R.natDegree d) <=
     g*(d:ℚ)+4*(b:ℚ)*(d:ℚ)+k*(b:ℚ):=by
    apply max_le
    ·have h1:(0:ℚ)<=4*(b:ℚ)*(d:ℚ):=by positivity
     have h2:(0:ℚ)<=k*(b:ℚ):=mul_nonneg (le_trans (by positivity) o) (Nat.cast_nonneg _)
     nlinarith only[Q,h1,h2,show (0:ℚ)<=(d:ℚ) by positivity]
    ·unfold uhQ
     dsimp only
     have w:(q:ℚ)*(R.natDegree:ℚ)=(r:ℚ)*(b:ℚ):=by exact_mod_cast v
     have W:(R.natDegree:ℚ)<=(m:ℚ):=by exact_mod_cast I
     have wf:((R.natDegree-(2*wY+1):ℕ):ℚ)<=((m-(2*wY+1):ℕ):ℚ):=by
      exact_mod_cast Nat.sub_le_sub_right I (2*wY+1)
     have G:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
     have wg:(1:ℚ)<=2*(wY:ℚ)-1:=by dsimp[wY];norm_num
     have we:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
       2*((R.natDegree-(2*wY+1):ℕ):ℚ) <=
       1+(2*(wY:ℚ)-1)*(2*(m:ℚ)-1)+2*((m-(2*wY+1):ℕ):ℚ):=by
      nlinarith only[W,wf,wg]
     have s:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
     have E:(0:ℚ)<=(b:ℚ):=Nat.cast_nonneg b
     have wn:=mul_le_mul_of_nonneg_left we (mul_nonneg G s)
     rw[w,mul_right_comm (q:ℚ) ((N-wY-1:ℕ):ℚ) (R.natDegree:ℚ),w]
     nlinarith only[U,o,W,wn,s,E,
      show (0:ℚ)<=4*(b:ℚ)*(d:ℚ) by positivity]
   exact wy.trans wc
  ·by_cases hY:Polynomial.derivative R=0
   ·by_cases hX:unf.aHn R=0
    ·let T:=cQT R
     have p:aID T=R:=flB R hY hX
     have ws:Irreducible T:=hC9 R B hY hX
     have wq:R.natDegree=T.natDegree*2:=by rw[<- p,ecq]
     have wt:1<=T.natDegree:=by omega
     have wx:T.natDegree<R.natDegree:=by omega
     have wm:wd R wY=2*wd T wY:=by
      rw[<- p,hDr T ws.ne_zero wY]
     let S':=S.image (bSN:Fld->Fld)
     let P':Fld->Fld[X]:=fun t=>P (t^2)
     let J:Fld->Finset Idx:=fun t=>l (t^2)
     have L: ∀ t∈S',t^2∈S:=by
      intro t M;obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp M;simpa using hz
     have wl:S'.card=S.card:=Finset.card_image_of_injective S hDs
     have wO:ah1 0 (2*q) 1 d T:=hDb T q d (by rwa [p])
     have wE:2*T.natDegree*wd T wY<Fintype.card Fld:=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
     have wC: ∀ i,Polynomial.expand Fld 2 (linePow c e q i)=linePow c e (2*q) i:=
      flA c e q
     have hm: ∀ i,Da R (BinaryIRSProfile.domain i) (linePow c e q i) =
       2*Da T (BinaryIRSProfile.domain i) (linePow c e (2*q) i):=by
      intro i;rw[<- p,flC T ws.ne_zero,wC]
     have wD:10000*T.natDegree<=T.natDegree*A -
       ∑ i,Da T (BinaryIRSProfile.domain i) (linePow c e (2*q) i):=by
      simp_rw[hm] at wu
      rw[<- Finset.mul_sum,wq,show T.natDegree*2*A=2*(T.natDegree*A) by ring,
       <- Nat.mul_sub_left_distrib] at wu
      omega
     have wa: ∀ t∈S',triEval T t (P' t)=0:=by
      intro t M;have hc:=n _ (L t M);rw[<- p] at hc
      exact eq_zero_of_pow_eq_zero ((hDm T t (P' t)).symm.trans hc)
     have wb: ∀ t∈S',∀ i∈J t,
       (P' t).eval (BinaryIRSProfile.domain i)=c i+t^(2*q)*e i:=by
      intro t M i hi
      have wJ:=u _ (L t M) i hi
      rwa [show (t^2)^q=t^(2*q) by rw[<- pow_mul]] at wJ
     have K: ∀ t∈S',
       axu T BinaryIRSProfile.domain (linePow c e (2*q)) (J t) (wd T wY) wY <=
        ((J t).card:ℤ)-wY \/
       axu T BinaryIRSProfile.domain (linePow c e (2*q)) (J t) (wd T wY) wY<=f:=by
      intro t M
      have wN:=L t M
      let C:ℤ:= ∑ i∈J t,((Da T (BinaryIRSProfile.domain i) (linePow c e (2*q) i)-1:ℕ):ℤ)
      let wh:ℤ:= ∑ i∈J t,((Da R (BinaryIRSProfile.domain i) (linePow c e q i)-1:ℕ):ℤ)
      have ww:wh<=2*C+(J t).card:=by
       have wL: ∀ i∈J t,
         ((Da R (BinaryIRSProfile.domain i) (linePow c e q i)-1:ℕ):ℤ) <=
         2*((Da T (BinaryIRSProfile.domain i) (linePow c e (2*q) i)-1:ℕ):ℤ)+1:=by
        intro i _;rw[hm i];omega
       calc
        wh <= ∑ i∈J t,(2*((Da T (BinaryIRSProfile.domain i) (linePow c e (2*q) i)-1:ℕ):ℤ)+1):=
          Finset.sum_le_sum wL
        _=2*C+(J t).card:=by
          rw[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
      by_cases wH:(wd T wY:ℤ)-C<=(J t).card
      ·left;change (wd T wY:ℤ)-wY-C<=_;linarith
      ·have y:axu T BinaryIRSProfile.domain (linePow c e (2*q)) (J t) (wd T wY) wY <=
         axu R BinaryIRSProfile.domain (linePow c e q) (l (t^2)) (wd R wY) wY:=by
        change (wd T wY:ℤ)-wY-C<=(wd R wY:ℤ)-wY-wh
        have wQ:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast wm
        linarith
       rcases x (t^2) wN with h1 | h2
       ·left;exact y.trans h1
       ·right;exact y.trans h2
     have wG:=ih T.natDegree wx T ws wt (2*q) (by omega)
      (by rw[<- v,wq];ring) (by omega) wO wE wD
      S' P' J (fun t M=>hP _ (L t M)) wa (fun t M=>D _ (L t M))
      wb (fun t M=>wp _ (L t M)) K rfl
     rwa [wl] at wG
    ·have hc:=unf.hCY R B (by omega) hY hX (wd R wY)
      (uoN.u32 R wY) hF S P n
     have wP:=flq.hDE R B.ne_zero q d (by omega) F
     have hm:S.card<=4*b*d:=by nlinarith only[hc,wP,V]
     have h1:(0:ℚ)<=g*(d:ℚ):=mul_nonneg (le_trans (by norm_num) Q) (Nat.cast_nonneg _)
     have h2:(0:ℚ)<=k*(b:ℚ):=mul_nonneg (le_trans (by positivity) o) (Nat.cast_nonneg _)
     have wK:(S.card:ℚ)<=4*(b:ℚ)*(d:ℚ):=by exact_mod_cast hm
     linarith only[wK,h1,h2]
   ·let β:=R.natDegree*A - ∑ i,Da R (BinaryIRSProfile.domain i) (linePow c e q i)
    have wo:0<β:=by dsimp[β];omega
    have wv:(∑ i,Da R (BinaryIRSProfile.domain i) (linePow c e q i))+β=R.natDegree*A:=by
     dsimp[β] at wo ⊢;omega
    have hc:=ljX R B hh hY (wd R wY) q d Δ f β (by omega) le_rfl F hF
     wr wu (linePow c e q) (ugF c e q) wv S P l hP n D
     (fun z hz i hi=>by rw[udz];exact u z hz i hi) x
    have wA:(10000^2:ℚ)*(S.card:ℚ) <=
      (2*f:ℕ)*(8*(N:ℚ)*(d:ℚ)+10000*(4*(q:ℚ)*(R.natDegree:ℚ)+1)) +
      (10000^2:ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
     have wz:((10000^2*S.card:ℕ):ℚ) <=
       ((2*f*(8*N*d+10000*(4*q*R.natDegree+1)) +
        10000^2*(N*d+2*R.natDegree*d):ℕ):ℚ):=by exact_mod_cast hc
     push_cast at wz ⊢;linarith only[wz]
    have w:(q:ℚ)*(R.natDegree:ℚ)=(r:ℚ)*(b:ℚ):=by exact_mod_cast v
    have O:(1:ℚ)<=(b:ℚ):=by exact_mod_cast (le_trans hh V)
    have wk:(R.natDegree:ℚ)<=(b:ℚ):=by exact_mod_cast V
    have wB:(S.card:ℚ) <=
      (((16*f*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ))*(d:ℚ) +
      2*(R.natDegree:ℚ)*(d:ℚ) +
      (((2*f*(4*r+1):ℕ):ℚ)/(10000:ℚ))*(b:ℚ):=by
     have H:(0:ℚ)<(10000^2:ℚ):=by norm_num
     refine le_of_mul_le_mul_left ?_ H
     have wF:(0:ℚ)<=(f:ℚ):=Nat.cast_nonneg f
     field_simp[H.ne']
     push_cast at wA ⊢
     nlinarith only[wA,w,O,wF]
    have s:(0:ℚ)<=(d:ℚ):=Nat.cast_nonneg d
    have E:(0:ℚ)<=(b:ℚ):=Nat.cast_nonneg b
    nlinarith only[wB,wi,wj,wk,s,E]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma lkx (Φ:Tri) (c:Φ≠0) (H:ℕ)
  (e: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H) (S:Finset Fld):
  (bty Φ S).card<=H:=by
 classical
 have h:Φ.coeff Φ.natDegree≠0:=leadingCoeff_ne_zero.mpr c
 let j:=Φ.natDegree
 let a:=(Φ.coeff j).natDegree
 have f:(Φ.coeff j).coeff a≠0:=leadingCoeff_ne_zero.mpr h
 have b:bty Φ S⊆((Φ.coeff j).coeff a).roots.toFinset:=by
  intro z d
  rw[bty,Finset.mem_filter] at d
  rw[Multiset.mem_toFinset,mem_roots f,IsRoot.def]
  have g:=congrArg (fun p:Polynomial (Polynomial Fld)=>(p.coeff j).coeff a) d.2
  simpa [aqI] using g
 calc
  (bty Φ S).card<=((Φ.coeff j).coeff a).roots.toFinset.card:=Finset.card_le_card b
  _<=((Φ.coeff j).coeff a).roots.card:=Multiset.toFinset_card_le _
  _<=((Φ.coeff j).coeff a).natDegree:=card_roots' _
  _<=H:=e j a
lemma mf5 (R:Tri) (c:ℕ):ah1 0 c 1 (yzd R c) R:=by
 intro a b l e
 have d:R.coeff b≠0:=fun h=>e (by simp[c3,h])
 have f:(R.coeff b).coeff a≠0:=fun h=>e (by simp[c3,h])
 have g:l<=((R.coeff b).coeff a).natDegree:=le_natDegree_of_ne_zero (by simpa [c3] using e)
 have j:((R.coeff b).coeff a).natDegree<=Polynomial.Bivariate.degreeX (R.coeff b):=
  Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a
 have k:=Fe.YZ.ukg R c b d
 omega
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma lqy
  (Φ R:Tri) (C:Φ≠0) (N:R∈factors Φ) (b:ℕ) (c d:Idx->Fld)
  (m Δ_max:ℕ) (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (Q: ∀ z∈S,(P z).natDegree<=wY)
  (w: ∀ z∈S,A<=(Az z).card)
  (o: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=c i+z^b*d i)
  (q: ∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(Da Φ (BinaryIRSProfile.domain i) (linePow c d b i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(A:ℤ))<=Δ_max)
  (K: ∀ a Q'',Φ=R^a*Q'' -> ¬ R∣Q''->a<=2*m):
  ∀ z∈bhH Φ S P R,
   ((wd R wY:ℤ) - ∑ i∈Az z,(Da R (BinaryIRSProfile.domain i) (linePow c d b i):ℤ)) +
    ((Az z).card-(A:ℤ))<=Δ_max:=by
 classical
 intro z O
 rw[bhH,Finset.mem_filter] at O
 obtain⟨hzS,_,hRz,hsingle⟩:=O
 have r:Irreducible R:=
  (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp N)).irreducible
 obtain⟨a,Q'',hndvd,hΦeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) C r
 have n:R≠0:=r.ne_zero
 have e:Q''≠0:=by rintro rfl;exact C (by rw[hΦeq,mul_zero])
 have v:1<=a:=by
  by_contra M;have J:a=0:=by omega
  subst J;rw[pow_zero,one_mul] at hΦeq
  exact hndvd (hΦeq ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp N))
 have t:a<=2*m:=K a Q'' hΦeq hndvd
 have k:triEval Q'' z (P z)≠0:=by
  intro M
  obtain⟨R',hR'mem,hR'0⟩:=hJO Q'' e z (P z) M
  have l:Irreducible R':=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R' hR'mem).irreducible
  have G:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri) hR'mem
  obtain⟨q',hq'mem,hR'q'⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (α:=Tri)
   C l (hΦeq ▸ dvd_mul_of_dvd_right G (R^a))
  have I:triEval q' z (P z)=0:=by
   obtain⟨u,hu⟩:=hR'q'
   rw[<- hu]
   exact(uiw.u89 z (P z) R' u).trans (by rw[hR'0,zero_mul])
  have H:=hsingle q' (Multiset.mem_toFinset.mpr hq'mem) I
  subst H
  exact hndvd (hR'q'.symm.dvd.trans G)
 have x: ∀ i∈Az z,
   Da Q'' (BinaryIRSProfile.domain i) (linePow c d b i) <=
    (triEval Q'' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=fun i T=>
  dh9 Q'' (BinaryIRSProfile.domain i) z (linePow c d b i) (P z) _
   ((aOZ e _ _ _).mpr le_rfl) (by rw[udz];exact o z hzS i T) k
 have h: ∑ i∈Az z,Da Q'' (BinaryIRSProfile.domain i) (linePow c d b i)<=wd Q'' wY:=
  (Finset.sum_le_sum x).trans ((uzU _ _ (Az z)).trans
   (hBN Q'' z (P z) wY (Q z hzS)))
 have p:wd Φ wY=a*wd R wY+wd Q'' wY:=by
  rw[hΦeq,Fe.Gl.uwM _ _ _ (pow_ne_zero a n) e,
   fwS R n]
 have f: ∀ i,Da Φ (BinaryIRSProfile.domain i) (linePow c d b i) =
   a*Da R (BinaryIRSProfile.domain i) (linePow c d b i) +
    Da Q'' (BinaryIRSProfile.domain i) (linePow c d b i):=by
  intro i;rw[hΦeq,u7g (pow_ne_zero a n) e,dig n]
 have g:=q z hzS
 simp_rw[f,Nat.cast_add,Nat.cast_mul] at g
 rw[Finset.sum_add_distrib,<- Finset.mul_sum] at g
 have L:(wd Φ wY:ℤ)=a*wd R wY+wd Q'' wY:=by exact_mod_cast p
 have s:(∑ i∈Az z,(Da Q'' (BinaryIRSProfile.domain i) (linePow c d b i):ℤ))<=wd Q'' wY:=by
  exact_mod_cast h
 have j:(A:ℤ)<=(Az z).card:=by exact_mod_cast w z hzS
 have D:(1:ℤ)<=a:=by exact_mod_cast v
 have E:(a:ℤ)<=2*m:=by exact_mod_cast t
 have y:(a:ℤ)*(((wd R wY:ℤ) - ∑ i∈Az z,(Da R (BinaryIRSProfile.domain i) (linePow c d b i):ℤ)) +
   ((Az z).card-(A:ℤ)))<=Δ_max:=by
  nlinarith only[g,L,s,j,E]
 have B:(0:ℤ)<=Δ_max:=Nat.cast_nonneg Δ_max
 nlinarith only[y,D,B]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish Fa unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => Fe.Gl.tG
local notation "yzd" => Fe.YZ.uiM
lemma k4m
  (h k:Idx->Fld) (b:ℕ) (M:b=1\/b=2)
  (Φ:Tri) (B H g m Δ_max:ℕ)
  (wi:Φ≠0) (hB:Φ.natDegree<=B)
  (hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=H)
  (xS:wd Φ wY<=g)
  (xq:2*B*g<Fintype.card Fld)
  (wM:(4*g/wY+B)*(4*g)<Fintype.card Fld)
  (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (xh: ∀ z∈S,triEval Φ z (P z)=0)
  (x: ∀ z∈S,A<=(Az z).card)
  (t: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=h i+z^b*k i)
  (wk: ∀ z∈S,ufs h k (Az z))
  (xp: ∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(Da Φ (BinaryIRSProfile.domain i) (linePow h k b i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(A:ℤ))<=Δ_max)
  (f c n v y r:ℕ)
  (wr:1<=f) (wA:1<=c) (wv:0<y)
  (w7:B<=2*m*(f+1))
  (x5:A+4*Δ_max+1<=4*(f+1)*wY)
  (wJ:4*B<=c)
  (wB:(4*g/wY)*(8*N)<=c*n)
  (xz:8*(wY:ℤ)*n*(f+1:ℤ)^2 +
   16*(wY:ℤ)*((A:ℤ)-wY+10000)*(f+1:ℤ)+((wY:ℤ)+2)^2 <=
   64*(wY:ℤ)*v*(f+1:ℤ)^2)
  (xQ:(y:ℤ)+v=(A:ℤ)-wY)
  (we:(r:ℤ)=(A:ℤ)-wY+Δ_max)
  (d e:ℚ)
  (yb:79<=f /\ v<=1500 /\
   (2*(A-wY)<=y*(f+1) /\
    (2*(f:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
     (1+(2*(wY:ℚ)-1)*(2*(f:ℚ)-1)+2*((f-(2*wY+1):ℕ):ℚ)) +
     ((max (4*g/wY) (4*B):ℕ):ℚ)<=d /\
    (1:ℚ)+((max (4*g/wY) (4*B):ℕ):ℚ)<=d /\
    ((2*r*(if 839<=f /\ v<=160 then 1687800 else if 565<=f then 1704700 else if 199<=f then 1704700 else 1788000:ℕ)*4:ℕ):ℚ)/(y:ℚ)+(N:ℚ)+((max (4*g/wY) (4*B):ℕ):ℚ)<=d /\
    (b:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ)) +
     (b:ℚ)*((c:ℚ)+(4*g/wY:ℕ))<=e /\
    ((2*r*(if 839<=f /\ v<=160 then 1687800 else if 565<=f then 1704700 else if 199<=f then 1704700 else 1788000:ℕ)*(2*b+2):ℕ):ℚ)/(y:ℚ)+(b:ℚ)*((c:ℚ)+(4*g/wY:ℕ))<=e))
  (U:(2*(f:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(f:ℚ)-1)+2*((f-(2*wY+1):ℕ):ℚ))<=d)
  (wo:(208984:ℚ)<=d)
  (wu:((2*r*(if 839<=f /\ v<=160 then 1687800 else if 565<=f then 1704700 else if 199<=f then 1704700 else 1788000:ℕ)*4:ℕ):ℚ)/(y:ℚ)+(N:ℚ)<=d)
  (w9:((16*r*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)<=d)
  (wK:(b:ℚ)*((c:ℚ)+(4*g/wY:ℕ))<=e)
  (s:(b:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))<=e)
  (xc:((2*r*(if 839<=f /\ v<=160 then 1687800 else if 565<=f then 1704700 else if 199<=f then 1704700 else 1788000:ℕ)*(2*b+2):ℕ):ℚ)/(y:ℚ)<=e)
  (xb:((2*r*(4*b+1):ℕ):ℚ)/(10000:ℚ)<=e):
  let wH:ℚ:=(H:ℚ)+(b:ℚ)*(B:ℚ)
  (S.card:ℚ)<=d*wH +
   (max (4*g/wY:ℕ) (4*B)+B:ℚ)*wH+e*(B:ℚ)+(H:ℚ):=by
 classical
 have p:1<=b:=by rcases M with rfl | rfl<;>omega
 have I:(1:ℚ)<=d:=le_trans (by norm_num) wo
 have xg:=lkD Φ wi S P xh
 have yc:=lkx Φ wi H hH S
 have wD:yzd Φ b<=H+b*B:=by
  unfold Fe.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have yj:j<=B:=(Polynomial.le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans hB
  have yp:Polynomial.Bivariate.degreeX (Φ.coeff j)<=H:=by
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le;intro a _;exact hH j a
  have yq:=Nat.mul_le_mul_left b yj
  omega
 have w4:yzd Φ 1<=H+b*B:=by
  have wV:yzd Φ 1<=yzd Φ b:=by
   change Φ.support.sup _<=yzd Φ b
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (Φ.coeff j)+1*j
     <= Polynomial.Bivariate.degreeX (Φ.coeff j)+b*j:=by rcases M with rfl | rfl<;>omega
    _<=yzd Φ b:=Fe.YZ.ukg Φ b j (mem_support_iff.mp hj)
  exact wV.trans wD
 have xK:(a5y Φ S P).card<=B*(H+b*B):=by
  have x6:2*Φ.natDegree*wd Φ wY<Fintype.card Fld:=
   (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB) xS).trans_lt xq
  exact(uoN.lkw Φ wi wY x6 S P).trans
   (Nat.mul_le_mul hB w4)
 let q:ℕ:=max (4*g/wY) (4*B)
 have xW: ∀ R∈factors Φ,
   ((bhH Φ S P R).card:ℚ) <=
    d*(yzd R b:ℚ)+(q:ℚ)*(yzd R b:ℚ)+e*(R.natDegree:ℚ):=by
  intro R hR
  have w:Irreducible R:=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp hR)).irreducible
  have xe:R≠0:=w.ne_zero
  have xr:R∣Φ:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hR)
  by_cases xI:R.natDegree=0
  ·rw[lkL Φ S P R hR xI];simp
   have:(0:ℚ)<=d:=le_trans (by norm_num) I
   have:(0:ℚ)<=e:=le_trans (by positivity) s
   positivity
  have u:1<=R.natDegree:=by omega
  have K:R.natDegree<=B:=(Polynomial.natDegree_le_of_dvd xr wi).trans hB
  have wf:wd R wY<=g:=by
   obtain⟨C,hC⟩:=xr
   have w8:C≠0:=by rintro rfl;exact wi (by simpa using hC)
   have x0:=Fe.Gl.uwM R C wY xe w8
   rw[<- hC] at x0
   omega
  have wj:ah1 0 b 1 (yzd R b) R:=mf5 R b
  have xN:yzd R 1<=yzd R b:=by
   change R.support.sup _<=yzd R b
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (R.coeff j)+1*j
     <= Polynomial.Bivariate.degreeX (R.coeff j)+b*j:=by rcases M with rfl | rfl<;>omega
    _<=yzd R b:=Fe.YZ.ukg R b j (mem_support_iff.mp hj)
  let Vs:=bhH Φ S P R
  have l: ∀ z∈Vs,z∈S:=fun z o=>(Finset.mem_filter.mp o).1
  have F: ∀ z∈Vs,triEval R z (P z)=0:=fun z o=>(Finset.mem_filter.mp o).2.2.1
  by_cases wC:R.natDegree<=f
  ·
   have x7: ∀ j a,((R.coeff j).coeff a).natDegree<=yzd R b:=
    uwg R b (yzd R b) wj
   have xU:=un4 h k b p R R.natDegree (yzd R b) xe le_rfl x7
    Vs P Az (fun z o=>hP z (l z o)) F (fun z o=>x z (l z o))
    (fun z o i hi=>(t z (l z o) i).mp hi) (fun z o=>wk z (l z o))
   refine xU.trans (max_le ?_ ?_)
   ·have h1:(0:ℚ)<=(q:ℚ)*(yzd R b:ℚ):=by positivity
    have h2:(0:ℚ)<=e*(R.natDegree:ℚ):=
     mul_nonneg (le_trans (by positivity) s) (Nat.cast_nonneg _)
    nlinarith only[I,h1,h2,show (0:ℚ)<=(yzd R b:ℚ) by positivity]
   ·unfold uhQ
    dsimp only
    have wN:(R.natDegree:ℚ)<=(f:ℚ):=by exact_mod_cast wC
    have w0:((R.natDegree-(2*wY+1):ℕ):ℚ)<=((f-(2*wY+1):ℕ):ℚ):=by
     exact_mod_cast Nat.sub_le_sub_right wC (2*wY+1)
    have ws:(0:ℚ)<=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
    have w3:(1:ℚ)<=2*(wY:ℚ)-1:=by dsimp[wY];norm_num
    have wZ:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
      2*((R.natDegree-(2*wY+1):ℕ):ℚ) <=
      1+(2*(wY:ℚ)-1)*(2*(f:ℚ)-1)+2*((f-(2*wY+1):ℕ):ℚ):=by
     nlinarith only[wN,w0,w3]
    have wU:(0:ℚ)<=(yzd R b:ℚ):=Nat.cast_nonneg _
    have xJ:(0:ℚ)<=(R.natDegree:ℚ):=Nat.cast_nonneg _
    have xn:=mul_le_mul_of_nonneg_left wZ (mul_nonneg ws wU)
    nlinarith only[U,s,wN,xn,wU,xJ,
     show (0:ℚ)<=(q:ℚ)*(yzd R b:ℚ) by positivity]
  ·
   have wS:f+1<=R.natDegree:=by omega
   by_cases wy:wY+1<=(urs.bsx R BinaryIRSProfile.domain (linePow h k b)).card
   ·have hl:=lRZ w u b (yzd R b) M wj h k Vs P Az
     (fun z o=>hP z (l z o)) F
     (fun z o=>t z (l z o)) (fun z o=>wk z (l z o)) wy
    have yk:(Vs.card:ℚ)<=(N:ℚ)*(yzd R b:ℚ):=by exact_mod_cast hl
    have w6:(N:ℚ)<=d:=(le_add_of_nonneg_left (by positivity)).trans wu
    have nn:(0:ℚ)<=e:=le_trans (by positivity) s
    exact(yk.trans (mul_le_mul_of_nonneg_right w6 (Nat.cast_nonneg _))).trans
     ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
   ·have wa:(urs.bsx R BinaryIRSProfile.domain (linePow h k b)).card<A:=
     lt_of_lt_of_le (lt_of_not_ge wy) (by norm_num[A,wY])
    have wx: ∀ z∈Vs,
      ((wd R wY:ℤ) - ∑ i∈Az z,(Da R (BinaryIRSProfile.domain i) (linePow h k b i):ℤ)) +
       ((Az z).card-(A:ℤ))<=Δ_max:=
     lqy Φ R wi hR b h k m Δ_max S P Az hP x
      (fun z o i hi=>(t z o i).mp hi) xp (fun a x4 w5 _=>by
       have xA:x4≠0:=by rintro rfl;exact wi (by rw[w5,mul_zero])
       have hd:a*R.natDegree<=Φ.natDegree:=by
        rw[w5,natDegree_mul (pow_ne_zero a xe) xA,natDegree_pow];omega
       have:a*(f+1)<=2*m*(f+1):=
        (Nat.mul_le_mul_left a wS).trans (hd.trans (hB.trans w7))
       exact Nat.le_of_mul_le_mul_right this (by omega))
    have V: ∀ z∈Vs,
      axu R BinaryIRSProfile.domain (linePow h k b) (Az z) (wd R wY) wY <=
       ((Az z).card:ℤ)-wY \/
      axu R BinaryIRSProfile.domain (linePow h k b) (Az z) (wd R wY) wY<=r:=by
     intro z o
     right
     have w1: ∑ i∈Az z,(Da R (BinaryIRSProfile.domain i) (linePow h k b i):ℤ)-(Az z).card <=
       ∑ i∈Az z,((Da R (BinaryIRSProfile.domain i) (linePow h k b i)-1:ℕ):ℤ):=by
      have yl: ∀ i∈Az z,(Da R (BinaryIRSProfile.domain i) (linePow h k b i):ℤ)-1 <=
        ((Da R (BinaryIRSProfile.domain i) (linePow h k b i)-1:ℕ):ℤ):=fun i _=>by omega
      calc
       _ = ∑ i∈Az z,((Da R (BinaryIRSProfile.domain i) (linePow h k b i):ℤ)-1):=by
          rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
       _<=_:=Finset.sum_le_sum yl
     have yf:=wx z o
     change (wd R wY:ℤ)-wY-_<=_
     linarith only[w1,yf,we]
    have xv:2*R.natDegree*wd R wY<Fintype.card Fld:=
     (Nat.mul_le_mul (Nat.mul_le_mul_left 2 K) wf).trans_lt xq
    by_cases xG:10000*R.natDegree <=
      R.natDegree*A - ∑ i,Da R (BinaryIRSProfile.domain i) (linePow h k b i)
    ·
     have yd:=lkE h k b R.natDegree f (yzd R b) Δ_max r
      p wr we R w u b p rfl le_rfl wj xv xG Vs P Az
      (fun z o=>hP z (l z o)) F (fun z o=>x z (l z o))
      (fun z o i hi=>(t z (l z o) i).mp hi) (fun z o=>wk z (l z o))
      V d e U I w9 s xb
     have wt:(4*R.natDegree:ℚ)<=(q:ℚ):=by
      exact_mod_cast (Nat.mul_le_mul_left 4 K).trans (le_max_right _ _)
     nlinarith only[yd,wt,show (0:ℚ)<=(yzd R b:ℚ) by positivity]
    ·
     let W:=4*wd R wY-(A+4*Δ_max+1)
     let J:=W/wY
     let c4:= ∑ i,(4*Da R (BinaryIRSProfile.domain i) (linePow h k b i)-1) *
      (4*Da R (BinaryIRSProfile.domain i) (linePow h k b i)-1+1)/2
     have xo:R.natDegree*wY<=wd R wY:=by
      have:=hBM R xe wY;rwa [mul_comm] at this
     have w8:A+4*Δ_max+1<=4*wd R wY:=by
      have:4*(f+1)*wY<=4*wd R wY:=by nlinarith only[wS,xo]
      omega
     have ym: ∀ i,4*Da R (BinaryIRSProfile.domain i) (linePow h k b i)-1<=c+J:=by
      intro i
      have xs:=uy0 w u (BinaryIRSProfile.domain i) (linePow h k b i)
      calc
       4*Da R (BinaryIRSProfile.domain i) (linePow h k b i)-1
        <= 4*B:=by omega
       _<=c:=wJ
       _<=c+J:=Nat.le_add_right _ _
     have wc:J<=4*g/wY:=Nat.div_le_div_right (by dsimp[W];omega)
     by_cases wq:(c+J)*c4<c*unz.aPH W
     ·
      have wL:(J+R.natDegree)*(4*wd R wY)<Fintype.card Fld:=
       (Nat.mul_le_mul (Nat.add_le_add wc K) (Nat.mul_le_mul_left 4 wf)).trans_lt wM
      have xV:=hE6 h k b M w u
       (fun z o=>hP z (l z o)) F (fun z o=>x z (l z o))
       (fun z o i hi=>(t z (l z o) i).mp hi) Δ_max wx c wA w8 ym wq wL
      have xx:J<=q:=wc.trans (le_max_left _ _)
      have xE:Vs.card<=q*yzd R b+R.natDegree*(b*(c+4*g/wY)):=by
       have h1:=Nat.mul_le_mul xx xN
       have h2:b*(c+J-1)<=b*(c+4*g/wY):=
        Nat.mul_le_mul_left b ((Nat.sub_le _ _).trans (Nat.add_le_add_left wc c))
       have h3:=Nat.mul_le_mul_left R.natDegree h2
       exact xV.trans (Nat.add_le_add h1 h3)
      have xF:(Vs.card:ℚ)<=(q:ℚ)*(yzd R b:ℚ) +
        (R.natDegree:ℚ)*((b:ℚ)*((c:ℚ)+(4*g/wY:ℕ))):=by
       exact_mod_cast xE
      have xa:(0:ℚ)<=d*(yzd R b:ℚ):=
       mul_nonneg (le_trans (by norm_num) I) (Nat.cast_nonneg _)
      nlinarith only[xF,wK,xa,show (0:ℚ)<=(R.natDegree:ℚ) by positivity]
     ·
      push_neg at wq
      let μ:Idx->ℕ:=fun i=>Da R (BinaryIRSProfile.domain i) (linePow h k b i)
      have wg:(c4:ℤ)=8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)):=by
       dsimp[c4,μ];rw[Nat.cast_sum];simp_rw[flP.iMg]
       rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.mul_sum]
      have xD:(∑ i,(μ i:ℤ)^2)<=(R.natDegree:ℤ)^2*N:=by
       calc
        _ <= ∑ _:Idx,(R.natDegree:ℤ)^2:=Finset.sum_le_sum fun i _=>
          by exact_mod_cast Nat.pow_le_pow_left (uy0 w u _ _) 2
        _=(R.natDegree:ℤ)^2*N:=by
          rw[Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
          change ((2097152:ℕ):ℤ)*_=_;dsimp only[N];push_cast;ring
      have wO:(0:ℤ) <= ∑ i,(μ i:ℤ):=Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
      have ww:c4<=8*R.natDegree^2*N:=by
       exact_mod_cast (show (c4:ℤ)<=8*R.natDegree^2*N by nlinarith only[wg,xD,wO])
      have x9:J*c4<=c*(n*R.natDegree^2):=by
       have h1:=Nat.mul_le_mul wc ww
       calc
        J*c4<=(4*g/wY)*(8*R.natDegree^2*N):=h1
        _=((4*g/wY)*(8*N))*R.natDegree^2:=by ring
        _<=(c*n)*R.natDegree^2:=Nat.mul_le_mul_right _ wB
        _=c*(n*R.natDegree^2):=by ring
      have hM:=hHS R.natDegree J c4 (unz.aPH W) c n (by omega) x9 wq
      have ya:(unz.aPH W:ℤ)<=8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)) +
        n*R.natDegree^2:=by
       have:(unz.aPH W:ℤ)<=c4+n*R.natDegree^2:=by exact_mod_cast hM
       rwa [wg] at this
      have xf:(W:ℤ)=4*wd R wY-((A:ℤ)+4*Δ_max+1):=by
       dsimp[W];rw[Nat.cast_sub w8];push_cast;ring
      have wz:=flP.hBk W
      rw[xf] at wz
      have x1:(4*(wd R wY:ℤ)-((A:ℤ)+4*Δ_max+1))^2 +
        ((wY:ℤ)+2)*(4*(wd R wY:ℤ)-((A:ℤ)+4*Δ_max+1)) <=
        2*(wY:ℤ)*(8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ))+n*R.natDegree^2):=by
       have wI:(2*(wY:ℤ))=2097150:=by dsimp[wY]
       have w2:((wY:ℤ)+2)=1048577:=by dsimp[wY]
       rw[wI,w2]
       exact wz.trans (mul_le_mul_of_nonneg_left ya (by norm_num))
      have xC:(R.natDegree:ℤ)*((A:ℤ)-10000) <= ∑ i,(μ i:ℤ):=by
       have:R.natDegree*(A-10000) <= ∑ i,μ i:=by
        have:R.natDegree*A - ∑ i,μ i<10000*R.natDegree:=by dsimp only[μ];omega
        have:R.natDegree*A=R.natDegree*(A-10000)+10000*R.natDegree:=by
         dsimp[A];ring
        omega
       have xL:((A-10000:ℕ):ℤ)=(A:ℤ)-10000:=by dsimp[A]
       rw[<- xL];exact_mod_cast this
      have wt:(4*R.natDegree:ℚ)<=(q:ℚ):=by
       exact_mod_cast (Nat.mul_le_mul_left 4 K).trans (le_max_right _ _)
      obtain⟨hsize,hPtop,hMhA,hCd_ark_b,hCd_1_b,hCd_c7_b,hCh_ark_b,hCh_c7_b⟩:=yb
      · let Wf:ℕ->ℕ:=fun O=>4 * wd R wY-(A + 4 * O + 1)
        let Jf:ℕ->ℕ:=fun O=>Wf O/wY
        have E: ∀ O ≤ Δ_max,c * unz.aPH (Wf O)<=(c + Jf O) * c4 ->
          ((1:ℕ):ℤ) * (2 * (R.natDegree:ℤ) * wd R wY-R.natDegree^2 * wY-(∑ i,(μ i:ℤ)^2)) <=
          ((1:ℕ):ℤ) * v * R.natDegree^2 + 2 * (O:ℤ) * R.natDegree:=by
         intro O yo yh
         have xO:A + 4 * O + 1<=4 * wd R wY:=by omega
         have x8:Jf O<=4 * g/wY:=Nat.div_le_div_right (by dsimp[Wf];omega)
         have xP:Jf O * c4<=c * (n * R.natDegree^2):=by
          have h1:=Nat.mul_le_mul x8 ww
          calc Jf O * c4<=(4 * g/wY) * (8 * R.natDegree^2 * N):=h1
           _=((4 * g/wY) * (8 * N)) * R.natDegree^2:=by ring
           _<=(c * n) * R.natDegree^2:=Nat.mul_le_mul_right _ wB
           _=c * (n * R.natDegree^2):=by ring
         have xR:=hHS R.natDegree (Jf O) c4 (unz.aPH (Wf O)) c n (by omega) xP yh
         have xy:(unz.aPH (Wf O):ℤ)<=8 * (∑ i,(μ i:ℤ)^2)-2 * (∑ i,(μ i:ℤ)) +
           n * R.natDegree^2:=by
          have:(unz.aPH (Wf O):ℤ)<=c4 + n * R.natDegree^2:=by exact_mod_cast xR
          rwa [wg] at this
         have wQ:(Wf O:ℤ)=4 * wd R wY-((A:ℤ) + 4 * O + 1):=by
          dsimp[Wf];rw[Nat.cast_sub xO];push_cast;ring
         have wm:=flP.hBk (Wf O)
         rw[wQ] at wm
         have wT:(4 * (wd R wY:ℤ)-((A:ℤ) + 4 * O + 1))^2 +
           ((wY:ℤ) + 2) * (4 * (wd R wY:ℤ)-((A:ℤ) + 4 * O + 1)) <=
           2 * (wY:ℤ) * (8 * (∑ i,(μ i:ℤ)^2)-2 * (∑ i,(μ i:ℤ)) + n * R.natDegree^2):=by
          have wI:(2 * (wY:ℤ))=2097150:=by dsimp[wY]
          have w2:((wY:ℤ) + 2)=1048577:=by dsimp[wY]
          rw[wI,w2]
          exact wm.trans (mul_le_mul_of_nonneg_left xy (by norm_num))
         have hp:=ley R.natDegree (wd R wY) (∑ i,(μ i:ℤ)) (∑ i,(μ i:ℤ)^2)
          O n 10000 (f + 1) v (by exact_mod_cast wS) (by omega) (Nat.cast_nonneg _)
          (by norm_num) xC xz wT
         simpa using hp
        let G:=(Finset.range (Δ_max + 1)).filter fun O=>(c + Jf O) * c4 < c * unz.aPH (Wf O)
        by_cases xB:G.Nonempty
        · let Q:=G.max' xB
          have wl:Q∈G:=Finset.max'_mem G xB
          have x2:Q<=Δ_max:=Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp wl).1)
          have L:(c + Jf Q) * c4 < c * unz.aPH (Wf Q):=(Finset.mem_filter.mp wl).2
          have x3:Q≠Δ_max:=by
           intro xi
           rw[xi] at L
           change (c + J) * c4 < c * unz.aPH W at L
           omega
          have D:Q + 1<=Δ_max:=by omega
          have wh:c * unz.aPH (Wf (Q + 1))<=(c + Jf (Q + 1)) * c4:=by
           by_contra wX;push_neg at wX
           have xZ:Q + 1∈G:=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),wX⟩
           have wV:=Finset.le_max' G (Q + 1) xZ
           change Q + 1<=Q at wV;omega
          let T:=Vs.filter fun z =>
           ((wd R wY:ℤ) - ∑ i∈Az z,(μ i:ℤ)) + ((Az z).card-(A:ℤ))<=Q
          let wn:=Vs.filter fun z =>
           ((Q + 1:ℕ):ℤ)<=((wd R wY:ℤ) - ∑ i∈Az z,(μ i:ℤ)) + ((Az z).card-(A:ℤ))
          have wP:Vs⊆T∪wn:=by
           intro z o
           by_cases wV:((wd R wY:ℤ) - ∑ i∈Az z,(μ i:ℤ)) + ((Az z).card-(A:ℤ))<=Q
           ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨o,wV⟩)
           ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨o,by omega⟩)
          have wE:(Vs.card:ℚ)<=(T.card:ℚ) + (wn.card:ℚ):=by
           exact_mod_cast (Finset.card_le_card wP).trans (Finset.card_union_le _ _)
          have wb:Jf Q<=4 * g/wY:=Nat.div_le_div_right (by dsimp[Wf];omega)
          have xu:A + 4 * Q + 1<=4 * wd R wY:=by omega
          have xM: ∀ i,4 * μ i-1<=c + Jf Q:=fun i=>by
           have xs:μ i<=R.natDegree:=uy0 w u (BinaryIRSProfile.domain i) (linePow h k b i)
           have yn:μ i<=B:=xs.trans K
           calc 4 * μ i-1<=4 * B:=by omega
            _<=c:=wJ
            _<=c + Jf Q:=Nat.le_add_right _ _
          have xw:(Jf Q + R.natDegree) * (4 * wd R wY) < Fintype.card Fld:=
           (Nat.mul_le_mul (Nat.add_le_add wb K) (Nat.mul_le_mul_left 4 wf)).trans_lt wM
          have wR:=hE6 h k b M w u
           (fun z o=>hP z (l z (Finset.mem_filter.mp o).1))
           (fun z o=>F z (Finset.mem_filter.mp o).1)
           (fun z o=>x z (l z (Finset.mem_filter.mp o).1))
           (fun z o i hi=>(t z (l z (Finset.mem_filter.mp o).1) i).mp hi)
           Q (fun z o=>(Finset.mem_filter.mp o).2) c wA xu xM L xw
          have xd:Jf Q<=q:=wb.trans (le_max_left _ _)
          have wW:T.card<=q * yzd R b + R.natDegree * (b * (c + 4 * g/wY)):=by
           have h1:=Nat.mul_le_mul xd xN
           have h2:b * (c + Jf Q-1)<=b * (c + 4 * g/wY):=
            Nat.mul_le_mul_left b ((Nat.sub_le _ _).trans (Nat.add_le_add_left wb c))
           exact wR.trans (Nat.add_le_add h1 (Nat.mul_le_mul_left R.natDegree h2))
          have xY:(T.card:ℚ)<=(q:ℚ) * (yzd R b:ℚ) +
            ((b:ℚ) * ((c:ℚ) + (4 * g/wY:ℕ))) * (R.natDegree:ℚ):=by
           have:(T.card:ℚ)<=(q:ℚ) * (yzd R b:ℚ) +
             (R.natDegree:ℚ) * ((b:ℚ) * ((c:ℚ) + (4 * g/wY:ℕ))):=by exact_mod_cast wW
           linarith only[this]
          have wF:=E (Q + 1) D wh
          have xX:=gb6 h k b R.natDegree f (yzd R b) Δ_max (Q + 1) v y r
           p wr hsize hPtop wv D xQ we hMhA R w u b 1 p le_rfl rfl le_rfl wj xv wa
           wF wn P Az
           (fun z o=>hP z (l z (Finset.mem_filter.mp o).1))
           (fun z o=>F z (Finset.mem_filter.mp o).1)
           (fun z o=>x z (l z (Finset.mem_filter.mp o).1))
           (fun z o=>t z (l z (Finset.mem_filter.mp o).1))
           (fun z o=>wk z (l z (Finset.mem_filter.mp o).1))
           (fun z o=>V z (Finset.mem_filter.mp o).1)
           (Or.inr fun z o=>by simpa using (Finset.mem_filter.mp o).2)
           (d-(q:ℚ)) (e-(b:ℚ) * ((c:ℚ) + (4 * g/wY:ℕ)))
           (by dsimp only[q];linarith only[hCd_ark_b])
           (by dsimp only[q];linarith only[hCd_1_b])
           (by dsimp only[q];linarith only[hCd_c7_b])
           (by linarith only[hCh_ark_b])
           (by linarith only[hCh_c7_b])
          nlinarith only[wE,xY,xX,wt,show (0:ℚ)<=(yzd R b:ℚ) by positivity]
        · have xt:c * unz.aPH (Wf 0)<=(c + Jf 0) * c4:=by
           by_contra wX;push_neg at wX
           exact xB ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),wX⟩⟩
          have xk:=E 0 (Nat.zero_le _) xt
          have ye:=gb6 h k b R.natDegree f (yzd R b) Δ_max 0 v y r
           p wr hsize hPtop wv (Nat.zero_le _) xQ we hMhA R w u b 1 p le_rfl rfl le_rfl wj xv wa
           xk Vs P Az
           (fun z o=>hP z (l z o)) F (fun z o=>x z (l z o))
           (fun z o=>t z (l z o)) (fun z o=>wk z (l z o)) V
           (Or.inl rfl) d e U I wu s xc
          nlinarith only[ye,wt,show (0:ℚ)<=(yzd R b:ℚ) by positivity]
 have xl: ∑ R∈factors Φ,yzd R b<=H+b*B:=
  (fRl Φ wi b).trans wD
 have xm: ∑ R∈factors Φ,R.natDegree<=B:=(fwh Φ wi).trans hB
 have wG:(∑ R∈factors Φ,((bhH Φ S P R).card:ℚ)) <=
   (d+(q:ℚ))*((H:ℚ)+(b:ℚ)*(B:ℚ))+e*(B:ℚ):=by
  calc
   _ <= ∑ R∈factors Φ,(d*(yzd R b:ℚ)+(q:ℚ)*(yzd R b:ℚ) +
       e*(R.natDegree:ℚ)):=Finset.sum_le_sum xW
   _=(d+(q:ℚ))*(∑ R∈factors Φ,(yzd R b:ℚ)) +
     e*(∑ R∈factors Φ,(R.natDegree:ℚ)):=by
      simp_rw[<- add_mul,Finset.sum_add_distrib,<- Finset.mul_sum]
   _<=(d+(q:ℚ))*((H:ℚ)+(b:ℚ)*(B:ℚ))+e*(B:ℚ):=by
      have yg:(∑ R∈factors Φ,(yzd R b:ℚ))<=(H:ℚ)+(b:ℚ)*(B:ℚ):=by
       exact_mod_cast xl
      have yi:(∑ R∈factors Φ,(R.natDegree:ℚ))<=(B:ℚ):=by exact_mod_cast xm
      have h1:(0:ℚ)<=d+(q:ℚ):=by
       have:=le_trans (by norm_num:(0:ℚ)<=1) I;positivity
      have h2:(0:ℚ)<=e:=le_trans (by positivity) s
      nlinarith only[yg,yi,h1,h2]
 have xH:(S.card:ℚ)<=(bty Φ S).card+(a5y Φ S P).card +
   ∑ R∈factors Φ,((bhH Φ S P R).card:ℚ):=by exact_mod_cast xg
 have xT:((bty Φ S).card:ℚ)<=(H:ℚ):=by exact_mod_cast yc
 have xj:((a5y Φ S P).card:ℚ)<=(B:ℚ)*((H:ℚ)+(b:ℚ)*(B:ℚ)):=by
  exact_mod_cast xK
 have wp:(q:ℚ)=max ((4*g/wY:ℕ):ℚ) (4*(B:ℚ)):=by
  dsimp only[q];rw[Nat.cast_max];push_cast;rfl
 nlinarith only[xH,xT,xj,wG,wp]
