import ProximityPrize.SubmissionBinaryLower.GroupOfP64StripOrders41
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
set_option Elab.async false
set_option linter.all false
section UnitBinary6407Hybrid12
section
set_option maxHeartbeats 800000
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
/--After fixing wY+1 full lines the two Atw Ftk have unique
    interpolants of degree at most wY. A KG parameter matching the full
    set must also match at a coordinate where the interpolants disagree
    with the Atw pair. Each such coordinate allows at most one
    parameter,even for the Fng challenge. -/
private lemma jN (Kc Kl:Idx→Fld) (q:ℕ) (hq:q=1∨q=2)
    (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
    (hP:∀ z∈S,(P z).natDegree≤wY)
    (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
    (Ar4:∀ z∈S,ufs Kc Kl (Az z))
    (L:Finset Idx) (size:L.card=wY+1):
    (S.filter fun z=>L ⊆ Az z).card≤1048576:=by
 classical
 let x:=BinaryIRSProfile.domain
 let p₀:=Lagrange.interpolate L x Kc
 let AlY:=Lagrange.interpolate L x Kl
 have inj:Set.InjOn x L:=x.injective.injOn
 have Foo:p₀.natDegree≤wY:=uzz.u4u
   (Lagrange.degree_interpolate_lt Kc inj) size.le
 have SF:AlY.natDegree≤wY:=uzz.u4u
   (Lagrange.degree_interpolate_lt Kl inj) size.le
 have n₀:∀ i∈L,p₀.eval (x i)=Kc i:=fun _ h=>Lagrange.eval_interpolate_at_node _ inj h
 have LG:∀ i∈L,AlY.eval (x i)=Kl i:=fun _ h=>Lagrange.eval_interpolate_at_node _ inj h
 let T:=S.filter fun z=>L ⊆ Az z
 let extra (i:Idx):=T.filter fun z=>i∈Az z∧¬(p₀.eval (x i)=Kc i∧AlY.eval (x i)=Kl i)
 have cover:T ⊆ (Finset.univ \ L).biUnion extra:=by
   intro z hz
   have hm:=(Finset.mem_filter.mp hz).1
   by_contra hn
   apply Ar4 z hm
   refine ⟨p₀,AlY,Foo,SF,?_⟩
   intro i hi
   by_cases h:i∈L
   · exact ⟨n₀ i h,LG i h⟩
   by_contra fail
   exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,h⟩,
     Finset.mem_filter.mpr ⟨hz,hi,fail⟩⟩)
 have identify (z:Fld) (hz:z∈T):P z=p₀+Polynomial.C (z^q)*AlY:=by
   obtain ⟨mem,sub⟩:=Finset.mem_filter.mp hz
   apply sub_eq_zero.mp
   apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s:=L) (v:=x) inj
   · have h:=natDegree_sub_le_of_le (hP z mem)
       ((natDegree_add_le _ _).trans (max_le Foo ((natDegree_C_mul_le (z^q) AlY).trans SF)))
     exact lt_of_le_of_lt (degree_le_natDegree (p:=P z -(p₀+Polynomial.C (z^q)*AlY))) (by exact_mod_cast h.trans_lt (by omega:wY<L.card))
   intro i hi
   rw [eval_sub,eval_add,eval_mul,eval_C,n₀ i hi,LG i hi]
   exact sub_eq_zero.mpr ((AV1 z mem i).mp (sub hi))
 have D1p (i:Idx) (z:Fld) (hz:z∈extra i):
     z^q*(AlY.eval (x i) -Kl i)=Kc i -p₀.eval (x i)∧AlY.eval (x i) -Kl i ≠ 0:=by
   obtain ⟨ht,hi,KG⟩:=Finset.mem_filter.mp hz
   have e:=(AV1 z (Finset.mem_filter.mp ht).1 i).mp hi
   change (P z).eval (x i)=_ at e
   rw [identify z ht,eval_add,eval_mul,eval_C] at e
   have eq:z^q*(AlY.eval (x i) -Kl i)=Kc i -p₀.eval (x i):=by
     linear_combination e
   refine ⟨eq,fun h=>KG ⟨?_,sub_eq_zero.mp h⟩⟩
   rw [h,mul_zero] at eq
   exact (sub_eq_zero.mp eq.symm).symm
 have AwS (i:Idx):(extra i).card≤1:=by
   apply Finset.card_le_one.mpr
   intro z hz y hy
   have h:=D1p i z hz
   have TT:=mul_right_cancel₀ h.2 (h.1.trans (D1p i y hy).1.symm)
   rcases hq with rfl | rfl
   · simpa using TT
   exact frobenius_inj Fld 2 (by simpa [frobenius_def] using TT)
 refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
   ((Finset.sum_le_sum (fun i _=>AwS i)).trans ?_))
 rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ _),
     Finset.card_univ,BinaryIRSProfile.card_index,size]
 decide

lemma SGe {R:Tri} (ADE:Irreducible R) (AGG:1≤R.natDegree)
  (q₀ d:ℕ) (B9X:q₀=1∨q₀=2) (BED:At9 0 q₀ 1 d R)
  (Kc Kl:Idx→Fld) (Vs:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP:∀ z∈Vs,(P z).natDegree≤wY)
  (Asl:∀ z∈Vs,triEval R z (P z)=0)
  (AV1:∀ z∈Vs,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (Ar4:∀ z∈Vs,ufs Kc Kl (Az z))
  (hf:wY+1≤(urs.Dmk R BinaryIRSProfile.domain (Tg Kc Kl q₀)).card):
  Vs.card≤N*d:=by
 classical
 have N9:yzd R 1≤d:=by
  unfold ucT.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have hj0:R.coeff j≠0:=mem_support_iff.mp hj
  have kI:Polynomial.Bivariate.degreeX (R.coeff j)+q₀*j≤d:=by
   unfold Polynomial.Bivariate.degreeX
   obtain ⟨XY,ha₀⟩:=Polynomial.support_nonempty.mpr hj0
   have hqj:q₀*j≤d:=by
    have hl:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha₀)
    have hw:=BED XY j ((R.coeff j).coeff XY).natDegree hl
    omega
   have FRy:(R.coeff j).support.sup (fun a=>((R.coeff j).coeff a).natDegree)≤d-q₀*j:=by
    apply Finset.sup_le
    intro a ha
    have hl:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha)
    have hw:=BED a j ((R.coeff j).coeff a).natDegree hl
    omega
   omega
  rcases B9X with rfl | rfl<;>omega
 have hd:1≤d:=by
  have hh:=ucT.YZ.ukg R 1 R.natDegree (leadingCoeff_ne_zero.mpr ADE.ne_zero)
  omega
 obtain ⟨Λs,hΛsub,hΛcard⟩:=Finset.exists_subset_card_eq hf
 have Da5:Vs ⊆ Λs.biUnion (fun i=>Vs.filter fun z=>i ∉ Az z) ∪
   Vs.filter fun z=>Λs ⊆ Az z:=by
  intro z hz
  by_cases AQ2:Λs ⊆ Az z
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,AQ2⟩)
  ·apply Finset.mem_union_left
   rw[Finset.not_subset] at AQ2
   obtain ⟨i,hi,hiA⟩:=AQ2
   exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hz,hiA⟩⟩
 have Dbp:∀ i∈Λs,(Vs.filter fun z=>i ∉ Az z).card≤d:=by
  intro i hi
  have C7R:YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)=R.natDegree:=
   (Finset.mem_filter.mp (hΛsub hi)).2
  exact (RlA BinaryIRSProfile.domain (Tg Kc Kl q₀) ADE AGG i
   C7R Vs P Az Asl (fun z hz h=>(AV1 z hz i).mpr (by rwa [udz] at h))).trans N9
 have IuI:=jN Kc Kl q₀ B9X Vs P Az hP AV1 Ar4 Λs hΛcard
 calc
  Vs.card≤_:=Finset.card_le_card Da5
  _≤(Λs.biUnion (fun i=>Vs.filter fun z=>i ∉ Az z)).card+
     (Vs.filter fun z=>Λs ⊆ Az z).card:=Finset.card_union_le _ _
  _≤(∑ i∈Λs,(Vs.filter fun z=>i ∉ Az z).card)+1048576:=
     Nat.add_le_add Finset.card_biUnion_le IuI
  _≤(∑ _i∈Λs,d)+1048576:=Nat.add_le_add_right (Finset.sum_le_sum Dbp) _
  _≤N*d:=by rw[Finset.sum_const,smul_eq_mul,hΛcard];unfold wY N;omega
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem RfY (h w Ay0 BB2 Δ A2o β₀ h_top lN:ℤ)
  (hh:h_top≤h) (k3:1≤h_top) (hΔ:0≤Δ) (k8:0≤β₀)
  (Py:h*(A-β₀)≤Ay0)
  (CMe:8*(wY:ℤ)*A2o*h_top^2+
   16*(wY:ℤ)*((A:ℤ)-wY+β₀)*h_top+((wY:ℤ)+2)^2≤
   64*(wY:ℤ)*lN*h_top^2)
  (Ilk:(4*w-((A:ℤ)+4*Δ+1))^2+((wY:ℤ)+2)*(4*w-((A:ℤ)+4*Δ+1))≤
   2*(wY:ℤ)*(8*BB2-2*Ay0+A2o*h^2)):
  2*h*w-h^2*(wY:ℤ)-BB2≤lN*h^2+2*Δ*h:=by
 let D:ℤ:=(wY:ℤ)
 let XP:ℤ:=(A:ℤ)+4*Δ+1
 have hsq:0≤(8*(w-h*D)-(2*XP-D-2))^2:=sq_nonneg _
 have hid:4*((4*w-XP)^2+(D+2)*(4*w-XP))=
   64*D*(2*h*w-h^2*D)+(8*(w-h*D)-(2*XP-D-2))^2 -
    (D+2)^2-16*D*(2*XP-D-2)*h:=by ring
 have Fr0:(0:ℤ)<D:=by dsimp[D,wY];norm_num
 have Xf:64*D*(2*h*w-h^2*D-BB2)≤
   8*D*A2o*h^2+16*D*((A:ℤ)-D+β₀+8*Δ)*h+(D+2)^2:=by
  have h4:4*((4*w-XP)^2+(D+2)*(4*w-XP))≤
    8*D*(8*BB2-2*Ay0+A2o*h^2):=by
   dsimp[D,XP];linarith
  have Y6:2*XP-D-2=2*(A:ℤ)-D+8*Δ:=by dsimp[XP];ring
  have i7:16*D*(h*(A-β₀))≤16*D*Ay0:=
   mul_le_mul_of_nonneg_left Py (by positivity)
  nlinarith only[hid,hsq,h4,Y6,i7]
 have S5:0<h_top:=by omega
 have Wl:0<h:=by omega
 have k5:h_top*h≤h^2:=by nlinarith
 have Up:h_top^2≤h^2:=by nlinarith
 have Yd:8*D*A2o*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2≤
   64*D*lN*h^2:=by
  have hmul:(8*D*A2o*h_top^2+16*D*((A:ℤ)-D+β₀)*h_top+(D+2)^2)*h^2≤
    (64*D*lN*h_top^2)*h^2:=
   mul_le_mul_of_nonneg_right CMe (sq_nonneg h)
  have Xz:0≤16*D*((A:ℤ)-D+β₀):=by
   have:(0:ℤ)≤(A:ℤ)-D:=by dsimp[D,A,wY];norm_num
   nlinarith
  have LXW:(16*D*((A:ℤ)-D+β₀)*h)*h_top^2≤
    (16*D*((A:ℤ)-D+β₀)*h_top)*h^2:=by
   calc
    (16*D*((A:ℤ)-D+β₀)*h)*h_top^2
     =(16*D*((A:ℤ)-D+β₀))*(h_top*h)*h_top:=by ring
    _≤(16*D*((A:ℤ)-D+β₀))*(h_top*h)*h:=
      mul_le_mul_of_nonneg_left hh (mul_nonneg Xz (mul_nonneg S5.le Wl.le))
    _=(16*D*((A:ℤ)-D+β₀)*h_top)*h^2:=by ring
  have LXX:(D+2)^2*h_top^2≤(D+2)^2*h^2:=
   mul_le_mul_of_nonneg_left Up (sq_nonneg _)
  have Bko:(8*D*A2o*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2)*h_top^2≤
    (64*D*lN*h^2)*h_top^2:=by nlinarith only[hmul,LXW,LXX]
  exact le_of_mul_le_mul_right Bko (pow_pos S5 2)
 have CZN:64*D*(2*h*w-h^2*D-BB2)≤64*D*(lN*h^2+2*Δ*h):=by
  nlinarith only[Xf,Yd]
 exact le_of_mul_le_mul_left CZN (by positivity)
lemma MwM (h J c m Arv A2o:ℕ) (Fr9:0<Arv)
  (Qv:J*c≤Arv*(A2o*h^2))
  (M5:Arv*m≤(Arv+J)*c):m≤c+A2o*h^2:=by
 by_contra hn
 have hm:c+A2o*h^2+1≤m:=by omega
 have hm':=Nat.mul_le_mul_left Arv hm
 nlinarith only[M5,Qv,hm',Fr9]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem Mtq (Kc Kl:Idx→Fld) (q₀:ℕ) (B9X:q₀=1∨q₀=2)
  {R:Tri} (ADE:Irreducible R) (AGG:1≤R.natDegree)
  {Vs:Finset Fld} {P:Fld→Fld[X]} {Az:Fld→Finset Idx}
  (hP:∀ z∈Vs,(P z).natDegree≤wY)
  (Asl:∀ z∈Vs,triEval R z (P z)=0)
  (AeP:∀ z∈Vs,A≤(Az z).card)
  (AV1:∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (AvA:ℕ)
  (P5:∀ z∈Vs,
   ((wd R wY:ℤ) -∑ i∈Az z,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))+
    ((Az z).card-(A:ℤ))≤AvA)
  (Arv:ℕ) (Mc:1≤Arv)
  (hC0:A+4*AvA+1≤4*wd R wY)
  (hφ:∀ i,4*YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1≤
   Arv+(4*wd R wY-(A+4*AvA+1))/wY)
  (M5:(Arv+(4*wd R wY-(A+4*AvA+1))/wY)*
   (∑ i,(4*YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1)*
      (4*YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1+1)/2)<
   Arv*unz.CHc (4*wd R wY-(A+4*AvA+1)))
  (hF:((4*wd R wY-(A+4*AvA+1))/wY+R.natDegree)*(4*wd R wY)<
   Fintype.card Fld):
  let J:=(4*wd R wY-(A+4*AvA+1))/wY
  Vs.card≤J*yzd R 1+R.natDegree*(q₀*(Arv+J-1)):=by
 classical
 let w:=wd R wY
 let XP:=A+4*AvA+1
 let W:=4*w-XP
 let J:=W/wY
 let μ:Idx→ℕ:=fun i=>YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)
 have hR0:R≠0:=ADE.ne_zero
 let p:=uADS.LID (fun i=>4*μ i-1) W Arv hφ Mc
 have UD:Fintype.card (P64GS.EGt p)<Fintype.card (P64GS.VarIndex p):=by
  have h1:=uADS.Rk8 p
  have h2:Arv*unz.CHc W≤Fintype.card (P64GS.VarIndex p):=
   uADS.RlF (fun i=>4*μ i-1) W Arv hφ Mc
  change Fintype.card (P64GS.EGt p)≤(Arv+J)*(∑ i,(4*μ i-1)*(4*μ i-1+1)/2) at h1
  dsimp only[J,W,XP,w,μ] at h1 h2
  omega
 obtain ⟨Ψ₀,hΨ₀0,hvan₀,hcaps₀⟩:=P64GS.SCS UD BinaryIRSProfile.domain Kc Kl
 change ∀ j a,((Ψ₀.coeff j).coeff a)≠0→
  j<J+1∧a+wY*j<W+1∧((Ψ₀.coeff j).coeff a).natDegree+j<Arv+J at hcaps₀
 let Ψ:Tri:=if q₀=1 then Ψ₀ else DmX Ψ₀
 have Nt:Function.Injective ((Polynomial.expand Fld 2).toRingHom:Fld[X]→Fld[X]):=
  Polynomial.expand_injective (by norm_num)
 have Q9:Ψ≠0:=by
  dsimp[Ψ];split_ifs
  ·exact hΨ₀0
  ·exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ Nt)).mpr hΨ₀0
 have AdN:∀ i,Asn Ψ (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i) (4*μ i-1):=by
  intro i
  rcases B9X with rfl | rfl
  ·simp only[Ψ,↓reduceIte,Mpc]
   exact fun a b hab=>hvan₀ i a b hab
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num,↓reduceIte]
   have h1:Asn Ψ₀ (BinaryIRSProfile.domain i) (u3e.FH2 Kc Kl i) (4*μ i-1):=
    fun a b hab=>hvan₀ i a b hab
   have Zz:DmX Ψ₀≠0:=by simpa [Ψ] using Q9
   rw[CRI Zz]
   rw[CRI hΨ₀0] at h1
   have heq:(AaO Ψ₀ (BinaryIRSProfile.domain i) (u3e.FH2 Kc Kl i)).map
     (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)=
     AaO (DmX Ψ₀) (BinaryIRSProfile.domain i) (Tg Kc Kl 2 i):=by
    change (Polynomial.Bivariate.shift Ψ₀ (Polynomial.C (BinaryIRSProfile.domain i))
     (u3e.FH2 Kc Kl i)).map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)=_
    rw[LJI]
    have hx:(Polynomial.expand Fld 2).toRingHom (Polynomial.C (BinaryIRSProfile.domain i))=
      Polynomial.C (BinaryIRSProfile.domain i):=by simp
    have hy:(Polynomial.expand Fld 2).toRingHom (u3e.FH2 Kc Kl i)=Tg Kc Kl 2 i:=by
     simpa [Mpc] using Jh7 Kc Kl 1 i
    rw[hx,hy];rfl
   have ht:=LK3 (Polynomial.expand Fld 2).toRingHom Nt
    (AaO Ψ₀ (BinaryIRSProfile.domain i) (u3e.FH2 Kc Kl i))
    ((u4k _ _ _).not.mpr hΨ₀0)
   rw[heq] at ht
   change 4*μ i-1≤YJ (DmX Ψ₀) _ _
   change YJ (DmX Ψ₀) _ _=YJ Ψ₀ _ _ at ht
   rw[ht];exact h1
 have kT:wd Ψ wY≤W:=by
  have h0:wd Ψ₀ wY≤W:=by
   have:=ucT.Weighted.Sej Ψ₀ wY (W+1) hΨ₀0
    (fun j a ha=>(hcaps₀ j a ha).2.1)
   omega
  dsimp[Ψ];split_ifs
  ·exact h0
  ·change wd (Ψ₀.map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)) wY≤W
   rwa [M6z _ Nt]
 have Fo7:Ψ.natDegree≤J:=by
  have h0:Ψ₀.natDegree≤J:=by
   rw[natDegree_le_iff_coeff_eq_zero]
   intro j hj;by_contra UA
   have ha:=(hcaps₀ j (Ψ₀.coeff j).natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr UA)).1
   omega
  dsimp[Ψ];split_ifs
  ·exact h0
  ·exact natDegree_map_le.trans h0
 have jG:∀ j a,((Ψ.coeff j).coeff a).natDegree≤q₀*(Arv+J-1):=by
  intro j a
  rcases B9X with rfl | rfl
  ·simp only[Ψ,↓reduceIte,one_mul]
   by_cases h0:(Ψ₀.coeff j).coeff a=0
   ·simp[h0]
   ·have:=(hcaps₀ j a h0).2.2;omega
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num,↓reduceIte]
   have A2R:((DmX Ψ₀).coeff j).coeff a=Polynomial.expand Fld 2 ((Ψ₀.coeff j).coeff a):=by
    simp[DmX,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
   rw[A2R]
   by_cases h0:(Ψ₀.coeff j).coeff a=0
   ·simp[h0]
   ·rw[Polynomial.natDegree_expand]
    have:=(hcaps₀ j a h0).2.2
    omega
 obtain ⟨a,Ψ',CDI,hΨeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) Q9 ADE
 have NL:R^a≠0:=pow_ne_zero a hR0
 have N7:Ψ'≠0:=by rintro rfl;exact Q9 (by rw[hΨeq,mul_zero])
 have kL:wd Ψ wY=a*w+wd Ψ' wY:=by
  rw[hΨeq,ucT.Weighted.uwM _ _ _ NL N7,
   Jsj R hR0]
 have jm:a<4:=by
  have ka:0<4*w:=by omega
  have:a*w<4*w:=by omega
  exact Nat.lt_of_mul_lt_mul_right this
 have Zp:wd Ψ' wY+a*w+XP≤4*w:=by omega
 have ZT:Ψ'.natDegree≤J:=by
  have:Ψ.natDegree=(R^a).natDegree+Ψ'.natDegree:=by rw[hΨeq,natDegree_mul NL N7]
  omega
 have j9:∀ j a_idx,((Ψ'.coeff j).coeff a_idx).natDegree≤q₀*(Arv+J-1):=by
  have k7:yzd Ψ 0≤q₀*(Arv+J-1):=by
   unfold ucT.YZ.uiM
   apply Finset.sup_le
   intro j _
   simp only[Nat.zero_mul,add_zero]
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le
   intro a_idx _
   exact jG j a_idx
  have k6:yzd Ψ 0=yzd (R^a) 0+yzd Ψ' 0:=by
   rw[hΨeq,ucT.YZ.M69 _ _ 0 NL N7]
  intro j a_idx
  by_cases hj:Ψ'.coeff j=0
  ·simp[hj]
  ·have h1:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (Ψ'.coeff j) a_idx
   have h2:=ucT.YZ.ukg Ψ' 0 j hj
   omega
 have GcP:∀ z∈Vs,triEval Ψ' z (P z)=0:=by
  intro z hz
  by_contra UA
  have GcU:∀ i∈Az z,4*μ i-1-a*μ i≤
    (triEval Ψ' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro i hi
   have h1:=SUO NL N7 (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i) _
    (hΨeq ▸ AdN i)
   rw[G2Y hR0] at h1
   exact G2V Ψ' (BinaryIRSProfile.domain i) z (Tg Kc Kl q₀ i) (P z) _
    h1 (by rw[udz];exact AV1 z hz i hi) UA
  have ACa:∑ i∈Az z,(4*μ i-1-a*μ i)≤wd Ψ' wY:=
   (Finset.sum_le_sum GcU).trans ((uzU _ _ (Az z)).trans
    (Mru Ψ' z (P z) wY (hP z hz)))
  have EZx:∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i)≤wd Ψ' wY:=by
   have h1:∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i)≤
     ∑ i∈Az z,((4*μ i-1-a*μ i:ℕ):ℤ):=
    Finset.sum_le_sum fun i _=>by
     have:=uADS.S1T (4*μ i) (a*μ i);push_cast at this;exact this
   exact h1.trans (by exact_mod_cast ACa)
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib] at EZx
  simp only[Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at EZx
  have hAz:(A:ℤ)≤(Az z).card:=by exact_mod_cast AeP z hz
  have j8:((wd Ψ' wY:ℕ):ℤ)+a*w+(A+4*AvA+1)≤4*w:=by
   exact_mod_cast Zp
  have kN:(a:ℤ)+1≤4:=by exact_mod_cast jm
  have kD:=P5 z hz
  have hp1:0≤(3-(a:ℤ))*((Az z).card-(A:ℤ)):=
   mul_nonneg (by omega) (by linarith)
  have hp2:0≤(4-(a:ℤ))*((AvA:ℤ)-((w:ℤ) -∑ i∈Az z,(μ i:ℤ)+((Az z).card-(A:ℤ)))):=
   mul_nonneg (by omega) (by linarith)
  have hp3:0≤(a:ℤ)*(AvA:ℤ):=by positivity
  linarith only[EZx,j8,hp1,hp2,hp3]
 have hXR:∀ j,(R.coeff j).natDegree≤4*w:=fun j=>
  (uoN.u32 R wY j).trans (by dsimp only[w];omega)
 have hXG:∀ j,(Ψ'.coeff j).natDegree≤4*w:=fun j=>
  (uoN.u32 Ψ' wY j).trans (by omega)
 have Lq:(Ψ'.natDegree+R.natDegree)*(4*w)<Fintype.card Fld:=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by dsimp only[J,W,XP,w] at ZT;omega)) hF
 have D7H:=uoN.IAl R Ψ' ADE (by omega) CDI
  (yzd R 1) (q₀*(Arv+J-1)) (4*w)
  (fun j a_idx=>uoN.IA2 R j a_idx) j9 hXR hXG Lq Vs P
  (fun z hz=>⟨Asl z hz,GcP z hz⟩)
 calc
  Vs.card≤Ψ'.natDegree*yzd R 1+R.natDegree*(q₀*(Arv+J-1)):=D7H
  _≤J*yzd R 1+R.natDegree*(q₀*(Arv+J-1)):=by gcongr
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem S2H (R:Tri) (ADE:Irreducible R) (hh:1≤R.natDegree)
  (w q d C:ℕ) (hqh:q*R.natDegree≤d) (hC:0<C)
  (hRw:wd R wY≤w) (BED:At9 0 q 1 d R)
  (y:Idx→Fld[X]) (i:Idx) (hy:(y i).natDegree≤q)
  (S:Finset Fld) (P:Fld→Fld[X]) (AMS:Fld→Finset Idx) (τ:Fld→ℕ)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hμ:∀ z∈S,∀ j∈AMS z,1≤YJ R (BinaryIRSProfile.domain j) (y j))
  (AV1:∀ z∈S,∀ j∈AMS z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (Bfi:∀ z∈S,(P z).eval (BinaryIRSProfile.domain i)≠(y i).eval z)
  (hτ:∀ z∈S,2*(τ z:ℤ)*Bau R BinaryIRSProfile.domain y (AMS z) w wY≤C):
  ∑ z∈S,τ z*YJ R (BinaryIRSProfile.domain i) (y i)^2≤
   C*R.natDegree^2*(2*d+1):=by
 classical
 let h:=R.natDegree
 let μ:=YJ R (BinaryIRSProfile.domain i) (y i)
 change ∑ z∈S,τ z*μ^2≤C*h^2*(2*d+1)
 by_cases hμ0:μ=0
 ·simp[hμ0]
 have T7:0<μ:=Nat.pos_of_ne_zero hμ0
 have B6m:μ≤h:=uy0 ADE hh (BinaryIRSProfile.domain i) (y i)
 have hqd:q*μ≤d:=(Nat.mul_le_mul_left q B6m).trans hqh
 obtain ⟨ν,R'',_,hR0,hu⟩:=uAoQ.SCW R ADE hh (BinaryIRSProfile.domain i) (y i)
 let E:=u9o.FFl h d μ
 have hc:=u9o.GBM R ADE wY w q d (2*h-μ) E (2*h) (C*μ) ν
  hRw BED BinaryIRSProfile.domain y i hy R'' hR0 hu B6m hqd (by omega) (Nat.succ_pos _)
  (Nat.mul_pos hC T7) (by omega) (u9o.leading h d μ (by omega) T7 B6m)
  S P AMS (fun z=>τ z*μ^2) hP Asl BIj hμ AV1 Bfi (fun z hz=>?_)
 ·have jL:μ*E≤2*h*d+h:=by
   have he:=Nat.mul_div_le (2*h*d) μ
   unfold E u9o.FFl
   rw[Nat.mul_add,Nat.mul_one]
   omega
  calc
   ∑ z∈S,τ z*μ^2≤h*(C*μ)*E:=hc
   _=C*h*(μ*E):=by ring
   _≤C*h*(2*h*d+h):=Nat.mul_le_mul_left _ jL
   _=C*h^2*(2*d+1):=by ring
 ·have he:((2*h:ℕ):ℤ)-(2*h-μ:ℕ)=μ:=by
   rw[Nat.cast_sub (by omega:μ≤2*h)];omega
  rw[he]
  have ht:=mul_le_mul_of_nonneg_right (hτ z hz) (show 0≤(μ:ℤ)^2 by positivity)
  push_cast;nlinarith only[ht]
set_option maxHeartbeats 1600000
theorem OtC (R:Tri) (ADE:Irreducible R) (hh:1≤R.natDegree)
  (w q d C:ℕ) (hqh:q*R.natDegree≤d) (hC:0<C)
  (hRw:wd R wY≤w) (BED:At9 0 q 1 d R)
  (y:Idx→Fld[X]) (hy:∀ j,(y j).natDegree≤q) (i:Idx)
  (S:Finset Fld) (P:Fld→Fld[X]) (AMS:Fld→Finset Idx) (τ:Fld→ℕ)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hμ:∀ z∈S,∀ j∈AMS z,1≤YJ R (BinaryIRSProfile.domain j) (y j))
  (AV1:∀ z∈S,∀ j∈AMS z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (hi:∀ z∈S,i∈AMS z)
  (hτ:∀ z∈S,2*(τ z:ℤ)*Bau R BinaryIRSProfile.domain y (AMS z) w wY≤C):
  ∑ z∈S,τ z*(R.natDegree-YJ R (BinaryIRSProfile.domain i) (y i))^2≤
   C*R.natDegree^2*(2*d+1):=by
 classical
 let h:=R.natDegree
 let μ:=YJ R (BinaryIRSProfile.domain i) (y i)
 change ∑ z∈S,τ z*(h-μ)^2≤C*h^2*(2*d+1)
 have B6m:μ≤h:=uy0 ADE hh (BinaryIRSProfile.domain i) (y i)
 by_cases C7R:μ=h
 ·simp[C7R]
 have Et6:μ<h:=by omega
 let σ:Idx→ℕ:=fun j=>if j=i then 2*h else 0
 let U:=h+μ
 let E:=2*h*d/(h-μ)+1
 have QL:2*h*d<(h-μ)*E:=Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt Et6)
 have hqE:q*(2*h)<E:=by
  have hp:0<h-μ:=by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=h-μ)
  calc
   (h-μ)*(q*(2*h))≤h*(q*(2*h)):=Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   _=2*h*(q*h):=by ring
   _≤2*h*d:=Nat.mul_le_mul_left _ hqh
   _<(h-μ)*E:=QL
 have hσ:∀ j,q*σ j<E:=by
  intro j;by_cases hj:j=i
  ·simpa [σ,hj] using hqE
  ·simp only[σ,if_neg hj,Nat.mul_zero];exact Nat.succ_pos _
 have CjL:(∑ j,urO.BrX q d E (σ j) (YJ R (BinaryIRSProfile.domain j) (y j)))<
   6*(h:ℤ)*U*E:=by
  have he:(∑ j,urO.BrX q d E (σ j) (YJ R (BinaryIRSProfile.domain j) (y j)))=
    urO.BrX q d E (2*h) μ:=by
   have ht:∀ j,urO.BrX q d E (σ j) (YJ R (BinaryIRSProfile.domain j) (y j))=
     if j=i then urO.BrX q d E (2*h) μ else 0:=by
    intro j;by_cases hj:j=i<;>simp[σ,hj,μ,urO.BrX]
   simp_rw[ht];simp
  rw[he]
  have he:2*(h:ℤ)*d<((h:ℤ)-μ)*E:=by exact_mod_cast (show 2*(h:ℤ)*d<((h:ℤ)-μ)*E from by
    zify [Et6.le] at QL
    exact QL)
  unfold urO.BrX
  have hp:0<(h:ℤ):=by omega
  unfold U
  push_cast
  nlinarith only [mul_lt_mul_of_pos_left he hp,show 0≤(q:ℤ)*μ*h^2 by positivity]
 have hb:∀ z∈S,umQ.DHY σ (AMS z) U=(h-μ:ℕ):=by
  intro z hz
  have hs:∑ j∈AMS z,σ j=2*h:=by simp[σ,hi z hz]
  have hs':∑ j∈AMS z,(σ j:ℤ)=2*h:=by exact_mod_cast hs
  unfold umQ.DHY
  rw[hs',Nat.cast_sub B6m];dsimp[U];push_cast;ring
 have hc:=umQ.GBM R ADE wY w q d U E (C*(h-μ)) hRw BED
  BinaryIRSProfile.domain y hy σ (by dsimp[U,h];omega) (Nat.succ_pos _)
  (Nat.mul_pos hC (Nat.sub_pos_of_lt Et6)) hσ CjL S P AMS
  (fun z=>τ z*(h-μ)^2) hP Asl BIj hμ AV1 (fun z hz=>?_) (fun z hz=>?_)
 ·have hE:(h-μ)*E≤2*h*d+h:=by
   have he:=Nat.mul_div_le (2*h*d) (h-μ)
   unfold E
   rw[Nat.mul_add,Nat.mul_one]
   omega
  calc
   ∑ z∈S,τ z*(h-μ)^2≤h*(C*(h-μ))*E:=hc
   _=C*h*((h-μ)*E):=by ring
   _≤C*h*(2*h*d+h):=Nat.mul_le_mul_left _ hE
   _=C*h^2*(2*d+1):=by ring
 ·rw[hb z hz];exact_mod_cast Nat.sub_pos_of_lt Et6
 ·rw[hb z hz]
  have ht:=mul_le_mul_of_nonneg_right (hτ z hz)
   (show 0≤((h-μ:ℕ):ℤ)^2 by positivity)
  push_cast;nlinarith only[ht]

theorem OpC (R:Tri) (ADE:Irreducible R) (hh:1≤R.natDegree)
  (w q d C:ℕ) (hd:0<d) (hqh:q*R.natDegree≤d) (hC:0<C)
  (hRw:wd R wY≤w) (BED:At9 0 q 1 d R)
  (y:Idx→Fld[X]) (hy:∀ j,(y j).natDegree≤q)
  (S:Finset Fld) (P:Fld→Fld[X]) (AMS:Fld→Finset Idx) (τ:Fld→ℕ)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hμ:∀ z∈S,∀ j∈AMS z,1≤YJ R (BinaryIRSProfile.domain j) (y j))
  (AV1:∀ z∈S,∀ j,j∈AMS z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (hτ:∀ z∈S,2*(τ z:ℤ)*Bau R BinaryIRSProfile.domain y (AMS z) w wY≤C)
  (AeP:∀z∈S,A≤(AMS z).card)
  (BVC:(∑i,YJ R (BinaryIRSProfile.domain i) (y i))≤1468007*R.natDegree):
  (∑ z∈S,τ z)≤C*d:=by
 classical
 let h:=R.natDegree
 let μ:Idx→ℕ:=fun i=>YJ R (BinaryIRSProfile.domain i) (y i)
 let σ:Idx→ℕ:=fun _=>h
 let U:=1470000*h
 let E:=1000*d
 have hp:0<h:=hh
 have CjL:(∑ j,urO.BrX q d E (σ j) (YJ R (BinaryIRSProfile.domain j) (y j)))<
   6*(h:ℤ)*U*E:=by
  have lim:(∑ i,(μ i:ℤ))≤1468007*(h:ℤ):=by exact_mod_cast BVC
  calc
   _≤∑ j:Idx,(6*(μ j:ℤ)*h*E+3*(d:ℤ)*h^2):=by
    apply Finset.sum_le_sum
    intro i _
    change urO.BrX q d E h (μ i)≤_
    unfold urO.BrX
    nlinarith only [show 0≤(q:ℤ)*μ i*h^2 by positivity]
   _<_:=by
    simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,Finset.sum_const,
     Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
    dsimp only [E,U]
    push_cast
    have hb:=mul_le_mul_of_nonneg_right lim (show (0:ℤ)≤h*d by positivity)
    have AGG:(0:ℤ)<(h:ℤ)^2*d:=by positivity
    nlinarith only [hb,AGG]
 have hb:∀ z∈S,(1000:ℤ)*h≤umQ.DHY σ (AMS z) U:=by
  intro z hz
  have ha:(1471000:ℤ)≤(AMS z).card:=by
   exact_mod_cast ((by decide:1471000≤A).trans (AeP z hz))
  simp only [umQ.DHY,σ,U,Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℤ) h)]
 have hc:=umQ.GBM R ADE wY w q d U E C hRw BED
  BinaryIRSProfile.domain y hy σ (by unfold U;positivity) (by unfold E;positivity)
  hC (fun i=>by dsimp [σ,E,h];omega) CjL S P AMS
  (fun z=>τ z*(1000*h)) hP Asl BIj hμ
  (fun z hz i hi=>(AV1 z hz i).mp hi) (fun z hz=>(by positivity:(0:ℤ)<1000*h).trans_le (hb z hz))
  (fun z hz=>?_)
 ·rw [← Finset.sum_mul] at hc
  apply Nat.le_of_mul_le_mul_right (c:=1000*h) _ (by positivity)
  exact hc.trans_eq (by dsimp only [E,h];ring)
 ·push_cast
  have h1:=mul_le_mul_of_nonneg_right (hτ z hz) (show (0:ℤ)≤1000*h by positivity)
  have h2:=mul_le_mul_of_nonneg_left (hb z hz) (Nat.cast_nonneg (α:=ℤ) C)
  nlinarith only [h1,h2]

theorem O2H (h w Nz K3 K2 lN:ℕ) (μ:Idx→ℕ) (AMS:Finset Idx)
  (hh:80≤h) (hp:lN≤1500) (Lg:1≤K2)
  (B6m:∀ i,μ i≤h) (hμ:∀ i∈AMS,1≤μ i)
  (AeP:A≤AMS.card)
  (hN:(Nz:ℤ)=(w:ℤ) -wY -∑ i∈AMS,((μ i -1:ℕ):ℤ))
  (Pq:K3=0∨(K3:ℤ)≤(K2:ℤ)*((Nz:ℤ) -((A:ℤ) -wY)))
  (DER:(K2:ℤ)*(2*(h:ℤ)*w -h ^ 2*wY -(∑ i,(μ i:ℤ) ^ 2))≤
    (K2:ℤ)*lN*h ^ 2+2*(K3:ℤ)*h):
  415000*h ^ 2≤uoM.mass h μ AMS:=by
 have hm:=u6A.MrU h μ AMS B6m
 have hN':(Nz:ℤ)=(w:ℤ) -wY -(∑ i∈AMS,(μ i:ℤ))+AMS.card:=
  hN.trans (u6A.IBF μ AMS w wY hμ)
 have he:(uoM.mass h μ AMS:ℤ)=
   ((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY)+2*h*Nz -
    (2*h*w -h ^ 2*wY -(∑ i,(μ i:ℤ) ^ 2)):=by
  nlinarith only [hm,congrArg (fun t:ℤ=>2*h*t) hN']

 have hD:(K3:ℤ)≤(K2:ℤ)*Nz:=by
  have ha:(wY:ℤ)≤A:=by decide
  rcases Pq with hz|hz
  · rw [hz];positivity
  · exact hz.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))
 have hz:=mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℤ) h)
 have hpw:(0:ℤ)<K2:=by omega
 have h0:((h:ℤ)^2 -2*h)*((AMS.card:ℤ)-wY) -lN*(h:ℤ)^2≤(uoM.mass h μ AMS:ℤ):=by
  apply le_of_mul_le_mul_left _ hpw
  have e:=congrArg (fun n:ℤ=>(K2:ℤ)*n) he
  nlinarith only [e,hz,DER]
 have hh':(80:ℤ)≤h:=by omega
 have W2:(428085:ℤ)≤(AMS.card:ℤ) -wY:=by
  have hA:428085+wY≤A:=by decide
  omega
 have hp':(lN:ℤ)≤1500:=by omega
 have h1:=mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α:=ℤ) h)
 have h2:=mul_le_mul_of_nonneg_left W2 (show 0≤(h:ℤ)^2-2*h by nlinarith)
 have h3:=mul_le_mul_of_nonneg_right hp' (sq_nonneg (h:ℤ))
 zify
 nlinarith only [h0,h1,h2,h3,sq_nonneg (h:ℤ)]


theorem O2k (h m r a b K:ℕ) (hm:m≤h)
 (ha:a*(h-m)^2≤K) (hb:b*m^2≤K)
 (hs:a+b=r) (hw:100*r*h^2≤1011*K):
 100*h*(a*(h-m)^2+b*m^2)+300*m*K≤401*h*K:=by
 by_cases lo:100*m≤67*h
 ·nlinarith only [Nat.mul_le_mul_right K lo,Nat.mul_le_mul_left h ha,Nat.mul_le_mul_left h hb]
 have hsq:m^2≤h^2:=Nat.pow_le_pow_left hm _
 have hi:100*(h-m)≤33*h:=by omega
 have h1:100*h*(a*(h-m)^2)≤33*(h-m)*(a*h^2):=by
  have h2:=Nat.mul_le_mul_right (a*(h-m)*h) hi
  nlinarith only [h2]
 have h2:a*h^2+b*m^2≤r*h^2:=by
  rw[←hs,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left b hsq) _
 have h3:=Nat.mul_le_mul_left (33*(h-m)) h2
 have h4:=Nat.mul_le_mul_left (33*(h-m)) hw
 have h5:=Nat.mul_le_mul_left (100*h-33*(h-m)) hb
 have he:=Nat.sub_add_cancel (show 33*(h-m)≤100*h by omega)
 have h6:=congrArg (fun x:ℕ=>x*(b*m^2)) he
 have h7:=congrArg (fun x:ℕ=>x*K) he
 have h8:=congrArg (fun x:ℕ=>x*K) (Nat.sub_add_cancel hm)
 nlinarith only [h1,h3,h4,h5,h6,h7,h8,show 0≤(h-m)*K by omega,show 0≤m*K by omega]
theorem Oh5 (h K:ℕ) (hl:0<h) (μ L:Idx→ℕ)

 (hs:1468007*h≤∑i,μ i)
 (hb:∀ i,100*h*L i+300*μ i*K≤401*h*K):
 (∑ i,L i)≤2*2003000*K:=by
 have ht:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hb i)
 simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,Finset.sum_const,
  Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at ht
 refine Nat.le_of_mul_le_mul_left ?_ hl
 nlinarith only [ht,Nat.mul_le_mul_right K hs,show 0≤h*K by omega]

theorem Id1 (R:Tri) (ADE:Irreducible R) (hh:1≤R.natDegree)
  (w q d C:ℕ) (hd:0<d) (hqh:q*R.natDegree≤d) (hC:0<C)
  (hRw:wd R wY≤w) (BED:At9 0 q 1 d R)
  (y:Idx→Fld[X]) (hy:∀ j,(y j).natDegree≤q)
  (S:Finset Fld) (P:Fld→Fld[X]) (AMS:Fld→Finset Idx) (τ:Fld→ℕ)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hμ:∀ z∈S,∀ j∈AMS z,1≤YJ R (BinaryIRSProfile.domain j) (y j))
  (AV1:∀ z∈S,∀ j,j∈AMS z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)
  (hτ:∀ z∈S,2*(τ z:ℤ)*Bau R BinaryIRSProfile.domain y (AMS z) w wY≤C)
  (AeP:∀z∈S,A≤(AMS z).card)
  (AVb:∀z∈S,415000*R.natDegree^2≤uoM.mass R.natDegree
    (fun i=>YJ R (BinaryIRSProfile.domain i) (y i)) (AMS z)):
  ∑ z∈S,τ z*uoM.mass R.natDegree
    (fun i=>YJ R (BinaryIRSProfile.domain i) (y i)) (AMS z)≤
   C*R.natDegree^2*2003000*(4*d+2*q*R.natDegree+2):=by
 classical
 let h:=R.natDegree
 let μ:Idx→ℕ:=fun i=>YJ R (BinaryIRSProfile.domain i) (y i)
 let K:=C*h^2*(2*d+1)
 let r:=∑ z∈S,τ z
 let L:Idx→ℕ:=fun i=>∑ z∈S,τ z*(if i∈AMS z then (h-μ i)^2 else μ i^2)
 have hL:(∑ z∈S,τ z*uoM.mass h μ (AMS z))=∑i,L i:=by
  dsimp [L,uoM.mass]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro z _;by_cases hz:i∈AMS z<;>simp [hz]
 have hN:Fintype.card Idx=2097152:=BinaryIRSProfile.card_index
 have hp:0<h:=hh
 have Td:∀i,μ i≤h:=fun i=>uy0 ADE hh _ _
 have Dbp:∀ i,L i≤2*K∧(100*r*h^2≤1011*K→100*h*L i+300*μ i*K≤401*h*K):=by
  intro i
  let Sm:=S.filter fun z=>i∈AMS z
  let Su:=S.filter fun z=>i ∉ AMS z
  have hm:=OtC R ADE hh w q d C hqh hC hRw BED y hy i Sm P AMS τ
   (fun z hz=>hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=>Asl z (Finset.mem_filter.mp hz).1)
   (fun z hz=>BIj z (Finset.mem_filter.mp hz).1)
   (fun z hz=>hμ z (Finset.mem_filter.mp hz).1)
   (fun z hz j hj=>(AV1 z (Finset.mem_filter.mp hz).1 j).mp hj)
   (fun _ hz=>(Finset.mem_filter.mp hz).2)
   (fun z hz=>hτ z (Finset.mem_filter.mp hz).1)
  have hu:=S2H R ADE hh w q d C hqh hC hRw BED y i (hy i) Su P AMS τ
   (fun z hz=>hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=>Asl z (Finset.mem_filter.mp hz).1)
   (fun z hz=>BIj z (Finset.mem_filter.mp hz).1)
   (fun z hz=>hμ z (Finset.mem_filter.mp hz).1)
   (fun z hz j hj=>(AV1 z (Finset.mem_filter.mp hz).1 j).mp hj)
   (fun z hz he=>(Finset.mem_filter.mp hz).2 ((AV1 z (Finset.mem_filter.mp hz).1 i).mpr he))
   (fun z hz=>hτ z (Finset.mem_filter.mp hz).1)
  have he:(∑ z∈S,τ z*(if i∈AMS z then (R.natDegree-μ i)^2 else μ i^2))=
    (∑ z∈Sm,τ z*(R.natDegree-μ i)^2)+(∑ z∈Su,τ z*μ i^2):=by
   simp only[Sm,Su,Finset.sum_filter,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro z _;split_ifs<;>simp_all
  simp only [←Finset.sum_mul] at hm hu
  have hi:L i=(∑ z∈Sm,τ z)*(h-μ i)^2+(∑ z∈Su,τ z)*μ i^2:=by
   simpa only [←Finset.sum_mul] using he
  have hr:(∑z∈Sm,τ z)+(∑z∈Su,τ z)=r:=by
   simp only [Sm,Su,r,Finset.sum_filter,←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro z _
   split_ifs<;>simp_all
  rw[hi]
  exact ⟨(Nat.add_le_add hm hu).trans_eq (two_mul K).symm,
    O2k h (μ i) r _ _ K (Td i) hm hu hr⟩
 change (∑ z∈S,τ z*uoM.mass h μ (AMS z))≤_
 rw[hL]
 suffices hx:(∑ i,L i)≤2*2003000*K by
  apply hx.trans
  dsimp only [K,h]
  nlinarith only [show 0≤C*R.natDegree^2*q*R.natDegree by positivity]
 by_cases hsm:(∑ i,μ i)≤1468007*h
 ·have hr:r≤C*d:=OpC R ADE hh w q d C hd hqh hC hRw BED y hy S P AMS τ
   hP Asl BIj hμ AV1 hτ AeP hsm
  have je:∀i,L i≤K:=by
   intro i
   calc
    _≤∑ z∈S,τ z*h^2:=by
     apply Finset.sum_le_sum
     intro z _
     apply Nat.mul_le_mul_left
     split_ifs
     ·exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
     ·exact Nat.pow_le_pow_left (Td i) _
    _=r*h^2:=by rw[←Finset.sum_mul]
    _≤K:=by dsimp only [K];nlinarith only [Nat.mul_le_mul_right (h^2) hr,show 0≤C*h^2*d by omega,show 0≤C*h^2 by omega]
  have Bko:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>je i)
  rw[Finset.sum_const,Finset.card_univ,hN,smul_eq_mul] at Bko
  exact Bko.trans (Nat.mul_le_mul_right _ (by decide))
 ·have ht:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(Dbp i).1)
  rw[Finset.sum_const,Finset.card_univ,hN,smul_eq_mul] at ht
  have Q6:=Finset.sum_le_sum (s:=S) (fun z hz=>Nat.mul_le_mul_left (τ z) (AVb z hz))
  rw[←Finset.sum_mul,hL] at Q6
  have hw:100*r*h^2≤1011*K:=by
   change r*(415000*h^2)≤_ at Q6
   nlinarith only [Q6,ht,show 0≤K by omega]
  exact Oh5 h K hp μ L (by omega) (fun i=>(Dbp i).2 hw)
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem SPP (h w Nz Δ K3 K2 lN ARP AOF:ℕ) (μ:Idx→ℕ) (AMS:Finset Idx)
  (hh2:2≤h) (Lg:1≤K2) (Mp:K3≤Δ)
  (B6m:∀ i,μ i≤h) (hμ:∀ i∈AMS,1≤μ i)
  (AeP:A≤AMS.card)
  (hN:(Nz:ℤ)=(w:ℤ) -wY -∑ i∈AMS,((μ i -1:ℕ):ℤ))
  (hM0:(ARP:ℤ)+lN=(A:ℤ) -wY)
  (K6:(AOF:ℤ)=(A:ℤ) -wY+Δ)
  (L9:2*(A -wY)≤ARP*h)
  (K5:(Nz:ℤ)≤(AMS.card:ℤ) -wY∨(Nz:ℤ)≤AOF)
  (Pq:K3=0∨(K3:ℤ)≤(K2:ℤ)*((Nz:ℤ) -((A:ℤ) -wY)))
  (DER:(K2:ℤ)*(2*(h:ℤ)*w -h ^ 2*wY -(∑ i,(μ i:ℤ) ^ 2))≤
    (K2:ℤ)*lN*h ^ 2+2*(K3:ℤ)*h):
  ARP*h ^ 2*Nz≤AOF*uoM.mass h μ AMS:=by
 have hm:=u6A.MrU h μ AMS B6m
 have hN':(Nz:ℤ)=(w:ℤ) -wY -(∑ i∈AMS,(μ i:ℤ))+AMS.card:=
  hN.trans (u6A.IBF μ AMS w wY hμ)
 have he:(uoM.mass h μ AMS:ℤ)=
   ((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY)+2*h*Nz -
    (2*h*w -h ^ 2*wY -(∑ i,(μ i:ℤ) ^ 2)):=by
  nlinarith only [hm,congrArg (fun t:ℤ=>2*h*t) hN']
 have XX:(1:ℤ)≤K2:=by exact_mod_cast Lg
 have LI:(0:ℤ)<K2:=by omega
 have M9:(2:ℤ)≤h:=by exact_mod_cast hh2
 have N2:(0:ℤ)≤(h:ℤ) ^ 2 -2*h:=by nlinarith only [M9]
 have k9:(A:ℤ)≤AMS.card:=by exact_mod_cast AeP
 have Pn:(0:ℤ)≤(AMS.card:ℤ) -A:=by linarith
 have LL:(0:ℤ)≤AOF:=Nat.cast_nonneg AOF
 have N1:(K2:ℤ)*(uoM.mass h μ AMS:ℤ)≥
   (K2:ℤ)*(((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY)+2*h*Nz -lN*h ^ 2) -
    2*(K3:ℤ)*h:=by
  nlinarith only [he,DER,LI]
 have Tq:(K2:ℤ)*((ARP:ℤ)*h ^ 2*Nz)≤
   (K2:ℤ)*((AOF:ℤ)*uoM.mass h μ AMS):=by
  by_cases hNz_le:(Nz:ℤ)≤AOF
  · rcases Pq with hΔ0 | BPj
    · subst hΔ0
      simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero] at N1
      have Sz:((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY)+2*h*Nz -lN*h ^ 2≤
        (uoM.mass h μ AMS:ℤ):=le_of_mul_le_mul_left N1 LI
      have AQ2:((A -wY:ℕ):ℤ)=(A:ℤ) -wY:=Nat.cast_sub (by decide:wY≤A)
      have TH:2*((A:ℤ) -wY)≤(ARP:ℤ)*h:=by
       have h1:((2*(A -wY):ℕ):ℤ)≤((ARP*h:ℕ):ℤ):=by exact_mod_cast L9
       push_cast [AQ2] at h1;exact h1
      by_cases hNzA:(A:ℤ) -wY≤Nz
      · have h1:(ARP:ℤ)*h ^ 2≤(uoM.mass h μ AMS:ℤ):=by
         have Mx:0≤((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -A):=mul_nonneg N2 Pn
         have h2h:0≤2*(h:ℤ)*((Nz:ℤ) -((A:ℤ) -wY)):=by nlinarith only [M9,hNzA]
         have hid:((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY)+2*h*Nz -lN*h ^ 2=
           (ARP:ℤ)*h ^ 2+((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -A)+
            2*(h:ℤ)*((Nz:ℤ) -((A:ℤ) -wY)):=by
          have hP0:(lN:ℤ)=(A:ℤ) -wY -ARP:=by linarith
          rw [hP0];ring
         linarith only [Sz,hid,Mx,h2h]
        have Po:(0:ℤ)≤(ARP:ℤ)*h ^ 2:=by positivity
        have h2:(ARP:ℤ)*h ^ 2*Nz≤(AOF:ℤ)*uoM.mass h μ AMS:=by
         nlinarith only [h1,hNz_le,Po,LL]
        exact mul_le_mul_of_nonneg_left h2 LI.le
      · set u:ℤ:=((A:ℤ) -wY) -Nz
        have Zo:0≤u:=by dsimp [u];linarith
        have Zn:u≤(A:ℤ) -wY:=by dsimp [u];linarith [Nat.cast_nonneg (α:=ℤ) Nz]
        have ht1:0≤(Δ:ℤ)*((ARP:ℤ)*h -2*u):=
         mul_nonneg (Nat.cast_nonneg Δ) (by linarith only [TH,Zn])
        have ht2:0≤u*((ARP:ℤ)*h -2*((A:ℤ) -wY)):=
         mul_nonneg Zo (by linarith only [TH])
        have Mx:0≤(AOF:ℤ)*(((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -A)):=
         mul_nonneg LL (mul_nonneg N2 Pn)
        have hid:(AOF:ℤ)*(((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY)+2*h*Nz -lN*h ^ 2) -
          (ARP:ℤ)*h ^ 2*Nz=
          (AOF:ℤ)*(((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -A))+
           (h:ℤ)*((Δ:ℤ)*((ARP:ℤ)*h -2*u)+u*((ARP:ℤ)*h -2*((A:ℤ) -wY))):=by
         have hP0:(lN:ℤ)=(A:ℤ) -wY -ARP:=by linarith
         rw [hP0,K6];dsimp [u];ring
        have hm1:=mul_le_mul_of_nonneg_left Sz LL
        have h2:(ARP:ℤ)*h ^ 2*Nz≤(AOF:ℤ)*uoM.mass h μ AMS:=by
         nlinarith only [hm1,hid,Mx,ht1,ht2,M9]
        exact mul_le_mul_of_nonneg_left h2 LI.le
    · have Mx:0≤(K2:ℤ)*(((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -A)):=
       mul_nonneg LI.le (mul_nonneg N2 Pn)
      have h2h:0≤2*(h:ℤ)*((K2:ℤ)*((Nz:ℤ) -((A:ℤ) -wY)) -(K3:ℤ)):=
       mul_nonneg (by linarith only [M9]) (by linarith only [BPj])
      have hid:(K2:ℤ)*(((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY)+2*h*Nz -lN*h ^ 2) -
        2*(K3:ℤ)*h=
        (K2:ℤ)*((ARP:ℤ)*h ^ 2)+
         (K2:ℤ)*(((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -A))+
         2*(h:ℤ)*((K2:ℤ)*((Nz:ℤ) -((A:ℤ) -wY)) -(K3:ℤ)):=by
       have hP0:(lN:ℤ)=(A:ℤ) -wY -ARP:=by linarith
       rw [hP0];ring
      have UE:(K2:ℤ)*((ARP:ℤ)*h ^ 2)≤(K2:ℤ)*(uoM.mass h μ AMS:ℤ):=by
       linarith only [N1,hid,Mx,h2h]
      have Po:(0:ℤ)≤(K2:ℤ)*((ARP:ℤ)*h ^ 2):=by positivity
      have hmul:=mul_le_mul_of_nonneg_left UE LL
      nlinarith only [hmul,hNz_le,Po]
  · have SS:(AOF:ℤ)<Nz:=lt_of_not_ge hNz_le
    have YY:(Nz:ℤ)≤(AMS.card:ℤ) -wY:=by
     rcases K5 with h1 | h2
     · exact h1
     · linarith
    have Uc:((h:ℤ) ^ 2 -2*h)*Nz≤((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY):=
     mul_le_mul_of_nonneg_left YY N2
    have U1:(K2:ℤ)*((h:ℤ) ^ 2*Nz -lN*h ^ 2) -2*(K3:ℤ)*h≤
      (K2:ℤ)*(uoM.mass h μ AMS:ℤ):=by
     have h1:(K2:ℤ)*(((h:ℤ) ^ 2 -2*h)*Nz+2*h*Nz -lN*h ^ 2)≤
       (K2:ℤ)*(((h:ℤ) ^ 2 -2*h)*((AMS.card:ℤ) -wY)+2*h*Nz -lN*h ^ 2):=
      mul_le_mul_of_nonneg_left (by linarith only [Uc]) LI.le
     have h2:((h:ℤ) ^ 2 -2*h)*Nz+2*h*Nz -lN*h ^ 2=(h:ℤ) ^ 2*Nz -lN*h ^ 2:=by ring
     linarith only [N1,h1,h2]
    have hmul:=mul_le_mul_of_nonneg_left U1 LL
    have Us:(K3:ℤ)≤Δ:=by exact_mod_cast Mp
    have U6:0≤(K2:ℤ)*lN*h ^ 2*((Nz:ℤ) -AOF):=by
     have:(0:ℤ)≤(K2:ℤ)*lN*h ^ 2:=by positivity
     exact mul_nonneg this (by linarith only [SS])
    have Ud:2*(K3:ℤ)*AOF≤(K2:ℤ)*Δ*h*Nz:=by
     have h1:(K3:ℤ)*(2*AOF)≤(Δ:ℤ)*(2*AOF):=
      mul_le_mul_of_nonneg_right Us (by linarith only [LL])
     have h2:2*(AOF:ℤ)≤(K2:ℤ)*h*Nz:=by
      have hp1:(2:ℤ)≤(K2:ℤ)*h:=by nlinarith only [XX,M9]
      nlinarith only [hp1,SS,LL]
     have h3:(Δ:ℤ)*(2*AOF)≤(Δ:ℤ)*((K2:ℤ)*h*Nz):=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Δ)
     linarith only [h1,h3]
    have hid:(AOF:ℤ)*((K2:ℤ)*((h:ℤ) ^ 2*Nz -lN*h ^ 2) -2*(K3:ℤ)*h) -
      (K2:ℤ)*((ARP:ℤ)*h ^ 2*Nz)=
      (K2:ℤ)*lN*h ^ 2*((Nz:ℤ) -AOF)+
       (h:ℤ)*((K2:ℤ)*Δ*h*Nz -2*(K3:ℤ)*AOF):=by
     have Hec:(ARP:ℤ)=(A:ℤ) -wY -lN:=by linarith
     rw [Hec,K6];ring
    nlinarith only [hmul,hid,U6,Ud,M9]
 have BDu:(ARP:ℤ)*h ^ 2*Nz≤(AOF:ℤ)*uoM.mass h μ AMS:=
  le_of_mul_le_mul_left Tq LI
 exact_mod_cast BDu
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem O5m (R:Tri) (ADE:Irreducible R) (hh:2≤R.natDegree)
  (DeU:Polynomial.derivative R ≠ 0) (w q d Δ K3 K2 lN ARP AOF:ℕ)
  (CjN:80≤R.natDegree) (Ett:lN≤1500) (hq:0<q) (Lg:1≤K2) (Mp:K3≤Δ)
  (hRw:wd R wY≤w) (BED:At9 0 q 1 d R)
  (hF:2*R.natDegree*w<Fintype.card Fld)
  (y:Idx→Fld[X]) (hy:∀ i,(y i).natDegree≤q)
  (hM0:(ARP:ℤ)+lN=(A:ℤ) -wY) (EYP:0<ARP)
  (K6:(AOF:ℤ)=(A:ℤ) -wY+Δ)
  (L9:2*(A -wY)≤ARP*R.natDegree)
  (DER:(K2:ℤ)*(2*(R.natDegree:ℤ)*w -R.natDegree ^ 2*wY -
   (∑ i,(YJ R (BinaryIRSProfile.domain i) (y i):ℤ) ^ 2))≤
   (K2:ℤ)*lN*R.natDegree ^ 2+2*(K3:ℤ)*R.natDegree)
  (C7R:(urs.Dmk R BinaryIRSProfile.domain y).card<A)
  (S:Finset Fld) (P:Fld→Fld[X]) (AMS:Fld→Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (AeP:∀ z∈S,A≤(AMS z).card)
  (AV1:∀ z∈S,∀ i,i∈AMS z↔(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (K5:∀ z∈S,
   Bau R BinaryIRSProfile.domain y (AMS z) w wY≤((AMS z).card:ℤ) -wY∨
   Bau R BinaryIRSProfile.domain y (AMS z) w wY≤AOF)
  (N0:K3=0∨∀ z∈S,
   (K3:ℤ)≤(K2:ℤ)*((w:ℤ) -(∑ i∈AMS z,(YJ R (BinaryIRSProfile.domain i) (y i):ℤ))+
    ((AMS z).card -(A:ℤ)))):
  ARP*S.card≤2*AOF*2003000*(4*d+2*q*R.natDegree+2)+
   ARP*(N*d+2*R.natDegree*d):=by
 classical
 have mZ:1≤R.natDegree:=by omega
 let good:=S.filter fun z=>AMS z ⊆ lam BinaryIRSProfile.domain y R∧Bas R (P z) z ≠ 0
 let missing:=S.filter fun z=>¬ AMS z ⊆ lam BinaryIRSProfile.domain y R
 let D6x:=S.filter fun z=>Bas R (P z) z=0
 have hqh:=uADT.JiA R ADE.ne_zero q d BED
 have hd:1≤d:=by have:=Nat.mul_pos hq (by omega:0<R.natDegree);omega
 have L7:∀ z∈good,∀ i∈AMS z,1≤YJ R (BinaryIRSProfile.domain i) (y i):=by
  intro z hz i hi
  have Dbp:=(Finset.mem_filter.mp hz).2.1 hi
  have hp:=(Finset.mem_filter.mp Dbp).2;omega
 have Uo:∀ z∈good,∃ i∈AMS z,YJ R (BinaryIRSProfile.domain i) (y i)<R.natDegree:=by
  intro z hz;by_contra hn;push_neg at hn
  have AQ2:AMS z ⊆ urs.Dmk R BinaryIRSProfile.domain y:=by
   intro i hi;apply Finset.mem_filter.mpr
   exact ⟨Finset.mem_univ _,le_antisymm (uy0 ADE mZ _ _) (hn i hi)⟩
  have:=(Finset.card_le_card AQ2).trans_lt C7R
  have:=AeP z (Finset.mem_filter.mp hz).1;omega
 have Dof:ARP*good.card≤2*AOF*2003000*(4*d+2*q*R.natDegree+2):=by
  let h:=R.natDegree
  let μ:Idx→ℕ:=fun i=>YJ R (BinaryIRSProfile.domain i) (y i)
  let Nz:Fld→ℕ:=fun z=>(Bau R BinaryIRSProfile.domain y (AMS z) w wY).toNat
  have hN:∀ z∈good,0<Bau R BinaryIRSProfile.domain y (AMS z) w wY:=by
   intro z hz;obtain ⟨i,hi,hin⟩:=Uo z hz
   exact uoM.RfV R ADE mZ wY w q d hd hqh hRw BED
    BinaryIRSProfile.domain y hy z (P z) (AMS z)
    (hP z (Finset.mem_filter.mp hz).1) (Asl z (Finset.mem_filter.mp hz).1)
    (Finset.mem_filter.mp hz).2.2 (L7 z hz)
    (fun j hj=>(AV1 z (Finset.mem_filter.mp hz).1 j).mp hj) i hi hin
  have M8:∀ z∈good,(Nz z:ℤ)=Bau R BinaryIRSProfile.domain y (AMS z) w wY:=
   fun z hz=>Int.toNat_of_nonneg (hN z hz).le
  have ji:∀ z∈good,0<Nz z:=fun z hz=>by have:=M8 z hz;have:=hN z hz;omega
  let C:=∏ z∈good,(2*Nz z)
  let τ:Fld→ℕ:=fun z=>C/(2*Nz z)
  have hC:0<C:=Finset.prod_pos (fun z hz=>Nat.mul_pos (by norm_num) (ji z hz))
  have TR:∀ z∈good,2*τ z*Nz z=C:=by
   intro z hz
   have AuL:2*Nz z∣C:=Finset.dvd_prod_of_mem (fun z=>2*Nz z) hz
   have he:=Nat.mul_div_cancel' AuL
   change 2*(C/(2*Nz z))*Nz z=C;nlinarith only [he]
  have hτ:∀ z∈good,2*(τ z:ℤ)*Bau R BinaryIRSProfile.domain y (AMS z) w wY≤C:=by
   intro z hz;rw [← M8 z hz];exact_mod_cast (TR z hz).le
  have B6m:∀ i,μ i≤h:=fun i=>uy0 ADE mZ _ _
  have BXJ:∀ z∈good,415000*h^2≤uoM.mass h μ (AMS z)∧ARP*(C*h ^ 2)≤2*AOF*(τ z*uoM.mass h μ (AMS z)):=by
   intro z hz
   have hzS:=(Finset.mem_filter.mp hz).1
   have jg:(Nz z:ℤ)≤((AMS z).card:ℤ) -wY∨(Nz z:ℤ)≤AOF:=by
    rw [M8 z hz];exact K5 z hzS
   have Rv:K3=0∨(K3:ℤ)≤(K2:ℤ)*((Nz z:ℤ) -((A:ℤ) -wY)):=by
    rcases N0 with rfl | hld
    · exact Or.inl rfl
    · right
      have Vn:(Nz z:ℤ)=(w:ℤ) -wY -(∑ i∈AMS z,(μ i:ℤ))+(AMS z).card:=
       (M8 z hz).trans (u6A.IBF μ (AMS z) w wY (L7 z hz))
      have kR:=hld z hzS
      have Zh:(Nz z:ℤ) -((A:ℤ) -wY)=
        (w:ℤ) -(∑ i∈AMS z,(μ i:ℤ))+((AMS z).card -(A:ℤ)):=by
       linarith only [Vn]
      rwa [Zh]
   refine ⟨O2H h w (Nz z) K3 K2 lN μ (AMS z)
     CjN Ett Lg B6m (L7 z hz) (AeP z hzS) (M8 z hz) Rv DER,?_⟩
   have hl:=SPP h w (Nz z) Δ K3 K2 lN ARP AOF μ (AMS z)
    hh Lg Mp B6m (L7 z hz) (AeP z hzS) (M8 z hz) hM0 K6 L9 jg Rv DER
   have hm:=Nat.mul_le_mul_left (2*τ z) hl
   have he:=congrArg (fun k:ℕ=>ARP*k*h ^ 2) (TR z hz)
   nlinarith only [hm,he]
  have hc:=Id1 R ADE mZ w q d C hd hqh hC hRw BED y hy good P AMS τ
   (fun z hz=>hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=>Asl z (Finset.mem_filter.mp hz).1)
   (fun _ hz=>(Finset.mem_filter.mp hz).2.2) L7
   (fun z hz=>AV1 z (Finset.mem_filter.mp hz).1) hτ
   (fun z hz=>AeP z (Finset.mem_filter.mp hz).1) (fun z hz=>(BXJ z hz).1)
  have hs:=Finset.sum_le_sum (s:=good) (fun z hz=>(BXJ z hz).2)
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
  have Bko:(C*h ^ 2)*(ARP*good.card)≤
    (C*h ^ 2)*(2*AOF*2003000*(4*d+2*q*h+2)):=by
   nlinarith only [hc,hs]
  exact Nat.le_of_mul_le_mul_left Bko (Nat.mul_pos hC (pow_pos (by dsimp [h];omega) 2))
 have O0:missing.card≤N*d:=MsU R ADE.ne_zero q d N BED
  (by rw [BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P AMS Asl
  (fun z hz i hi=>(AV1 z hz i).mp hi)
 have Q0:D6x.card≤2*R.natDegree*d:=
  MsS R ADE (by omega) DeU wY w q d hRw BED hF S P Asl
 have Da5:S ⊆ good ∪ missing ∪ D6x:=by
  intro z hz
  by_cases ha:AMS z ⊆ lam BinaryIRSProfile.domain y R
  · by_cases hd0:Bas R (P z) z=0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hd0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,hd0⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
 have LP:S.card≤good.card+missing.card+D6x.card:=
  (Finset.card_le_card Da5).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_right (Finset.card_union_le _ _) _))
 nlinarith only [LP,Dof,O0,Q0]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem RkJ (R:Tri) (ADE:Irreducible R) (hh:1≤R.natDegree)
  (DeU:Polynomial.derivative R≠0) (w q d Δ AOF β:ℕ) (hq:0<q)
  (hRw:wd R wY≤w) (BED:At9 0 q 1 d R)
  (hF:2*R.natDegree*w<Fintype.card Fld)
  (K6:(AOF:ℤ)=(A:ℤ)-wY+Δ)
  (hβ:10000*R.natDegree≤β)
  (y:Idx→Fld[X]) (hy:∀ i,(y i).natDegree≤q)
  (N8:(∑ i,YJ R (BinaryIRSProfile.domain i) (y i))+β=R.natDegree*A)
  (S:Finset Fld) (P:Fld→Fld[X]) (AMS:Fld→Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (AeP:∀ z∈S,A≤(AMS z).card)
  (AV1:∀ z∈S,∀ i∈AMS z,(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)
  (K5:∀ z∈S,
   Bau R BinaryIRSProfile.domain y (AMS z) w wY≤((AMS z).card:ℤ)-wY∨
   Bau R BinaryIRSProfile.domain y (AMS z) w wY≤AOF):
  10000^2*S.card≤2*AOF*(8*N*d+10000*(4*q*R.natDegree+1))+
   10000^2*(N*d+2*R.natDegree*d):=by
 classical
 by_cases hS:S.Nonempty
 ·obtain ⟨AF7,BIn⟩:=hS
  let h:=R.natDegree
  let μ:Idx→ℕ:=fun i=>YJ R (BinaryIRSProfile.domain i) (y i)
  let good:=S.filter fun z=>AMS z ⊆ lam BinaryIRSProfile.domain y R∧Bas R (P z) z≠0
  let missing:=S.filter fun z=>¬ AMS z ⊆ lam BinaryIRSProfile.domain y R
  let D6x:=S.filter fun z=>Bas R (P z) z=0
  have L7:∀ z∈good,∀ i∈AMS z,1≤μ i:=by
   intro z hz i hi
   have Dbp:=(Finset.mem_filter.mp hz).2.1 hi
   have hp:=(Finset.mem_filter.mp Dbp).2;dsimp only[μ];omega
  have Dof:10000^2*good.card≤2*AOF*(8*N*d+10000*(4*q*h+1)):=by
   by_cases hgne:good.Nonempty
   ·obtain ⟨zg,hzg⟩:=hgne
    have Te:=(Finset.mem_filter.mp hzg).1
    have Zq:h*wY≤w:=by
     have:=Mrt R ADE.ne_zero wY
     rw[mul_comm] at this
     exact this.trans hRw
    have S3:Bau R BinaryIRSProfile.domain y (AMS zg) w wY=
      (w:ℤ)-wY-(∑ i∈AMS zg,(μ i:ℤ))+(AMS zg).card:=
     u6A.IBF μ (AMS zg) w wY (L7 zg hzg)
    have Iia:∑ i∈AMS zg,μ i≤∑ i,μ i:=
     Finset.sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)
    have YT:(w:ℤ) -∑ i∈AMS zg,(μ i:ℤ)≤Δ:=by
     rcases K5 zg Te with h1 | h2
     ·rw[S3] at h1;linarith
     ·rw[S3] at h2;have:(A:ℤ)≤(AMS zg).card:=by exact_mod_cast AeP zg Te
      linarith
    have ft:β≤4*h*AOF:=by
     have h1:(h:ℤ)*wY≤w:=by exact_mod_cast Zq
     have h2:(∑ i∈AMS zg,(μ i:ℤ))≤∑ i,(μ i:ℤ):=by exact_mod_cast Iia
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast N8
     have mZ:(1:ℤ)≤h:=by exact_mod_cast hh
     have Q1:(0:ℤ)≤Δ:=Nat.cast_nonneg Δ
     have ja:(0:ℤ)≤(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     exact_mod_cast (show (β:ℤ)≤4*h*AOF by nlinarith only[h1,h2,h3,YT,mZ,Q1,ja,K6])
    let Q:=∑ i,(d-q*μ i)
    let U:=4*(∑ i,μ i)+β
    let E:=u9k.parameter h q Q β
    have hqh:q*h≤d:=uADT.JiA R ADE.ne_zero q d BED
    have hqd:∀ i,q*μ i≤d:=fun i=>
     (Nat.mul_le_mul_left q (uy0 ADE hh _ _)).trans hqh
    have hQ:(Q:ℤ)=∑ i,((d:ℤ)-q*μ i):=by
     dsimp only[Q];rw[Nat.cast_sum]
     apply Finset.sum_congr rfl;intro i _;rw[Nat.cast_sub (hqd i),Nat.cast_mul]
    have i6:Q≤N*d:=by
     calc
      Q≤∑ _:Idx,d:=Finset.sum_le_sum fun i _=>Nat.sub_le _ _
      _=Fintype.card Idx*d:=by simp
      _=N*d:=by rw[BinaryIRSProfile.card_index];rfl
    have N4:0<β:=by clear * - hh hβ;omega
    have hU:0<U:=by dsimp[U];omega
    have N6:∀ z∈good,(β:ℤ)+4*h*((AMS z).card-A:ℕ)≤
      umQ.DHY (fun _=>4*h) (AMS z) U:=by
     intro z hz
     have hzS:=(Finset.mem_filter.mp hz).1
     have hcz:=AeP z hzS
     unfold umQ.DHY
     simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_sub hcz]
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast N8
     dsimp[U];push_cast;linarith only[h3]
    have P5:∀ z∈good,
      Bau R BinaryIRSProfile.domain y (AMS z) w wY≤
       AOF+((AMS z).card-A:ℕ):=by
     intro z hz
     have hzS:=(Finset.mem_filter.mp hz).1
     have hcz:=AeP z hzS
     rw[Nat.cast_sub hcz]
     rcases K5 z hzS with h1 | h2
     ·linarith
     ·linarith
    have hb:∀ z∈good,0<umQ.DHY (fun _=>4*h) (AMS z) U:=fun z hz=>by
     have hb0:=N6 z hz
     have hx:(0:ℤ)≤4*h*((AMS z).card-A:ℕ):=by positivity
     have kV:(0:ℤ)<β:=by exact_mod_cast N4
     linarith
    have D11:∀ z∈good,2*(β:ℤ)*Bau R BinaryIRSProfile.domain y (AMS z) w wY≤
      (2*AOF:ℕ)*umQ.DHY (fun _=>4*h) (AMS z) U:=by
     intro z hz
     have Sf:=P5 z hz
     have hb0:=N6 z hz
     have Xy:(β:ℤ)≤4*h*AOF:=by exact_mod_cast ft
     have h1:=mul_le_mul_of_nonneg_left Sf (show 0≤2*(β:ℤ) by positivity)
     have h2:=mul_le_mul_of_nonneg_right Xy (Nat.cast_nonneg ((AMS z).card-A))
     have h3:=mul_le_mul_of_nonneg_left hb0 (show 0≤2*(AOF:ℤ) by positivity)
     push_cast;linarith only[h1,h2,h3]
    have jz:0<AOF:=by
     have:(0:ℤ)<(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     omega
    have hc:=umQ.GBM R ADE wY w q d U E (2*AOF) hRw BED
     BinaryIRSProfile.domain y hy (fun _=>4*h) hU
     (u9k.SV1 h q Q β) (by positivity)
     (fun _=>u9k.SV2 h q Q β)
     (u9k.SN3 h q d Q β μ (by omega) N4 hQ)
     good P AMS (fun _=>β)
     (fun z hz=>hP z (Finset.mem_filter.mp hz).1)
     (fun z hz=>Asl z (Finset.mem_filter.mp hz).1)
     (fun _ hz=>(Finset.mem_filter.mp hz).2.2) L7
     (fun z hz=>AV1 z (Finset.mem_filter.mp hz).1) hb D11
    have hc':good.card*β≤h*(2*AOF)*E:=by simpa using hc
    have WC:10000*good.card≤2*AOF*E:=by
     apply le_of_mul_le_mul_left (a:=h) ?_ (by omega)
     calc
      h*(10000*good.card)=good.card*(10000*h):=by ring
      _≤good.card*β:=Nat.mul_le_mul_left _ hβ
      _≤h*(2*AOF)*E:=hc'
      _=h*(2*AOF*E):=by ring
    have hk:10000*(8*h*Q/β)≤8*Q:=by
     apply le_of_mul_le_mul_left (a:=h) ?_ (by omega)
     calc
      h*(10000*(8*h*Q/β))=(10000*h)*(8*h*Q/β):=by ring
      _≤β*(8*h*Q/β):=Nat.mul_le_mul_right _ hβ
      _≤8*h*Q:=Nat.mul_div_le _ _
      _=h*(8*Q):=by ring
    have hE:10000*E≤8*N*d+10000*(4*q*h+1):=by
     change 10000*(8*h*Q/β+4*q*h+1)≤_
     rw[Nat.add_assoc,Nat.mul_add]
     exact Nat.add_le_add_right (hk.trans (by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 i6)) _
    calc
     10000^2*good.card=10000*(10000*good.card):=by ring
     _≤10000*(2*AOF*E):=Nat.mul_le_mul_left 10000 WC
     _=2*AOF*(10000*E):=by ring
     _≤2*AOF*(8*N*d+10000*(4*q*h+1)):=Nat.mul_le_mul_left _ hE
   ·rw[Finset.not_nonempty_iff_eq_empty.mp hgne];simp
  have O0:missing.card≤N*d:=MsU R ADE.ne_zero q d N BED
   (by rw[BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P AMS Asl AV1
  have Q0:D6x.card≤2*R.natDegree*d:=
   MsS R ADE (by omega) DeU wY w q d hRw BED hF S P Asl
  have Da5:S ⊆ good ∪ missing ∪ D6x:=by
   intro z hz
   by_cases ha:AMS z ⊆ lam BinaryIRSProfile.domain y R
   ·by_cases hd0:Bas R (P z) z=0
    ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hd0⟩)
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,hd0⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
  have LP:S.card≤good.card+missing.card+D6x.card:=
   (Finset.card_le_card Da5).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  nlinarith only[LP,Dof,O0,Q0]
 ·rw[Finset.not_nonempty_iff_eq_empty.mp hS];simp
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem LYo
  (Kc Kl:Idx→Fld) (q₀ BA0 h₀ d Δ K3 lN ARP AOF:ℕ)
  (B9X:1≤q₀) (Bhk:1≤h₀) (CjN:79≤h₀) (Ett:lN≤1500) (EYP:0<ARP) (Mp:K3≤Δ)
  (hM0:(ARP:ℤ)+lN=(A:ℤ) -wY)
  (K6:(AOF:ℤ)=(A:ℤ) -wY+Δ)
  (L9:2*(A -wY)≤ARP*(h₀+1))
  (R:Tri) (ADE:Irreducible R) (hh:1≤R.natDegree)
  (q K2:ℕ) (hq:1≤q) (Lg:1≤K2)
  (LR:q*R.natDegree=q₀*BA0) (Bdq:R.natDegree≤BA0)
  (BED:At9 0 q 1 d R)
  (hF:2*R.natDegree*wd R wY<Fintype.card Fld)
  (C7R:(urs.Dmk R BinaryIRSProfile.domain (Tg Kc Kl q)).card<A)
  (DER:(K2:ℤ)*(2*(R.natDegree:ℤ)*wd R wY -R.natDegree ^ 2*wY -
   (∑ i,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ) ^ 2))≤
   (K2:ℤ)*lN*R.natDegree ^ 2+2*(K3:ℤ)*R.natDegree)
  (S:Finset Fld) (P:Fld→Fld[X]) (AMS:Fld→Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (AeP:∀ z∈S,A≤(AMS z).card)
  (AV1:∀ z∈S,∀ i,i∈AMS z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z ^ q*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (AMS z))
  (K5:∀ z∈S,
   Bau R BinaryIRSProfile.domain (Tg Kc Kl q) (AMS z) (wd R wY) wY≤
    ((AMS z).card:ℤ) -wY∨
   Bau R BinaryIRSProfile.domain (Tg Kc Kl q) (AMS z) (wd R wY) wY≤AOF)
  (N0:K3=0∨∀ z∈S,
   (K3:ℤ)≤(K2:ℤ)*((wd R wY:ℤ) -
    (∑ i∈AMS z,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    ((AMS z).card -(A:ℤ))))
  (C_per_d C_per_h:ℚ)
  (EXd:(2*(h₀:ℚ) -1)+(((N -wY:ℕ):ℚ)/((A -wY:ℕ):ℚ))*
   (1+(2*(wY:ℚ) -1)*(2*(h₀:ℚ) -1)+2*((h₀ -(2*wY+1):ℕ):ℚ))≤C_per_d)
  (K8:(1:ℚ)≤C_per_d)
  (Fot:((2*AOF*2003000*4:ℕ):ℚ)/(ARP:ℚ)+(N:ℚ)≤C_per_d)
  (Cxl:(q₀:ℚ)*((((N -wY:ℕ):ℚ)/((A -wY:ℕ):ℚ))+((N -wY -1:ℕ):ℚ))≤C_per_h)
  (GYK:((2*AOF*2003000*(2*q₀+2):ℕ):ℚ)/(ARP:ℚ)≤C_per_h):
  (S.card:ℚ)≤C_per_d*(d:ℚ)+4*(BA0:ℚ)*(d:ℚ)+C_per_h*(BA0:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q K2 S P AMS with
 | ind h ih=>
  subst heq
  by_cases BVC:R.natDegree≤h₀
  · have hH:∀ j a,((R.coeff j).coeff a).natDegree≤d:=
     uwg R q d BED
    have C9i:=un4 Kc Kl q hq R R.natDegree d ADE.ne_zero le_rfl hH
     S P AMS hP Asl AeP (fun z hz i hi=>(AV1 z hz i).mp hi) Ar4
    have P7:max (d:ℚ) (uhQ q R.natDegree d)≤
      C_per_d*(d:ℚ)+4*(BA0:ℚ)*(d:ℚ)+C_per_h*(BA0:ℚ):=by
     apply max_le
     · have h1:(0:ℚ)≤4*(BA0:ℚ)*(d:ℚ):=by positivity
       have h2:(0:ℚ)≤C_per_h*(BA0:ℚ):=by
        have:(0:ℚ)≤C_per_h:=le_trans (by positivity) Cxl
        positivity
       nlinarith only [K8,h1,h2,show (0:ℚ)≤(d:ℚ) by positivity]
     · unfold uhQ
       dsimp only
       have L6:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(BA0:ℚ):=by exact_mod_cast LR
       have L8:(R.natDegree:ℚ)≤(h₀:ℚ):=by exact_mod_cast BVC
       have D1K:((R.natDegree -(2*wY+1):ℕ):ℚ)≤((h₀ -(2*wY+1):ℕ):ℚ):=by
        exact_mod_cast Nat.sub_le_sub_right BVC (2*wY+1)
       have MN:(0:ℚ)≤((N -wY:ℕ):ℚ)/((A -wY:ℕ):ℚ):=by positivity
       have MZ:(1:ℚ)≤2*(wY:ℚ) -1:=by dsimp [wY];norm_num
       have MT:1+(2*(wY:ℚ) -1)*(2*(R.natDegree:ℚ) -1)+
         2*((R.natDegree -(2*wY+1):ℕ):ℚ)≤
         1+(2*(wY:ℚ) -1)*(2*(h₀:ℚ) -1)+2*((h₀ -(2*wY+1):ℕ):ℚ):=by
        nlinarith only [L8,D1K,MZ]
       have K9:(0:ℚ)≤(d:ℚ):=Nat.cast_nonneg d
       have L5:(0:ℚ)≤(BA0:ℚ):=Nat.cast_nonneg BA0
       have Mo:=mul_le_mul_of_nonneg_left MT (mul_nonneg MN K9)
       rw [L6,mul_right_comm (q:ℚ) ((N -wY -1:ℕ):ℚ) (R.natDegree:ℚ),L6]
       nlinarith only [EXd,Cxl,L8,Mo,K9,L5,
        show (0:ℚ)≤4*(BA0:ℚ)*(d:ℚ) by positivity]
    exact C9i.trans P7
  · have EeD:h₀+1≤R.natDegree:=by omega
    by_cases hY:Polynomial.derivative R=0
    · by_cases hX:unf.Bx8 R=0
      · let T:=GTx R
        have C7P:B1B T=R:=Jh8 R hY hX
        have LC:Irreducible T:=MsY R ADE hY hX
        have AOH:R.natDegree=T.natDegree*2:=by rw [← C7P,H9X]
        have FKA:1≤T.natDegree:=by omega
        have Q4:T.natDegree<R.natDegree:=by omega
        have Md:wd R wY=2*wd T wY:=by
         rw [← C7P,Msg T LC.ne_zero wY]
        let S':=S.image (Cyl:Fld→Fld)
        let P':Fld→Fld[X]:=fun t=>P (t ^ 2)
        let A':Fld→Finset Idx:=fun t=>AMS (t ^ 2)
        have K7:∀ t∈S',t ^ 2∈S:=by
         intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
        have LP:S'.card=S.card:=Finset.card_image_of_injective S Msi
        have hwt:At9 0 (2*q) 1 d T:=MsZ T q d (by rwa [C7P])
        have Lq:2*T.natDegree*wd T wY<Fintype.card Fld:=
         (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
        have DSz:∀ i,Polynomial.expand Fld 2 (Tg Kc Kl q i)=Tg Kc Kl (2*q) i:=
         Jh7 Kc Kl q
        have hm:∀ i,YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i)=
          2*YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i):=by
         intro i;rw [← C7P,Jh9 T LC.ne_zero,DSz]
        have Wg:(urs.Dmk T BinaryIRSProfile.domain (Tg Kc Kl (2*q))).card<A:=by
         have Wd:urs.Dmk R BinaryIRSProfile.domain (Tg Kc Kl q)=
           urs.Dmk T BinaryIRSProfile.domain (Tg Kc Kl (2*q)):=by
          rw [← C7P,uAoL.RWM T LC.ne_zero]
          simp only [DSz]
         exact Wd ▸ C7R
        have U4:((2*K2:ℕ):ℤ)*(2*(T.natDegree:ℤ)*wd T wY -T.natDegree ^ 2*wY -
          (∑ i,(YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i):ℤ) ^ 2))≤
          ((2*K2:ℕ):ℤ)*lN*T.natDegree ^ 2+2*(K3:ℤ)*T.natDegree:=by
         rw [AOH,Md] at DER
         simp_rw [hm,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at DER
         rw [← Finset.mul_sum] at DER
         push_cast at DER ⊢
         linarith only [DER]
        have On:∀ t∈S',triEval T t (P' t)=0:=by
         intro t ht
         have hc:=Asl _ (K7 t ht)
         rw [← C7P] at hc
         exact eq_zero_of_pow_eq_zero ((Mse T t (P' t)).symm.trans hc)
        have P6:∀ t∈S',∀ i,i∈A' t↔
          (P' t).eval (BinaryIRSProfile.domain i)=Kc i+t ^ (2*q)*Kl i:=by
         intro t ht i
         have hm0:=AV1 _ (K7 t ht) i
         rwa [show (t ^ 2) ^ q=t ^ (2*q) by rw [← pow_mul]] at hm0
        have Nn:∀ t∈S',
          Bau T BinaryIRSProfile.domain (Tg Kc Kl (2*q)) (A' t) (wd T wY) wY≤
           ((A' t).card:ℤ) -wY∨
          Bau T BinaryIRSProfile.domain (Tg Kc Kl (2*q)) (A' t) (wd T wY) wY≤AOF:=by
         intro t ht
         have Re:=K7 t ht
         let CaD:ℤ:=∑ i∈A' t,((YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i) -1:ℕ):ℤ)
         let Lo:ℤ:=∑ i∈A' t,((YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i) -1:ℕ):ℤ)
         have Ub:Lo≤2*CaD+(A' t).card:=by
          have hpt:∀ i∈A' t,
            ((YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i) -1:ℕ):ℤ)≤
            2*((YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i) -1:ℕ):ℤ)+1:=by
           intro i _;rw [hm i];omega
          calc
           Lo≤∑ i∈A' t,(2*((YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i) -1:ℕ):ℤ)+1):=
             Finset.sum_le_sum hpt
           _=2*CaD+(A' t).card:=by
             rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
         by_cases ATR:(wd T wY:ℤ) -CaD≤(A' t).card
         · left;change (wd T wY:ℤ) -wY -CaD≤_;linarith
         · have MP:Bau T BinaryIRSProfile.domain (Tg Kc Kl (2*q)) (A' t) (wd T wY) wY≤
            Bau R BinaryIRSProfile.domain (Tg Kc Kl q) (AMS (t ^ 2)) (wd R wY) wY:=by
            change (wd T wY:ℤ) -wY -CaD≤(wd R wY:ℤ) -wY -Lo
            have hw2:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast Md
            linarith
           rcases K5 (t ^ 2) Re with h1 | h2
           · left;exact MP.trans h1
           · right;exact MP.trans h2
        have Tu:K3=0∨∀ t∈S',
          (K3:ℤ)≤((2*K2:ℕ):ℤ)*((wd T wY:ℤ) -
           (∑ i∈A' t,(YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i):ℤ))+
           ((A' t).card -(A:ℤ))):=by
         rcases N0 with rfl | hld
         · exact Or.inl rfl
         · right;intro t ht
           have Q7:=hld (t ^ 2) (K7 t ht)
           have hw2:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast Md
           have hs2:(∑ i∈A' t,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))=
             2*(∑ i∈A' t,(YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i):ℤ)):=by
            simp_rw [hm,Nat.cast_mul,Nat.cast_ofNat];rw [← Finset.mul_sum]
           have ZB:(0:ℤ)≤((A' t).card:ℤ) -A:=by
            have:(A:ℤ)≤(A' t).card:=by exact_mod_cast AeP _ (K7 t ht)
            linarith
           have Un:(0:ℤ)≤K2:=Nat.cast_nonneg K2
           change (K3:ℤ)≤(K2:ℤ)*((wd R wY:ℤ) -
             (∑ i∈A' t,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
             ((A' t).card -(A:ℤ))) at Q7
           rw [hw2,hs2] at Q7
           push_cast
           nlinarith only [Q7,ZB,Un]
        have Rd:=ih T.natDegree Q4 T LC FKA (2*q) (2*K2) (by omega) (by omega)
         (by rw [← LR,AOH];ring) (by omega) hwt Lq Wg U4
         S' P' A' (fun t ht=>hP _ (K7 t ht)) On (fun t ht=>AeP _ (K7 t ht))
         P6 (fun t ht=>Ar4 _ (K7 t ht)) Nn Tu rfl
        rwa [LP] at Rd
      · have hc:=unf.MsT R ADE (by omega) hY hX (wd R wY)
         (uoN.u32 R wY) hF S P Asl
        have hyz:=uAQ1.Msr R ADE.ne_zero q d (by omega) BED
        have hm:S.card≤4*BA0*d:=by nlinarith only [hc,hyz,Bdq]
        have h1:(0:ℚ)≤C_per_d*(d:ℚ):=mul_nonneg (le_trans (by norm_num) K8) (Nat.cast_nonneg _)
        have h2:(0:ℚ)≤C_per_h*(BA0:ℚ):=mul_nonneg (le_trans (by positivity) Cxl) (Nat.cast_nonneg _)
        have hmQ:(S.card:ℚ)≤4*(BA0:ℚ)*(d:ℚ):=by exact_mod_cast hm
        linarith only [hmQ,h1,h2]
    · have hh2:2≤R.natDegree:=by omega
      have YN:2*(A -wY)≤ARP*R.natDegree:=L9.trans (Nat.mul_le_mul_left ARP EeD)
      have hc:=O5m R ADE hh2 hY (wd R wY) q d Δ K3 K2 lN ARP AOF
       (by omega) Ett (by omega) Lg Mp le_rfl BED hF (Tg Kc Kl q) (ugF Kc Kl q)
       hM0 EYP K6 YN DER C7R S P AMS hP Asl AeP
       (fun z hz i=>by rw [udz];exact AV1 z hz i) K5 N0
      have EMr:(0:ℚ)<(ARP:ℚ):=by exact_mod_cast EYP
      have MM:(ARP:ℚ)*(S.card:ℚ)≤
        (2*AOF*2003000:ℕ)*(4*(d:ℚ)+2*(q:ℚ)*(R.natDegree:ℚ)+2)+
        (ARP:ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
       have hc':((ARP*S.card:ℕ):ℚ)≤
         ((2*AOF*2003000*(4*d+2*q*R.natDegree+2)+ARP*(N*d+2*R.natDegree*d):ℕ):ℚ):=by
        exact_mod_cast hc
       push_cast at hc' ⊢;linarith only [hc']
      have L6:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(BA0:ℚ):=by exact_mod_cast LR
      have O2:(1:ℚ)≤(BA0:ℚ):=by exact_mod_cast (le_trans hh Bdq)
      have P9:(R.natDegree:ℚ)≤(BA0:ℚ):=by exact_mod_cast Bdq
      have hdiv:(S.card:ℚ)≤
        (((2*AOF*2003000*4:ℕ):ℚ)/(ARP:ℚ)+(N:ℚ))*(d:ℚ)+
        2*(R.natDegree:ℚ)*(d:ℚ)+
        (((2*AOF*2003000*(2*q₀+2):ℕ):ℚ)/(ARP:ℚ))*(BA0:ℚ):=by
       refine le_of_mul_le_mul_left ?_ EMr
       have RK:(0:ℚ)≤2*((2*AOF*2003000:ℕ):ℚ):=by positivity
       have h2h:=mul_le_mul_of_nonneg_left O2 RK
       field_simp [EMr.ne']
       push_cast at MM h2h ⊢
       rw [mul_assoc (2:ℚ) (q:ℚ) (R.natDegree:ℚ),L6] at MM
       linarith only [MM,h2h]
      have K9:(0:ℚ)≤(d:ℚ):=Nat.cast_nonneg d
      have L5:(0:ℚ)≤(BA0:ℚ):=Nat.cast_nonneg BA0
      nlinarith only [hdiv,Fot,GYK,P9,K9,L5]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem RlC
  (Kc Kl:Idx→Fld) (q₀ BA0 h₀ d Δ AOF:ℕ)
  (B9X:1≤q₀) (Bhk:1≤h₀)
  (K6:(AOF:ℤ)=(A:ℤ)-wY+Δ)
  (R:Tri) (ADE:Irreducible R) (hh:1≤R.natDegree)
  (q:ℕ) (hq:1≤q) (LR:q*R.natDegree=q₀*BA0) (Bdq:R.natDegree≤BA0)
  (BED:At9 0 q 1 d R)
  (hF:2*R.natDegree*wd R wY<Fintype.card Fld)
  (hβ:10000*R.natDegree≤R.natDegree*A -∑ i,YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
  (S:Finset Fld) (P:Fld→Fld[X]) (AMS:Fld→Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (AeP:∀ z∈S,A≤(AMS z).card)
  (AV1:∀ z∈S,∀ i∈AMS z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (AMS z))
  (K5:∀ z∈S,
   Bau R BinaryIRSProfile.domain (Tg Kc Kl q) (AMS z) (wd R wY) wY≤
    ((AMS z).card:ℤ)-wY∨
   Bau R BinaryIRSProfile.domain (Tg Kc Kl q) (AMS z) (wd R wY) wY≤AOF)
  (C_per_d C_per_h:ℚ)
  (EXd:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))*
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))≤C_per_d)
  (K8:(1:ℚ)≤C_per_d)
  (FHq:((16*AOF*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)≤C_per_d)
  (Cxl:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))≤C_per_h)
  (GYJ:((2*AOF*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)≤C_per_h):
  (S.card:ℚ)≤C_per_d*(d:ℚ)+4*(BA0:ℚ)*(d:ℚ)+C_per_h*(BA0:ℚ):=by
 classical
 generalize heq:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q S P AMS with
 | ind h ih=>
  subst heq
  by_cases BVC:R.natDegree≤h₀
  ·have hH:∀ j a,((R.coeff j).coeff a).natDegree≤d:=
    uwg R q d BED
   have C9i:=un4 Kc Kl q hq R R.natDegree d ADE.ne_zero le_rfl hH
    S P AMS hP Asl AeP AV1 Ar4
   have P7:max (d:ℚ) (uhQ q R.natDegree d)≤
     C_per_d*(d:ℚ)+4*(BA0:ℚ)*(d:ℚ)+C_per_h*(BA0:ℚ):=by
    apply max_le
    ·have h1:(0:ℚ)≤4*(BA0:ℚ)*(d:ℚ):=by positivity
     have h2:(0:ℚ)≤C_per_h*(BA0:ℚ):=mul_nonneg (le_trans (by positivity) Cxl) (Nat.cast_nonneg _)
     nlinarith only[K8,h1,h2,show (0:ℚ)≤(d:ℚ) by positivity]
    ·unfold uhQ
     dsimp only
     have L6:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(BA0:ℚ):=by exact_mod_cast LR
     have L8:(R.natDegree:ℚ)≤(h₀:ℚ):=by exact_mod_cast BVC
     have D1K:((R.natDegree-(2*wY+1):ℕ):ℚ)≤((h₀-(2*wY+1):ℕ):ℚ):=by
      exact_mod_cast Nat.sub_le_sub_right BVC (2*wY+1)
     have MN:(0:ℚ)≤((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
     have MZ:(1:ℚ)≤2*(wY:ℚ)-1:=by dsimp[wY];norm_num
     have MT:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1)+
       2*((R.natDegree-(2*wY+1):ℕ):ℚ)≤
       1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
      nlinarith only[L8,D1K,MZ]
     have K9:(0:ℚ)≤(d:ℚ):=Nat.cast_nonneg d
     have L5:(0:ℚ)≤(BA0:ℚ):=Nat.cast_nonneg BA0
     have Mo:=mul_le_mul_of_nonneg_left MT (mul_nonneg MN K9)
     rw[L6,mul_right_comm (q:ℚ) ((N-wY-1:ℕ):ℚ) (R.natDegree:ℚ),L6]
     nlinarith only[EXd,Cxl,L8,Mo,K9,L5,
      show (0:ℚ)≤4*(BA0:ℚ)*(d:ℚ) by positivity]
   exact C9i.trans P7
  ·by_cases hY:Polynomial.derivative R=0
   ·by_cases hX:unf.Bx8 R=0
    ·let T:=GTx R
     have C7P:B1B T=R:=Jh8 R hY hX
     have LC:Irreducible T:=MsY R ADE hY hX
     have AOH:R.natDegree=T.natDegree*2:=by rw[← C7P,H9X]
     have FKA:1≤T.natDegree:=by omega
     have Q4:T.natDegree<R.natDegree:=by omega
     have Md:wd R wY=2*wd T wY:=by
      rw[← C7P,Msg T LC.ne_zero wY]
     let S':=S.image (Cyl:Fld→Fld)
     let P':Fld→Fld[X]:=fun t=>P (t^2)
     let A':Fld→Finset Idx:=fun t=>AMS (t^2)
     have K7:∀ t∈S',t^2∈S:=by
      intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
     have LP:S'.card=S.card:=Finset.card_image_of_injective S Msi
     have hwt:At9 0 (2*q) 1 d T:=MsZ T q d (by rwa [C7P])
     have Lq:2*T.natDegree*wd T wY<Fintype.card Fld:=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
     have DSz:∀ i,Polynomial.expand Fld 2 (Tg Kc Kl q i)=Tg Kc Kl (2*q) i:=
      Jh7 Kc Kl q
     have hm:∀ i,YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i)=
       2*YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i):=by
      intro i;rw[← C7P,Jh9 T LC.ne_zero,DSz]
     have jK:10000*T.natDegree≤T.natDegree*A -
       ∑ i,YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i):=by
      simp_rw[hm] at hβ
      rw[← Finset.mul_sum,AOH,show T.natDegree*2*A=2*(T.natDegree*A) by ring,
       ← Nat.mul_sub_left_distrib] at hβ
      omega
     have On:∀ t∈S',triEval T t (P' t)=0:=by
      intro t ht;have hc:=Asl _ (K7 t ht);rw[← C7P] at hc
      exact eq_zero_of_pow_eq_zero ((Mse T t (P' t)).symm.trans hc)
     have P6:∀ t∈S',∀ i∈A' t,
       (P' t).eval (BinaryIRSProfile.domain i)=Kc i+t^(2*q)*Kl i:=by
      intro t ht i hi
      have hm0:=AV1 _ (K7 t ht) i hi
      rwa [show (t^2)^q=t^(2*q) by rw[← pow_mul]] at hm0
     have Nn:∀ t∈S',
       Bau T BinaryIRSProfile.domain (Tg Kc Kl (2*q)) (A' t) (wd T wY) wY≤
        ((A' t).card:ℤ)-wY∨
       Bau T BinaryIRSProfile.domain (Tg Kc Kl (2*q)) (A' t) (wd T wY) wY≤AOF:=by
      intro t ht
      have Re:=K7 t ht
      let CaD:ℤ:=∑ i∈A' t,((YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i)-1:ℕ):ℤ)
      let Lo:ℤ:=∑ i∈A' t,((YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i)-1:ℕ):ℤ)
      have Ub:Lo≤2*CaD+(A' t).card:=by
       have hpt:∀ i∈A' t,
         ((YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i)-1:ℕ):ℤ)≤
         2*((YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i)-1:ℕ):ℤ)+1:=by
        intro i _;rw[hm i];omega
       calc
        Lo≤∑ i∈A' t,(2*((YJ T (BinaryIRSProfile.domain i) (Tg Kc Kl (2*q) i)-1:ℕ):ℤ)+1):=
          Finset.sum_le_sum hpt
        _=2*CaD+(A' t).card:=by
          rw[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
      by_cases ATR:(wd T wY:ℤ)-CaD≤(A' t).card
      ·left;change (wd T wY:ℤ)-wY-CaD≤_;linarith
      ·have MP:Bau T BinaryIRSProfile.domain (Tg Kc Kl (2*q)) (A' t) (wd T wY) wY≤
         Bau R BinaryIRSProfile.domain (Tg Kc Kl q) (AMS (t^2)) (wd R wY) wY:=by
        change (wd T wY:ℤ)-wY-CaD≤(wd R wY:ℤ)-wY-Lo
        have hw2:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast Md
        linarith
       rcases K5 (t^2) Re with h1 | h2
       ·left;exact MP.trans h1
       ·right;exact MP.trans h2
     have Rd:=ih T.natDegree Q4 T LC FKA (2*q) (by omega)
      (by rw[← LR,AOH];ring) (by omega) hwt Lq jK
      S' P' A' (fun t ht=>hP _ (K7 t ht)) On (fun t ht=>AeP _ (K7 t ht))
      P6 (fun t ht=>Ar4 _ (K7 t ht)) Nn rfl
     rwa [LP] at Rd
    ·have hc:=unf.MsT R ADE (by omega) hY hX (wd R wY)
      (uoN.u32 R wY) hF S P Asl
     have hyz:=uAQ1.Msr R ADE.ne_zero q d (by omega) BED
     have hm:S.card≤4*BA0*d:=by nlinarith only[hc,hyz,Bdq]
     have h1:(0:ℚ)≤C_per_d*(d:ℚ):=mul_nonneg (le_trans (by norm_num) K8) (Nat.cast_nonneg _)
     have h2:(0:ℚ)≤C_per_h*(BA0:ℚ):=mul_nonneg (le_trans (by positivity) Cxl) (Nat.cast_nonneg _)
     have hmQ:(S.card:ℚ)≤4*(BA0:ℚ)*(d:ℚ):=by exact_mod_cast hm
     linarith only[hmQ,h1,h2]
   ·let β:=R.natDegree*A -∑ i,YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i)
    have N4:0<β:=by dsimp[β];omega
    have N8:(∑ i,YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q i))+β=R.natDegree*A:=by
     dsimp[β] at N4 ⊢;omega
    have hc:=RkJ R ADE hh hY (wd R wY) q d Δ AOF β (by omega) le_rfl BED hF
     K6 hβ (Tg Kc Kl q) (ugF Kc Kl q) N8 S P AMS hP Asl AeP
     (fun z hz i hi=>by rw[udz];exact AV1 z hz i hi) K5
    have MM:(10000^2:ℚ)*(S.card:ℚ)≤
      (2*AOF:ℕ)*(8*(N:ℚ)*(d:ℚ)+10000*(4*(q:ℚ)*(R.natDegree:ℚ)+1))+
      (10000^2:ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
     have hc':((10000^2*S.card:ℕ):ℚ)≤
       ((2*AOF*(8*N*d+10000*(4*q*R.natDegree+1))+
        10000^2*(N*d+2*R.natDegree*d):ℕ):ℚ):=by exact_mod_cast hc
     push_cast at hc' ⊢;linarith only[hc']
    have L6:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(BA0:ℚ):=by exact_mod_cast LR
    have O2:(1:ℚ)≤(BA0:ℚ):=by exact_mod_cast (le_trans hh Bdq)
    have P9:(R.natDegree:ℚ)≤(BA0:ℚ):=by exact_mod_cast Bdq
    have hdiv:(S.card:ℚ)≤
      (((16*AOF*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ))*(d:ℚ)+
      2*(R.natDegree:ℚ)*(d:ℚ)+
      (((2*AOF*(4*q₀+1):ℕ):ℚ)/(10000:ℚ))*(BA0:ℚ):=by
     have T2:(0:ℚ)<(10000^2:ℚ):=by norm_num
     refine le_of_mul_le_mul_left ?_ T2
     have RK:(0:ℚ)≤(AOF:ℚ):=Nat.cast_nonneg AOF
     field_simp[T2.ne']
     push_cast at MM ⊢
     nlinarith only[MM,L6,O2,RK]
    have K9:(0:ℚ)≤(d:ℚ):=Nat.cast_nonneg d
    have L5:(0:ℚ)≤(BA0:ℚ):=Nat.cast_nonneg BA0
    nlinarith only[hdiv,FHq,GYJ,P9,K9,L5]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
lemma Rk6 (Φ:Tri) (hΦ:Φ≠0) (H:ℕ)
  (hH:∀ j a,((Φ.coeff j).coeff a).natDegree≤H) (S:Finset Fld):
  (Dno Φ S).card≤H:=by
 classical
 have hj:Φ.coeff Φ.natDegree≠0:=leadingCoeff_ne_zero.mpr hΦ
 let j:=Φ.natDegree
 let a:=(Φ.coeff j).natDegree
 have ha:(Φ.coeff j).coeff a≠0:=leadingCoeff_ne_zero.mpr hj
 have AQ2:Dno Φ S ⊆ ((Φ.coeff j).coeff a).roots.toFinset:=by
  intro z hz
  rw[Dno,Finset.mem_filter] at hz
  rw[Multiset.mem_toFinset,mem_roots ha,IsRoot.def]
  have hc:=congrArg (fun p:Polynomial (Polynomial Fld)=>(p.coeff j).coeff a) hz.2
  simpa [BFx] using hc
 calc
  (Dno Φ S).card≤((Φ.coeff j).coeff a).roots.toFinset.card:=Finset.card_le_card AQ2
  _≤((Φ.coeff j).coeff a).roots.card:=Multiset.toFinset_card_le _
  _≤((Φ.coeff j).coeff a).natDegree:=card_roots' _
  _≤H:=hH j a
lemma SfB (R:Tri) (q₀:ℕ):At9 0 q₀ 1 (yzd R q₀) R:=by
 intro a b l hl
 have hb0:R.coeff b≠0:=fun h=>hl (by simp[c3,h])
 have ha0:(R.coeff b).coeff a≠0:=fun h=>hl (by simp[c3,h])
 have h1:l≤((R.coeff b).coeff a).natDegree:=le_natDegree_of_ne_zero (by simpa [c3] using hl)
 have h2:((R.coeff b).coeff a).natDegree≤Polynomial.Bivariate.degreeX (R.coeff b):=
  Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a
 have h3:=ucT.YZ.ukg R q₀ b hb0
 omega
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem RpU
  (Φ R:Tri) (hΦ:Φ≠0) (hR:R∈factors Φ) (q₀:ℕ) (Kc Kl:Idx→Fld)
  (m AvA:ℕ) (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (AeP:∀ z∈S,A≤(Az z).card)
  (AV1:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (FH1:∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(YJ Φ (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))+
    (2*m:ℤ)*((Az z).card-(A:ℤ))≤AvA)
  (jk:∀ a Q'',Φ=R^a*Q''→¬ R∣Q''→a≤2*m):
  ∀ z∈DPD Φ S P R,
   ((wd R wY:ℤ) -∑ i∈Az z,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))+
    ((Az z).card-(A:ℤ))≤AvA:=by
 classical
 intro z hz
 rw[DPD,Finset.mem_filter] at hz
 obtain ⟨hzS,_,hRz,FGr⟩:=hz
 have ADE:Irreducible R:=
  (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp hR)).irreducible
 obtain ⟨a,Q'',CDI,hΦeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) hΦ ADE
 have hR0:R≠0:=ADE.ne_zero
 have Lw:Q''≠0:=by rintro rfl;exact hΦ (by rw[hΦeq,mul_zero])
 have Z2:1≤a:=by
  by_contra h0;have ha0:a=0:=by omega
  subst ha0;rw[pow_zero,one_mul] at hΦeq
  exact CDI (hΦeq ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hR))
 have Yz:a≤2*m:=jk a Q'' hΦeq CDI
 have Vq:triEval Q'' z (P z)≠0:=by
  intro h0
  obtain ⟨R',hR'mem,hR'0⟩:=Mxw Q'' Lw z (P z) h0
  have Vv:Irreducible R':=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R' hR'mem).irreducible
  have hd1:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri) hR'mem
  obtain ⟨q',hq'mem,hR'q'⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (α:=Tri)
   hΦ Vv (hΦeq ▸ dvd_mul_of_dvd_right hd1 (R^a))
  have j7:triEval q' z (P z)=0:=by
   obtain ⟨u,hu⟩:=hR'q'
   rw[← hu]
   exact (uiw.u89 z (P z) R' u).trans (by rw[hR'0,zero_mul])
  have heqR:=FGr q' (Multiset.mem_toFinset.mpr hq'mem) j7
  subst heqR
  exact CDI (hR'q'.symm.dvd.trans hd1)
 have GcU:∀ i∈Az z,
   YJ Q'' (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)≤
    (triEval Q'' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=fun i hi=>
  G2V Q'' (BinaryIRSProfile.domain i) z (Tg Kc Kl q₀ i) (P z) _
   ((CRI Lw _ _ _).mpr le_rfl) (by rw[udz];exact AV1 z hzS i hi) Vq
 have Uq:∑ i∈Az z,YJ Q'' (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)≤wd Q'' wY:=
  (Finset.sum_le_sum GcU).trans ((uzU _ _ (Az z)).trans
   (Mru Q'' z (P z) wY (hP z hzS)))
 have Xv:wd Φ wY=a*wd R wY+wd Q'' wY:=by
  rw[hΦeq,ucT.Weighted.uwM _ _ _ (pow_ne_zero a hR0) Lw,
   Jsj R hR0]
 have UN:∀ i,YJ Φ (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)=
   a*YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)+
    YJ Q'' (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):=by
  intro i;rw[hΦeq,u7g (pow_ne_zero a hR0) Lw,G2Y hR0]
 have DIe:=FH1 z hzS
 simp_rw[UN,Nat.cast_add,Nat.cast_mul] at DIe
 rw[Finset.sum_add_distrib,← Finset.mul_sum] at DIe
 have jx:(wd Φ wY:ℤ)=a*wd R wY+wd Q'' wY:=by exact_mod_cast Xv
 have Yn:(∑ i∈Az z,(YJ Q'' (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))≤wd Q'' wY:=by
  exact_mod_cast Uq
 have V1:(A:ℤ)≤(Az z).card:=by exact_mod_cast AeP z hzS
 have i9:(1:ℤ)≤a:=by exact_mod_cast Z2
 have j3:(a:ℤ)≤2*m:=by exact_mod_cast Yz
 have Axc:(a:ℤ)*(((wd R wY:ℤ) -∑ i∈Az z,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))+
   ((Az z).card-(A:ℤ)))≤AvA:=by
  nlinarith only[DIe,jx,Yn,V1,j3]
 have Q1:(0:ℤ)≤AvA:=Nat.cast_nonneg AvA
 nlinarith only[Axc,i9,Q1]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T≤h_0`)+Generalized P64 (`h_T>h_0`) for Binary 64.01
Unifies ArkLib's BmN AEK-equation bound (for low-degree factors `R.natDegree≤h_0`,
including the C6i of any Frobenius BSC chain!) with P64's Bessel/Ask/shortening
machinery (for high-degree factors `R.natDegree>h_0`,generalized to arbitrary `q₀∈{1,2}`,
BAu threshold `A=1476660`,and CxA defect budget `AvA`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-BDs Ask bound (`(8(w -h·wY) -(2C₀ -wY -2))²≥0`),eliminating
  any DEA `Δ_max²` penalty and giving `2 h w -h² wY -BB2≤lN h²+2 AvA h`.
2. Retaining `+2 h N_z` in `mass_lower` cancels `-2 AvA h` via the 1-line factorization
  `AOF (ARP h² -2 h (AOF -N_z)) -ARP h² N_z=h (AOF -N_z) (ARP h -2 AOF)≥0`,
  valid BTl EVERY Frobenius BSC step under the invariant `N_T≤ |A_z| -wY∨N_T≤AOF`.
3. Tight C7 single-line DD6 `4 d+2 q h+2` (saving 60% vs P64's `10 d`) with `q · h=q₀ · BA0`
  invariant under Frobenius BSC!
-/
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
local notation "wd" => ucT.Weighted.Vi
local notation "yzd" => ucT.YZ.uiM
theorem RWP
  (Kc Kl:Idx→Fld) (q₀:ℕ) (B9X:q₀=1∨q₀=2)
  (Φ:Tri) (B H W_Φ m AvA:ℕ)
  (hΦ:Φ≠0) (hB:Φ.natDegree≤B)
  (hH:∀ j a,((Φ.coeff j).coeff a).natDegree≤H)
  (EeA:wd Φ wY≤W_Φ)
  (Hrv:2*B*W_Φ<Fintype.card Fld)
  (Heb:(4*W_Φ/wY+B)*(4*W_Φ)<Fintype.card Fld)
  (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (Asl:∀ z∈S,triEval Φ z (P z)=0)
  (AeP:∀ z∈S,A≤(Az z).card)
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (Az z))
  (FH1:∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(YJ Φ (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))+
    (2*m:ℤ)*((Az z).card-(A:ℤ))≤AvA)
  (h₀ Arv A2o lN ARP AOF:ℕ)
  (Bhk:1≤h₀) (Mc:1≤Arv) (EYP:0<ARP)
  (V2:B≤2*m*(h₀+1))
  (kC:A+4*AvA+1≤4*(h₀+1)*wY)
  (T9:4*B≤Arv)
  (HaI:(4*W_Φ/wY)*(8*N)≤Arv*A2o)
  (CMe:8*(wY:ℤ)*A2o*(h₀+1:ℤ)^2+
   16*(wY:ℤ)*((A:ℤ)-wY+10000)*(h₀+1:ℤ)+((wY:ℤ)+2)^2≤
   64*(wY:ℤ)*lN*(h₀+1:ℤ)^2)
  (hM0:(ARP:ℤ)+lN=(A:ℤ)-wY)
  (K6:(AOF:ℤ)=(A:ℤ)-wY+AvA)
  (C_per_d C_per_h:ℚ)
  (hMh:79≤h₀∧lN≤1500∧
   (2*(A-wY)≤ARP*(h₀+1)∧
    (2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))*
     (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))+
     ((max (4*W_Φ/wY) (4*B):ℕ):ℚ)≤C_per_d∧
    (1:ℚ)+((max (4*W_Φ/wY) (4*B):ℕ):ℚ)≤C_per_d∧
    ((2*AOF*2003000*4:ℕ):ℚ)/(ARP:ℚ)+(N:ℚ)+((max (4*W_Φ/wY) (4*B):ℕ):ℚ)≤C_per_d∧
    (q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))+
     (q₀:ℚ)*((Arv:ℚ)+(4*W_Φ/wY:ℕ))≤C_per_h∧
    ((2*AOF*2003000*(2*q₀+2):ℕ):ℚ)/(ARP:ℚ)+(q₀:ℚ)*((Arv:ℚ)+(4*W_Φ/wY:ℕ))≤C_per_h))
  (EXd:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))*
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))≤C_per_d)
  (IdE:(208984:ℚ)≤C_per_d)
  (Fot:((2*AOF*2003000*4:ℕ):ℚ)/(ARP:ℚ)+(N:ℚ)≤C_per_d)
  (FHq:((16*AOF*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)≤C_per_d)
  (IiJ:(q₀:ℚ)*((Arv:ℚ)+(4*W_Φ/wY:ℕ))≤C_per_h)
  (Cxl:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))≤C_per_h)
  (GYK:((2*AOF*2003000*(2*q₀+2):ℕ):ℚ)/(ARP:ℚ)≤C_per_h)
  (GYJ:((2*AOF*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)≤C_per_h):
  let T8:ℚ:=(H:ℚ)+(q₀:ℚ)*(B:ℚ)
  (S.card:ℚ)≤C_per_d*T8+
   (max (4*W_Φ/wY:ℕ) (4*B)+B:ℚ)*T8+C_per_h*(B:ℚ)+(H:ℚ):=by
 classical
 have EW4:1≤q₀:=by rcases B9X with rfl | rfl<;>omega
 have K8:(1:ℚ)≤C_per_d:=le_trans (by norm_num) IdE
 have Da5:=RlB Φ hΦ S P Asl
 have hY0:=Rk6 Φ hΦ H hH S
 have T4:yzd Φ q₀≤H+q₀*B:=by
  unfold ucT.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have ju:j≤B:=(Polynomial.le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans hB
  have hdX:Polynomial.Bivariate.degreeX (Φ.coeff j)≤H:=by
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le;intro a _;exact hH j a
  have hqj:=Nat.mul_le_mul_left q₀ ju
  omega
 have Ut:yzd Φ 1≤H+q₀*B:=by
  have hle:yzd Φ 1≤yzd Φ q₀:=by
   change Φ.support.sup _≤yzd Φ q₀
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (Φ.coeff j)+1*j
     ≤Polynomial.Bivariate.degreeX (Φ.coeff j)+q₀*j:=by rcases B9X with rfl | rfl<;>omega
    _≤yzd Φ q₀:=ucT.YZ.ukg Φ q₀ j (mem_support_iff.mp hj)
  exact hle.trans T4
 have D24:(Cw9 Φ S P).card≤B*(H+q₀*B):=by
  have Lq:2*Φ.natDegree*wd Φ wY<Fintype.card Fld:=
   (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB) EeA).trans_lt Hrv
  exact (uoN.Rk5 Φ hΦ wY Lq S P).trans
   (Nat.mul_le_mul hB Ut)
 let M_B:ℕ:=max (4*W_Φ/wY) (4*B)
 have C1O:∀ R∈factors Φ,
   ((DPD Φ S P R).card:ℚ)≤
    C_per_d*(yzd R q₀:ℚ)+(M_B:ℚ)*(yzd R q₀:ℚ)+C_per_h*(R.natDegree:ℚ):=by
  intro R hR
  have ADE:Irreducible R:=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp hR)).irreducible
  have hR0:R≠0:=ADE.ne_zero
  have AuL:R∣Φ:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hR)
  by_cases DQS:R.natDegree=0
  ·rw[RlI Φ S P R hR DQS];simp
   have:(0:ℚ)≤C_per_d:=le_trans (by norm_num) K8
   have:(0:ℚ)≤C_per_h:=le_trans (by positivity) Cxl
   positivity
  have Kj:1≤R.natDegree:=by omega
  have Lx:R.natDegree≤B:=(Polynomial.natDegree_le_of_dvd AuL hΦ).trans hB
  have PL:wd R wY≤W_Φ:=by
   obtain ⟨C,hC⟩:=AuL
   have hC0:C≠0:=by rintro rfl;exact hΦ (by simpa using hC)
   have hmul:=ucT.Weighted.uwM R C wY hR0 hC0
   rw[← hC] at hmul
   omega
  have BED:At9 0 q₀ 1 (yzd R q₀) R:=SfB R q₀
  have N9:yzd R 1≤yzd R q₀:=by
   change R.support.sup _≤yzd R q₀
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (R.coeff j)+1*j
     ≤Polynomial.Bivariate.degreeX (R.coeff j)+q₀*j:=by rcases B9X with rfl | rfl<;>omega
    _≤yzd R q₀:=ucT.YZ.ukg R q₀ j (mem_support_iff.mp hj)
  let Vs:=DPD Φ S P R
  have K4:∀ z∈Vs,z∈S:=fun z hz=>(Finset.mem_filter.mp hz).1
  have Ln:∀ z∈Vs,triEval R z (P z)=0:=fun z hz=>(Finset.mem_filter.mp hz).2.2.1
  by_cases BVC:R.natDegree≤h₀
  ·
   have jc:∀ j a,((R.coeff j).coeff a).natDegree≤yzd R q₀:=
    uwg R q₀ (yzd R q₀) BED
   have C9i:=un4 Kc Kl q₀ EW4 R R.natDegree (yzd R q₀) hR0 le_rfl jc
    Vs P Az (fun z hz=>hP z (K4 z hz)) Ln (fun z hz=>AeP z (K4 z hz))
    (fun z hz i hi=>(AV1 z (K4 z hz) i).mp hi) (fun z hz=>Ar4 z (K4 z hz))
   refine C9i.trans (max_le ?_ ?_)
   ·have h1:(0:ℚ)≤(M_B:ℚ)*(yzd R q₀:ℚ):=by positivity
    have h2:(0:ℚ)≤C_per_h*(R.natDegree:ℚ):=
     mul_nonneg (le_trans (by positivity) Cxl) (Nat.cast_nonneg _)
    nlinarith only[K8,h1,h2,show (0:ℚ)≤(yzd R q₀:ℚ) by positivity]
   ·unfold uhQ
    dsimp only
    have L8:(R.natDegree:ℚ)≤(h₀:ℚ):=by exact_mod_cast BVC
    have D1K:((R.natDegree-(2*wY+1):ℕ):ℚ)≤((h₀-(2*wY+1):ℕ):ℚ):=by
     exact_mod_cast Nat.sub_le_sub_right BVC (2*wY+1)
    have MN:(0:ℚ)≤((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
    have MZ:(1:ℚ)≤2*(wY:ℚ)-1:=by dsimp[wY];norm_num
    have MT:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1)+
      2*((R.natDegree-(2*wY+1):ℕ):ℚ)≤
      1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
     nlinarith only[L8,D1K,MZ]
    have K9:(0:ℚ)≤(yzd R q₀:ℚ):=Nat.cast_nonneg _
    have L5:(0:ℚ)≤(R.natDegree:ℚ):=Nat.cast_nonneg _
    have Mo:=mul_le_mul_of_nonneg_left MT (mul_nonneg MN K9)
    nlinarith only[EXd,Cxl,L8,Mo,K9,L5,
     show (0:ℚ)≤(M_B:ℚ)*(yzd R q₀:ℚ) by positivity]
  ·
   have EeD:h₀+1≤R.natDegree:=by omega
   by_cases hlight:wY+1≤(urs.Dmk R BinaryIRSProfile.domain (Tg Kc Kl q₀)).card
   ·have hl:=SGe ADE Kj q₀ (yzd R q₀) B9X BED Kc Kl Vs P Az
     (fun z hz=>hP z (K4 z hz)) Ln
     (fun z hz=>AV1 z (K4 z hz)) (fun z hz=>Ar4 z (K4 z hz)) hlight
    have jw:(Vs.card:ℚ)≤(N:ℚ)*(yzd R q₀:ℚ):=by exact_mod_cast hl
    have Uv:(N:ℚ)≤C_per_d:=(le_add_of_nonneg_left (by positivity)).trans Fot
    have nn:(0:ℚ)≤C_per_h:=le_trans (by positivity) Cxl
    exact (jw.trans (mul_le_mul_of_nonneg_right Uv (Nat.cast_nonneg _))).trans
     ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
   ·have Rt:(urs.Dmk R BinaryIRSProfile.domain (Tg Kc Kl q₀)).card<A:=
     lt_of_lt_of_le (lt_of_not_ge hlight) (by norm_num[A,wY])
    have Sn:∀ z∈Vs,
      ((wd R wY:ℤ) -∑ i∈Az z,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ))+
       ((Az z).card-(A:ℤ))≤AvA:=
     RpU Φ R hΦ hR q₀ Kc Kl m AvA S P Az hP AeP
      (fun z hz i hi=>(AV1 z hz i).mp hi) FH1 (fun a Q'' hΦeq _=>by
       have Lw:Q''≠0:=by rintro rfl;exact hΦ (by rw[hΦeq,mul_zero])
       have hd:a*R.natDegree≤Φ.natDegree:=by
        rw[hΦeq,natDegree_mul (pow_ne_zero a hR0) Lw,natDegree_pow];omega
       have:a*(h₀+1)≤2*m*(h₀+1):=
        (Nat.mul_le_mul_left a EeD).trans (hd.trans (hB.trans V2))
       exact Nat.le_of_mul_le_mul_right this (by omega))
    have K5:∀ z∈Vs,
      Bau R BinaryIRSProfile.domain (Tg Kc Kl q₀) (Az z) (wd R wY) wY≤
       ((Az z).card:ℤ)-wY∨
      Bau R BinaryIRSProfile.domain (Tg Kc Kl q₀) (Az z) (wd R wY) wY≤AOF:=by
     intro z hz
     right
     have Ur:∑ i∈Az z,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ)-(Az z).card≤
       ∑ i∈Az z,((YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1:ℕ):ℤ):=by
      have hpt:∀ i∈Az z,(YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ)-1≤
        ((YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1:ℕ):ℤ):=fun i _=>by omega
      calc
       _=∑ i∈Az z,((YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i):ℤ)-1):=by
          rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
       _≤_:=Finset.sum_le_sum hpt
     have hd0:=Sn z hz
     change (wd R wY:ℤ)-wY-_≤_
     linarith only[Ur,hd0,K6]
    have Qn:2*R.natDegree*wd R wY<Fintype.card Fld:=
     (Nat.mul_le_mul (Nat.mul_le_mul_left 2 Lx) PL).trans_lt Hrv
    by_cases N6:10000*R.natDegree≤
      R.natDegree*A -∑ i,YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)
    ·
     have jo:=RlC Kc Kl q₀ R.natDegree h₀ (yzd R q₀) AvA AOF
      EW4 Bhk K6 R ADE Kj q₀ EW4 rfl le_rfl BED Qn N6 Vs P Az
      (fun z hz=>hP z (K4 z hz)) Ln (fun z hz=>AeP z (K4 z hz))
      (fun z hz i hi=>(AV1 z (K4 z hz) i).mp hi) (fun z hz=>Ar4 z (K4 z hz))
      K5 C_per_d C_per_h EXd K8 FHq Cxl GYJ
     have Gpm:(4*R.natDegree:ℚ)≤(M_B:ℚ):=by
      exact_mod_cast (Nat.mul_le_mul_left 4 Lx).trans (le_max_right _ _)
     nlinarith only[jo,Gpm,show (0:ℚ)≤(yzd R q₀:ℚ) by positivity]
    ·
     let W:=4*wd R wY-(A+4*AvA+1)
     let J:=W/wY
     let c4:=∑ i,(4*YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1)*
      (4*YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1+1)/2
     have Xx:R.natDegree*wY≤wd R wY:=by
      have:=Mrt R hR0 wY;rwa [mul_comm] at this
     have hC0:A+4*AvA+1≤4*wd R wY:=by
      have:4*(h₀+1)*wY≤4*wd R wY:=by nlinarith only[EeD,Xx]
      omega
     have hφ:∀ i,4*YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1≤Arv+J:=by
      intro i
      have B6m:=uy0 ADE Kj (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)
      calc
       4*YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)-1
        ≤4*B:=by omega
       _≤Arv:=T9
       _≤Arv+J:=Nat.le_add_right _ _
     have N5:J≤4*W_Φ/wY:=Nat.div_le_div_right (by dsimp[W];omega)
     by_cases M5:(Arv+J)*c4<Arv*unz.CHc W
     ·
      have Ue:(J+R.natDegree)*(4*wd R wY)<Fintype.card Fld:=
       (Nat.mul_le_mul (Nat.add_le_add N5 Lx) (Nat.mul_le_mul_left 4 PL)).trans_lt Heb
      have I8B:=Mtq Kc Kl q₀ B9X ADE Kj
       (fun z hz=>hP z (K4 z hz)) Ln (fun z hz=>AeP z (K4 z hz))
       (fun z hz i hi=>(AV1 z (K4 z hz) i).mp hi) AvA Sn Arv Mc hC0 hφ M5 Ue
      have YD:J≤M_B:=N5.trans (le_max_left _ _)
      have Z3:Vs.card≤M_B*yzd R q₀+R.natDegree*(q₀*(Arv+4*W_Φ/wY)):=by
       have h1:=Nat.mul_le_mul YD N9
       have h2:q₀*(Arv+J-1)≤q₀*(Arv+4*W_Φ/wY):=
        Nat.mul_le_mul_left q₀ ((Nat.sub_le _ _).trans (Nat.add_le_add_left N5 Arv))
       have h3:=Nat.mul_le_mul_left R.natDegree h2
       exact I8B.trans (Nat.add_le_add h1 h3)
      have Z5:(Vs.card:ℚ)≤(M_B:ℚ)*(yzd R q₀:ℚ)+
        (R.natDegree:ℚ)*((q₀:ℚ)*((Arv:ℚ)+(4*W_Φ/wY:ℕ))):=by
       exact_mod_cast Z3
      have V3:(0:ℚ)≤C_per_d*(yzd R q₀:ℚ):=
       mul_nonneg (le_trans (by norm_num) K8) (Nat.cast_nonneg _)
      nlinarith only[Z5,IiJ,V3,show (0:ℚ)≤(R.natDegree:ℚ) by positivity]
     ·
      push_neg at M5
      let μ:Idx→ℕ:=fun i=>YJ R (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)
      have PR:(c4:ℤ)=8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)):=by
       dsimp[c4,μ];rw[Nat.cast_sum];simp_rw[uAY5.Omu]
       rw[Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
      have Yt:(∑ i,(μ i:ℤ)^2)≤(R.natDegree:ℤ)^2*N:=by
       calc
        _≤∑ _:Idx,(R.natDegree:ℤ)^2:=Finset.sum_le_sum fun i _=>
          by exact_mod_cast Nat.pow_le_pow_left (uy0 ADE Kj _ _) 2
        _=(R.natDegree:ℤ)^2*N:=by
          rw[Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
          change ((2097152:ℕ):ℤ)*_=_;dsimp only[N];push_cast;ring
      have Ug:(0:ℤ)≤∑ i,(μ i:ℤ):=Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
      have SW:c4≤8*R.natDegree^2*N:=by
       exact_mod_cast (show (c4:ℤ)≤8*R.natDegree^2*N by nlinarith only[PR,Yt,Ug])
      have Qv:J*c4≤Arv*(A2o*R.natDegree^2):=by
       have h1:=Nat.mul_le_mul N5 SW
       calc
        J*c4≤(4*W_Φ/wY)*(8*R.natDegree^2*N):=h1
        _=((4*W_Φ/wY)*(8*N))*R.natDegree^2:=by ring
        _≤(Arv*A2o)*R.natDegree^2:=Nat.mul_le_mul_right _ HaI
        _=Arv*(A2o*R.natDegree^2):=by ring
      have hM:=MwM R.natDegree J c4 (unz.CHc W) Arv A2o (by omega) Qv M5
      have hM':(unz.CHc W:ℤ)≤8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ))+
        A2o*R.natDegree^2:=by
       have:(unz.CHc W:ℤ)≤c4+A2o*R.natDegree^2:=by exact_mod_cast hM
       rwa [PR] at this
      have W1:(W:ℤ)=4*wd R wY-((A:ℤ)+4*AvA+1):=by
       dsimp[W];rw[Nat.cast_sub hC0];push_cast;ring
      have Sq:=uAY5.Mrc W
      rw[W1] at Sq
      have Ilk:(4*(wd R wY:ℤ)-((A:ℤ)+4*AvA+1))^2+
        ((wY:ℤ)+2)*(4*(wd R wY:ℤ)-((A:ℤ)+4*AvA+1))≤
        2*(wY:ℤ)*(8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ))+A2o*R.natDegree^2):=by
       have Q3:(2*(wY:ℤ))=2097150:=by dsimp[wY]
       have Q8:((wY:ℤ)+2)=1048577:=by dsimp[wY]
       rw[Q3,Q8]
       exact Sq.trans (mul_le_mul_of_nonneg_left hM' (by norm_num))
      have Py:(R.natDegree:ℤ)*((A:ℤ)-10000)≤∑ i,(μ i:ℤ):=by
       have:R.natDegree*(A-10000)≤∑ i,μ i:=by
        have:R.natDegree*A -∑ i,μ i<10000*R.natDegree:=by dsimp only[μ];omega
        have:R.natDegree*A=R.natDegree*(A-10000)+10000*R.natDegree:=by
         dsimp[A];ring
        omega
       have Zk:((A-10000:ℕ):ℤ)=(A:ℤ)-10000:=by dsimp[A]
       rw[← Zk];exact_mod_cast this
      have Gpm:(4*R.natDegree:ℚ)≤(M_B:ℚ):=by
       exact_mod_cast (Nat.mul_le_mul_left 4 Lx).trans (le_max_right _ _)
      obtain ⟨CjN,Ett,L9,hCd_ark_b,hCd_1_b,hCd_c7_b,hCh_ark_b,hCh_c7_b⟩:=hMh
      · let Wf:ℕ→ℕ:=fun d'=>4*wd R wY -(A+4*d'+1)
        let Jf:ℕ→ℕ:=fun d'=>Wf d'/wY
        have Rh:∀ d'≤AvA,Arv*unz.CHc (Wf d')≤(Arv+Jf d')*c4→
          ((1:ℕ):ℤ)*(2*(R.natDegree:ℤ)*wd R wY -R.natDegree ^ 2*wY -(∑ i,(μ i:ℤ) ^ 2))≤
          ((1:ℕ):ℤ)*lN*R.natDegree ^ 2+2*(d':ℤ)*R.natDegree:=by
         intro d' hd' hge
         have i3:A+4*d'+1≤4*wd R wY:=by omega
         have hJ':Jf d'≤4*W_Φ/wY:=Nat.div_le_div_right (by dsimp [Wf];omega)
         have i4:Jf d'*c4≤Arv*(A2o*R.natDegree ^ 2):=by
          have h1:=Nat.mul_le_mul hJ' SW
          calc Jf d'*c4≤(4*W_Φ/wY)*(8*R.natDegree ^ 2*N):=h1
           _=((4*W_Φ/wY)*(8*N))*R.natDegree ^ 2:=by ring
           _≤(Arv*A2o)*R.natDegree ^ 2:=Nat.mul_le_mul_right _ HaI
           _=Arv*(A2o*R.natDegree ^ 2):=by ring
         have i5:=MwM R.natDegree (Jf d') c4 (unz.CHc (Wf d')) Arv A2o (by omega) i4 hge
         have YE:(unz.CHc (Wf d'):ℤ)≤8*(∑ i,(μ i:ℤ) ^ 2) -2*(∑ i,(μ i:ℤ))+
           A2o*R.natDegree ^ 2:=by
          have:(unz.CHc (Wf d'):ℤ)≤c4+A2o*R.natDegree ^ 2:=by exact_mod_cast i5
          rwa [PR] at this
         have Uj:(Wf d':ℤ)=4*wd R wY -((A:ℤ)+4*d'+1):=by
          dsimp [Wf];rw [Nat.cast_sub i3];push_cast;ring
         have SE:=uAY5.Mrc (Wf d')
         rw [Uj] at SE
         have Ul:(4*(wd R wY:ℤ) -((A:ℤ)+4*d'+1)) ^ 2+
           ((wY:ℤ)+2)*(4*(wd R wY:ℤ) -((A:ℤ)+4*d'+1))≤
           2*(wY:ℤ)*(8*(∑ i,(μ i:ℤ) ^ 2) -2*(∑ i,(μ i:ℤ))+A2o*R.natDegree ^ 2):=by
          have Q3:(2*(wY:ℤ))=2097150:=by dsimp [wY]
          have Q8:((wY:ℤ)+2)=1048577:=by dsimp [wY]
          rw [Q3,Q8]
          exact SE.trans (mul_le_mul_of_nonneg_left YE (by norm_num))
         have hp:=RfY R.natDegree (wd R wY) (∑ i,(μ i:ℤ)) (∑ i,(μ i:ℤ) ^ 2)
          d' A2o 10000 (h₀+1) lN (by exact_mod_cast EeD) (by omega) (Nat.cast_nonneg _)
          (by norm_num) Py CMe Ul
         simpa using hp
        let Ls:=(Finset.range (AvA+1)).filter fun d'=>(Arv+Jf d')*c4<Arv*unz.CHc (Wf d')
        by_cases hSc:Ls.Nonempty
        · let d1:=Ls.max' hSc
          have S0:d1∈Ls:=Finset.max'_mem Ls hSc
          have Ilm:d1≤AvA:=Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp S0).1)
          have Nr:(Arv+Jf d1)*c4<Arv*unz.CHc (Wf d1):=(Finset.mem_filter.mp S0).2
          have HaA:d1 ≠ AvA:=by
           intro HZ9
           rw [HZ9] at Nr
           change (Arv+J)*c4<Arv*unz.CHc W at Nr
           omega
          have Rf:d1+1≤AvA:=by omega
          have Tf:Arv*unz.CHc (Wf (d1+1))≤(Arv+Jf (d1+1))*c4:=by
           by_contra hlt;push_neg at hlt
           have AEr:d1+1∈Ls:=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hlt⟩
           have hle:=Finset.le_max' Ls (d1+1) AEr
           change d1+1≤d1 at hle;omega
          let Mr:=Vs.filter fun z=>
           ((wd R wY:ℤ) -∑ i∈Az z,(μ i:ℤ))+((Az z).card -(A:ℤ))≤d1
          let Pe:=Vs.filter fun z=>
           ((d1+1:ℕ):ℤ)≤((wd R wY:ℤ) -∑ i∈Az z,(μ i:ℤ))+((Az z).card -(A:ℤ))
          have Uh:Vs ⊆ Mr ∪ Pe:=by
           intro z hz
           by_cases hle:((wd R wY:ℤ) -∑ i∈Az z,(μ i:ℤ))+((Az z).card -(A:ℤ))≤d1
           · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hle⟩)
           · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,by omega⟩)
          have U7:(Vs.card:ℚ)≤(Mr.card:ℚ)+(Pe.card:ℚ):=by
           exact_mod_cast (Finset.card_le_card Uh).trans (Finset.card_union_le _ _)
          have P8:Jf d1≤4*W_Φ/wY:=Nat.div_le_div_right (by dsimp [Wf];omega)
          have Y5:A+4*d1+1≤4*wd R wY:=by omega
          have i2:∀ i,4*μ i -1≤Arv+Jf d1:=fun i=>by
           have B6m:μ i≤R.natDegree:=uy0 ADE Kj (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i)
           have kZ:μ i≤B:=B6m.trans Lx
           calc 4*μ i -1≤4*B:=by omega
            _≤Arv:=T9
            _≤Arv+Jf d1:=Nat.le_add_right _ _
          have Y7:(Jf d1+R.natDegree)*(4*wd R wY)<Fintype.card Fld:=
           (Nat.mul_le_mul (Nat.add_le_add P8 Lx) (Nat.mul_le_mul_left 4 PL)).trans_lt Heb
          have Uk:=Mtq Kc Kl q₀ B9X ADE Kj
           (fun z hz=>hP z (K4 z (Finset.mem_filter.mp hz).1))
           (fun z hz=>Ln z (Finset.mem_filter.mp hz).1)
           (fun z hz=>AeP z (K4 z (Finset.mem_filter.mp hz).1))
           (fun z hz i hi=>(AV1 z (K4 z (Finset.mem_filter.mp hz).1) i).mp hi)
           d1 (fun z hz=>(Finset.mem_filter.mp hz).2) Arv Mc Y5 i2 Nr Y7
          have Ve:Jf d1≤M_B:=P8.trans (le_max_left _ _)
          have Um:Mr.card≤M_B*yzd R q₀+R.natDegree*(q₀*(Arv+4*W_Φ/wY)):=by
           have h1:=Nat.mul_le_mul Ve N9
           have h2:q₀*(Arv+Jf d1 -1)≤q₀*(Arv+4*W_Φ/wY):=
            Nat.mul_le_mul_left q₀ ((Nat.sub_le _ _).trans (Nat.add_le_add_left P8 Arv))
           exact Uk.trans (Nat.add_le_add h1 (Nat.mul_le_mul_left R.natDegree h2))
          have j6:(Mr.card:ℚ)≤(M_B:ℚ)*(yzd R q₀:ℚ)+
            ((q₀:ℚ)*((Arv:ℚ)+(4*W_Φ/wY:ℕ)))*(R.natDegree:ℚ):=by
           have:(Mr.card:ℚ)≤(M_B:ℚ)*(yzd R q₀:ℚ)+
             (R.natDegree:ℚ)*((q₀:ℚ)*((Arv:ℚ)+(4*W_Φ/wY:ℕ))):=by exact_mod_cast Um
           linarith only [this]
          have UR:=Rh (d1+1) Rf Tf
          have j5:=LYo Kc Kl q₀ R.natDegree h₀ (yzd R q₀) AvA (d1+1) lN ARP AOF
           EW4 Bhk CjN Ett EYP Rf hM0 K6 L9 R ADE Kj q₀ 1 EW4 le_rfl rfl le_rfl BED Qn Rt
           UR Pe P Az
           (fun z hz=>hP z (K4 z (Finset.mem_filter.mp hz).1))
           (fun z hz=>Ln z (Finset.mem_filter.mp hz).1)
           (fun z hz=>AeP z (K4 z (Finset.mem_filter.mp hz).1))
           (fun z hz=>AV1 z (K4 z (Finset.mem_filter.mp hz).1))
           (fun z hz=>Ar4 z (K4 z (Finset.mem_filter.mp hz).1))
           (fun z hz=>K5 z (Finset.mem_filter.mp hz).1)
           (Or.inr fun z hz=>by simpa using (Finset.mem_filter.mp hz).2)
           (C_per_d -(M_B:ℚ)) (C_per_h -(q₀:ℚ)*((Arv:ℚ)+(4*W_Φ/wY:ℕ)))
           (by dsimp only [M_B];linarith only [hCd_ark_b])
           (by dsimp only [M_B];linarith only [hCd_1_b])
           (by dsimp only [M_B];linarith only [hCd_c7_b])
           (by linarith only [hCh_ark_b])
           (by linarith only [hCh_c7_b])
          nlinarith only [U7,j6,j5,Gpm,show (0:ℚ)≤(yzd R q₀:ℚ) by positivity]
        · have It6:Arv*unz.CHc (Wf 0)≤(Arv+Jf 0)*c4:=by
           by_contra hlt;push_neg at hlt
           exact hSc ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),hlt⟩⟩
          have Xb:=Rh 0 (Nat.zero_le _) It6
          have jr:=LYo Kc Kl q₀ R.natDegree h₀ (yzd R q₀) AvA 0 lN ARP AOF
           EW4 Bhk CjN Ett EYP (Nat.zero_le _) hM0 K6 L9 R ADE Kj q₀ 1 EW4 le_rfl rfl le_rfl BED Qn Rt
           Xb Vs P Az
           (fun z hz=>hP z (K4 z hz)) Ln (fun z hz=>AeP z (K4 z hz))
           (fun z hz=>AV1 z (K4 z hz)) (fun z hz=>Ar4 z (K4 z hz)) K5
           (Or.inl rfl) C_per_d C_per_h EXd K8 Fot Cxl GYK
          nlinarith only [jr,Gpm,show (0:ℚ)≤(yzd R q₀:ℚ) by positivity]
 have GYl:∑ R∈factors Φ,yzd R q₀≤H+q₀*B:=
  (LJS Φ hΦ q₀).trans T4
 have Xs:∑ R∈factors Φ,R.natDegree≤B:=(Jr8 Φ hΦ).trans hB
 have Ua:(∑ R∈factors Φ,((DPD Φ S P R).card:ℚ))≤
   (C_per_d+(M_B:ℚ))*((H:ℚ)+(q₀:ℚ)*(B:ℚ))+C_per_h*(B:ℚ):=by
  calc
   _≤∑ R∈factors Φ,(C_per_d*(yzd R q₀:ℚ)+(M_B:ℚ)*(yzd R q₀:ℚ)+
       C_per_h*(R.natDegree:ℚ)):=Finset.sum_le_sum C1O
   _=(C_per_d+(M_B:ℚ))*(∑ R∈factors Φ,(yzd R q₀:ℚ))+
     C_per_h*(∑ R∈factors Φ,(R.natDegree:ℚ)):=by
      simp_rw[← add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
   _≤(C_per_d+(M_B:ℚ))*((H:ℚ)+(q₀:ℚ)*(B:ℚ))+C_per_h*(B:ℚ):=by
      have hdQ:(∑ R∈factors Φ,(yzd R q₀:ℚ))≤(H:ℚ)+(q₀:ℚ)*(B:ℚ):=by
       exact_mod_cast GYl
      have jt:(∑ R∈factors Φ,(R.natDegree:ℚ))≤(B:ℚ):=by exact_mod_cast Xs
      have h1:(0:ℚ)≤C_per_d+(M_B:ℚ):=by
       have:=le_trans (by norm_num:(0:ℚ)≤1) K8;positivity
      have h2:(0:ℚ)≤C_per_h:=le_trans (by positivity) Cxl
      nlinarith only[hdQ,jt,h1,h2]
 have ZH:(S.card:ℚ)≤(Dno Φ S).card+(Cw9 Φ S P).card+
   ∑ R∈factors Φ,((DPD Φ S P R).card:ℚ):=by exact_mod_cast Da5
 have i8:((Dno Φ S).card:ℚ)≤(H:ℚ):=by exact_mod_cast hY0
 have X3:((Cw9 Φ S P).card:ℚ)≤(B:ℚ)*((H:ℚ)+(q₀:ℚ)*(B:ℚ)):=by
  exact_mod_cast D24
 have To:(M_B:ℚ)=max ((4*W_Φ/wY:ℕ):ℚ) (4*(B:ℚ)):=by
  dsimp only[M_B];rw[Nat.cast_max];push_cast;rfl
 nlinarith only[ZH,i8,X3,Ua,To]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
end
end UnitBinary6407Hybrid12
