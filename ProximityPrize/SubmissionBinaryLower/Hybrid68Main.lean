import ProximityPrize.SubmissionBinaryLower.GroupOfP64StripOrders41
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
set_option Elab.async false
set_option linter.all false
section UnitBinary6407Hybrid12
section
set_option maxHeartbeats 800000
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
/-- After fixing wY + 1 full lines the two received words have unique
    interpolants of degree at most wY. A bad parameter matching the full
    set must also match at a coordinate where the interpolants disagree
    with the received pair. Each such coordinate allows at most one
    parameter, even for the squared challenge. -/
private lemma uCDw (u₀ u₁:Idx → Fld)(q:ℕ)(w : q=1 ∨ q=2)(S:Finset Fld)(P:Fld → Fld[X])(Az:Fld → Finset Idx)(t : ∀ z∈S,(P z).natDegree ≤ wY)(k : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(r : ∀ z∈S,ufs u₀ u₁ (Az z))(L:Finset Idx)(d:L.card=wY+1) :
    (S.filter fun z=>L ⊆ Az z).card ≤ 1048576:=by
 classical
 let x:=BinaryIRSProfile.domain
 let b:=Lagrange.interpolate L x u₀
 let a:=Lagrange.interpolate L x u₁
 have c:Set.InjOn x L:=x.injective.injOn
 have g : b.natDegree ≤ wY:=uzz.u4u
   (Lagrange.degree_interpolate_lt u₀ c) d.le
 have j : a.natDegree ≤ wY:=uzz.u4u
   (Lagrange.degree_interpolate_lt u₁ c) d.le
 have n₀ : ∀ i∈L,b.eval (x i)=u₀ i:=fun _ h=>Lagrange.eval_interpolate_at_node _ c h
 have n₁ : ∀ i∈L,a.eval (x i)=u₁ i:=fun _ h=>Lagrange.eval_interpolate_at_node _ c h
 let T:=S.filter fun z=>L ⊆ Az z
 let extra (i:Idx):=T.filter fun z=>i ∈ Az z ∧ ¬(b.eval (x i)=u₀ i ∧ a.eval (x i)=u₁ i)
 have n:T ⊆ (Finset.univ \ L).biUnion extra:=by
   intro z hz
   have hm:=(Finset.mem_filter.mp hz).1
   by_contra hn
   apply r z hm
   refine ⟨b,a,g,j,?_⟩
   intro i hi
   by_cases h : i∈L
   · exact ⟨n₀ i h,n₁ i h⟩
   by_contra fail
   exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,h⟩,
     Finset.mem_filter.mpr ⟨hz,hi,fail⟩⟩)
 have m (z:Fld) (hz : z ∈ T) : P z = b + Polynomial.C (z^q)*a:=by
   obtain ⟨mem,sub⟩:=Finset.mem_filter.mp hz
   apply sub_eq_zero.mp
   apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s:=L) (v:=x) c
   · have h:=natDegree_sub_le_of_le (t z mem)
       ((natDegree_add_le _ _).trans (max_le g ((natDegree_C_mul_le (z^q) a).trans j)))
     exact lt_of_le_of_lt (degree_le_natDegree (p:=P z - (b+Polynomial.C (z^q)*a))) (by exact_mod_cast h.trans_lt (by omega : wY < L.card))
   intro i hi
   rw [eval_sub,eval_add,eval_mul,eval_C,n₀ i hi,n₁ i hi]
   exact sub_eq_zero.mpr ((k z mem i).mp (sub hi))
 have f (i:Idx) (z:Fld) (hz : z∈extra i) :
     z^q * (a.eval (x i) - u₁ i) = u₀ i - b.eval (x i) ∧ a.eval (x i) - u₁ i ≠ 0:=by
   obtain ⟨ht,hi,bad⟩:=Finset.mem_filter.mp hz
   have e:=(k z (Finset.mem_filter.mp ht).1 i).mp hi
   change (P z).eval (x i) = _ at e
   rw [m z ht,eval_add,eval_mul,eval_C] at e
   have eq : z^q * (a.eval (x i) - u₁ i) = u₀ i - b.eval (x i):=by
     linear_combination e
   refine ⟨eq,fun h=>bad ⟨?_,sub_eq_zero.mp h⟩⟩
   rw [h,mul_zero] at eq
   exact (sub_eq_zero.mp eq.symm).symm
 have o (i:Idx) : (extra i).card ≤ 1:=by
   apply Finset.card_le_one.mpr
   intro z hz y hy
   have h:=f i z hz
   have l:=mul_right_cancel₀ h.2 (h.1.trans (f i y hy).1.symm)
   rcases w with rfl | rfl
   · simpa using l
   exact frobenius_inj Fld 2 (by simpa [frobenius_def] using l)
 refine (Finset.card_le_card n).trans (Finset.card_biUnion_le.trans
   ((Finset.sum_le_sum (fun i _=>o i)).trans ?_))
 rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ _),
     Finset.card_univ,BinaryIRSProfile.card_index,d]
 decide

lemma uCHP {R:Tri}(m:Irreducible R)(t:1≤R.natDegree)(c d:ℕ)(k:c=1∨c=2)(l:WtLE 0 c 1 d R)(u₀ u₁:Idx→Fld)(b:Finset Fld)(P:Fld→Fld[X])(Az:Fld→Finset Idx)(x: ∀ z∈b,(P z).natDegree≤wY)(o: ∀ z∈b,triEval R z (P z)=0)(g: ∀ z∈b,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^c*u₁ i)(s: ∀ z∈b,ufs u₀ u₁ (Az z))(y:wY+1≤(urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ c)).card):
  b.card≤N*d:=by
 classical
 have v:yzd R 1≤d:=by
  unfold ucT.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have w:R.coeff j≠0:=mem_support_iff.mp hj
  have aa:Polynomial.Bivariate.degreeX (R.coeff j)+c*j≤d:=by
   unfold Polynomial.Bivariate.degreeX
   obtain ⟨a₀,ha₀⟩:=Polynomial.support_nonempty.mpr w
   have ac:c*j≤d:=by
    have f:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha₀)
    have hw:=l a₀ j ((R.coeff j).coeff a₀).natDegree f
    omega
   have ab:(R.coeff j).support.sup (fun a=> ((R.coeff j).coeff a).natDegree)≤d-c*j:=by
    apply Finset.sup_le
    intro a ha
    have f:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp ha)
    have hw:=l a j ((R.coeff j).coeff a).natDegree f
    omega
   omega
  rcases k with rfl | rfl<;>omega
 have hd:1≤d:=by
  have hh:=ucT.YZ.ukg R 1 R.natDegree (leadingCoeff_ne_zero.mpr m.ne_zero)
  omega
 obtain ⟨Λs,hΛsub,hΛcard⟩:=Finset.exists_subset_card_eq y
 have n:b ⊆ Λs.biUnion (fun i=> b.filter fun z=> i ∉ Az z) ∪
   b.filter fun z=> Λs ⊆ Az z:=by
  intro z hz
  by_cases e:Λs ⊆ Az z
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,e⟩)
  ·apply Finset.mem_union_left
   rw[Finset.not_subset] at e
   obtain ⟨i,hi,hiA⟩:=e
   exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hz,hiA⟩⟩
 have r: ∀ i∈Λs,(b.filter fun z=> i ∉ Az z).card≤d:=by
  intro i hi
  have q:lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ c i)=R.natDegree:=
   (Finset.mem_filter.mp (hΛsub hi)).2
  exact (uBXT BinaryIRSProfile.domain (linePow u₀ u₁ c) m t i
   q b P Az o (fun z hz h=> (g z hz i).mpr (by rwa [udz] at h))).trans v
 have p:=uCDw u₀ u₁ c k b P Az x g s Λs hΛcard
 calc
  b.card≤_:=Finset.card_le_card n
  _≤(Λs.biUnion (fun i=> b.filter fun z=> i ∉ Az z)).card +
     (b.filter fun z=> Λs ⊆ Az z).card:=Finset.card_union_le _ _
  _≤(∑ i∈Λs,(b.filter fun z=> i ∉ Az z).card)+1048576:=
     Nat.add_le_add Finset.card_biUnion_le p
  _≤(∑ _i∈Λs,d)+1048576:=Nat.add_le_add_right (Finset.sum_le_sum r) _
  _≤N*d:=by rw[Finset.sum_const,smul_eq_mul,hΛcard];unfold wY N;omega
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uBCL (h w S₁ S₂ Δ slack β₀ h_top P₀:ℤ)(s:h_top≤h)(t:1≤h_top)(aa:0≤Δ)(x:0≤β₀)(l:h*(A-β₀)≤S₁)(k:8*(wY:ℤ)*slack*h_top^2 +
   16*(wY:ℤ)*((A:ℤ)-wY+β₀)*h_top+((wY:ℤ)+2)^2 ≤
   64*(wY:ℤ)*P₀*h_top^2)(y:(4*w-((A:ℤ)+4*Δ+1))^2+((wY:ℤ)+2)*(4*w-((A:ℤ)+4*Δ+1)) ≤
   2*(wY:ℤ)*(8*S₂-2*S₁+slack*h^2)):
  2*h*w-h^2*(wY:ℤ)-S₂≤P₀*h^2+2*Δ*h:=by
 let D:ℤ:=(wY:ℤ)
 let C₀:ℤ:=(A:ℤ)+4*Δ+1
 have r:0≤(8*(w-h*D)-(2*C₀-D-2))^2:=sq_nonneg _
 have q:4*((4*w-C₀)^2+(D+2)*(4*w-C₀)) =
   64*D*(2*h*w-h^2*D)+(8*(w-h*D)-(2*C₀-D-2))^2 -
    (D+2)^2-16*D*(2*C₀-D-2)*h:=by ring
 have z:(0:ℤ)<D:=by dsimp[D,wY];norm_num
 have d:64*D*(2*h*w-h^2*D-S₂) ≤
   8*D*slack*h^2+16*D*((A:ℤ)-D+β₀+8*Δ)*h+(D+2)^2:=by
  have h4:4*((4*w-C₀)^2+(D+2)*(4*w-C₀)) ≤
    8*D*(8*S₂-2*S₁+slack*h^2):=by
   dsimp[D,C₀];linarith
  have i:2*C₀-D-2=2*(A:ℤ)-D+8*Δ:=by dsimp[C₀];ring
  have m:16*D*(h*(A-β₀))≤16*D*S₁:=
   mul_le_mul_of_nonneg_left l (by positivity)
  nlinarith only[q,r,h4,i,m]
 have a:0<h_top:=by omega
 have c:0<h:=by omega
 have v:h_top*h≤h^2:=by nlinarith
 have b:h_top^2≤h^2:=by nlinarith
 have j:8*D*slack*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2 ≤
   64*D*P₀*h^2:=by
  have o:(8*D*slack*h_top^2+16*D*((A:ℤ)-D+β₀)*h_top+(D+2)^2)*h^2 ≤
    (64*D*P₀*h_top^2)*h^2:=
   mul_le_mul_of_nonneg_right k (sq_nonneg h)
  have g:0≤16*D*((A:ℤ)-D+β₀):=by
   have:(0:ℤ)≤(A:ℤ)-D:=by dsimp[D,A,wY];norm_num
   nlinarith
  have e:(16*D*((A:ℤ)-D+β₀)*h)*h_top^2 ≤
    (16*D*((A:ℤ)-D+β₀)*h_top)*h^2:=by
   calc
    (16*D*((A:ℤ)-D+β₀)*h)*h_top^2
     = (16*D*((A:ℤ)-D+β₀))*(h_top*h)*h_top:=by ring
    _≤(16*D*((A:ℤ)-D+β₀))*(h_top*h)*h:=
      mul_le_mul_of_nonneg_left s (mul_nonneg g (mul_nonneg a.le c.le))
    _=(16*D*((A:ℤ)-D+β₀)*h_top)*h^2:=by ring
  have f:(D+2)^2*h_top^2≤(D+2)^2*h^2:=
   mul_le_mul_of_nonneg_left b (sq_nonneg _)
  have p:(8*D*slack*h^2+16*D*((A:ℤ)-D+β₀)*h+(D+2)^2)*h_top^2 ≤
    (64*D*P₀*h^2)*h_top^2:=by nlinarith only[o,e,f]
  exact le_of_mul_le_mul_right p (pow_pos a 2)
 have n:64*D*(2*h*w-h^2*D-S₂)≤64*D*(P₀*h^2+2*Δ*h):=by
  nlinarith only[d,j]
 exact le_of_mul_le_mul_left n (by positivity)
lemma uAsY (h J c m a b:ℕ)(e:0<a)(f:J*c≤a*(b*h^2))(d:a*m≤(a+J)*c):m≤c+b*h^2:=by
 by_contra hn
 have i:c+b*h^2+1≤m:=by omega
 have g:=Nat.mul_le_mul_left a i;nlinarith only[d,f,g,e]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uApf (u₀ u₁:Idx→Fld)(c:ℕ)(r:c=1∨c=2)
  {R:Tri}(l:Irreducible R)(aE:1≤R.natDegree)
  {e:Finset Fld} {P:Fld→Fld[X]} {Az:Fld→Finset Idx}(hP: ∀ z∈e,(P z).natDegree≤wY)(y: ∀ z∈e,triEval R z (P z)=0)(ab: ∀ z∈e,A≤(Az z).card)(aa: ∀ z∈e,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^c*u₁ i)(Δ_max:ℕ)(v: ∀ z∈e,
   ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ c i):ℤ)) +
    ((Az z).card-(A:ℤ))≤Δ_max)(d:ℕ)(q:1≤d)(aI:A+4*Δ_max+1≤4*wd R wY)(s: ∀ i,4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ c i)-1 ≤
   d+(4*wd R wY-(A+4*Δ_max+1))/wY)(aA:(d+(4*wd R wY-(A+4*Δ_max+1))/wY) *
   (∑ i,(4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ c i)-1) *
      (4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ c i)-1+1)/2) <
   d*unz.Mbox (4*wd R wY-(A+4*Δ_max+1)))(hF:((4*wd R wY-(A+4*Δ_max+1))/wY+R.natDegree)*(4*wd R wY) <
   Fintype.card Fld):
  let J:=(4*wd R wY-(A+4*Δ_max+1))/wY
  e.card≤J*yzd R 1+R.natDegree*(c*(d+J-1)):=by
 classical
 let w:=wd R wY
 let C₀:=A+4*Δ_max+1
 let W:=4*w-C₀
 let J:=W/wY
 let μ:Idx→ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ c i)
 have n:R≠0:=l.ne_zero
 let p:=uADS.auxParams (fun i=> 4*μ i-1) W d s q
 have t:Fintype.card (P64GS.ConIndex p)<Fintype.card (P64GS.VarIndex p):=by
  have h1:=uADS.uBXR p
  have h2:d*unz.Mbox W≤Fintype.card (P64GS.VarIndex p):=
   uADS.uBXc (fun i=> 4*μ i-1) W d s q
  change Fintype.card (P64GS.ConIndex p)≤(d+J)*(∑ i,(4*μ i-1)*(4*μ i-1+1)/2) at h1
  dsimp only[J,W,C₀,w,μ] at h1 h2
  omega
 obtain ⟨Ψ₀,hΨ₀0,hvan₀,hcaps₀⟩:=P64GS.uCBj t BinaryIRSProfile.domain u₀ u₁
 change ∀ j a,((Ψ₀.coeff j).coeff a)≠0 →
  j<J+1∧a+wY*j<W+1∧((Ψ₀.coeff j).coeff a).natDegree+j<d+J at hcaps₀
 let Ψ:Tri:=if c=1 then Ψ₀ else paramSquare Ψ₀
 have h:Function.Injective ((Polynomial.expand Fld 2).toRingHom:Fld[X]→Fld[X]):=
  Polynomial.expand_injective (by norm_num)
 have m:Ψ≠0:=by
  dsimp[Ψ];split_ifs
  ·exact hΨ₀0
  ·exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ h)).mpr hΨ₀0
 have ai: ∀ i,OrdGE Ψ (BinaryIRSProfile.domain i) (linePow u₀ u₁ c i) (4*μ i-1):=by
  intro i
  rcases r with rfl | rfl
  ·simp only[Ψ,↓reduceIte,uA27]
   exact fun a b hab=> hvan₀ i a b hab
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num,↓reduceIte]
   have h1:OrdGE Ψ₀ (BinaryIRSProfile.domain i) (u3e.lineOf u₀ u₁ i) (4*μ i-1):=
    fun a b hab=> hvan₀ i a b hab
   have ag:paramSquare Ψ₀≠0:=by simpa [Ψ] using m
   rw[ordGE_iff ag]
   rw[ordGE_iff hΨ₀0] at h1
   have ar:(lineShift Ψ₀ (BinaryIRSProfile.domain i) (u3e.lineOf u₀ u₁ i)).map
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
   have o:=tord_map (Polynomial.expand Fld 2).toRingHom h
    (lineShift Ψ₀ (BinaryIRSProfile.domain i) (u3e.lineOf u₀ u₁ i))
    ((u4k _ _ _).not.mpr hΨ₀0)
   rw[ar] at o
   change 4*μ i-1≤lineOrd (paramSquare Ψ₀) _ _
   change lineOrd (paramSquare Ψ₀) _ _=lineOrd Ψ₀ _ _ at o
   rw[o];exact h1
 have aF:wd Ψ wY≤W:=by
  have h0:wd Ψ₀ wY≤W:=by
   have:=ucT.Weighted.uD1R Ψ₀ wY (W+1) hΨ₀0
    (fun j a ha=> (hcaps₀ j a ha).2.1)
   omega
  dsimp[Ψ];split_ifs
  ·exact h0
  ·change wd (Ψ₀.map (Polynomial.mapRingHom (Polynomial.expand Fld 2).toRingHom)) wY≤W
   rwa [uBQH _ h]
 have az:Ψ.natDegree≤J:=by
  have h0:Ψ₀.natDegree≤J:=by
   rw[natDegree_le_iff_coeff_eq_zero]
   intro j hj;by_contra hne
   have ha:=(hcaps₀ j (Ψ₀.coeff j).natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hne)).1
   omega
  dsimp[Ψ];split_ifs
  ·exact h0
  ·exact natDegree_map_le.trans h0
 have am: ∀ j a,((Ψ.coeff j).coeff a).natDegree≤c*(d+J-1):=by
  intro j a
  rcases r with rfl | rfl
  ·simp only[Ψ,↓reduceIte,one_mul]
   by_cases h0:(Ψ₀.coeff j).coeff a=0
   ·simp[h0]
   ·have:=(hcaps₀ j a h0).2.2;omega
  ·simp only[Ψ,show (2:ℕ)≠1 by norm_num,↓reduceIte]
   have x:((paramSquare Ψ₀).coeff j).coeff a=Polynomial.expand Fld 2 ((Ψ₀.coeff j).coeff a):=by
    simp[paramSquare,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
   rw[x]
   by_cases h0:(Ψ₀.coeff j).coeff a=0
   ·simp[h0]
   ·rw[Polynomial.natDegree_expand]
    have:=(hcaps₀ j a h0).2.2
    omega
 obtain ⟨a,Ψ',hndvd,hΨeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) m l
 have g:R^a≠0:=pow_ne_zero a n
 have f:Ψ'≠0:=by rintro rfl;exact m (by rw[hΨeq,mul_zero])
 have aC:wd Ψ wY=a*w+wd Ψ' wY:=by
  rw[hΨeq,ucT.Weighted.uwM _ _ _ g f,
   uAnY R n]
 have aq:a<4:=by
  have aG:0<4*w:=by omega
  have:a*w<4*w:=by omega
  exact Nat.lt_of_mul_lt_mul_right this
 have af:wd Ψ' wY+a*w+C₀≤4*w:=by omega
 have ac:Ψ'.natDegree≤J:=by
  have:Ψ.natDegree=(R^a).natDegree+Ψ'.natDegree:=by rw[hΨeq,natDegree_mul g f]
  omega
 have al: ∀ j a_idx,((Ψ'.coeff j).coeff a_idx).natDegree≤c*(d+J-1):=by
  have ay:yzd Ψ 0≤c*(d+J-1):=by
   unfold ucT.YZ.uiM
   apply Finset.sup_le
   intro j _
   simp only[Nat.zero_mul,add_zero]
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le
   intro a_idx _
   exact am j a_idx
  have ax:yzd Ψ 0=yzd (R^a) 0+yzd Ψ' 0:=by
   rw[hΨeq,ucT.YZ.uBQS _ _ 0 g f]
  intro j a_idx
  by_cases hj:Ψ'.coeff j=0
  ·simp[hj]
  ·have h1:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (Ψ'.coeff j) a_idx
   have h2:=ucT.YZ.ukg Ψ' 0 j hj
   omega
 have ad: ∀ z∈e,triEval Ψ' z (P z)=0:=by
  intro z hz
  by_contra hne
  have ae: ∀ i∈Az z,4*μ i-1-a*μ i ≤
    (triEval Ψ' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro i hi
   have h1:=uCcr g f (BinaryIRSProfile.domain i) (linePow u₀ u₁ c i) _
    (hΨeq ▸ ai i)
   rw[uAF7 n] at h1
   exact uAF2 Ψ' (BinaryIRSProfile.domain i) z (linePow u₀ u₁ c i) (P z) _
    h1 (by rw[udz];exact aa z hz i hi) hne
  have aj: ∑ i∈Az z,(4*μ i-1-a*μ i)≤wd Ψ' wY:=
   (Finset.sum_le_sum ae).trans ((uzU _ _ (Az z)).trans
    (uA9S Ψ' z (P z) wY (hP z hz)))
  have k: ∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i)≤wd Ψ' wY:=by
   have h1: ∑ i∈Az z,((4:ℤ)*μ i-1-a*μ i) ≤
     ∑ i∈Az z,((4*μ i-1-a*μ i:ℕ):ℤ):=
    Finset.sum_le_sum fun i _=> by
     have:=uADS.uDgv (4*μ i) (a*μ i);push_cast at this;exact this
   exact h1.trans (by exact_mod_cast aj)
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib] at k
  simp only[Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at k
  have aH:(A:ℤ)≤(Az z).card:=by exact_mod_cast ab z hz
  have ak:((wd Ψ' wY:ℕ):ℤ)+a*w+(A+4*Δ_max+1)≤4*w:=by
   exact_mod_cast af
  have aD:(a:ℤ)+1≤4:=by exact_mod_cast aq
  have aB:=v z hz
  have au:0≤(3-(a:ℤ))*((Az z).card-(A:ℤ)):=
   mul_nonneg (by omega) (by linarith)
  have av:0≤(4-(a:ℤ))*((Δ_max:ℤ)-((w:ℤ) - ∑ i∈Az z,(μ i:ℤ)+((Az z).card-(A:ℤ)))):=
   mul_nonneg (by omega) (by linarith)
  have aw:0≤(a:ℤ)*(Δ_max:ℤ):=by positivity
  linarith only[k,ak,au,av,aw]
 have ap: ∀ j,(R.coeff j).natDegree≤4*w:=fun j=>
  (uoN.u32 R wY j).trans (by dsimp only[w];omega)
 have ao: ∀ j,(Ψ'.coeff j).natDegree≤4*w:=fun j=>
  (uoN.u32 Ψ' wY j).trans (by omega)
 have an:(Ψ'.natDegree+R.natDegree)*(4*w)<Fintype.card Fld:=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by dsimp only[J,W,C₀,w] at ac;omega)) hF
 have ah:=uoN.uASO R Ψ' l (by omega) hndvd
  (yzd R 1) (c*(d+J-1)) (4*w)
  (fun j a_idx=> uoN.uASg R j a_idx) al ap ao an e P
  (fun z hz=> ⟨y z hz,ad z hz⟩)
 calc
  e.card≤Ψ'.natDegree*yzd R 1+R.natDegree*(c*(d+J-1)):=ah
  _≤J*yzd R 1+R.natDegree*(c*(d+J-1)):=by gcongr
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uDi1 (R:Tri)(b:Irreducible R)(g:1≤R.natDegree)(w q d C:ℕ)(t:q*R.natDegree≤d)(hC:0<C)(r:wd R wY≤w)(o:WtLE 0 q 1 d R)(y:Idx→Fld[X])(i:Idx)(hy:(y i).natDegree≤q)(S:Finset Fld)(P:Fld→Fld[X])(a:Fld→Finset Idx)(τ:Fld→ℕ)(hP: ∀ z∈S,(P z).natDegree≤wY)(k: ∀ z∈S,triEval R z (P z)=0)(l: ∀ z∈S,derivativeAlong R (P z) z≠0)(v: ∀ z∈S,∀ j∈a z,1≤lineOrd R (BinaryIRSProfile.domain j) (y j))(m: ∀ z∈S,∀ j∈a z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)(n: ∀ z∈S,(P z).eval (BinaryIRSProfile.domain i)≠(y i).eval z)(x: ∀ z∈S,2*(τ z:ℤ)*normalDefect R BinaryIRSProfile.domain y (a z) w wY≤C):
  ∑ z∈S,τ z*lineOrd R (BinaryIRSProfile.domain i) (y i)^2 ≤
   C*R.natDegree^2*(2*d+1):=by
 classical
 let h:=R.natDegree
 let μ:=lineOrd R (BinaryIRSProfile.domain i) (y i)
 change ∑ z∈S,τ z*μ^2≤C*h^2*(2*d+1)
 by_cases f:μ=0
 ·simp[f]
 have e:0<μ:=Nat.pos_of_ne_zero f
 have c:μ≤h:=uy0 b g (BinaryIRSProfile.domain i) (y i)
 have s:q*μ≤d:=(Nat.mul_le_mul_left q c).trans t
 obtain ⟨ν,R'',_,hR0,hu⟩:=uAoQ.uCBn R b g (BinaryIRSProfile.domain i) (y i)
 let E:=u9o.missingE h d μ
 have hc:=u9o.uAQD R b wY w q d (2*h-μ) E (2*h) (C*μ) ν
  r o BinaryIRSProfile.domain y i hy R'' hR0 hu c s (by omega) (Nat.succ_pos _)
  (Nat.mul_pos hC e) (by omega) (u9o.leading h d μ (by omega) e c)
  S P a (fun z=> τ z*μ^2) hP k l v m n (fun z hz=> ?_)
 ·have p:μ*E≤2*h*d+h:=by
   have he:=Nat.mul_div_le (2*h*d) μ
   unfold E u9o.missingE
   rw[Nat.mul_add,Nat.mul_one]
   omega
  calc
   ∑ z∈S,τ z*μ^2≤h*(C*μ)*E:=hc
   _=C*h*(μ*E):=by ring
   _≤C*h*(2*h*d+h):=Nat.mul_le_mul_left _ p
   _=C*h^2*(2*d+1):=by ring
 ·have he:((2*h:ℕ):ℤ)-(2*h-μ:ℕ)=μ:=by
   rw[Nat.cast_sub (by omega:μ≤2*h)];omega
  rw[he]
  have ht:=mul_le_mul_of_nonneg_right (x z hz) (show 0≤(μ:ℤ)^2 by positivity)
  push_cast;nlinarith only[ht]
set_option maxHeartbeats 1600000
lemma match77 (R:Tri)(g:Irreducible R)(hh:1≤R.natDegree)(w q d C:ℕ)(aa:q*R.natDegree≤d)(hC:0<C)(v:wd R wY≤w)(s:WtLE 0 q 1 d R)(y:Idx→Fld[X])(hy: ∀ j,(y j).natDegree≤q)(i:Idx)(S:Finset Fld)(P:Fld→Fld[X])(b:Fld→Finset Idx)(τ:Fld→ℕ)(hP: ∀ z∈S,(P z).natDegree≤wY)(m: ∀ z∈S,triEval R z (P z)=0)(n: ∀ z∈S,derivativeAlong R (P z) z≠0)(ac: ∀ z∈S,∀ j∈b z,1≤lineOrd R (BinaryIRSProfile.domain j) (y j))(o: ∀ z∈S,∀ j∈b z,(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)(hi: ∀ z∈S,i∈b z)(ae: ∀ z∈S,2*(τ z:ℤ)*normalDefect R BinaryIRSProfile.domain y (b z) w wY≤C):
  ∑ z∈S,τ z*(R.natDegree-lineOrd R (BinaryIRSProfile.domain i) (y i))^2 ≤
   C*R.natDegree^2*(2*d+1):=by
 classical
 let h:=R.natDegree
 let μ:=lineOrd R (BinaryIRSProfile.domain i) (y i)
 change ∑ z∈S,τ z*(h-μ)^2≤C*h^2*(2*d+1)
 have t:μ≤h:=uy0 g hh (BinaryIRSProfile.domain i) (y i)
 by_cases p:μ=h
 ·simp[p]
 have c:μ<h:=by omega
 let σ:Idx→ℕ:=fun j=> if j=i then 2*h else 0
 let U:=h+μ
 let E:=2*h*d/(h-μ)+1
 have f:2*h*d<(h-μ)*E:=Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt c)
 have x:q*(2*h)<E:=by
  have l:0<h-μ:=by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=h-μ)
  calc
   (h-μ)*(q*(2*h)) ≤ h*(q*(2*h)):=Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   _ = 2*h*(q*h):=by ring
   _ ≤ 2*h*d:=Nat.mul_le_mul_left _ aa
   _ < (h-μ)*E:=f
 have ad: ∀ j,q*σ j<E:=by
  intro j;by_cases e:j=i
  ·simpa [σ,e] using x
  ·simp only[σ,if_neg e,Nat.mul_zero];exact Nat.succ_pos _
 have r:(∑ j,urO.quadraticCost q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have he:(∑ j,urO.quadraticCost q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j))) =
    urO.quadraticCost q d E (2*h) μ:=by
   have ht: ∀ j,urO.quadraticCost q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j)) =
     if j=i then urO.quadraticCost q d E (2*h) μ else 0:=by
    intro j;by_cases e:j=i<;>simp[σ,e,μ,urO.quadraticCost]
   simp_rw[ht];simp
  rw[he]
  have he:2*(h:ℤ)*d<((h:ℤ)-μ)*E:=by exact_mod_cast (show 2*(h:ℤ)*d<((h:ℤ)-μ)*E from by
    zify [c.le] at f
    exact f)
  unfold urO.quadraticCost
  have l:0<(h:ℤ):=by omega
  unfold U
  push_cast
  nlinarith only[mul_lt_mul_of_pos_left he l,show 0≤(q:ℤ)*μ*h^2 by positivity]
 have k: ∀ z∈S,umQ.bias σ (b z) U=(h-μ:ℕ):=by
  intro z hz
  have hs: ∑ j∈b z,σ j=2*h:=by simp[σ,hi z hz]
  have ab: ∑ j∈b z,(σ j:ℤ)=2*h:=by exact_mod_cast hs
  unfold umQ.bias
  rw[ab,Nat.cast_sub t];dsimp[U];push_cast;ring
 have hc:=umQ.uAQD R g wY w q d U E (C*(h-μ)) v s
  BinaryIRSProfile.domain y hy σ (by dsimp[U,h];omega) (Nat.succ_pos _)
  (Nat.mul_pos hC (Nat.sub_pos_of_lt c)) ad r S P b
  (fun z=> τ z*(h-μ)^2) hP m n ac o (fun z hz=> ?_) (fun z hz=> ?_)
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
 ·rw[k z hz];exact_mod_cast Nat.sub_pos_of_lt c
 ·rw[k z hz]
  have ht:=mul_le_mul_of_nonneg_right (ae z hz)
   (show 0≤((h-μ:ℕ):ℤ)^2 by positivity)
  push_cast;nlinarith only[ht]

lemma sparse77 (R:Tri)(o:Irreducible R)(hh:1≤R.natDegree)(w q d C:ℕ)(hd:0<d)(aa:q*R.natDegree≤d)(x:0<C)(r:wd R wY≤w)(n:WtLE 0 q 1 d R)(y:Idx→Fld[X])(hy: ∀ j,(y j).natDegree≤q)(S:Finset Fld)(P:Fld→Fld[X])(a:Fld→Finset Idx)(τ:Fld→ℕ)(hP: ∀ z∈S,(P z).natDegree≤wY)(e: ∀ z∈S,triEval R z (P z)=0)(f: ∀ z∈S,derivativeAlong R (P z) z≠0)(s: ∀ z∈S,∀ j∈a z,1≤lineOrd R (BinaryIRSProfile.domain j) (y j))(g: ∀ z∈S,∀ j,j∈a z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)(t: ∀ z∈S,2*(τ z:ℤ)*normalDefect R BinaryIRSProfile.domain y (a z) w wY≤C)(l:∀z∈S,A≤(a z).card)(k:(∑i,lineOrd R (BinaryIRSProfile.domain i) (y i))≤1468007*R.natDegree) :
  (∑ z∈S,τ z) ≤ C*d:=by
 classical
 let h:=R.natDegree
 let μ:Idx→ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
 let σ:Idx→ℕ:=fun _=>h
 let U:=1470000*h
 let E:=1000*d
 have hp : 0<h:=hh
 have m:(∑ j,urO.quadraticCost q d E (σ j) (lineOrd R (BinaryIRSProfile.domain j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have v : (∑ i,(μ i:ℤ)) ≤ 1468007*(h:ℤ):=by exact_mod_cast k
  calc
   _ ≤ ∑ j:Idx,(6*(μ j:ℤ)*h*E + 3*(d:ℤ)*h^2):=by
    apply Finset.sum_le_sum
    intro i _
    change urO.quadraticCost q d E h (μ i) ≤ _
    unfold urO.quadraticCost
    nlinarith only[show 0 ≤ (q:ℤ)*μ i*h^2 by positivity]
   _ < _:=by
    simp only[Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,Finset.sum_const,
     Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
    dsimp only[E,U]
    push_cast
    have b:=mul_le_mul_of_nonneg_right v (show (0:ℤ) ≤ h*d by positivity)
    have p : (0:ℤ)<(h:ℤ)^2*d:=by positivity
    nlinarith only[b,p]
 have b : ∀ z∈S,(1000:ℤ)*h ≤ umQ.bias σ (a z) U:=by
  intro z hz
  have ha : (1471000:ℤ) ≤ (a z).card:=by
   exact_mod_cast ((by decide : 1471000 ≤ A).trans (l z hz))
  simp only[umQ.bias,σ,U,Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only[mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℤ) h)]
 have hc:=umQ.uAQD R o wY w q d U E C r n
  BinaryIRSProfile.domain y hy σ (by unfold U;positivity) (by unfold E;positivity)
  x (fun i=>by dsimp [σ,E,h];omega) m S P a
  (fun z=> τ z*(1000*h)) hP e f s
  (fun z hz i hi=>(g z hz i).mp hi) (fun z hz=>(by positivity : (0:ℤ)<1000*h).trans_le (b z hz))
  (fun z hz=> ?_)
 ·rw [←Finset.sum_mul] at hc
  apply Nat.le_of_mul_le_mul_right (c:=1000*h) _ (by positivity)
  exact hc.trans_eq (by dsimp only[E,h];ring)
 ·push_cast
  have h1:=mul_le_mul_of_nonneg_right (t z hz) (show (0:ℤ)≤1000*h by positivity)
  have h2:=mul_le_mul_of_nonneg_left (b z hz) (Nat.cast_nonneg (α:=ℤ) C)
  nlinarith only[h1,h2]

lemma mass77 (h w Nz Δ_prof pow2 P₀:ℕ)(μ:Idx → ℕ)(a:Finset Idx)(x : 80 ≤ h)(y:P₀ ≤ 1500)(s : 1 ≤ pow2)(f : ∀ i,μ i ≤ h)(m : ∀ i ∈ a,1 ≤ μ i)(r:A ≤ a.card)(p : (Nz:ℤ) = (w:ℤ) - wY - ∑ i ∈ a,((μ i - 1:ℕ) : ℤ))(d : Δ_prof = 0 ∨ (Δ_prof:ℤ) ≤ (pow2:ℤ) * ((Nz:ℤ) - ((A:ℤ) - wY)))(b : (pow2:ℤ) * (2 * (h:ℤ) * w - h ^ 2 * wY - (∑ i,(μ i:ℤ) ^ 2)) ≤
    (pow2:ℤ) * P₀ * h ^ 2 + 2 * (Δ_prof:ℤ) * h) :
  415000 * h ^ 2 ≤ uoM.mass h μ a:=by
 have q:=u6A.uA8o h μ a f
 have g : (Nz:ℤ) = (w:ℤ) - wY - (∑ i ∈ a,(μ i:ℤ)) + a.card :=
  p.trans (u6A.uASz μ a w wY m)
 have he : (uoM.mass h μ a:ℤ) =
   ((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) + 2 * h * Nz -
    (2 * h * w - h ^ 2 * wY - (∑ i,(μ i:ℤ) ^ 2)):=by
  nlinarith only[q,congrArg (fun t:ℤ=>2 * h * t) g]

 have o : (Δ_prof:ℤ) ≤ (pow2:ℤ) * Nz:=by
  have ha : (wY:ℤ) ≤ A:=by decide
  rcases d with hz|hz
  · rw [hz];positivity
  · exact hz.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))
 have hz:=mul_le_mul_of_nonneg_right o (Nat.cast_nonneg (α:=ℤ) h)
 have l : (0:ℤ)<pow2:=by omega
 have h0 : ((h:ℤ)^2 - 2*h)*((a.card:ℤ)-wY) - P₀*(h:ℤ)^2 ≤ (uoM.mass h μ a:ℤ):=by
  apply le_of_mul_le_mul_left _ l
  have e:=congrArg (fun n:ℤ=>(pow2:ℤ)*n) he
  nlinarith only[e,hz,b]
 have j : (80:ℤ) ≤ h:=by omega
 have c : (428085:ℤ) ≤ (a.card:ℤ) - wY:=by
  have v : 428085+wY ≤ A:=by decide
  omega
 have k : (P₀:ℤ) ≤ 1500:=by omega
 have h1:=mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℤ) h)
 have h2:=mul_le_mul_of_nonneg_left c (show 0 ≤ (h:ℤ)^2-2*h by nlinarith)
 have h3:=mul_le_mul_of_nonneg_right k (sq_nonneg (h:ℤ))
 zify
 nlinarith only[h0,h1,h2,h3,sq_nonneg (h:ℤ)]


lemma pair77 (h m r a b K:ℕ)(d:m≤h)(f:a*(h-m)^2≤K)(c:b*m^2≤K)(i:a+b=r)(j:100*r*h^2≤1011*K):
 100*h*(a*(h-m)^2+b*m^2)+300*m*K≤401*h*K:=by
 by_cases k:100*m≤67*h
 ·nlinarith only[Nat.mul_le_mul_right K k,Nat.mul_le_mul_left h f,Nat.mul_le_mul_left h c]
 have e:m^2≤h^2:=Nat.pow_le_pow_left d _
 have g:100*(h-m)≤33*h:=by omega
 have h1:100*h*(a*(h-m)^2) ≤ 33*(h-m)*(a*h^2):=by
  have h2:=Nat.mul_le_mul_right (a*(h-m)*h) g
  nlinarith only[h2]
 have h2:a*h^2+b*m^2≤r*h^2:=by
  rw[←i,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left b e) _
 have h3:=Nat.mul_le_mul_left (33*(h-m)) h2
 have h4:=Nat.mul_le_mul_left (33*(h-m)) j
 have h5:=Nat.mul_le_mul_left (100*h-33*(h-m)) c
 have he:=Nat.sub_add_cancel (show 33*(h-m)≤100*h by omega)
 have h6:=congrArg (fun x:ℕ=>x*(b*m^2)) he
 have h7:=congrArg (fun x:ℕ=>x*K) he
 have h8:=congrArg (fun x:ℕ=>x*K) (Nat.sub_add_cancel d)
 nlinarith only[h1,h3,h4,h5,h6,h7,h8,show 0≤(h-m)*K by omega,show 0≤m*K by omega]
lemma combine77 (h K:ℕ)(c:0<h)(μ L:Idx→ℕ)

 (d:1468007*h≤∑i,μ i)(b:∀ i,100*h*L i+300*μ i*K≤401*h*K):
 (∑ i,L i) ≤ 2*2003000*K:=by
 have a:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)
 simp only[Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,Finset.sum_const,
  Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at a
 refine Nat.le_of_mul_le_mul_left ?_ c;nlinarith only[a,Nat.mul_le_mul_right K d,show 0≤h*K by omega]

lemma budget77 (R:Tri)(k:Irreducible R)(f:1≤R.natDegree)(w q d C:ℕ)(hd:0<d)(t:q*R.natDegree≤d)(hC:0<C)(p:wd R wY≤w)(n:WtLE 0 q 1 d R)(y:Idx→Fld[X])(hy: ∀ j,(y j).natDegree≤q)(S:Finset Fld)(P:Fld→Fld[X])(b:Fld→Finset Idx)(τ:Fld→ℕ)(hP: ∀ z∈S,(P z).natDegree≤wY)(l: ∀ z∈S,triEval R z (P z)=0)(m: ∀ z∈S,derivativeAlong R (P z) z≠0)(v: ∀ z∈S,∀ j∈b z,1≤lineOrd R (BinaryIRSProfile.domain j) (y j))(g: ∀ z∈S,∀ j,j∈b z↔(P z).eval (BinaryIRSProfile.domain j)=(y j).eval z)(x: ∀ z∈S,2*(τ z:ℤ)*normalDefect R BinaryIRSProfile.domain y (b z) w wY≤C)(ad:∀z∈S,A≤(b z).card)(ae:∀z∈S,415000*R.natDegree^2≤uoM.mass R.natDegree
    (fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)) (b z)):
  ∑ z∈S,τ z*uoM.mass R.natDegree
    (fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)) (b z) ≤
   C*R.natDegree^2*2003000*(4*d+2*q*R.natDegree+2):=by
 classical
 let h:=R.natDegree
 let μ:Idx→ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
 let K:=C*h^2*(2*d+1)
 let r:=∑ z∈S,τ z
 let L:Idx→ℕ:=fun i=>∑ z∈S,τ z*(if i∈b z then (h-μ i)^2 else μ i^2)
 have hL:(∑ z∈S,τ z*uoM.mass h μ (b z))=∑i,L i:=by
  dsimp [L,uoM.mass]
  simp only[Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro z _;by_cases a:i∈b z<;>simp [a]
 have hN:Fintype.card Idx=2097152:=BinaryIRSProfile.card_index
 have hp:0<h:=f
 have ab:∀i,μ i≤h:=fun i=>uy0 k f _ _
 have aa:∀ i,L i≤2*K ∧ (100*r*h^2≤1011*K → 100*h*L i+300*μ i*K≤401*h*K):=by
  intro i
  let c:=S.filter fun z=> i∈b z
  let e:=S.filter fun z=> i ∉ b z
  have hm:=match77 R k f w q d C t hC p n y hy i c P b τ
   (fun z a=> hP z (Finset.mem_filter.mp a).1)
   (fun z a=> l z (Finset.mem_filter.mp a).1)
   (fun z a=> m z (Finset.mem_filter.mp a).1)
   (fun z a=> v z (Finset.mem_filter.mp a).1)
   (fun z a j hj=> (g z (Finset.mem_filter.mp a).1 j).mp hj)
   (fun _ a=> (Finset.mem_filter.mp a).2)
   (fun z a=> x z (Finset.mem_filter.mp a).1)
  have hu:=uDi1 R k f w q d C t hC p n y i (hy i) e P b τ
   (fun z a=> hP z (Finset.mem_filter.mp a).1)
   (fun z a=> l z (Finset.mem_filter.mp a).1)
   (fun z a=> m z (Finset.mem_filter.mp a).1)
   (fun z a=> v z (Finset.mem_filter.mp a).1)
   (fun z a j hj=> (g z (Finset.mem_filter.mp a).1 j).mp hj)
   (fun z a he=> (Finset.mem_filter.mp a).2 ((g z (Finset.mem_filter.mp a).1 i).mpr he))
   (fun z a=> x z (Finset.mem_filter.mp a).1)
  have he:(∑ z∈S,τ z*(if i∈b z then (R.natDegree-μ i)^2 else μ i^2)) =
    (∑ z∈c,τ z*(R.natDegree-μ i)^2)+(∑ z∈e,τ z*μ i^2):=by
   simp only[c,e,Finset.sum_filter,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro z _;split_ifs<;>simp_all
  simp only[←Finset.sum_mul] at hm hu
  have hi:L i=(∑ z∈c,τ z)*(h-μ i)^2+(∑ z∈e,τ z)*μ i^2:=by
   simpa only [←Finset.sum_mul] using he
  have hr:(∑z∈c,τ z)+(∑z∈e,τ z)=r:=by
   simp only[c,e,r,Finset.sum_filter,←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro z _
   split_ifs<;>simp_all
  rw[hi]
  exact ⟨(Nat.add_le_add hm hu).trans_eq (two_mul K).symm,
    pair77 h (μ i) r _ _ K (ab i) hm hu hr⟩
 change (∑ z∈S,τ z*uoM.mass h μ (b z))≤_
 rw[hL]
 suffices hx:(∑ i,L i)≤2*2003000*K by
  apply hx.trans
  dsimp only[K,h]
  nlinarith only[show 0≤C*R.natDegree^2*q*R.natDegree by positivity]
 by_cases ag:(∑ i,μ i)≤1468007*h
 ·have hr:r≤C*d:=sparse77 R k f w q d C hd t hC p n y hy S P b τ
   hP l m v g x ad ag
  have af:∀i,L i≤K:=by
   intro i
   calc
    _ ≤ ∑ z∈S,τ z*h^2:=by
     apply Finset.sum_le_sum
     intro z _
     apply Nat.mul_le_mul_left
     split_ifs
     ·exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
     ·exact Nat.pow_le_pow_left (ab i) _
    _ = r*h^2:=by rw[←Finset.sum_mul]
    _ ≤ K:=by dsimp only[K];nlinarith only[Nat.mul_le_mul_right (h^2) hr,show 0≤C*h^2*d by omega,show 0≤C*h^2 by omega]
  have ac:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>af i)
  rw[Finset.sum_const,Finset.card_univ,hN,smul_eq_mul] at ac
  exact ac.trans (Nat.mul_le_mul_right _ (by decide))
 ·have ht:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(aa i).1)
  rw[Finset.sum_const,Finset.card_univ,hN,smul_eq_mul] at ht
  have o:=Finset.sum_le_sum (s:=S) (fun z a=>Nat.mul_le_mul_left (τ z) (ae z a))
  rw[←Finset.sum_mul,hL] at o
  have hw:100*r*h^2≤1011*K:=by
   change r*(415000*h^2)≤_ at o
   nlinarith only[o,ht,show 0≤K by omega]
  exact combine77 h K hp μ L (by omega) (fun i=>(aa i).2 hw)
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uCW7 (h w Nz Δ Δ_prof pow2 P₀ M₀ N_eff:ℕ)(μ:Idx → ℕ)(a:Finset Idx)(aw : 2 ≤ h)(am : 1 ≤ pow2)(ah : Δ_prof ≤ Δ)(au : ∀ i,μ i ≤ h)(aB : ∀ i ∈ a,1 ≤ μ i)(al:A ≤ a.card)(hN : (Nz:ℤ) = (w:ℤ) - wY - ∑ i ∈ a,((μ i - 1:ℕ) : ℤ))(aD : (M₀:ℤ) + P₀ = (A:ℤ) - wY)(v : (N_eff:ℤ) = (A:ℤ) - wY + Δ)(ap : 2 * (A - wY) ≤ M₀ * h)(ae : (Nz:ℤ) ≤ (a.card:ℤ) - wY ∨ (Nz:ℤ) ≤ N_eff)(aj : Δ_prof = 0 ∨ (Δ_prof:ℤ) ≤ (pow2:ℤ) * ((Nz:ℤ) - ((A:ℤ) - wY)))(ab : (pow2:ℤ) * (2 * (h:ℤ) * w - h ^ 2 * wY - (∑ i,(μ i:ℤ) ^ 2)) ≤
    (pow2:ℤ) * P₀ * h ^ 2 + 2 * (Δ_prof:ℤ) * h) :
  M₀ * h ^ 2 * Nz ≤ N_eff * uoM.mass h μ a:=by
 have hm:=u6A.uA8o h μ a au
 have av : (Nz:ℤ) = (w:ℤ) - wY - (∑ i ∈ a,(μ i:ℤ)) + a.card :=
  hN.trans (u6A.uASz μ a w wY aB)
 have he : (uoM.mass h μ a:ℤ) =
   ((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) + 2 * h * Nz -
    (2 * h * w - h ^ 2 * wY - (∑ i,(μ i:ℤ) ^ 2)):=by
  nlinarith only[hm,congrArg (fun t:ℤ=>2 * h * t) av]
 have ag : (1:ℤ) ≤ pow2:=by exact_mod_cast am
 have b : (0:ℤ) < pow2:=by omega
 have e : (2:ℤ) ≤ h:=by exact_mod_cast aw
 have k : (0:ℤ) ≤ (h:ℤ) ^ 2 - 2 * h:=by nlinarith only[e]
 have aC : (A:ℤ) ≤ a.card:=by exact_mod_cast al
 have m : (0:ℤ) ≤ (a.card:ℤ) - A:=by linarith
 have c : (0:ℤ) ≤ N_eff:=Nat.cast_nonneg N_eff
 have j : (pow2:ℤ) * (uoM.mass h μ a:ℤ) ≥
   (pow2:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2) -
    2 * (Δ_prof:ℤ) * h:=by
  nlinarith only[he,ab,b]
 have x : (pow2:ℤ) * ((M₀:ℤ) * h ^ 2 * Nz) ≤
   (pow2:ℤ) * ((N_eff:ℤ) * uoM.mass h μ a):=by
  by_cases l : (Nz:ℤ) ≤ N_eff
  · rcases aj with hΔ0 | hlow
    · subst hΔ0
      simp only[Nat.cast_zero,mul_zero,zero_mul,sub_zero] at j
      have r : ((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2 ≤
        (uoM.mass h μ a:ℤ):=le_of_mul_le_mul_left j b
      have ar : ((A - wY:ℕ) : ℤ) = (A:ℤ) - wY:=Nat.cast_sub (by decide : wY ≤ A)
      have s : 2 * ((A:ℤ) - wY) ≤ (M₀:ℤ) * h:=by
       have h1 : ((2 * (A - wY) : ℕ) : ℤ) ≤ ((M₀ * h:ℕ) : ℤ):=by exact_mod_cast ap
       push_cast [ar] at h1;exact h1
      by_cases aq : (A:ℤ) - wY ≤ Nz
      · have h1 : (M₀:ℤ) * h ^ 2 ≤ (uoM.mass h μ a:ℤ):=by
         have f : 0 ≤ ((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - A):=mul_nonneg k m
         have p : 0 ≤ 2 * (h:ℤ) * ((Nz:ℤ) - ((A:ℤ) - wY)):=by nlinarith only[e,aq]
         have d : ((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2 =
           (M₀:ℤ) * h ^ 2 + ((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - A) +
            2 * (h:ℤ) * ((Nz:ℤ) - ((A:ℤ) - wY)):=by
          have g : (P₀:ℤ) = (A:ℤ) - wY - M₀:=by linarith
          rw [g];ring
         linarith only[r,d,f,p]
        have n : (0:ℤ) ≤ (M₀:ℤ) * h ^ 2:=by positivity
        have h2 : (M₀:ℤ) * h ^ 2 * Nz ≤ (N_eff:ℤ) * uoM.mass h μ a:=by
         nlinarith only[h1,l,n,c]
        exact mul_le_mul_of_nonneg_left h2 b.le
      · set u:ℤ:=((A:ℤ) - wY) - Nz
        have ao : 0 ≤ u:=by dsimp [u];linarith
        have an : u ≤ (A:ℤ) - wY:=by dsimp [u];linarith [Nat.cast_nonneg (α:=ℤ) Nz]
        have az : 0 ≤ (Δ:ℤ) * ((M₀:ℤ) * h - 2 * u) :=
         mul_nonneg (Nat.cast_nonneg Δ) (by linarith only[s,an])
        have aA : 0 ≤ u * ((M₀:ℤ) * h - 2 * ((A:ℤ) - wY)) :=
         mul_nonneg ao (by linarith only[s])
        have f : 0 ≤ (N_eff:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - A)) :=
         mul_nonneg c (mul_nonneg k m)
        have d : (N_eff:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2) -
          (M₀:ℤ) * h ^ 2 * Nz =
          (N_eff:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - A)) +
           (h:ℤ) * ((Δ:ℤ) * ((M₀:ℤ) * h - 2 * u) + u * ((M₀:ℤ) * h - 2 * ((A:ℤ) - wY))):=by
         have g : (P₀:ℤ) = (A:ℤ) - wY - M₀:=by linarith
         rw [g,v];dsimp [u];ring
        have ax:=mul_le_mul_of_nonneg_left r c
        have h2 : (M₀:ℤ) * h ^ 2 * Nz ≤ (N_eff:ℤ) * uoM.mass h μ a:=by
         nlinarith only[ax,d,f,az,aA,e]
        exact mul_le_mul_of_nonneg_left h2 b.le
    · have f : 0 ≤ (pow2:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - A)) :=
       mul_nonneg b.le (mul_nonneg k m)
      have p : 0 ≤ 2 * (h:ℤ) * ((pow2:ℤ) * ((Nz:ℤ) - ((A:ℤ) - wY)) - (Δ_prof:ℤ)) :=
       mul_nonneg (by linarith only[e]) (by linarith only[hlow])
      have d : (pow2:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2) -
        2 * (Δ_prof:ℤ) * h =
        (pow2:ℤ) * ((M₀:ℤ) * h ^ 2) +
         (pow2:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - A)) +
         2 * (h:ℤ) * ((pow2:ℤ) * ((Nz:ℤ) - ((A:ℤ) - wY)) - (Δ_prof:ℤ)):=by
       have g : (P₀:ℤ) = (A:ℤ) - wY - M₀:=by linarith
       rw [g];ring
      have aa : (pow2:ℤ) * ((M₀:ℤ) * h ^ 2) ≤ (pow2:ℤ) * (uoM.mass h μ a:ℤ):=by
       linarith only[j,d,f,p]
      have n : (0:ℤ) ≤ (pow2:ℤ) * ((M₀:ℤ) * h ^ 2):=by positivity
      have o:=mul_le_mul_of_nonneg_left aa c
      nlinarith only[o,l,n]
  · have q : (N_eff:ℤ) < Nz:=lt_of_not_ge l
    have ak : (Nz:ℤ) ≤ (a.card:ℤ) - wY:=by
     rcases ae with h1 | h2
     · exact h1
     · linarith
    have ac : ((h:ℤ) ^ 2 - 2 * h) * Nz ≤ ((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) :=
     mul_le_mul_of_nonneg_left ak k
    have y : (pow2:ℤ) * ((h:ℤ) ^ 2 * Nz - P₀ * h ^ 2) - 2 * (Δ_prof:ℤ) * h ≤
      (pow2:ℤ) * (uoM.mass h μ a:ℤ):=by
     have h1 : (pow2:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * Nz + 2 * h * Nz - P₀ * h ^ 2) ≤
       (pow2:ℤ) * (((h:ℤ) ^ 2 - 2 * h) * ((a.card:ℤ) - wY) + 2 * h * Nz - P₀ * h ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only[ac]) b.le
     have h2 : ((h:ℤ) ^ 2 - 2 * h) * Nz + 2 * h * Nz - P₀ * h ^ 2 = (h:ℤ) ^ 2 * Nz - P₀ * h ^ 2:=by ring
     linarith only[j,h1,h2]
    have o:=mul_le_mul_of_nonneg_left y c
    have af : (Δ_prof:ℤ) ≤ Δ:=by exact_mod_cast ah
    have z : 0 ≤ (pow2:ℤ) * P₀ * h ^ 2 * ((Nz:ℤ) - N_eff):=by
     have : (0:ℤ) ≤ (pow2:ℤ) * P₀ * h ^ 2:=by positivity
     exact mul_nonneg this (by linarith only[q])
    have ad : 2 * (Δ_prof:ℤ) * N_eff ≤ (pow2:ℤ) * Δ * h * Nz:=by
     have h1 : (Δ_prof:ℤ) * (2 * N_eff) ≤ (Δ:ℤ) * (2 * N_eff) :=
      mul_le_mul_of_nonneg_right af (by linarith only[c])
     have h2 : 2 * (N_eff:ℤ) ≤ (pow2:ℤ) * h * Nz:=by
      have ay : (2:ℤ) ≤ (pow2:ℤ) * h:=by nlinarith only[ag,e]
      nlinarith only[ay,q,c]
     have h3 : (Δ:ℤ) * (2 * N_eff) ≤ (Δ:ℤ) * ((pow2:ℤ) * h * Nz) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Δ)
     linarith only[h1,h3]
    have d : (N_eff:ℤ) * ((pow2:ℤ) * ((h:ℤ) ^ 2 * Nz - P₀ * h ^ 2) - 2 * (Δ_prof:ℤ) * h) -
      (pow2:ℤ) * ((M₀:ℤ) * h ^ 2 * Nz) =
      (pow2:ℤ) * P₀ * h ^ 2 * ((Nz:ℤ) - N_eff) +
       (h:ℤ) * ((pow2:ℤ) * Δ * h * Nz - 2 * (Δ_prof:ℤ) * N_eff):=by
     have ai : (M₀:ℤ) = (A:ℤ) - wY - P₀:=by linarith
     rw [ai,v];ring
    nlinarith only[o,d,z,ad,e]
 have hgoal : (M₀:ℤ) * h ^ 2 * Nz ≤ (N_eff:ℤ) * uoM.mass h μ a :=
  le_of_mul_le_mul_left x b
 exact_mod_cast hgoal
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uDiz77 (R:Tri)(e:Irreducible R)(hh : 2 ≤ R.natDegree)(aC:Polynomial.derivative R ≠ 0)(w q d Δ Δ_prof pow2 P₀ M₀ N_eff:ℕ)(az : 80 ≤ R.natDegree)(ar:P₀ ≤ 1500)(hq : 0 < q)(ad : 1 ≤ pow2)(ap : Δ_prof ≤ Δ)(x : wd R wY ≤ w)(l:WtLE 0 q 1 d R)(hF : 2 * R.natDegree * w < Fintype.card Fld)(y:Idx → Fld[X])(hy : ∀ i,(y i).natDegree ≤ q)(aF : (M₀:ℤ) + P₀ = (A:ℤ) - wY)(aH : 0 < M₀)(aq : (N_eff:ℤ) = (A:ℤ) - wY + Δ)(aA : 2 * (A - wY) ≤ M₀ * R.natDegree)(aa : (pow2:ℤ) * (2 * (R.natDegree:ℤ) * w - R.natDegree ^ 2 * wY -
   (∑ i,(lineOrd R (BinaryIRSProfile.domain i) (y i) : ℤ) ^ 2)) ≤
   (pow2:ℤ) * P₀ * R.natDegree ^ 2 + 2 * (Δ_prof:ℤ) * R.natDegree)(aw : (urs.fullLines R BinaryIRSProfile.domain y).card < A)(S:Finset Fld)(P:Fld → Fld[X])(a:Fld → Finset Idx)(hP : ∀ z ∈ S,(P z).natDegree ≤ wY)(m : ∀ z ∈ S,triEval R z (P z) = 0)(n : ∀ z ∈ S,A ≤ (a z).card)(t : ∀ z ∈ S,∀ i,i ∈ a z ↔ (P z).eval (BinaryIRSProfile.domain i) = (y i).eval z)(ak : ∀ z ∈ S,
   normalDefect R BinaryIRSProfile.domain y (a z) w wY ≤ ((a z).card:ℤ) - wY ∨
   normalDefect R BinaryIRSProfile.domain y (a z) w wY ≤ N_eff)(ai : Δ_prof = 0 ∨ ∀ z ∈ S,
   (Δ_prof:ℤ) ≤ (pow2:ℤ) * ((w:ℤ) - (∑ i ∈ a z,(lineOrd R (BinaryIRSProfile.domain i) (y i) : ℤ)) +
    ((a z).card - (A:ℤ)))) :
  M₀ * S.card ≤ 2 * N_eff * 2003000 * (4 * d + 2 * q * R.natDegree + 2) +
   M₀ * (N * d + 2 * R.natDegree * d):=by
 classical
 have o : 1 ≤ R.natDegree:=by omega
 let c:=S.filter fun z=>a z ⊆ lam BinaryIRSProfile.domain y R ∧ derivativeAlong R (P z) z ≠ 0
 let r:=S.filter fun z=>¬ a z ⊆ lam BinaryIRSProfile.domain y R
 let v:=S.filter fun z=>derivativeAlong R (P z) z = 0
 have ah:=uADT.uAV3 R e.ne_zero q d l
 have hd : 1 ≤ d:=by have:=Nat.mul_pos hq (by omega : 0 < R.natDegree);omega
 have g : ∀ z ∈ c,∀ i ∈ a z,1 ≤ lineOrd R (BinaryIRSProfile.domain i) (y i):=by
  intro z hz i hi
  have ay:=(Finset.mem_filter.mp hz).2.1 hi
  have hp:=(Finset.mem_filter.mp ay).2;omega
 have al : ∀ z ∈ c,∃ i ∈ a z,lineOrd R (BinaryIRSProfile.domain i) (y i) < R.natDegree:=by
  intro z hz;by_contra hn;push_neg at hn
  have aD : a z ⊆ urs.fullLines R BinaryIRSProfile.domain y:=by
   intro i hi;apply Finset.mem_filter.mpr
   exact ⟨Finset.mem_univ _,le_antisymm (uy0 e o _ _) (hn i hi)⟩
  have:=(Finset.card_le_card aD).trans_lt aw
  have:=n z (Finset.mem_filter.mp hz).1;omega
 have ax:M₀ * c.card ≤ 2 * N_eff * 2003000 * (4 * d + 2 * q * R.natDegree + 2):=by
  let h:=R.natDegree
  let μ:Idx → ℕ:=fun i=>lineOrd R (BinaryIRSProfile.domain i) (y i)
  let b:Fld → ℕ:=fun z=>(normalDefect R BinaryIRSProfile.domain y (a z) w wY).toNat
  have hN : ∀ z ∈ c,0 < normalDefect R BinaryIRSProfile.domain y (a z) w wY:=by
   intro z hz;obtain ⟨i,hi,hin⟩:=al z hz
   exact uoM.uBB3 R e o wY w q d hd ah x l
    BinaryIRSProfile.domain y hy z (P z) (a z)
    (hP z (Finset.mem_filter.mp hz).1) (m z (Finset.mem_filter.mp hz).1)
    (Finset.mem_filter.mp hz).2.2 (g z hz)
    (fun j hj=>(t z (Finset.mem_filter.mp hz).1 j).mp hj) i hi hin
  have f : ∀ z ∈ c,(b z:ℤ) = normalDefect R BinaryIRSProfile.domain y (a z) w wY :=
   fun z hz=>Int.toNat_of_nonneg (hN z hz).le
  have aG : ∀ z ∈ c,0 < b z:=fun z hz=>by have:=f z hz;have:=hN z hz;omega
  let C:=∏ z ∈ c,(2 * b z)
  let τ:Fld → ℕ:=fun z=>C / (2 * b z)
  have hC : 0 < C:=Finset.prod_pos (fun z hz=>Nat.mul_pos (by norm_num) (aG z hz))
  have ae : ∀ z ∈ c,2 * τ z * b z = C:=by
   intro z hz
   have aB : 2 * b z ∣ C:=Finset.dvd_prod_of_mem (fun z=>2 * b z) hz
   have he:=Nat.mul_div_cancel' aB
   change 2 * (C / (2 * b z)) * b z = C;nlinarith only[he]
  have hτ : ∀ z ∈ c,2 * (τ z:ℤ) * normalDefect R BinaryIRSProfile.domain y (a z) w wY ≤ C:=by
   intro z hz;rw [←f z hz];exact_mod_cast (ae z hz).le
  have af : ∀ i,μ i ≤ h:=fun i=>uy0 e o _ _
  have ac : ∀ z ∈ c,415000*h^2 ≤ uoM.mass h μ (a z) ∧ M₀ * (C * h ^ 2) ≤ 2 * N_eff * (τ z * uoM.mass h μ (a z)):=by
   intro z hz
   have p:=(Finset.mem_filter.mp hz).1
   have hNb : (b z:ℤ) ≤ ((a z).card:ℤ) - wY ∨ (b z:ℤ) ≤ N_eff:=by
    rw [f z hz];exact ak z p
   have ab : Δ_prof = 0 ∨ (Δ_prof:ℤ) ≤ (pow2:ℤ) * ((b z:ℤ) - ((A:ℤ) - wY)):=by
    rcases ai with rfl | hld
    · exact Or.inl rfl
    · right
      have am : (b z:ℤ) = (w:ℤ) - wY - (∑ i ∈ a z,(μ i:ℤ)) + (a z).card :=
       (f z hz).trans (u6A.uASz μ (a z) w wY (g z hz))
      have aI:=hld z p
      have av : (b z:ℤ) - ((A:ℤ) - wY) =
        (w:ℤ) - (∑ i ∈ a z,(μ i:ℤ)) + ((a z).card - (A:ℤ)):=by
       linarith only[am]
      rwa [av]
   refine ⟨mass77 h w (b z) Δ_prof pow2 P₀ μ (a z)
     az ar ad af (g z hz) (n z p) (f z hz) ab aa,?_⟩
   have hl:=uCW7 h w (b z) Δ Δ_prof pow2 P₀ M₀ N_eff μ (a z)
    hh ad ap af (g z hz) (n z p) (f z hz) aF aq aA hNb ab aa
   have hm:=Nat.mul_le_mul_left (2 * τ z) hl
   have he:=congrArg (fun k:ℕ=>M₀ * k * h ^ 2) (ae z hz)
   nlinarith only[hm,he]
  have hc:=budget77 R e o w q d C hd ah hC x l y hy c P a τ
   (fun z hz=>hP z (Finset.mem_filter.mp hz).1)
   (fun z hz=>m z (Finset.mem_filter.mp hz).1)
   (fun _ hz=>(Finset.mem_filter.mp hz).2.2) g
   (fun z hz=>t z (Finset.mem_filter.mp hz).1) hτ
   (fun z hz=>n z (Finset.mem_filter.mp hz).1) (fun z hz=>(ac z hz).1)
  have hs:=Finset.sum_le_sum (s:=c) (fun z hz=>(ac z hz).2)
  simp only[Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
  have aE : (C * h ^ 2) * (M₀ * c.card) ≤
    (C * h ^ 2) * (2 * N_eff * 2003000 * (4 * d + 2 * q * h + 2)):=by
   nlinarith only[hc,hs]
  exact Nat.le_of_mul_le_mul_left aE (Nat.mul_pos hC (pow_pos (by dsimp [h];omega) 2))
 have aj : r.card ≤ N * d:=uAaH R e.ne_zero q d N l
  (by rw [BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P a m
  (fun z hz i hi=>(t z hz i).mp hi)
 have au : v.card ≤ 2 * R.natDegree * d :=
  uAaF R e (by omega) aC wY w q d x l hF S P m
 have ao:S ⊆ c ∪ r ∪ v:=by
  intro z hz
  by_cases ha : a z ⊆ lam BinaryIRSProfile.domain y R
  · by_cases ag : derivativeAlong R (P z) z = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ag⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,ag⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
 have an:S.card ≤ c.card + r.card + v.card :=
  (Finset.card_le_card ao).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_right (Finset.card_union_le _ _) _))
 nlinarith only[an,ax,aj,au]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uBWa (R:Tri)(e:Irreducible R)(r:1≤R.natDegree)(aA:Polynomial.derivative R≠0)(w q d Δ N_eff β:ℕ)(hq:0<q)(n:wd R wY≤w)(f:WtLE 0 q 1 d R)(hF:2*R.natDegree*w<Fintype.card Fld)(aq:(N_eff:ℤ)=(A:ℤ)-wY+Δ)(p:10000*R.natDegree≤β)(y:Idx→Fld[X])(hy: ∀ i,(y i).natDegree≤q)(ac:(∑ i,lineOrd R (BinaryIRSProfile.domain i) (y i))+β=R.natDegree*A)(S:Finset Fld)(P:Fld→Fld[X])(b:Fld→Finset Idx)(hP: ∀ z∈S,(P z).natDegree≤wY)(k: ∀ z∈S,triEval R z (P z)=0)(l: ∀ z∈S,A≤(b z).card)(x: ∀ z∈S,∀ i∈b z,(P z).eval (BinaryIRSProfile.domain i)=(y i).eval z)(s: ∀ z∈S,
   normalDefect R BinaryIRSProfile.domain y (b z) w wY≤((b z).card:ℤ)-wY ∨
   normalDefect R BinaryIRSProfile.domain y (b z) w wY≤N_eff):
  10000^2*S.card≤2*N_eff*(8*N*d+10000*(4*q*R.natDegree+1)) +
   10000^2*(N*d+2*R.natDegree*d):=by
 classical
 by_cases hS:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=hS
  let h:=R.natDegree
  let μ:Idx→ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (y i)
  let c:=S.filter fun z=> b z ⊆ lam BinaryIRSProfile.domain y R∧derivativeAlong R (P z) z≠0
  let j:=S.filter fun z=> ¬ b z ⊆ lam BinaryIRSProfile.domain y R
  let m:=S.filter fun z=> derivativeAlong R (P z) z=0
  have v: ∀ z∈c,∀ i∈b z,1≤μ i:=by
   intro z hz i hi
   have av:=(Finset.mem_filter.mp hz).2.1 hi
   have hp:=(Finset.mem_filter.mp av).2;dsimp only[μ];omega
  have au:10000^2*c.card≤2*N_eff*(8*N*d+10000*(4*q*h+1)):=by
   by_cases ad:c.Nonempty
   ·obtain ⟨zg,hzg⟩:=ad
    have ae:=(Finset.mem_filter.mp hzg).1
    have aw:h*wY≤w:=by
     have:=uA9R R e.ne_zero wY
     rw[mul_comm] at this
     exact this.trans n
    have t:normalDefect R BinaryIRSProfile.domain y (b zg) w wY =
      (w:ℤ)-wY-(∑ i∈b zg,(μ i:ℤ))+(b zg).card:=
     u6A.uASz μ (b zg) w wY (v zg hzg)
    have aj: ∑ i∈b zg,μ i ≤ ∑ i,μ i:=
     Finset.sum_le_univ_sum_of_nonneg (fun _=> Nat.zero_le _)
    have ap:(w:ℤ) - ∑ i∈b zg,(μ i:ℤ)≤Δ:=by
     rcases s zg ae with h1 | h2
     ·rw[t] at h1;linarith
     ·rw[t] at h2;have:(A:ℤ)≤(b zg).card:=by exact_mod_cast l zg ae
      linarith
    have ay:β≤4*h*N_eff:=by
     have h1:(h:ℤ)*wY≤w:=by exact_mod_cast aw
     have h2:(∑ i∈b zg,(μ i:ℤ)) ≤ ∑ i,(μ i:ℤ):=by exact_mod_cast aj
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast ac
     have aD:(1:ℤ)≤h:=by exact_mod_cast r
     have ax:(0:ℤ)≤Δ:=Nat.cast_nonneg Δ
     have aB:(0:ℤ)≤(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     exact_mod_cast (show (β:ℤ)≤4*h*N_eff by nlinarith only[h1,h2,h3,ap,aD,ax,aB,aq])
    let Q:=∑ i,(d-q*μ i)
    let U:=4*(∑ i,μ i)+β
    let E:=u9k.parameter h q Q β
    have aG:q*h≤d:=uADT.uAV3 R e.ne_zero q d f
    have aF: ∀ i,q*μ i≤d:=fun i=>
     (Nat.mul_le_mul_left q (uy0 e r _ _)).trans aG
    have hQ:(Q:ℤ) = ∑ i,((d:ℤ)-q*μ i):=by
     dsimp only[Q];rw[Nat.cast_sum]
     apply Finset.sum_congr rfl;intro i _;rw[Nat.cast_sub (aF i),Nat.cast_mul]
    have az:Q≤N*d:=by
     calc
      Q ≤ ∑ _:Idx,d:=Finset.sum_le_sum fun i _=> Nat.sub_le _ _
      _=Fintype.card Idx*d:=by simp
      _=N*d:=by rw[BinaryIRSProfile.card_index];rfl
    have aa:0<β:=by clear*-r p;omega
    have hU:0<U:=by dsimp[U];omega
    have ab: ∀ z∈c,(β:ℤ)+4*h*((b z).card-A:ℕ) ≤
      umQ.bias (fun _=> 4*h) (b z) U:=by
     intro z hz
     have g:=(Finset.mem_filter.mp hz).1
     have o:=l z g
     unfold umQ.bias
     simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_sub o]
     have h3:(∑ i,(μ i:ℤ))+β=h*A:=by exact_mod_cast ac
     dsimp[U];push_cast;linarith only[h3]
    have ai: ∀ z∈c,
      normalDefect R BinaryIRSProfile.domain y (b z) w wY ≤
       N_eff+((b z).card-A:ℕ):=by
     intro z hz
     have g:=(Finset.mem_filter.mp hz).1
     have o:=l z g
     rw[Nat.cast_sub o]
     rcases s z g with h1 | h2
     ·linarith
     ·linarith
    have hb: ∀ z∈c,0<umQ.bias (fun _=> 4*h) (b z) U:=fun z hz=> by
     have af:=ab z hz
     have hx:(0:ℤ)≤4*h*((b z).card-A:ℕ):=by positivity
     have aI:(0:ℤ)<β:=by exact_mod_cast aa
     linarith
    have an: ∀ z∈c,2*(β:ℤ)*normalDefect R BinaryIRSProfile.domain y (b z) w wY ≤
      (2*N_eff:ℕ)*umQ.bias (fun _=> 4*h) (b z) U:=by
     intro z hz
     have aE:=ai z hz
     have af:=ab z hz
     have ao:(β:ℤ)≤4*h*N_eff:=by exact_mod_cast ay
     have h1:=mul_le_mul_of_nonneg_left aE (show 0≤2*(β:ℤ) by positivity)
     have h2:=mul_le_mul_of_nonneg_right ao (Nat.cast_nonneg ((b z).card-A))
     have h3:=mul_le_mul_of_nonneg_left af (show 0≤2*(N_eff:ℤ) by positivity)
     push_cast;linarith only[h1,h2,h3]
    have aH:0<N_eff:=by
     have:(0:ℤ)<(A:ℤ)-wY:=by dsimp[A,wY];norm_num
     omega
    have hc:=umQ.uAQD R e wY w q d U E (2*N_eff) n f
     BinaryIRSProfile.domain y hy (fun _=> 4*h) hU
     (u9k.uCeu h q Q β) (by positivity)
     (fun _=> u9k.uCev h q Q β)
     (u9k.uCSH h q d Q β μ (by omega) aa hQ)
     c P b (fun _=> β)
     (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
     (fun z hz=> k z (Finset.mem_filter.mp hz).1)
     (fun _ hz=> (Finset.mem_filter.mp hz).2.2) v
     (fun z hz=> x z (Finset.mem_filter.mp hz).1) hb an
    have aC:c.card*β≤h*(2*N_eff)*E:=by simpa using hc
    have al:10000*c.card≤2*N_eff*E:=by
     apply le_of_mul_le_mul_left (a:=h) ?_ (by omega)
     calc
      h*(10000*c.card)=c.card*(10000*h):=by ring
      _≤c.card*β:=Nat.mul_le_mul_left _ p
      _≤h*(2*N_eff)*E:=aC
      _=h*(2*N_eff*E):=by ring
    have hk:10000*(8*h*Q/β)≤8*Q:=by
     apply le_of_mul_le_mul_left (a:=h) ?_ (by omega)
     calc
      h*(10000*(8*h*Q/β))=(10000*h)*(8*h*Q/β):=by ring
      _≤β*(8*h*Q/β):=Nat.mul_le_mul_right _ p
      _≤8*h*Q:=Nat.mul_div_le _ _
      _=h*(8*Q):=by ring
    have hE:10000*E≤8*N*d+10000*(4*q*h+1):=by
     change 10000*(8*h*Q/β+4*q*h+1)≤_
     rw[Nat.add_assoc,Nat.mul_add]
     exact Nat.add_le_add_right (hk.trans (by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 az)) _
    calc
     10000^2*c.card=10000*(10000*c.card):=by ring
     _≤10000*(2*N_eff*E):=Nat.mul_le_mul_left 10000 al
     _=2*N_eff*(10000*E):=by ring
     _≤2*N_eff*(8*N*d+10000*(4*q*h+1)):=Nat.mul_le_mul_left _ hE
   ·rw[Finset.not_nonempty_iff_eq_empty.mp ad];simp
  have ah:j.card≤N*d:=uAaH R e.ne_zero q d N f
   (by rw[BinaryIRSProfile.card_index];rfl) BinaryIRSProfile.domain y hy S P b k x
  have ar:m.card≤2*R.natDegree*d:=
   uAaF R e (by omega) aA wY w q d n f hF S P k
  have am:S ⊆ c ∪ j ∪ m:=by
   intro z hz
   by_cases ha:b z ⊆ lam BinaryIRSProfile.domain y R
   ·by_cases ag:derivativeAlong R (P z) z=0
    ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ag⟩)
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,ha,ag⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,ha⟩))
  have ak:S.card≤c.card+j.card+m.card:=
   (Finset.card_le_card am).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  nlinarith only[ak,au,ah,ar]
 ·rw[Finset.not_nonempty_iff_eq_empty.mp hS];simp
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uAqF77
  (u₀ u₁:Idx → Fld)(q₀ h_orig h₀ d Δ Δ_prof P₀ M₀ N_eff:ℕ)(bn : 1 ≤ q₀)(bm : 1 ≤ h₀)(bo : 79 ≤ h₀)(aY:P₀ ≤ 1500)(an : 0 < M₀)(aV : Δ_prof ≤ Δ)(a8 : (M₀:ℤ) + P₀ = (A:ℤ) - wY)(aX : (N_eff:ℤ) = (A:ℤ) - wY + Δ)(a2 : 2 * (A - wY) ≤ M₀ * (h₀ + 1))(R:Tri)(o:Irreducible R)(hh : 1 ≤ R.natDegree)(q e:ℕ)(hq : 1 ≤ q)(a1 : 1 ≤ e)(ac : q * R.natDegree = q₀ * h_orig)(af:R.natDegree ≤ h_orig)(ag:WtLE 0 q 1 d R)(hF : 2 * R.natDegree * wd R wY < Fintype.card Fld)(ar : (urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q)).card < A)(l : (e:ℤ) * (2 * (R.natDegree:ℤ) * wd R wY - R.natDegree ^ 2 * wY -
   (∑ i,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ) ^ 2)) ≤
   (e:ℤ) * P₀ * R.natDegree ^ 2 + 2 * (Δ_prof:ℤ) * R.natDegree)(S:Finset Fld)(P:Fld → Fld[X])(c:Fld → Finset Idx)(hP : ∀ z ∈ S,(P z).natDegree ≤ wY)(r : ∀ z ∈ S,triEval R z (P z) = 0)(s : ∀ z ∈ S,A ≤ (c z).card)(ab : ∀ z ∈ S,∀ i,i ∈ c z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)(av : ∀ z ∈ S,ufs u₀ u₁ (c z))(al : ∀ z ∈ S,
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (c z) (wd R wY) wY ≤
    ((c z).card:ℤ) - wY ∨
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (c z) (wd R wY) wY ≤ N_eff)(ak : Δ_prof = 0 ∨ ∀ z ∈ S,
   (Δ_prof:ℤ) ≤ (e:ℤ) * ((wd R wY:ℤ) -
    (∑ i ∈ c z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
    ((c z).card - (A:ℤ))))(m g:ℚ)(aG : (2 * (h₀:ℚ) - 1) + (((N - wY:ℕ) : ℚ) / ((A - wY:ℕ) : ℚ)) *
   (1 + (2 * (wY:ℚ) - 1) * (2 * (h₀:ℚ) - 1) + 2 * ((h₀ - (2 * wY + 1) : ℕ) : ℚ)) ≤ m)(ap : (1:ℚ) ≤ m)(aO : ((2 * N_eff * 2003000 * 4:ℕ) : ℚ) / (M₀:ℚ) + (N:ℚ) ≤ m)(aa : (q₀:ℚ) * ((((N - wY:ℕ) : ℚ) / ((A - wY:ℕ) : ℚ)) + ((N - wY - 1:ℕ) : ℚ)) ≤ g)(aP : ((2 * N_eff * 2003000 * (2 * q₀ + 2) : ℕ) : ℚ) / (M₀:ℚ) ≤ g) :
  (S.card:ℚ) ≤ m * (d:ℚ) + 4 * (h_orig:ℚ) * (d:ℚ) + g * (h_orig:ℚ):=by
 classical
 generalize bb:R.natDegree = h
 induction h using Nat.strong_induction_on generalizing R q e S P c with
 | ind h ih =>
  subst bb
  by_cases ao:R.natDegree ≤ h₀
  · have hH : ∀ j a,((R.coeff j).coeff a).natDegree ≤ d :=
     uwg R q d ag
    have a4:=un4 u₀ u₁ q hq R R.natDegree d o.ne_zero le_rfl hH
     S P c hP r s (fun z hz i hi=>(ab z hz i).mp hi) av
    have aJ : max (d:ℚ) (uhQ q R.natDegree d) ≤
      m * (d:ℚ) + 4 * (h_orig:ℚ) * (d:ℚ) + g * (h_orig:ℚ):=by
     apply max_le
     · have h1 : (0:ℚ) ≤ 4 * (h_orig:ℚ) * (d:ℚ):=by positivity
       have h2 : (0:ℚ) ≤ g * (h_orig:ℚ):=by
        have : (0:ℚ) ≤ g:=le_trans (by positivity) aa
        positivity
       nlinarith only[ap,h1,h2,show (0:ℚ) ≤ (d:ℚ) by positivity]
     · unfold uhQ
       dsimp only
       have w : (q:ℚ) * (R.natDegree:ℚ) = (q₀:ℚ) * (h_orig:ℚ):=by exact_mod_cast ac
       have aq : (R.natDegree:ℚ) ≤ (h₀:ℚ):=by exact_mod_cast ao
       have aM : ((R.natDegree - (2 * wY + 1) : ℕ) : ℚ) ≤ ((h₀ - (2 * wY + 1) : ℕ) : ℚ):=by
        exact_mod_cast Nat.sub_le_sub_right ao (2 * wY + 1)
       have aD : (0:ℚ) ≤ ((N - wY:ℕ) : ℚ) / ((A - wY:ℕ) : ℚ):=by positivity
       have aN : (1:ℚ) ≤ 2 * (wY:ℚ) - 1:=by dsimp [wY];norm_num
       have aL : 1 + (2 * (wY:ℚ) - 1) * (2 * (R.natDegree:ℚ) - 1) +
         2 * ((R.natDegree - (2 * wY + 1) : ℕ) : ℚ) ≤
         1 + (2 * (wY:ℚ) - 1) * (2 * (h₀:ℚ) - 1) + 2 * ((h₀ - (2 * wY + 1) : ℕ) : ℚ):=by
        nlinarith only[aq,aM,aN]
       have v : (0:ℚ) ≤ (d:ℚ):=Nat.cast_nonneg d
       have ae : (0:ℚ) ≤ (h_orig:ℚ):=Nat.cast_nonneg h_orig
       have aU:=mul_le_mul_of_nonneg_left aL (mul_nonneg aD v)
       rw [w,mul_right_comm (q:ℚ) ((N - wY - 1:ℕ) : ℚ) (R.natDegree:ℚ),w]
       nlinarith only[aG,aa,aq,aU,v,ae,
        show (0:ℚ) ≤ 4 * (h_orig:ℚ) * (d:ℚ) by positivity]
    exact a4.trans aJ
  · have a5 : h₀ + 1 ≤ R.natDegree:=by omega
    by_cases hY:Polynomial.derivative R = 0
    · by_cases hX : unf.dXPoly R = 0
      · let T:=twistPoly R
        have n : frobLift T = R:=uATd R hY hX
        have x:Irreducible T:=uAha R o hY hX
        have aw:R.natDegree = T.natDegree * 2:=by rw [←n,uAGc]
        have aZ : 1 ≤ T.natDegree:=by omega
        have a3:T.natDegree < R.natDegree:=by omega
        have ad : wd R wY = 2 * wd T wY:=by
         rw [←n,uAmJ T x.ne_zero wY]
        let k:=S.image (sqrtF:Fld → Fld)
        let y:Fld → Fld[X]:=fun t=>P (t ^ 2)
        let b:Fld → Finset Idx:=fun t=>c (t ^ 2)
        have f : ∀ t ∈ k,t ^ 2 ∈ S:=by
         intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
        have aR : k.card = S.card:=Finset.card_image_of_injective S uAmT
        have bi:WtLE 0 (2 * q) 1 d T:=uAjY T q d (by rwa [n])
        have a7 : 2 * T.natDegree * wd T wY < Fintype.card Fld :=
         (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
        have ax : ∀ i,Polynomial.expand Fld 2 (linePow u₀ u₁ q i) = linePow u₀ u₁ (2 * q) i :=
         uATN u₀ u₁ q
        have hm : ∀ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) =
          2 * lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i):=by
         intro i;rw [←n,uAUg T x.ne_zero,ax]
        have aT : (urs.fullLines T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q))).card < A:=by
         have aS : urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ q) =
           urs.fullLines T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q)):=by
          rw [←n,uAoL.uAv1 T x.ne_zero]
          simp only[ax]
         exact aS ▸ ar
        have aC : ((2 * e:ℕ) : ℤ) * (2 * (T.natDegree:ℤ) * wd T wY - T.natDegree ^ 2 * wY -
          (∑ i,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) : ℤ) ^ 2)) ≤
          ((2 * e:ℕ) : ℤ) * P₀ * T.natDegree ^ 2 + 2 * (Δ_prof:ℤ) * T.natDegree:=by
         rw [aw,ad] at l
         simp_rw [hm,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at l
         rw [←Finset.mul_sum] at l
         push_cast at l ⊢
         linarith only[l]
        have aH : ∀ t ∈ k,triEval T t (y t) = 0:=by
         intro t ht
         have hc:=r _ (f t ht)
         rw [←n] at hc
         exact eq_zero_of_pow_eq_zero ((uAm2 T t (y t)).symm.trans hc)
        have aI : ∀ t ∈ k,∀ i,i ∈ b t ↔
          (y t).eval (BinaryIRSProfile.domain i) = u₀ i + t ^ (2 * q) * u₁ i:=by
         intro t ht i
         have bd:=ab _ (f t ht) i
         rwa [show (t ^ 2) ^ q = t ^ (2 * q) by rw [←pow_mul]] at bd
        have aE : ∀ t ∈ k,
          normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q)) (b t) (wd T wY) wY ≤
           ((b t).card:ℤ) - wY ∨
          normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q)) (b t) (wd T wY) wY ≤ N_eff:=by
         intro t ht
         have bh:=f t ht
         let p:ℤ:=∑ i ∈ b t,((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) - 1:ℕ) : ℤ)
         let ai:ℤ:=∑ i ∈ b t,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) - 1:ℕ) : ℤ)
         have bk : ai ≤ 2 * p + (b t).card:=by
          have bf : ∀ i ∈ b t,
            ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) - 1:ℕ) : ℤ) ≤
            2 * ((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) - 1:ℕ) : ℤ) + 1:=by
           intro i _;rw [hm i];omega
          calc
           ai ≤ ∑ i ∈ b t,(2 * ((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) - 1:ℕ) : ℤ) + 1) :=
             Finset.sum_le_sum bf
           _ = 2 * p + (b t).card:=by
             rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
         by_cases bl : (wd T wY:ℤ) - p ≤ (b t).card
         · left;change (wd T wY:ℤ) - wY - p ≤ _;linarith
         · have am : normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2 * q)) (b t) (wd T wY) wY ≤
            normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (c (t ^ 2)) (wd R wY) wY:=by
            change (wd T wY:ℤ) - wY - p ≤ (wd R wY:ℤ) - wY - ai
            have aA : (wd R wY:ℤ) = 2 * (wd T wY:ℤ):=by exact_mod_cast ad
            linarith
           rcases al (t ^ 2) bh with h1 | h2
           · left;exact am.trans h1
           · right;exact am.trans h2
        have aB : Δ_prof = 0 ∨ ∀ t ∈ k,
          (Δ_prof:ℤ) ≤ ((2 * e:ℕ) : ℤ) * ((wd T wY:ℤ) -
           (∑ i ∈ b t,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) : ℤ)) +
           ((b t).card - (A:ℤ))):=by
         rcases ak with rfl | hld
         · exact Or.inl rfl
         · right;intro t ht
           have ah:=hld (t ^ 2) (f t ht)
           have aA : (wd R wY:ℤ) = 2 * (wd T wY:ℤ):=by exact_mod_cast ad
           have bg : (∑ i ∈ b t,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) =
             2 * (∑ i ∈ b t,(lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2 * q) i) : ℤ)):=by
            simp_rw [hm,Nat.cast_mul,Nat.cast_ofNat];rw [←Finset.mul_sum]
           have a0 : (0:ℤ) ≤ ((b t).card:ℤ) - A:=by
            have : (A:ℤ) ≤ (b t).card:=by exact_mod_cast s _ (f t ht)
            linarith
           have aK : (0:ℤ) ≤ e:=Nat.cast_nonneg e
           change (Δ_prof:ℤ) ≤ (e:ℤ) * ((wd R wY:ℤ) -
             (∑ i ∈ b t,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
             ((b t).card - (A:ℤ))) at ah
           rw [aA,bg] at ah
           push_cast
           nlinarith only[ah,a0,aK]
        have ba:=ih T.natDegree a3 T x aZ (2 * q) (2 * e) (by omega) (by omega)
         (by rw [←ac,aw];ring) (by omega) bi a7 aT aC
         k y b (fun t ht=>hP _ (f t ht)) aH (fun t ht=>s _ (f t ht))
         aI (fun t ht=>av _ (f t ht)) aE aB rfl
        rwa [aR] at ba
      · have hc:=unf.uAaG R o (by omega) hY hX (wd R wY)
         (uoN.u32 R wY) hF S P r
        have bj:=uAQ1.uAnb R o.ne_zero q d (by omega) ag
        have hm:S.card ≤ 4 * h_orig * d:=by nlinarith only[hc,bj,af]
        have h1 : (0:ℚ) ≤ m * (d:ℚ):=mul_nonneg (le_trans (by norm_num) ap) (Nat.cast_nonneg _)
        have h2 : (0:ℚ) ≤ g * (h_orig:ℚ):=mul_nonneg (le_trans (by positivity) aa) (Nat.cast_nonneg _)
        have be : (S.card:ℚ) ≤ 4 * (h_orig:ℚ) * (d:ℚ):=by exact_mod_cast hm
        linarith only[be,h1,h2]
    · have bc : 2 ≤ R.natDegree:=by omega
      have aW : 2 * (A - wY) ≤ M₀ * R.natDegree:=a2.trans (Nat.mul_le_mul_left M₀ a5)
      have hc:=uDiz77 R o bc hY (wd R wY) q d Δ Δ_prof e P₀ M₀ N_eff
       (by omega) aY (by omega) a1 aV le_rfl ag hF (linePow u₀ u₁ q) (ugF u₀ u₁ q)
       a8 an aX aW l ar S P c hP r s
       (fun z hz i=>by rw [udz];exact ab z hz i) al ak
      have au : (0:ℚ) < (M₀:ℚ):=by exact_mod_cast an
      have aj : (M₀:ℚ) * (S.card:ℚ) ≤
        (2 * N_eff * 2003000:ℕ) * (4 * (d:ℚ) + 2 * (q:ℚ) * (R.natDegree:ℚ) + 2) +
        (M₀:ℚ) * ((N:ℚ) * (d:ℚ) + 2 * (R.natDegree:ℚ) * (d:ℚ)):=by
       have az : ((M₀ * S.card:ℕ) : ℚ) ≤
         ((2 * N_eff * 2003000 * (4 * d + 2 * q * R.natDegree + 2) + M₀ * (N * d + 2 * R.natDegree * d) : ℕ) : ℚ):=by
        exact_mod_cast hc
       push_cast at az ⊢;linarith only[az]
      have w : (q:ℚ) * (R.natDegree:ℚ) = (q₀:ℚ) * (h_orig:ℚ):=by exact_mod_cast ac
      have aF : (1:ℚ) ≤ (h_orig:ℚ):=by exact_mod_cast (le_trans hh af)
      have aQ : (R.natDegree:ℚ) ≤ (h_orig:ℚ):=by exact_mod_cast af
      have a6 : (S.card:ℚ) ≤
        (((2 * N_eff * 2003000 * 4:ℕ) : ℚ) / (M₀:ℚ) + (N:ℚ)) * (d:ℚ) +
        2 * (R.natDegree:ℚ) * (d:ℚ) +
        (((2 * N_eff * 2003000 * (2 * q₀ + 2) : ℕ) : ℚ) / (M₀:ℚ)) * (h_orig:ℚ):=by
       refine le_of_mul_le_mul_left ?_ au
       have a9 : (0:ℚ) ≤ 2 * ((2 * N_eff * 2003000:ℕ) : ℚ):=by positivity
       have ay:=mul_le_mul_of_nonneg_left aF a9
       field_simp [au.ne']
       push_cast at aj ay ⊢
       rw [mul_assoc (2:ℚ) (q:ℚ) (R.natDegree:ℚ),w] at aj
       linarith only[aj,ay]
      have v : (0:ℚ) ≤ (d:ℚ):=Nat.cast_nonneg d
      have ae : (0:ℚ) ≤ (h_orig:ℚ):=Nat.cast_nonneg h_orig
      nlinarith only[a6,aO,aP,aQ,v,ae]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uBXW
  (u₀ u₁:Idx→Fld)(q₀ h_orig h₀ d Δ N_eff:ℕ)(a5:1≤q₀)(a4:1≤h₀)(aK:(N_eff:ℤ)=(A:ℤ)-wY+Δ)(R:Tri)(m:Irreducible R)(hh:1≤R.natDegree)(q:ℕ)(hq:1≤q)(y:q*R.natDegree=q₀*h_orig)(ac:R.natDegree≤h_orig)(ad:WtLE 0 q 1 d R)(hF:2*R.natDegree*wd R wY<Fintype.card Fld)(ag:10000*R.natDegree≤R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))(S:Finset Fld)(P:Fld→Fld[X])(c:Fld→Finset Idx)(hP: ∀ z∈S,(P z).natDegree≤wY)(o: ∀ z∈S,triEval R z (P z)=0)(aa: ∀ z∈S,A≤(c z).card)(x: ∀ z∈S,∀ i∈c z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(an: ∀ z∈S,ufs u₀ u₁ (c z))(ah: ∀ z∈S,
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (c z) (wd R wY) wY ≤
    ((c z).card:ℤ)-wY ∨
   normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (c z) (wd R wY) wY≤N_eff)(e f:ℚ)(aw:(2*(h₀:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ))≤e)(al:(1:ℚ)≤e)(aD:((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)≤e)(w:(q₀:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))≤f)(aE:((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ)≤f):
  (S.card:ℚ)≤e*(d:ℚ)+4*(h_orig:ℚ)*(d:ℚ)+f*(h_orig:ℚ):=by
 classical
 generalize aV:R.natDegree=h
 induction h using Nat.strong_induction_on generalizing R q S P c with
 | ind h ih=>
  subst aV
  by_cases ak:R.natDegree≤h₀
  ·have hH: ∀ j a,((R.coeff j).coeff a).natDegree≤d:=
    uwg R q d ad
   have aO:=un4 u₀ u₁ q hq R R.natDegree d m.ne_zero le_rfl hH
    S P c hP o aa x an
   have az:max (d:ℚ) (uhQ q R.natDegree d) ≤
     e*(d:ℚ)+4*(h_orig:ℚ)*(d:ℚ)+f*(h_orig:ℚ):=by
    apply max_le
    ·have h1:(0:ℚ)≤4*(h_orig:ℚ)*(d:ℚ):=by positivity
     have h2:(0:ℚ)≤f*(h_orig:ℚ):=mul_nonneg (le_trans (by positivity) w) (Nat.cast_nonneg _)
     nlinarith only[al,h1,h2,show (0:ℚ)≤(d:ℚ) by positivity]
    ·unfold uhQ
     dsimp only
     have r:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(h_orig:ℚ):=by exact_mod_cast y
     have am:(R.natDegree:ℚ)≤(h₀:ℚ):=by exact_mod_cast ak
     have aB:((R.natDegree-(2*wY+1):ℕ):ℚ)≤((h₀-(2*wY+1):ℕ):ℚ):=by
      exact_mod_cast Nat.sub_le_sub_right ak (2*wY+1)
     have ar:(0:ℚ)≤((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
     have aC:(1:ℚ)≤2*(wY:ℚ)-1:=by dsimp[wY];norm_num
     have aA:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
       2*((R.natDegree-(2*wY+1):ℕ):ℚ) ≤
       1+(2*(wY:ℚ)-1)*(2*(h₀:ℚ)-1)+2*((h₀-(2*wY+1):ℕ):ℚ):=by
      nlinarith only[am,aB,aC]
     have p:(0:ℚ)≤(d:ℚ):=Nat.cast_nonneg d
     have ab:(0:ℚ)≤(h_orig:ℚ):=Nat.cast_nonneg h_orig
     have aI:=mul_le_mul_of_nonneg_left aA (mul_nonneg ar p)
     rw[r,mul_right_comm (q:ℚ) ((N-wY-1:ℕ):ℚ) (R.natDegree:ℚ),r]
     nlinarith only[aw,w,am,aI,p,ab,
      show (0:ℚ)≤4*(h_orig:ℚ)*(d:ℚ) by positivity]
   exact aO.trans az
  ·by_cases v:Polynomial.derivative R=0
   ·by_cases hX:unf.dXPoly R=0
    ·let T:=twistPoly R
     have l:frobLift T=R:=uATd R v hX
     have af:Irreducible T:=uAha R m v hX
     have ao:R.natDegree=T.natDegree*2:=by rw[← l,uAGc]
     have aL:1≤T.natDegree:=by omega
     have aN:T.natDegree<R.natDegree:=by omega
     have aH:wd R wY=2*wd T wY:=by
      rw[← l,uAmJ T af.ne_zero wY]
     let k:=S.image (sqrtF:Fld→Fld)
     let s:Fld→Fld[X]:=fun t=> P (t^2)
     let b:Fld→Finset Idx:=fun t=> c (t^2)
     have g: ∀ t∈k,t^2∈S:=by
      intro t ht;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht;simpa using hz
     have aG:k.card=S.card:=Finset.card_image_of_injective S uAmT
     have a0:WtLE 0 (2*q) 1 d T:=uAjY T q d (by rwa [l])
     have aS:2*T.natDegree*wd T wY<Fintype.card Fld:=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)).trans_lt hF
     have aQ: ∀ i,Polynomial.expand Fld 2 (linePow u₀ u₁ q i)=linePow u₀ u₁ (2*q) i:=
      uATN u₀ u₁ q
     have hm: ∀ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) =
       2*lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
      intro i;rw[← l,uAUg T af.ne_zero,aQ]
     have aR:10000*T.natDegree≤T.natDegree*A -
       ∑ i,lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i):=by
      simp_rw[hm] at ag
      rw[← Finset.mul_sum,ao,show T.natDegree*2*A=2*(T.natDegree*A) by ring,
       ← Nat.mul_sub_left_distrib] at ag
      omega
     have ax: ∀ t∈k,triEval T t (s t)=0:=by
      intro t ht;have hc:=o _ (g t ht);rw[← l] at hc
      exact eq_zero_of_pow_eq_zero ((uAm2 T t (s t)).symm.trans hc)
     have ay: ∀ t∈k,∀ i∈b t,
       (s t).eval (BinaryIRSProfile.domain i)=u₀ i+t^(2*q)*u₁ i:=by
      intro t ht i hi
      have aW:=x _ (g t ht) i hi
      rwa [show (t^2)^q=t^(2*q) by rw[← pow_mul]] at aW
     have au: ∀ t∈k,
       normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (b t) (wd T wY) wY ≤
        ((b t).card:ℤ)-wY ∨
       normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (b t) (wd T wY) wY≤N_eff:=by
      intro t ht
      have aZ:=g t ht
      let n:ℤ:=∑ i∈b t,((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)
      let ae:ℤ:=∑ i∈b t,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ)
      have a2:ae≤2*n+(b t).card:=by
       have aY: ∀ i∈b t,
         ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)-1:ℕ):ℤ) ≤
         2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1:=by
        intro i _;rw[hm i];omega
       calc
        ae ≤ ∑ i∈b t,(2*((lineOrd T (BinaryIRSProfile.domain i) (linePow u₀ u₁ (2*q) i)-1:ℕ):ℤ)+1):=
          Finset.sum_le_sum aY
        _=2*n+(b t).card:=by
          rw[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
      by_cases a3:(wd T wY:ℤ)-n≤(b t).card
      ·left;change (wd T wY:ℤ)-wY-n≤_;linarith
      ·have ai:normalDefect T BinaryIRSProfile.domain (linePow u₀ u₁ (2*q)) (b t) (wd T wY) wY ≤
         normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ q) (c (t^2)) (wd R wY) wY:=by
        change (wd T wY:ℤ)-wY-n≤(wd R wY:ℤ)-wY-ae
        have a6:(wd R wY:ℤ)=2*(wd T wY:ℤ):=by exact_mod_cast aH
        linarith
       rcases ah (t^2) aZ with h1 | h2
       ·left;exact ai.trans h1
       ·right;exact ai.trans h2
     have aU:=ih T.natDegree aN T af aL (2*q) (by omega)
      (by rw[← y,ao];ring) (by omega) a0 aS aR
      k s b (fun t ht=> hP _ (g t ht)) ax (fun t ht=> aa _ (g t ht))
      ay (fun t ht=> an _ (g t ht)) au rfl
     rwa [aG] at aU
    ·have hc:=unf.uAaG R m (by omega) v hX (wd R wY)
      (uoN.u32 R wY) hF S P o
     have a1:=uAQ1.uAnb R m.ne_zero q d (by omega) ad
     have hm:S.card≤4*h_orig*d:=by nlinarith only[hc,a1,ac]
     have h1:(0:ℚ)≤e*(d:ℚ):=mul_nonneg (le_trans (by norm_num) al) (Nat.cast_nonneg _)
     have h2:(0:ℚ)≤f*(h_orig:ℚ):=mul_nonneg (le_trans (by positivity) w) (Nat.cast_nonneg _)
     have aX:(S.card:ℚ)≤4*(h_orig:ℚ)*(d:ℚ):=by exact_mod_cast hm
     linarith only[aX,h1,h2]
   ·let β:=R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
    have aJ:0<β:=by dsimp[β];omega
    have aM:(∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))+β=R.natDegree*A:=by
     dsimp[β] at aJ ⊢;omega
    have hc:=uBWa R m hh v (wd R wY) q d Δ N_eff β (by omega) le_rfl ad hF
     aK ag (linePow u₀ u₁ q) (ugF u₀ u₁ q) aM S P c hP o aa
     (fun z hz i hi=> by rw[udz];exact x z hz i hi) ah
    have aq:(10000^2:ℚ)*(S.card:ℚ) ≤
      (2*N_eff:ℕ)*(8*(N:ℚ)*(d:ℚ)+10000*(4*(q:ℚ)*(R.natDegree:ℚ)+1)) +
      (10000^2:ℚ)*((N:ℚ)*(d:ℚ)+2*(R.natDegree:ℚ)*(d:ℚ)):=by
     have ap:((10000^2*S.card:ℕ):ℚ) ≤
       ((2*N_eff*(8*N*d+10000*(4*q*R.natDegree+1)) +
        10000^2*(N*d+2*R.natDegree*d):ℕ):ℚ):=by exact_mod_cast hc
     push_cast at ap ⊢;linarith only[ap]
    have r:(q:ℚ)*(R.natDegree:ℚ)=(q₀:ℚ)*(h_orig:ℚ):=by exact_mod_cast y
    have av:(1:ℚ)≤(h_orig:ℚ):=by exact_mod_cast (le_trans hh ac)
    have aF:(R.natDegree:ℚ)≤(h_orig:ℚ):=by exact_mod_cast ac
    have aP:(S.card:ℚ) ≤
      (((16*N_eff*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ))*(d:ℚ) +
      2*(R.natDegree:ℚ)*(d:ℚ) +
      (((2*N_eff*(4*q₀+1):ℕ):ℚ)/(10000:ℚ))*(h_orig:ℚ):=by
     have aj:(0:ℚ)<(10000^2:ℚ):=by norm_num
     refine le_of_mul_le_mul_left ?_ aj
     have aT:(0:ℚ)≤(N_eff:ℚ):=Nat.cast_nonneg N_eff
     field_simp[aj.ne']
     push_cast at aq ⊢
     nlinarith only[aq,r,av,aT]
    have p:(0:ℚ)≤(d:ℚ):=Nat.cast_nonneg d
    have ab:(0:ℚ)≤(h_orig:ℚ):=Nat.cast_nonneg h_orig
    nlinarith only[aP,aD,aE,aF,p,ab]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uBXP (Φ:Tri)(c:Φ≠0)(H:ℕ)(d: ∀ j a,((Φ.coeff j).coeff a).natDegree≤H)(S:Finset Fld):
  (caseY0 Φ S).card≤H:=by
 classical
 have f:Φ.coeff Φ.natDegree≠0:=leadingCoeff_ne_zero.mpr c
 let j:=Φ.natDegree
 let a:=(Φ.coeff j).natDegree
 have ha:(Φ.coeff j).coeff a≠0:=leadingCoeff_ne_zero.mpr f
 have b:caseY0 Φ S ⊆ ((Φ.coeff j).coeff a).roots.toFinset:=by
  intro z hz
  rw[caseY0,Finset.mem_filter] at hz
  rw[Multiset.mem_toFinset,mem_roots ha,IsRoot.def]
  have e:=congrArg (fun p:Polynomial (Polynomial Fld)=> (p.coeff j).coeff a) hz.2
  simpa [specializeZ] using e
 calc
  (caseY0 Φ S).card≤((Φ.coeff j).coeff a).roots.toFinset.card:=Finset.card_le_card b
  _≤((Φ.coeff j).coeff a).roots.card:=Multiset.toFinset_card_le _
  _≤((Φ.coeff j).coeff a).natDegree:=card_roots' _
  _≤H:=d j a
lemma uD1y (R:Tri)(c:ℕ):WtLE 0 c 1 (yzd R c) R:=by
 intro a b l hl;have d:R.coeff b≠0:=fun h=> hl (by simp[c3,h])
 have e:(R.coeff b).coeff a≠0:=fun h=> hl (by simp[c3,h])
 have h1:l≤((R.coeff b).coeff a).natDegree:=le_natDegree_of_ne_zero (by simpa [c3] using hl)
 have h2:((R.coeff b).coeff a).natDegree≤Polynomial.Bivariate.degreeX (R.coeff b):=
  Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a
 have h3:=ucT.YZ.ukg R c b d;omega
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uBfn
  (Φ R:Tri)(f:Φ≠0)(j:R∈factors Φ)(b:ℕ)(u₀ u₁:Idx→Fld)(m Δ_max:ℕ)(S:Finset Fld)(P:Fld→Fld[X])(Az:Fld→Finset Idx)(hP: ∀ z∈S,(P z).natDegree≤wY)(x: ∀ z∈S,A≤(Az z).card)(q: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^b*u₁ i)(s: ∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(A:ℤ))≤Δ_max)(ah: ∀ a Q'',Φ=R^a*Q'' → ¬ R∣Q''→a≤2*m):
  ∀ z∈caseSingle Φ S P R,
   ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ)) +
    ((Az z).card-(A:ℤ))≤Δ_max:=by
 classical
 intro z hz;rw[caseSingle,Finset.mem_filter] at hz;obtain ⟨hzS,_,hRz,hsingle⟩:=hz
 have g:Irreducible R:=
  (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp j)).irreducible
 obtain ⟨a,Q'',hndvd,hΦeq⟩:=WfDvdMonoid.max_power_factor (α:=Tri) f g;have d:R≠0:=g.ne_zero;have c:Q''≠0:=by rintro rfl;exact f (by rw[hΦeq,mul_zero])
 have w:1≤a:=by
  by_contra h0;have ag:a=0:=by omega
  subst ag;rw[pow_zero,one_mul] at hΦeq
  exact hndvd (hΦeq ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp j))
 have v:a≤2*m:=ah a Q'' hΦeq hndvd
 have o:triEval Q'' z (P z)≠0:=by
  intro h0;obtain ⟨R',hR'mem,hR'0⟩:=uAud Q'' c z (P z) h0
  have p:Irreducible R':=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R' hR'mem).irreducible
  have h:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri) hR'mem
  obtain ⟨q',hq'mem,hR'q'⟩:=UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (α:=Tri)
   f p (hΦeq ▸ dvd_mul_of_dvd_right h (R^a))
  have af:triEval q' z (P z)=0:=by
   obtain ⟨u,hu⟩:=hR'q';rw[← hu];exact (uiw.u89 z (P z) R' u).trans (by rw[hR'0,zero_mul])
  have ae:=hsingle q' (Multiset.mem_toFinset.mpr hq'mem) af;subst ae;exact hndvd (hR'q'.symm.dvd.trans h)
 have y: ∀ i∈Az z,
   lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i) ≤
    (triEval Q'' z (P z)).rootMultiplicity (BinaryIRSProfile.domain i):=fun i hi=>
  uAF2 Q'' (BinaryIRSProfile.domain i) z (linePow u₀ u₁ b i) (P z) _
   ((ordGE_iff c _ _ _).mpr le_rfl) (by rw[udz];exact q z hzS i hi) o
 have l: ∑ i∈Az z,lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)≤wd Q'' wY:=
  (Finset.sum_le_sum y).trans ((uzU _ _ (Az z)).trans
   (uA9S Q'' z (P z) wY (hP z hzS)))
 have r:wd Φ wY=a*wd R wY+wd Q'' wY:=by
  rw[hΦeq,ucT.Weighted.uwM _ _ _ (pow_ne_zero a d) c,
   uAnY R d]
 have k: ∀ i,lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i) =
   a*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i) +
    lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):=by
  intro i;rw[hΦeq,u7g (pow_ne_zero a d) c,uAF7 d]
 have e:=s z hzS
 simp_rw[k,Nat.cast_add,Nat.cast_mul] at e
 rw[Finset.sum_add_distrib,← Finset.mul_sum] at e;have ai:(wd Φ wY:ℤ)=a*wd R wY+wd Q'' wY:=by exact_mod_cast r
 have t:(∑ i∈Az z,(lineOrd Q'' (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ))≤wd Q'' wY:=by
  exact_mod_cast l
 have n:(A:ℤ)≤(Az z).card:=by exact_mod_cast x z hzS
 have ac:(1:ℤ)≤a:=by exact_mod_cast w
 have ad:(a:ℤ)≤2*m:=by exact_mod_cast v
 have aa:(a:ℤ)*(((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ)) +
   ((Az z).card-(A:ℤ)))≤Δ_max:=by
  nlinarith only[e,ai,t,n,ad]
 have ab:(0:ℤ)≤Δ_max:=Nat.cast_nonneg Δ_max;nlinarith only[aa,ac,ab]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`,generalized to arbitrary `q₀ ∈ {1,2}`,
agreement threshold `A = 1476660`,and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`),eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `4 d + 2 q h + 2` (saving 60% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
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
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
lemma uAz3
  (u₀ u₁:Idx→Fld)(b:ℕ)(ai:b=1∨b=2)(Φ:Tri)(B H W_Φ m Δ_max:ℕ)(w:Φ≠0)(hB:Φ.natDegree≤B)(hH: ∀ j a,((Φ.coeff j).coeff a).natDegree≤H)(b3:wd Φ wY≤W_Φ)(a1:2*B*W_Φ<Fintype.card Fld)(aY:(4*W_Φ/wY+B)*(4*W_Φ)<Fintype.card Fld)(S:Finset Fld)(P:Fld→Fld[X])(Az:Fld→Finset Idx)(y: ∀ z∈S,(P z).natDegree≤wY)(bA: ∀ z∈S,triEval Φ z (P z)=0)(ac: ∀ z∈S,A≤(Az z).card)(x: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^b*u₁ i)(al: ∀ z∈S,ufs u₀ u₁ (Az z))(bI: ∀ z∈S,
   (wd Φ wY:ℤ)-(∑ i∈Az z,(lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ)) +
    (2*m:ℤ)*((Az z).card-(A:ℤ))≤Δ_max)(d c n ad v r:ℕ)(aB:1≤d)(aS:1≤c)(aN:0<v)(br:B≤2*m*(d+1))(cv:A+4*Δ_max+1≤4*(d+1)*wY)(aX:4*B≤c)(aT:(4*W_Φ/wY)*(8*N)≤c*n)(bO:8*(wY:ℤ)*n*(d+1:ℤ)^2 +
   16*(wY:ℤ)*((A:ℤ)-wY+10000)*(d+1:ℤ)+((wY:ℤ)+2)^2 ≤
   64*(wY:ℤ)*ad*(d+1:ℤ)^2)(a5:(v:ℤ)+ad=(A:ℤ)-wY)(ao:(r:ℤ)=(A:ℤ)-wY+Δ_max)(h k:ℚ)(ch:79≤d ∧ ad≤1500 ∧
   (2*(A-wY)≤v*(d+1) ∧
    (2*(d:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
     (1+(2*(wY:ℚ)-1)*(2*(d:ℚ)-1)+2*((d-(2*wY+1):ℕ):ℚ)) +
     ((max (4*W_Φ/wY) (4*B):ℕ):ℚ)≤h ∧
    (1:ℚ)+((max (4*W_Φ/wY) (4*B):ℕ):ℚ)≤h ∧
    ((2*r*2003000*4:ℕ):ℚ)/(v:ℚ)+(N:ℚ)+((max (4*W_Φ/wY) (4*B):ℕ):ℚ)≤h ∧
    (b:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ)) +
     (b:ℚ)*((c:ℚ)+(4*W_Φ/wY:ℕ))≤k ∧
    ((2*r*2003000*(2*b+2):ℕ):ℚ)/(v:ℚ)+(b:ℚ)*((c:ℚ)+(4*W_Φ/wY:ℕ))≤k))(au:(2*(d:ℚ)-1)+(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   (1+(2*(wY:ℚ)-1)*(2*(d:ℚ)-1)+2*((d-(2*wY+1):ℕ):ℚ))≤h)(a7:(208984:ℚ)≤h)(aM:((2*r*2003000*4:ℕ):ℚ)/(v:ℚ)+(N:ℚ)≤h)(bs:((16*r*N:ℕ):ℚ)/(10000^2:ℚ)+(N:ℚ)≤h)(bd:(b:ℚ)*((c:ℚ)+(4*W_Φ/wY:ℕ))≤k)(ab:(b:ℚ)*((((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))+((N-wY-1:ℕ):ℚ))≤k)(bv:((2*r*2003000*(2*b+2):ℕ):ℚ)/(v:ℚ)≤k)(bu:((2*r*(4*b+1):ℕ):ℚ)/(10000:ℚ)≤k):
  let aW:ℚ:=(H:ℚ)+(b:ℚ)*(B:ℚ)
  (S.card:ℚ)≤h*aW +
   (max (4*W_Φ/wY:ℕ) (4*B)+B:ℚ)*aW+k*(B:ℚ)+(H:ℚ):=by
 classical
 have aa:1≤b:=by rcases ai with rfl | rfl<;>omega
 have ag:(1:ℚ)≤h:=le_trans (by norm_num) a7
 have bz:=uBXV Φ w S P bA
 have ci:=uBXP Φ w H hH S
 have aV:yzd Φ b≤H+b*B:=by
  unfold ucT.YZ.uiM
  apply Finset.sup_le
  intro j hj
  have co:j≤B:=(Polynomial.le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans hB
  have cx:Polynomial.Bivariate.degreeX (Φ.coeff j)≤H:=by
   unfold Polynomial.Bivariate.degreeX
   apply Finset.sup_le;intro a _;exact hH j a
  have cy:=Nat.mul_le_mul_left b co
  omega
 have bp:yzd Φ 1≤H+b*B:=by
  have am:yzd Φ 1≤yzd Φ b:=by
   change Φ.support.sup _≤yzd Φ b
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (Φ.coeff j)+1*j
     ≤ Polynomial.Bivariate.degreeX (Φ.coeff j)+b*j:=by rcases ai with rfl | rfl<;>omega
    _≤yzd Φ b:=ucT.YZ.ukg Φ b j (mem_support_iff.mp hj)
  exact am.trans aV
 have bX:(casePair Φ S P).card≤B*(H+b*B):=by
  have cc:2*Φ.natDegree*wd Φ wY<Fintype.card Fld:=
   (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB) b3).trans_lt a1
  exact (uoN.uBXO Φ w wY cc S P).trans
   (Nat.mul_le_mul hB bp)
 let g:ℕ:=max (4*W_Φ/wY) (4*B)
 have b7: ∀ R∈factors Φ,
   ((caseSingle Φ S P R).card:ℚ) ≤
    h*(yzd R b:ℚ)+(g:ℚ)*(yzd R b:ℚ)+k*(R.natDegree:ℚ):=by
  intro R hR
  have s:Irreducible R:=
   (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R (Multiset.mem_toFinset.mp hR)).irreducible
  have aq:R≠0:=s.ne_zero
  have a2:R∣Φ:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hR)
  by_cases bV:R.natDegree=0
  ·rw[uBXf Φ S P R hR bV];simp
   have:(0:ℚ)≤h:=le_trans (by norm_num) ag
   have:(0:ℚ)≤k:=le_trans (by positivity) ab
   positivity
  have t:1≤R.natDegree:=by omega
  have ah:R.natDegree≤B:=(Polynomial.natDegree_le_of_dvd a2 w).trans hB
  have ax:wd R wY≤W_Φ:=by
   obtain ⟨C,hC⟩:=a2
   have hC0:C≠0:=by rintro rfl;exact w (by simpa using hC)
   have cb:=ucT.Weighted.uwM R C wY aq hC0
   rw[← hC] at cb
   omega
  have ak:WtLE 0 b 1 (yzd R b) R:=uD1y R b
  have a4:yzd R 1≤yzd R b:=by
   change R.support.sup _≤yzd R b
   apply Finset.sup_le;intro j hj
   calc
    Polynomial.Bivariate.degreeX (R.coeff j)+1*j
     ≤ Polynomial.Bivariate.degreeX (R.coeff j)+b*j:=by rcases ai with rfl | rfl<;>omega
    _≤yzd R b:=ucT.YZ.ukg R b j (mem_support_iff.mp hj)
  let p:=caseSingle Φ S P R
  have e: ∀ z∈p,z∈S:=fun z hz=> (Finset.mem_filter.mp hz).1
  have ae: ∀ z∈p,triEval R z (P z)=0:=fun z hz=> (Finset.mem_filter.mp hz).2.2.1
  by_cases aU:R.natDegree≤d
  ·
   have cd: ∀ j a,((R.coeff j).coeff a).natDegree≤yzd R b:=
    uwg R b (yzd R b) ak
   have b5:=un4 u₀ u₁ b aa R R.natDegree (yzd R b) aq le_rfl cd
    p P Az (fun z hz=> y z (e z hz)) ae (fun z hz=> ac z (e z hz))
    (fun z hz i hi=> (x z (e z hz) i).mp hi) (fun z hz=> al z (e z hz))
   refine b5.trans (max_le ?_ ?_)
   ·have h1:(0:ℚ)≤(g:ℚ)*(yzd R b:ℚ):=by positivity
    have h2:(0:ℚ)≤k*(R.natDegree:ℚ):=
     mul_nonneg (le_trans (by positivity) ab) (Nat.cast_nonneg _)
    nlinarith only[ag,h1,h2,show (0:ℚ)≤(yzd R b:ℚ) by positivity]
   ·unfold uhQ
    dsimp only
    have aZ:(R.natDegree:ℚ)≤(d:ℚ):=by exact_mod_cast aU
    have bm:((R.natDegree-(2*wY+1):ℕ):ℚ)≤((d-(2*wY+1):ℕ):ℚ):=by
     exact_mod_cast Nat.sub_le_sub_right aU (2*wY+1)
    have a9:(0:ℚ)≤((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
    have bo:(1:ℚ)≤2*(wY:ℚ)-1:=by dsimp[wY];norm_num
    have bl:1+(2*(wY:ℚ)-1)*(2*(R.natDegree:ℚ)-1) +
      2*((R.natDegree-(2*wY+1):ℕ):ℚ) ≤
      1+(2*(wY:ℚ)-1)*(2*(d:ℚ)-1)+2*((d-(2*wY+1):ℕ):ℚ):=by
     nlinarith only[aZ,bm,bo]
    have a0:(0:ℚ)≤(yzd R b:ℚ):=Nat.cast_nonneg _
    have bW:(0:ℚ)≤(R.natDegree:ℚ):=Nat.cast_nonneg _
    have bG:=mul_le_mul_of_nonneg_left bl (mul_nonneg a9 a0)
    nlinarith only[au,ab,aZ,bG,a0,bW,
     show (0:ℚ)≤(g:ℚ)*(yzd R b:ℚ) by positivity]
  ·
   have aD:d+1≤R.natDegree:=by omega
   by_cases aQ:wY+1≤(urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ b)).card
   ·have hl:=uCHP s t b (yzd R b) ai ak u₀ u₁ p P Az
     (fun z hz=> y z (e z hz)) ae
     (fun z hz=> x z (e z hz)) (fun z hz=> al z (e z hz)) aQ
    have cp:(p.card:ℚ)≤(N:ℚ)*(yzd R b:ℚ):=by exact_mod_cast hl
    have bq:(N:ℚ)≤h:=(le_add_of_nonneg_left (by positivity)).trans aM
    have nn:(0:ℚ)≤k:=le_trans (by positivity) ab
    exact (cp.trans (mul_le_mul_of_nonneg_right bq (Nat.cast_nonneg _))).trans
     ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
   ·have aJ:(urs.fullLines R BinaryIRSProfile.domain (linePow u₀ u₁ b)).card<A:=
     lt_of_lt_of_le (lt_of_not_ge aQ) (by norm_num[A,wY])
    have aP: ∀ z∈p,
      ((wd R wY:ℤ) - ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ)) +
       ((Az z).card-(A:ℤ))≤Δ_max:=
     uBfn Φ R w hR b u₀ u₁ m Δ_max S P Az y ac
      (fun z hz i hi=> (x z hz i).mp hi) bI (fun a Q'' hΦeq _=> by
       have bP:Q''≠0:=by rintro rfl;exact w (by rw[hΦeq,mul_zero])
       have hd:a*R.natDegree≤Φ.natDegree:=by
        rw[hΦeq,natDegree_mul (pow_ne_zero a aq) bP,natDegree_pow];omega
       have:a*(d+1)≤2*m*(d+1):=
        (Nat.mul_le_mul_left a aD).trans (hd.trans (hB.trans br))
       exact Nat.le_of_mul_le_mul_right this (by omega))
    have av: ∀ z∈p,
      normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ b) (Az z) (wd R wY) wY ≤
       ((Az z).card:ℤ)-wY ∨
      normalDefect R BinaryIRSProfile.domain (linePow u₀ u₁ b) (Az z) (wd R wY) wY≤r:=by
     intro z hz
     right
     have bn: ∑ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ)-(Az z).card ≤
       ∑ i∈Az z,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)-1:ℕ):ℤ):=by
      have cq: ∀ i∈Az z,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ)-1 ≤
        ((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)-1:ℕ):ℤ):=fun i _=> by omega
      calc
       _ = ∑ i∈Az z,((lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i):ℤ)-1):=by
          rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
       _≤_:=Finset.sum_le_sum cq
     have cl:=aP z hz
     change (wd R wY:ℤ)-wY-_≤_
     linarith only[bn,cl,ao]
    have aF:2*R.natDegree*wd R wY<Fintype.card Fld:=
     (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ah) ax).trans_lt a1
    by_cases bT:10000*R.natDegree ≤
      R.natDegree*A - ∑ i,lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)
    ·
     have cj:=uBXW u₀ u₁ b R.natDegree d (yzd R b) Δ_max r
      aa aB ao R s t b aa rfl le_rfl ak aF bT p P Az
      (fun z hz=> y z (e z hz)) ae (fun z hz=> ac z (e z hz))
      (fun z hz i hi=> (x z (e z hz) i).mp hi) (fun z hz=> al z (e z hz))
      av h k au ag bs ab bu
     have ap:(4*R.natDegree:ℚ)≤(g:ℚ):=by
      exact_mod_cast (Nat.mul_le_mul_left 4 ah).trans (le_max_right _ _)
     nlinarith only[cj,ap,show (0:ℚ)≤(yzd R b:ℚ) by positivity]
    ·
     let W:=4*wd R wY-(A+4*Δ_max+1)
     let J:=W/wY
     let l:=∑ i,(4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)-1) *
      (4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)-1+1)/2
     have bH:R.natDegree*wY≤wd R wY:=by
      have:=uA9R R aq wY;rwa [mul_comm] at this
     have hC0:A+4*Δ_max+1≤4*wd R wY:=by
      have:4*(d+1)*wY≤4*wd R wY:=by nlinarith only[aD,bH]
      omega
     have cr: ∀ i,4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)-1≤c+J:=by
      intro i
      have a3:=uy0 s t (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)
      calc
       4*lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)-1
        ≤ 4*B:=by omega
       _≤c:=aX
       _≤c+J:=Nat.le_add_right _ _
     have an:J≤4*W_Φ/wY:=Nat.div_le_div_right (by dsimp[W];omega)
     by_cases aA:(c+J)*l<c*unz.Mbox W
     ·
      have be:(J+R.natDegree)*(4*wd R wY)<Fintype.card Fld:=
       (Nat.mul_le_mul (Nat.add_le_add an ah) (Nat.mul_le_mul_left 4 ax)).trans_lt aY
      have b6:=uApf u₀ u₁ b ai s t
       (fun z hz=> y z (e z hz)) ae (fun z hz=> ac z (e z hz))
       (fun z hz i hi=> (x z (e z hz) i).mp hi) Δ_max aP c aS hC0 cr aA be
      have bM:J≤g:=an.trans (le_max_left _ _)
      have bR:p.card≤g*yzd R b+R.natDegree*(b*(c+4*W_Φ/wY)):=by
       have h1:=Nat.mul_le_mul bM a4
       have h2:b*(c+J-1)≤b*(c+4*W_Φ/wY):=
        Nat.mul_le_mul_left b ((Nat.sub_le _ _).trans (Nat.add_le_add_left an c))
       have h3:=Nat.mul_le_mul_left R.natDegree h2
       exact b6.trans (Nat.add_le_add h1 h3)
      have bS:(p.card:ℚ)≤(g:ℚ)*(yzd R b:ℚ) +
        (R.natDegree:ℚ)*((b:ℚ)*((c:ℚ)+(4*W_Φ/wY:ℕ))):=by
       exact_mod_cast bR
      have bt:(0:ℚ)≤h*(yzd R b:ℚ):=
       mul_nonneg (le_trans (by norm_num) ag) (Nat.cast_nonneg _)
      nlinarith only[bS,bd,bt,show (0:ℚ)≤(R.natDegree:ℚ) by positivity]
     ·
      push_neg at aA
      let μ:Idx→ℕ:=fun i=> lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)
      have ay:(l:ℤ)=8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)):=by
       dsimp[l,μ];rw[Nat.cast_sum];simp_rw[uAY5.con_term]
       rw[Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
      have bQ:(∑ i,(μ i:ℤ)^2)≤(R.natDegree:ℤ)^2*N:=by
       calc
        _ ≤ ∑ _:Idx,(R.natDegree:ℤ)^2:=Finset.sum_le_sum fun i _=>
          by exact_mod_cast Nat.pow_le_pow_left (uy0 s t _ _) 2
        _=(R.natDegree:ℤ)^2*N:=by
          rw[Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,nsmul_eq_mul]
          change ((2097152:ℕ):ℤ)*_=_;dsimp only[N];push_cast;ring
      have bf:(0:ℤ) ≤ ∑ i,(μ i:ℤ):=Finset.sum_nonneg (fun _ _=> Nat.cast_nonneg _)
      have aO:l≤8*R.natDegree^2*N:=by
       exact_mod_cast (show (l:ℤ)≤8*R.natDegree^2*N by nlinarith only[ay,bQ,bf])
      have cf:J*l≤c*(n*R.natDegree^2):=by
       have h1:=Nat.mul_le_mul an aO
       calc
        J*l≤(4*W_Φ/wY)*(8*R.natDegree^2*N):=h1
        _=((4*W_Φ/wY)*(8*N))*R.natDegree^2:=by ring
        _≤(c*n)*R.natDegree^2:=Nat.mul_le_mul_right _ aT
        _=c*(n*R.natDegree^2):=by ring
      have hM:=uAsY R.natDegree J l (unz.Mbox W) c n (by omega) cf aA
      have cg:(unz.Mbox W:ℤ)≤8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ)) +
        n*R.natDegree^2:=by
       have:(unz.Mbox W:ℤ)≤l+n*R.natDegree^2:=by exact_mod_cast hM
       rwa [ay] at this
      have bx:(W:ℤ)=4*wd R wY-((A:ℤ)+4*Δ_max+1):=by
       dsimp[W];rw[Nat.cast_sub hC0];push_cast;ring
      have aR:=uAY5.uA8w W
      rw[bx] at aR
      have cs:(4*(wd R wY:ℤ)-((A:ℤ)+4*Δ_max+1))^2 +
        ((wY:ℤ)+2)*(4*(wd R wY:ℤ)-((A:ℤ)+4*Δ_max+1)) ≤
        2*(wY:ℤ)*(8*(∑ i,(μ i:ℤ)^2)-2*(∑ i,(μ i:ℤ))+n*R.natDegree^2):=by
       have aC:(2*(wY:ℤ))=2097150:=by dsimp[wY]
       have aE:((wY:ℤ)+2)=1048577:=by dsimp[wY]
       rw[aC,aE]
       exact aR.trans (mul_le_mul_of_nonneg_left cg (by norm_num))
      have hS₁:(R.natDegree:ℤ)*((A:ℤ)-10000) ≤ ∑ i,(μ i:ℤ):=by
       have:R.natDegree*(A-10000) ≤ ∑ i,μ i:=by
        have:R.natDegree*A - ∑ i,μ i<10000*R.natDegree:=by dsimp only[μ];omega
        have:R.natDegree*A=R.natDegree*(A-10000)+10000*R.natDegree:=by
         dsimp[A];ring
        omega
       have bY:((A-10000:ℕ):ℤ)=(A:ℤ)-10000:=by dsimp[A]
       rw[← bY];exact_mod_cast this
      have ap:(4*R.natDegree:ℚ)≤(g:ℚ):=by
       exact_mod_cast (Nat.mul_le_mul_left 4 ah).trans (le_max_right _ _)
      obtain ⟨hsize,hPtop,hMhA,hCd_ark_b,hCd_1_b,hCd_c7_b,hCh_ark_b,hCh_c7_b⟩:=ch
      · let q:ℕ → ℕ:=fun d'=>4 * wd R wY - (A + 4 * d' + 1)
        let o:ℕ → ℕ:=fun d'=>q d' / wY
        have aI : ∀ d' ≤ Δ_max,c * unz.Mbox (q d') ≤ (c + o d') * l →
          ((1:ℕ) : ℤ) * (2 * (R.natDegree:ℤ) * wd R wY - R.natDegree ^ 2 * wY - (∑ i,(μ i:ℤ) ^ 2)) ≤
          ((1:ℕ) : ℤ) * ad * R.natDegree ^ 2 + 2 * (d' : ℤ) * R.natDegree:=by
         intro d' hd' hge
         have b0:A + 4 * d' + 1 ≤ 4 * wd R wY:=by omega
         have ce : o d' ≤ 4 * W_Φ / wY:=Nat.div_le_div_right (by dsimp [q];omega)
         have b1 : o d' * l ≤ c * (n * R.natDegree ^ 2):=by
          have h1:=Nat.mul_le_mul ce aO
          calc o d' * l ≤ (4 * W_Φ / wY) * (8 * R.natDegree ^ 2 * N):=h1
           _ = ((4 * W_Φ / wY) * (8 * N)) * R.natDegree ^ 2:=by ring
           _ ≤ (c * n) * R.natDegree ^ 2:=Nat.mul_le_mul_right _ aT
           _ = c * (n * R.natDegree ^ 2):=by ring
         have b2:=uAsY R.natDegree (o d') l (unz.Mbox (q d')) c n (by omega) b1 hge
         have bN : (unz.Mbox (q d') : ℤ) ≤ 8 * (∑ i,(μ i:ℤ) ^ 2) - 2 * (∑ i,(μ i:ℤ)) +
           n * R.natDegree ^ 2:=by
          have : (unz.Mbox (q d') : ℤ) ≤ l + n * R.natDegree ^ 2:=by exact_mod_cast b2
          rwa [ay] at this
         have bh : (q d' : ℤ) = 4 * wd R wY - ((A:ℤ) + 4 * d' + 1):=by
          dsimp [q];rw [Nat.cast_sub b0];push_cast;ring
         have aL:=uAY5.uA8w (q d')
         rw [bh] at aL
         have bj : (4 * (wd R wY:ℤ) - ((A:ℤ) + 4 * d' + 1)) ^ 2 +
           ((wY:ℤ) + 2) * (4 * (wd R wY:ℤ) - ((A:ℤ) + 4 * d' + 1)) ≤
           2 * (wY:ℤ) * (8 * (∑ i,(μ i:ℤ) ^ 2) - 2 * (∑ i,(μ i:ℤ)) + n * R.natDegree ^ 2):=by
          have aC : (2 * (wY:ℤ)) = 2097150:=by dsimp [wY]
          have aE : ((wY:ℤ) + 2) = 1048577:=by dsimp [wY]
          rw [aC,aE]
          exact aL.trans (mul_le_mul_of_nonneg_left bN (by norm_num))
         have hp:=uBCL R.natDegree (wd R wY) (∑ i,(μ i:ℤ)) (∑ i,(μ i:ℤ) ^ 2)
          d' n 10000 (d + 1) ad (by exact_mod_cast aD) (by omega) (Nat.cast_nonneg _)
          (by norm_num) hS₁ bO bj
         simpa using hp
        let af:=(Finset.range (Δ_max + 1)).filter fun d'=>(c + o d') * l < c * unz.Mbox (q d')
        by_cases aG : af.Nonempty
        · let f:=af.max' aG
          have aK : f ∈ af:=Finset.max'_mem af aG
          have ct : f ≤ Δ_max:=Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp aK).1)
          have ar : (c + o f) * l < c * unz.Mbox (q f):=(Finset.mem_filter.mp aK).2
          have cu : f ≠ Δ_max:=by
           intro bB
           rw [bB] at ar
           change (c + J) * l < c * unz.Mbox W at ar
           omega
          have aH : f + 1 ≤ Δ_max:=by omega
          have a6 : c * unz.Mbox (q (f + 1)) ≤ (c + o (f + 1)) * l:=by
           by_contra hlt;push_neg at hlt
           have ca : f + 1 ∈ af :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hlt⟩
           have am:=Finset.le_max' af (f + 1) ca
           change f + 1 ≤ f at am;omega
          let aj:=p.filter fun z =>
           ((wd R wY:ℤ) - ∑ i ∈ Az z,(μ i:ℤ)) + ((Az z).card - (A:ℤ)) ≤ f
          let az:=p.filter fun z =>
           ((f + 1:ℕ) : ℤ) ≤ ((wd R wY:ℤ) - ∑ i ∈ Az z,(μ i:ℤ)) + ((Az z).card - (A:ℤ))
          have bg : p ⊆ aj ∪ az:=by
           intro z hz
           by_cases am : ((wd R wY:ℤ) - ∑ i ∈ Az z,(μ i:ℤ)) + ((Az z).card - (A:ℤ)) ≤ f
           · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,am⟩)
           · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,by omega⟩)
          have ba : (p.card:ℚ) ≤ (aj.card:ℚ) + (az.card:ℚ):=by
           exact_mod_cast (Finset.card_le_card bg).trans (Finset.card_union_le _ _)
          have aw : o f ≤ 4 * W_Φ / wY:=Nat.div_le_div_right (by dsimp [q];omega)
          have bK:A + 4 * f + 1 ≤ 4 * wd R wY:=by omega
          have bZ : ∀ i,4 * μ i - 1 ≤ c + o f:=fun i=>by
           have a3 : μ i ≤ R.natDegree:=uy0 s t (BinaryIRSProfile.domain i) (linePow u₀ u₁ b i)
           have cw : μ i ≤ B:=a3.trans ah
           calc 4 * μ i - 1 ≤ 4 * B:=by omega
            _ ≤ c:=aX
            _ ≤ c + o f:=Nat.le_add_right _ _
          have bL : (o f + R.natDegree) * (4 * wd R wY) < Fintype.card Fld :=
           (Nat.mul_le_mul (Nat.add_le_add aw ah) (Nat.mul_le_mul_left 4 ax)).trans_lt aY
          have bi:=uApf u₀ u₁ b ai s t
           (fun z hz=>y z (e z (Finset.mem_filter.mp hz).1))
           (fun z hz=>ae z (Finset.mem_filter.mp hz).1)
           (fun z hz=>ac z (e z (Finset.mem_filter.mp hz).1))
           (fun z hz i hi=>(x z (e z (Finset.mem_filter.mp hz).1) i).mp hi)
           f (fun z hz=>(Finset.mem_filter.mp hz).2) c aS bK bZ ar bL
          have bw : o f ≤ g:=aw.trans (le_max_left _ _)
          have bk : aj.card ≤ g * yzd R b + R.natDegree * (b * (c + 4 * W_Φ / wY)):=by
           have h1:=Nat.mul_le_mul bw a4
           have h2 : b * (c + o f - 1) ≤ b * (c + 4 * W_Φ / wY) :=
            Nat.mul_le_mul_left b ((Nat.sub_le _ _).trans (Nat.add_le_add_left aw c))
           exact bi.trans (Nat.add_le_add h1 (Nat.mul_le_mul_left R.natDegree h2))
          have b9 : (aj.card:ℚ) ≤ (g:ℚ) * (yzd R b:ℚ) +
            ((b:ℚ) * ((c:ℚ) + (4 * W_Φ / wY:ℕ))) * (R.natDegree:ℚ):=by
           have : (aj.card:ℚ) ≤ (g:ℚ) * (yzd R b:ℚ) +
             (R.natDegree:ℚ) * ((b:ℚ) * ((c:ℚ) + (4 * W_Φ / wY:ℕ))):=by exact_mod_cast bk
           linarith only[this]
          have bb:=aI (f + 1) aH a6
          have b8:=uAqF77 u₀ u₁ b R.natDegree d (yzd R b) Δ_max (f + 1) ad v r
           aa aB hsize hPtop aN aH a5 ao hMhA R s t b 1 aa le_rfl rfl le_rfl ak aF aJ
           bb az P Az
           (fun z hz=>y z (e z (Finset.mem_filter.mp hz).1))
           (fun z hz=>ae z (Finset.mem_filter.mp hz).1)
           (fun z hz=>ac z (e z (Finset.mem_filter.mp hz).1))
           (fun z hz=>x z (e z (Finset.mem_filter.mp hz).1))
           (fun z hz=>al z (e z (Finset.mem_filter.mp hz).1))
           (fun z hz=>av z (Finset.mem_filter.mp hz).1)
           (Or.inr fun z hz=>by simpa using (Finset.mem_filter.mp hz).2)
           (h - (g:ℚ)) (k - (b:ℚ) * ((c:ℚ) + (4 * W_Φ / wY:ℕ)))
           (by dsimp only[g];linarith only[hCd_ark_b])
           (by dsimp only[g];linarith only[hCd_1_b])
           (by dsimp only[g];linarith only[hCd_c7_b])
           (by linarith only[hCh_ark_b])
           (by linarith only[hCh_c7_b])
          nlinarith only[ba,b9,b8,ap,show (0:ℚ) ≤ (yzd R b:ℚ) by positivity]
        · have bJ : c * unz.Mbox (q 0) ≤ (c + o 0) * l:=by
           by_contra hlt;push_neg at hlt
           exact aG ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),hlt⟩⟩
          have bD:=aI 0 (Nat.zero_le _) bJ
          have ck:=uAqF77 u₀ u₁ b R.natDegree d (yzd R b) Δ_max 0 ad v r
           aa aB hsize hPtop aN (Nat.zero_le _) a5 ao hMhA R s t b 1 aa le_rfl rfl le_rfl ak aF aJ
           bD p P Az
           (fun z hz=>y z (e z hz)) ae (fun z hz=>ac z (e z hz))
           (fun z hz=>x z (e z hz)) (fun z hz=>al z (e z hz)) av
           (Or.inl rfl) h k au ag aM ab bv
          nlinarith only[ck,ap,show (0:ℚ) ≤ (yzd R b:ℚ) by positivity]
 have bE: ∑ R∈factors Φ,yzd R b≤H+b*B:=
  (sum_yz_le Φ w b).trans aV
 have bF: ∑ R∈factors Φ,R.natDegree≤B:=(uAmb Φ w).trans hB
 have bc:(∑ R∈factors Φ,((caseSingle Φ S P R).card:ℚ)) ≤
   (h+(g:ℚ))*((H:ℚ)+(b:ℚ)*(B:ℚ))+k*(B:ℚ):=by
  calc
   _ ≤ ∑ R∈factors Φ,(h*(yzd R b:ℚ)+(g:ℚ)*(yzd R b:ℚ) +
       k*(R.natDegree:ℚ)):=Finset.sum_le_sum b7
   _=(h+(g:ℚ))*(∑ R∈factors Φ,(yzd R b:ℚ)) +
     k*(∑ R∈factors Φ,(R.natDegree:ℚ)):=by
      simp_rw[← add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
   _≤(h+(g:ℚ))*((H:ℚ)+(b:ℚ)*(B:ℚ))+k*(B:ℚ):=by
      have cm:(∑ R∈factors Φ,(yzd R b:ℚ))≤(H:ℚ)+(b:ℚ)*(B:ℚ):=by
       exact_mod_cast bE
      have cn:(∑ R∈factors Φ,(R.natDegree:ℚ))≤(B:ℚ):=by exact_mod_cast bF
      have h1:(0:ℚ)≤h+(g:ℚ):=by
       have:=le_trans (by norm_num:(0:ℚ)≤1) ag;positivity
      have h2:(0:ℚ)≤k:=le_trans (by positivity) ab
      nlinarith only[cm,cn,h1,h2]
 have bU:(S.card:ℚ)≤(caseY0 Φ S).card+(casePair Φ S P).card +
   ∑ R∈factors Φ,((caseSingle Φ S P R).card:ℚ):=by exact_mod_cast bz
 have b4:((caseY0 Φ S).card:ℚ)≤(H:ℚ):=by exact_mod_cast ci
 have bC:((casePair Φ S P).card:ℚ)≤(B:ℚ)*((H:ℚ)+(b:ℚ)*(B:ℚ)):=by
  exact_mod_cast bX
 have a8:(g:ℚ)=max ((4*W_Φ/wY:ℕ):ℚ) (4*(B:ℚ)):=by
  dsimp only[g];rw[Nat.cast_max];push_cast;rfl
 nlinarith only[bU,b4,bC,bc,a8]
end ubx
end ProximityPrize.SubmissionBinaryLower
end
end
end UnitBinary6407Hybrid12
