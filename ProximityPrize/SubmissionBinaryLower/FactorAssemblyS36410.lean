import ProximityPrize.SubmissionBinaryLower.GroupOfBetaKernelGroupedTail
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial B6401ContactKerD B6401QuotInterp B6402DimensionBudget
open B6410CubicCase (A)
/-
The cubic limits the number of factors. A quintic of multiplicity nine
bounds the seed degree of each common factor by 152. For factors that
separate, the resultant has degree at most 159 and height at most 3186.
-/
theorem first_6410_surplus:
  (2097152:ℤ)*localSize 7 3 1 546<sourceSize 1048575 20686679 3 1 546:=by
 unfold sourceSize localSize
 rw[fmE_eq,fmG_eq,fmR_eq,fmL_eq]
 decide +kernel
theorem first_6410 {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I→K[X])
  (hy: ∀ i,(y i).natDegree≤1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0∧Q.natDegree≤3 ∧
   wdeg 1048575 Q≤20686679∧wYZ 1 Q≤546 ∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤1048575→A≤S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (evalZContact Q z) P=0:=by
 exact mixed_first x y hy 1048575 20686679 7 3 A 546
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact first_6410_surplus)
theorem second_6410_surplus:
  (2097152:ℤ)*localSize 9 5 1 152<sourceSize 1048575 26597159 5 1 152:=by
 unfold sourceSize localSize
 rw[fmE_eq,fmG_eq,fmR_eq,fmL_eq]
 decide +kernel
theorem second_6410 {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I→K[X])
  (hy: ∀ i,(y i).natDegree≤1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0∧Q.natDegree≤5 ∧
   wdeg 1048575 Q≤26597159∧wYZ 1 Q≤152 ∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤1048575→A≤S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (evalZContact Q z) P=0:=by
 exact mixed_first x y hy 1048575 26597159 9 5 A 152
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact second_6410_surplus)
end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
namespace ProximityPrize.SubmissionBinaryLower.B6410FactorAssembly
open Polynomial ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6410CubicCase (A BadOn6410)
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Main P64Cofactor
open B6401SmallAlg (wdegBiDom)
open B6401FactorBound (wdegBiDom_le_of_wdeg_coeff wdegBiDom_ge_natDegree_mul)
open B6410FactorCases
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
/- A common irreducible factor belongs to a small invariant divisor of both
interpolants. In characteristic two a non-invariant factor occurs squared. -/
private theorem common_divisor {Q G F:Poly}
  (hQ:Q≠0) (dQ:contactDeriv Q=0) (sQ:Q.natDegree≤3) (wQ:wdeg wY Q≤20686679)
  (hG:G≠0) (dG:contactDeriv G=0) (zG:wYZ 1 G≤152)
  (irr:Irreducible F) (q:F∣Q) (g:F∣G):
  ∃ H:Poly,H≠0∧contactDeriv H=0∧H.natDegree≤3∧wdeg wY H≤20686679∧wYZ 1 H≤152∧F∣H:=by
 have common:∃ H:Poly,H≠0∧contactDeriv H=0∧F∣H∧H∣Q∧H∣G:=by
  by_cases h:contactDeriv F=0
  ·exact ⟨F,irr.ne_zero,h,dvd_refl F,q,g⟩
  ·exact ⟨F^2,pow_ne_zero _ irr.ne_zero,contactDeriv_sq F,⟨F,sq F⟩,
    sq_dvd_of_contactDeriv_ne_zero dQ irr q h,sq_dvd_of_contactDeriv_ne_zero dG irr g h⟩
 obtain ⟨H,nH,dH,dvd,⟨J,j⟩,⟨L,l⟩⟩:=common
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 have nL:L≠0:=fun h=>hG (by rw[l,h,mul_zero])
 rw[j,natDegree_mul nH nJ] at sQ
 rw[j,wdeg_mul wY nH nJ] at wQ
 rw[l,wYZ_mul 1 nH nL] at zG
 exact ⟨H,nH,dH,by omega,by omega,by omega,dvd⟩
/- Factors absent from the second interpolant give a nonzero resultant. -/
private theorem separate_bound (u₀ u₁:Idx→Fld) {Q G F:Poly}
  (hQ:Q≠0) (sQ:Q.natDegree≤3) (wQ:wdeg wY Q≤20686679) (zQ:wYZ 1 Q≤546)
  (hG:G≠0) (sG:G.natDegree≤5) (wG:wdeg wY G≤26597159) (zG:wYZ 1 G≤152)
  (irr:Irreducible F) (hp:1≤F.natDegree) (q:F∣Q) (g:¬F∣G)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (spec:∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z))
  (fit:∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF:∀ z∈S,evalContact (evalZContact F z) (P z)=0)
  (onG:∀ z∈S,evalContact (evalZContact G z) (P z)=0):
  S.card≤5200000000000:=by
 obtain ⟨J,j⟩:=q
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 rw[j,natDegree_mul irr.ne_zero nJ] at sQ
 rw[j,wdeg_mul wY irr.ne_zero nJ] at wQ
 rw[j,wYZ_mul 1 irr.ne_zero nJ] at zQ
 have wF:wdeg wY F≤20686679:=by omega
 have zF:wYZ 1 F≤546:=by omega
 let R:=Polynomial.resultant F G F.natDegree 5
 have nR:R≠0:=by
  apply resultant_ne_zero_of_not_dvd F G F.natDegree 5
   (irreducible_liftCRat_of_irred irr hp) rfl hp sG hG
  exact fun h=>g (B6402Cofactor.true_polynomial_multiple irr hp h)
 have bR:R.natDegree≤159:=by
  have hw:wY=1048575:=rfl
  have h:=weightedSupportDegree_resultant_le F G wY 20686679 26597159 F.natDegree 5
   wF wG (by rw[hw];omega)
  refine (natDegree_le_weightedSupportDegree_div R wY (by decide)).trans
   ((Nat.div_le_div_right h).trans ?_)
  rw[hw]
  omega
 have zR:∀ j a,((R.coeff j).coeff a).natDegree≤3186:=by
  intro k a
  exact (degZ_resultant_le F G F.natDegree 5 546 152
   (natDegree_Z_le_of_wYZ zF) (natDegree_Z_le_of_wYZ zG) k a).trans (by omega)
 have curve:∀ z∈S,triEval R z (P z)=0:=fun z hz=>
  triEval_resultant_eq_zero F G F.natDegree 5 le_rfl sG (by omega) z (P z) (onF z hz) (onG z hz)
 have hark:=B6410CubicCase.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R 159 3186 nR bR zR S P Az
  (fun z hz=>(spec z hz).1) curve (fun z hz=>(spec z hz).2.1)
  (fun z hz i hi=>by simpa only [pow_one] using (fit z hz i).mp hi)
  (fun z hz=>(spec z hz).2.2)
 have pay:(S.card:ℚ)≤(5200000000000:ℚ):=by
  refine hark.trans (max_le (by norm_num) ?_)
  unfold B6410CubicCase.arklibBoundPowQ
  norm_num[N,wY,A]
 exact_mod_cast pay
private def degreeBudget (linearCap1 linearCap2 quadCap cubicCap d:ℕ):ℕ:=
 if d=0 then 0
 else if d=1 then linearCap1
 else if d=2 then max (2*linearCap1) (max (linearCap2+1000000000000) quadCap)
 else max (3*linearCap1) (max (linearCap1+max (linearCap2+1000000000000) quadCap) cubicCap)
def lineCap (linearCap1 linearCap2 quadCap cubicCap:ℕ):ℕ:=
 86769117242+degreeBudget linearCap1 linearCap2 quadCap cubicCap 3

/- The outer degree of the positive factors is charged against the same
   weight as the Y-degree of the remaining curve. -/
private lemma joint_degree65 {R:BiPoly (Polynomial Fld)} {U:Poly}
  (hr:R≠0) (hu:U≠0) (e:Polyˣ)
  (bound:wdeg wY (Polynomial.C R*U*(e:Poly))≤20686679) :
  R.natDegree≤19 ∧ (U.natDegree=3 → R.natDegree≤16):=by
 rw[wdeg_mul wY (mul_ne_zero (Polynomial.C_ne_zero.mpr hr) hu) e.ne_zero,
    wdeg_mul wY (Polynomial.C_ne_zero.mpr hr) hu] at bound
 have r:R.natDegree*wY≤wdeg wY (Polynomial.C R):=by
  refine (wdegBiDom_ge_natDegree_mul wY R hr).trans ?_
  simpa only [Polynomial.coeff_C_zero,zero_mul,Nat.sub_zero] using
   wdegBiDom_le_of_wdeg_coeff (wY:=wY) (Fpoly:=Polynomial.C R) le_rfl 0
 have u:=B6401FactorBound.wdegBiDom_coeff_le_of_wdeg (wY:=wY) (Fpoly:=U)
   le_rfl U.natDegree (by rw[Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hu)
 -- Keep the weight expressions opaque to arithmetic.
 have total:R.natDegree*1048575 + U.natDegree*1048574≤20686679:=by
  change R.natDegree*wY + U.natDegree*(wY-1)≤20686679
  omega
 omega

private lemma joint_budget65 (l₁ l₂ q c d:ℕ) (h:d≤3) (hl:12000000000000≤l₁) :
  (if d=3 then 86769117242 else 103563038200)+degreeBudget l₁ l₂ q c d≤lineCap l₁ l₂ q c:=by
 interval_cases d <;> simp [lineCap,degreeBudget] <;> omega

private lemma degreeBudget_add (l₁ l₂ q c:ℕ) {a b:ℕ} (h:a+b≤3):
  degreeBudget l₁ l₂ q c a+degreeBudget l₁ l₂ q c b≤degreeBudget l₁ l₂ q c (a+b):=by
 have ha:a≤3:=by omega
 have hb:b≤3:=by omega
 interval_cases a<;>interval_cases b<;>simp_all [degreeBudget]<;>omega
private lemma factorPrice_le (l₁ l₂ q c:ℕ) {F:Poly}
  (hp:1≤F.natDegree) (hd:F.natDegree≤3):
  max l₁ (factorPrice l₁ l₂ q c F)≤degreeBudget l₁ l₂ q c F.natDegree:=by
 classical
 rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with h|h|h <;>
  simp[factorPrice,h,degreeBudget]<;>(try split_ifs)<;>omega
private theorem union_degree (l₁ l₂ q c:ℕ) (m:Multiset Poly) (f:Poly→Finset Fld)
  (hn: ∀ x∈m,x≠0) (hp: ∀ x∈m,1≤x.natDegree) (hd:m.prod.natDegree≤3)
  (hc: ∀ x∈m,(f x).card≤max l₁ (factorPrice l₁ l₂ q c x)):
  (m.toFinset.biUnion f).card≤degreeBudget l₁ l₂ q c m.prod.natDegree:=by
 classical
 induction m using Multiset.induction_on with
 | empty=> simp[degreeBudget]
 | cons x l ih=>
  have hx:=hn x (Multiset.mem_cons_self _ _)
  have hl:=fun a ha=> hn a (Multiset.mem_cons_of_mem ha)
  have h0:l.prod≠0:=Multiset.prod_ne_zero (s:=l) fun h=> hl 0 h rfl
  rw[Multiset.prod_cons,natDegree_mul hx h0] at hd ⊢
  rw[Multiset.toFinset_cons,Finset.biUnion_insert]
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ?_ ?_).trans (degreeBudget_add l₁ l₂ q c hd))
  ·exact (hc x (Multiset.mem_cons_self _ _)).trans
    (factorPrice_le l₁ l₂ q c (hp x (Multiset.mem_cons_self _ _)) (by omega))
  ·exact ih hl (fun a ha=> hp a (Multiset.mem_cons_of_mem ha)) (by omega)
    (fun a ha=> hc a (Multiset.mem_cons_of_mem ha))
theorem line_bound_of_factors {linearCap1 linearCap2 quadCap cubicCap:ℕ}
  (hlinear1:12000000000000≤linearCap1)
  (count:PositiveFactorCount linearCap1 linearCap2 quadCap cubicCap):
  LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A
   (lineCap linearCap1 linearCap2 quadCap cubicCap:ℝ):=by
 intro u₀ u₁
 let agr (z:Fld) (Q:Polynomial Fld):Finset Idx:=
  polynomialAgreementSet BinaryIRSProfile.domain (fun i=> u₀ i+z*u₁ i) Q
 let pred (z:Fld):Prop:=
  ∃ P:Polynomial Fld,P.natDegree≤wY ∧
   A≤(agr z P).card∧BadOn6410 u₀ u₁ (agr z P)
 classical
 let S:Finset Fld:=Set.toFinset {z:Fld | pred z}
 have hS_mem: ∀ z:Fld,z∈S↔pred z:=fun z=> by
  simp only[S,Set.mem_toFinset,Set.mem_ofPred_eq]
 have hS_card:(S.card:ℚ)≤((lineCap linearCap1 linearCap2 quadCap cubicCap:ℕ):ℚ):=by
  let P (z:Fld):Polynomial Fld:=
   if hz:z∈S then Classical.choose ((hS_mem z).mp hz) else 0
  let Az (z:Fld):Finset Idx:=agr z (P z)
  have hPspec: ∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z):=by
   intro z hz;simp only[P,Az,dite_eq_left hz]
   exact Classical.choose_spec ((hS_mem z).mp hz)
  have hmatch: ∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
   fun z _ i=> by simp only[Az,agr,mem_polynomialAgreementSet]
  let W0:ℕ:=20686679
  obtain ⟨Q,hQ_ne,hQ_D,hQ_deg,hQ_wdeg,hQ_wYZ,van⟩:=
   BinaryHeadroom.first_6410 BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> linePow_natDegree_le u₀ u₁ 1 i)
  change wdeg wY Q≤W0 at hQ_wdeg
  obtain ⟨G,hG_ne,hG_D,hG_deg,hG_wdeg,hG_wYZ,vanG⟩:=
   BinaryHeadroom.second_6410 BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> linePow_natDegree_le u₀ u₁ 1 i)
  have hG_eval: ∀ z∈S,evalContact (evalZContact G z) (P z)=0:=by
   intro z hz
   refine vanG z (P z) (Az z) (hPspec z hz).1 (hPspec z hz).2.1 ?_
   intro i hi;rw[eval_linePow,pow_one];exact (hmatch z hz i).mp hi
  have hQ_eval: ∀ z∈S,evalContact (evalZContact Q z) (P z)=0:=by
   intro z hz
   refine van z (P z) (Az z) (hPspec z hz).1 (hPspec z hz).2.1 ?_
   intro i hi;rw[eval_linePow,pow_one];exact (hmatch z hz i).mp hi
  let facs:=UniqueFactorizationMonoid.normalizedFactors Q
  let facs0:=facs.filter fun F=> F.natDegree=0
  let facs1:=facs.filter fun F=> 1≤F.natDegree
  have hfacs_split:facs=facs0+facs1:=by
   ext F;simp only[facs0,facs1,Multiset.count_add,Multiset.count_filter]
   by_cases h0:F.natDegree=0
   ·simp[h0]
   ·simp[h0,show 1≤F.natDegree by omega]
  obtain ⟨uQ,huQ⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q) hQ_ne
  have hQ_fac:facs0.prod*facs1.prod*(uQ:ContactPoly (Polynomial Fld))=Q:=by
   rw[← Multiset.prod_add,← hfacs_split];exact huQ
  have hfacs0_deg0:facs0.prod.natDegree=0:=by
   have hgen: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ F∈m,F.natDegree=0)→m.prod.natDegree=0:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h;rw[Multiset.prod_cons]
      exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
       (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
   exact hgen facs0 fun F hF=> (Multiset.mem_filter.mp hF).2
  let G0:BiPoly (Polynomial Fld):=facs0.prod.coeff 0
  have hfacs0_eq:facs0.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero hfacs0_deg0
  have hG0_ne:G0≠0:=fun h0=> hQ_ne (by rw[← hQ_fac,hfacs0_eq,h0,map_zero,zero_mul,zero_mul])
  have hf1p_ne:facs1.prod≠0:=fun h0=> hQ_ne (by rw[← hQ_fac,h0,mul_zero,zero_mul])
  obtain ⟨deg19,deg16⟩:=joint_degree65 hG0_ne hf1p_ne uQ (by
   rw[← hfacs0_eq,hQ_fac];exact hQ_wdeg)
  have hG0_wYZ:wYZ 1 (Polynomial.C G0)≤546:=by
   have h1:=wYZ_mul 1 (Polynomial.C_ne_zero.mpr hG0_ne) (mul_ne_zero hf1p_ne uQ.ne_zero)
   rw[← mul_assoc,show Polynomial.C G0*facs1.prod*(uQ:ContactPoly (Polynomial Fld))=Q by
    rw[← hfacs0_eq,hQ_fac]] at h1;omega
  let S0:=S.filter fun z=> triEval G0 z (P z)=0
  have residual (b:ℕ) (h:G0.natDegree≤b) :
    (S0.card:ℚ)≤max (546:ℚ) (B6410CubicCase.arklibBoundPowQ 1 b 546):=by
   exact B6410CubicCase.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl G0 b 546 hG0_ne h
    (fun j a=> by simpa only [Polynomial.coeff_C_zero] using natDegree_Z_le_of_wYZ hG0_wYZ 0 j a) S0 P Az
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> (Finset.mem_filter.mp hz).2)
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=> by simpa only [pow_one] using (hmatch z (Finset.mem_filter.mp hz).1 i).mp hi)
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).2.2)
  have hs0:S0.card≤(if facs1.prod.natDegree=3 then 86769117242 else 103563038200):=by
   split
   ·rename_i full
    have strict:(S0.card:ℚ)<86769117243:=by
     refine (residual 16 (deg16 full)).trans_lt (max_lt (by norm_num) ?_)
     unfold B6410CubicCase.arklibBoundPowQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
   ·have strict:(S0.card:ℚ)<103563038201:=by
     refine (residual 19 deg19).trans_lt (max_lt (by norm_num) ?_)
     unfold B6410CubicCase.arklibBoundPowQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
  let SF (F:ContactPoly (Polynomial Fld)):Finset Fld:=S.filter fun z=> evalContact (evalZContact F z) (P z)=0
  have hS_cover: ∀ z∈S,z∈S0∨∃ F∈facs1,z∈SF F:=by
   intro z hz
   have h0:=hQ_eval z hz
   rw[← hQ_fac] at h0
   have hmulZ: ∀ A B:ContactPoly (Polynomial Fld),evalZContact (A*B) z=evalZContact A z*evalZContact B z:=
    fun A B=> by unfold evalZContact;exact Polynomial.map_mul _
   rw[hmulZ,hmulZ,evalContact_mul,evalContact_mul,hfacs0_eq] at h0
   have hu_ne:evalContact (evalZContact (uQ:ContactPoly (Polynomial Fld)) z) (P z)≠0:=by
    rcases uQ.isUnit with ⟨v,hv⟩;intro h0'
    have h1:=congrArg (fun q=> evalContact (evalZContact q z) (P z)) v.mul_inv
    rw[hmulZ,evalContact_mul,hv,h0',zero_mul] at h1
    have:evalContact (evalZContact (1:ContactPoly (Polynomial Fld)) z) (P z)=1:=by
     unfold evalZContact evalContact;simp
    rw[this] at h1;exact one_ne_zero h1.symm
   rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu_ne) with hG | hFprod
   ·left;exact Finset.mem_filter.mpr ⟨hz,by simpa [evalZContact,evalContact,triEval] using hG⟩
   ·right
    have hgen: ∀ m:Multiset (ContactPoly (Polynomial Fld)),
      evalContact (evalZContact m.prod z) (P z)=0 → ∃ F∈m,evalContact (evalZContact F z) (P z)=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=> intro h;unfold evalZContact evalContact at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,hmulZ,evalContact_mul] at h
       rcases mul_eq_zero.mp h with ha | hs
       ·exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain ⟨F,hF,hv⟩:=ih hs;exact ⟨F,Multiset.mem_cons_of_mem hF,hv⟩
    obtain ⟨F,hF,hv⟩:=hgen facs1 hFprod
    exact ⟨F,hF,Finset.mem_filter.mpr ⟨hz,hv⟩⟩
  have hc: ∀ F∈facs1,(SF F).card≤max linearCap1 (factorPrice linearCap1 linearCap2 quadCap cubicCap F):=by
   intro F hF
   have mem:=(Multiset.mem_filter.mp hF).1
   have irr:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F mem
   have dvd:F∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors mem
   have pos:1≤F.natDegree:=(Multiset.mem_filter.mp hF).2
   have back:∀ z∈SF F,z∈S:=fun z hz=>(Finset.mem_filter.mp hz).1
   have onF:∀ z∈SF F,evalContact (evalZContact F z) (P z)=0:=fun z hz=>(Finset.mem_filter.mp hz).2
   by_cases common:F∣G
   ·obtain ⟨H,nH,dH,sH,wH,zH,fH⟩:=common_divisor hQ_ne hQ_D hQ_deg hQ_wdeg
     hG_ne hG_D hG_wYZ irr dvd common
    exact (count u₀ u₁ H F nH dH sH (wH.trans (by decide)) (zH.trans (by decide)) fH irr pos (SF F) P Az
     (fun z hz=> hPspec z (back z hz)) (fun z hz=> hmatch z (back z hz)) onF).trans (le_max_right _ _)
   ·exact (separate_bound u₀ u₁ hQ_ne hQ_deg hQ_wdeg hQ_wYZ hG_ne hG_deg hG_wdeg hG_wYZ
     irr pos dvd common (SF F) P Az (fun z hz=>hPspec z (back z hz))
     (fun z hz=>hmatch z (back z hz)) onF (fun z hz=>hG_eval z (back z hz))).trans
      ((by decide : 5200000000000≤12000000000000).trans (hlinear1.trans (le_max_left _ _)))
  have hn: ∀ F∈facs1,F≠0:=fun F hf=>
   (UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_filter.mp hf).1).ne_zero
  have hdeg:facs1.prod.natDegree≤3:=by
   have hmul:=congrArg Polynomial.natDegree hQ_fac
   rw[Polynomial.natDegree_mul (mul_ne_zero (hfacs0_eq ▸ Polynomial.C_ne_zero.mpr hG0_ne) hf1p_ne) uQ.ne_zero,
     Polynomial.natDegree_mul (hfacs0_eq ▸ Polynomial.C_ne_zero.mpr hG0_ne) hf1p_ne] at hmul
   omega
  have hsub:S ⊆ S0 ∪ facs1.toFinset.biUnion SF:=by
   intro z hz
   rcases hS_cover z hz with h|⟨F,hF,hzF⟩
   ·exact Finset.mem_union_left _ h
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,Multiset.mem_toFinset.mpr hF,hzF⟩)
  have hcard:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos:=union_degree linearCap1 linearCap2 quadCap cubicCap facs1 SF hn
   (fun F hF=> (Multiset.mem_filter.mp hF).2) hdeg hc
  have hcap:=joint_budget65 linearCap1 linearCap2 quadCap cubicCap _ hdeg hlinear1
  exact_mod_cast hcard.trans ((Nat.add_le_add hs0 hpos).trans hcap)
 have hS_nat:S.card≤lineCap linearCap1 linearCap2 quadCap cubicCap:=by exact_mod_cast hS_card
 refine ⟨S,by exact_mod_cast hS_nat, ?_⟩
 intro z hz P hPdeg hA
 have hPnat:P.natDegree≤wY:=by
  by_cases hP0:P=0
  ·simp[hP0]
  ·have:=(Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hPdeg;omega
 have hnot_bad: ¬ BadOn6410 u₀ u₁ (agr z P):=by
  intro hbad
  exact hz ((hS_mem z).mpr ⟨P,hPnat,hA,hbad⟩)
 unfold BadOn6410 B6407HybridP64.BadOn6407 at hnot_bad;push Not at hnot_bad
 obtain ⟨P₀,P₁,hP₀_deg,hP₁_deg,hagree⟩:=hnot_bad
 have hP₀_lt:P₀.degree<(wY+1:ℕ):=by
  by_cases h0:P₀=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have hP₁_lt:P₁.degree<(wY+1:ℕ):=by
  by_cases h0:P₁=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have hP_eq:P=P₀+Polynomial.C z*P₁:=by
  let D:=P-(P₀+Polynomial.C z*P₁)
  have hD_deg:D.natDegree≤wY:=by
   refine (Polynomial.natDegree_sub_le _ _).trans (max_le hPnat ?_)
   exact (Polynomial.natDegree_add_le _ _).trans (max_le hP₀_deg ((Polynomial.natDegree_C_mul_le _ _).trans hP₁_deg))
  have hD_zero:D=0:=by
   by_contra hDne
   let roots_im:=(agr z P).image BinaryIRSProfile.domain
   have hsub:roots_im ⊆ D.roots.toFinset:=by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
    rw[Multiset.mem_toFinset,Polynomial.mem_roots hDne,Polynomial.IsRoot.def]
    have hPi:P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
     (mem_polynomialAgreementSet _ _ _ _).mp hi
    have ⟨h0i,h1i⟩:=hagree i hi
    simp[D,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hPi,h0i,h1i]
   have hcard_r:A≤D.natDegree:=by
    calc
     A≤(agr z P).card:=hA
     _=roots_im.card:=(Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective).symm
     _≤D.roots.toFinset.card:=Finset.card_le_card hsub
     _≤D.roots.card:=Multiset.toFinset_card_le _
     _≤D.natDegree:=Polynomial.card_roots' D
   norm_num[A,wY] at hcard_r hD_deg;omega
  exact sub_eq_zero.mp hD_zero
 refine ⟨P₀,P₁,hP₀_lt,hP₁_lt,hP_eq, ?_⟩
 ext i
 rw[mem_polynomialAgreementSet,mem_commonPolynomialAgreementSet]
 constructor
 ·intro hi;exact hagree i ((mem_polynomialAgreementSet _ _ _ _).mpr hi)
 ·rintro ⟨h0i,h1i⟩;rw[hP_eq];simp[h0i,h1i]
theorem assemble_s3 {linearCap1 linearCap2 quadCap cubicCap listCap:ℕ}
  (linearBound:LinearFactorBound linearCap1 linearCap2)
  (quadraticBound:QuadraticCount quadCap) (cubicBound:CubicCount cubicCap)
  (hlinear1:12000000000000≤linearCap1) (hlinear2:10000000000000≤linearCap2)
  (hbudget:lineCap linearCap1 linearCap2 quadCap cubicCap+listCap≤2^64):
  ∃ mcaCap:ℕ,mcaCap+listCap≤2^64 ∧
   LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ):=
 ⟨_,hbudget,line_bound_of_factors hlinear1 (positive_s3 linearBound quadraticBound cubicBound ((by decide : 10000000000000≤12000000000000).trans hlinear1) hlinear2)⟩
