import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Ordinary.Equation
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.PowerToLine
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.LineToAffine
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace ukA
open Polynomial MvPolynomial PolynomialDifferential ReedSolomon
open CoreDefinitions ProximityGap ToyProblem
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi
open scoped BigOperators NNReal Polynomial
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
noncomputable def uep {F:Type*} [CommRing F] (Φ:Nd (Polynomial F)) (z:F):
  Nd F:=
 Φ.map (Polynomial.mapRingHom (evalRingHom z))
noncomputable def ulR {F:Type*} [CommRing F]:
  Nd (Polynomial F)→+*DifferentialPolynomial (Polynomial F) 0:=
 eval₂RingHom
  (eval₂RingHom MvPolynomial.C (MvPolynomial.X none))
  (MvPolynomial.X (some 0))
lemma Jjq {F:Type*} [CommRing F] (Φ:Nd (Polynomial F))
  (m:Option (Fin 1)→₀ ℕ):
  (ulR Φ).coeff m=(Φ.coeff (m (some 0))).coeff (m none):=by
 classical
 let a:=m none
 let b:=m (some 0)
 have CRx:m=Finsupp.single none a+Finsupp.single (some 0) b:=by
  ext x
  rcases x with _ | x
  ·simp[a]
  ·fin_cases x;simp[b]
 have ACa:ulR Φ=
   ∑ j∈Φ.support,∑ i∈(Φ.coeff j).support,
    MvPolynomial.monomial (Finsupp.single none i+Finsupp.single (some 0) j)
     ((Φ.coeff j).coeff i):=by
  unfold ulR
  change Polynomial.eval₂ _ _ Φ=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl;intro j _
  change Polynomial.eval₂ _ _ (Φ.coeff j)*_=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  rw[MvPolynomial.monomial_eq,Finsupp.prod_add_index']
  ·simp[Finsupp.prod_single_index,mul_assoc]
  ·intro _;simp
  ·intro _ _ _;rw[pow_add]
 rw[ACa,MvPolynomial.coeff_sum]
 simp_rw[MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 have L8:∀ j i,
   (Finsupp.single (none:Option (Fin 1)) i+Finsupp.single (some 0) j=m)↔(j=b∧i=a):=by
  intro j i
  constructor
  ·intro h
   have h1:=congrArg (fun f:Option (Fin 1)→₀ ℕ=>f (some 0)) h
   have h2:=congrArg (fun f:Option (Fin 1)→₀ ℕ=>f none) h
   simp only[Finsupp.add_apply,Finsupp.single_apply,reduceCtorEq,↓reduceIte,zero_add,add_zero] at h1 h2
   exact ⟨h1,h2⟩
  ·rintro ⟨rfl,rfl⟩;exact CRx.symm
 simp_rw[L8]
 by_cases hb:b∈Φ.support
 ·rw[Finset.sum_eq_single b]
  ·by_cases ha:a∈(Φ.coeff b).support
   ·rw[Finset.sum_eq_single a]
    ·simp[a,b]
    ·intro i _ UA;simp[UA]
    ·intro h;exact absurd ha h
   ·have h0:(Φ.coeff b).coeff a=0:=by simpa [Polynomial.mem_support_iff] using ha
    rw[h0]
    apply Finset.sum_eq_zero;intro i hi
    have UA:i≠a:=fun h=>ha (h ▸ hi)
    simp[UA]
  ·intro j _ UA
   apply Finset.sum_eq_zero;intro i _;simp[UA]
  ·intro h;exact absurd hb h
 ·have h0:Φ.coeff b=0:=by simpa [Polynomial.mem_support_iff] using hb
  rw[h0,Polynomial.coeff_zero]
  apply Finset.sum_eq_zero;intro j hj
  apply Finset.sum_eq_zero;intro i _
  have UA:j≠b:=fun h=>hb (h ▸ hj)
  simp[UA]
lemma Jia {F:Type*} [CommRing F] {Φ:Nd (Polynomial F)} (hΦ:Φ≠0):
  ulR Φ≠0:=by
 intro h0
 apply hΦ
 apply Polynomial.ext;intro j
 apply Polynomial.ext;intro i
 have hm:=congrArg (fun p:DifferentialPolynomial (Polynomial F) 0=>
  p.coeff (Finsupp.single none i+Finsupp.single (some 0) j)) h0
 rw[Jjq] at hm
 simpa using hm
lemma Jlj {F:Type*} [CommRing F] (Φ:Nd (Polynomial F)):
  (ulR Φ).degreeOf (some 0)≤Φ.natDegree:=by
 rw[MvPolynomial.degreeOf_eq_sup]
 apply Finset.sup_le
 intro m hm
 have UA:(ulR Φ).coeff m≠0:=MvPolynomial.mem_support_iff.mp hm
 rw[Jjq] at UA
 have FKP:Φ.coeff (m (some 0))≠0:=fun h=>UA (by simp[h])
 exact le_natDegree_of_ne_zero FKP
lemma Jjo {F:Type*} [CommRing F] (Φ:Nd (Polynomial F))
  {H:ℕ} (hH:∀ j i,((Φ.coeff j).coeff i).natDegree≤H):
  MvPolynomial.CoeffNatDegreeLE (ulR Φ) H:=by
 intro m
 rw[Jjq]
 exact hH (m (some 0)) (m none)
theorem Jk1 {F:Type*} [CommRing F]
  (Φ:Nd (Polynomial F)) (z:F) (P:Polynomial F):
  differentialSpecialization (challengeSpecialization (ulR Φ) z) P=
   (uep Φ z).eval P:=by
 induction Φ using Polynomial.induction_on' with
 | add p q hp hq=>
   have h1:ulR (p+q)=ulR p+ulR q:=map_add _ _ _
   have h2:uep (p+q) z=uep p z+uep q z:=by
    unfold uep;simp[Polynomial.map_add]
   rw[h1,h2,Polynomial.eval_add]
   change differentialSpecializationHom P
    (MvPolynomial.map (Polynomial.aeval z).toRingHom (ulR p+ulR q))=_
   rw[map_add,map_add]
   exact congrArg₂ (·+·) hp hq
 | monomial j a=>
   induction a using Polynomial.induction_on' with
   | add r s hr hs=>
     have h1:Polynomial.monomial j (r+s)=Polynomial.monomial j r+Polynomial.monomial j s:=
      map_add (Polynomial.monomial j) r s
     rw[h1]
     have hm1:ulR (Polynomial.monomial j r+Polynomial.monomial j s)=
       ulR (Polynomial.monomial j r)+ulR (Polynomial.monomial j s):=map_add _ _ _
     have hm2:uep (Polynomial.monomial j r+Polynomial.monomial j s) z=
       uep (Polynomial.monomial j r) z+uep (Polynomial.monomial j s) z:=by
      unfold uep;simp[Polynomial.map_add]
     rw[hm1,hm2,Polynomial.eval_add]
     change differentialSpecializationHom P
      (MvPolynomial.map (Polynomial.aeval z).toRingHom
       (ulR (Polynomial.monomial j r)+ulR (Polynomial.monomial j s)))=_
     rw[map_add,map_add]
     exact congrArg₂ (·+·) hr hs
   | monomial i c=>
     have Ed6:ulR (Polynomial.monomial j (Polynomial.monomial i c))=
       MvPolynomial.C c*MvPolynomial.X none^i*MvPolynomial.X (some 0)^j:=by
      unfold ulR
      change Polynomial.eval₂ _ _ (Polynomial.monomial j (Polynomial.monomial i c))=_
      rw[Polynomial.eval₂_monomial]
      change Polynomial.eval₂ _ _ (Polynomial.monomial i c)*_=_
      rw[Polynomial.eval₂_monomial]
     have C1L:(uep (Polynomial.monomial j (Polynomial.monomial i c)) z).eval P=
       (Polynomial.C (c.eval z)*Polynomial.X^i)*P^j:=by
      unfold uep
      rw[Polynomial.map_monomial]
      change (Polynomial.monomial j (Polynomial.map (Polynomial.evalRingHom z) (Polynomial.monomial i c))).eval P=_
      rw[Polynomial.map_monomial,Polynomial.eval_monomial,
       Polynomial.coe_evalRingHom,← Polynomial.C_mul_X_pow_eq_monomial]
     rw[Ed6,C1L]
     simp[challengeSpecialization,differentialSpecialization,differentialSpecializationHom]
noncomputable abbrev GSL:
  Set (Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld):=
 Code.interleavedCodeSet (κ:=Fin 2)
  (BinaryIRSProfile.code:Set (Idx→Fin BinaryIRSProfile.interleaving→Fld))
lemma SRz {m q t:ℕ} (hm:0<m) (hq:m*2^t≤q):
  (m:ENNReal)/(q:ENNReal)≤1/2^t:=by
 have hm0:(m:ENNReal)≠0:=by exact_mod_cast hm.ne'
 have Lq:(m:ENNReal) ≠ ⊤:=ENNReal.natCast_ne_top m
 have hqE:((m*2^t:ℕ):ENNReal)≤(q:ENNReal):=by exact_mod_cast hq
 have BHC:((m*2^t:ℕ):ENNReal)=(m:ENNReal)*2^t:=by push_cast;ring
 calc
  (m:ENNReal)/(q:ENNReal)
   ≤(m:ENNReal)/((m*2^t:ℕ):ENNReal):=ENNReal.div_le_div_left hqE _
  _=(m:ENNReal)/((m:ENNReal)*2^t):=by rw[BHC]
  _=(m:ENNReal)*1/((m:ENNReal)*2^t):=by rw[mul_one]
  _=1/2^t:=ENNReal.mul_div_mul_left 1 (2^t) hm0 Lq
end ukA
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.uzr
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped NNReal
set_option maxRecDepth 65536
set_option exponentiation.threshold 14000
abbrev Dmn:ℕ:=545
abbrev Px:ℕ:=1842
abbrev BAu:ℕ:=1476660
noncomputable abbrev radius:=claimedRadius Dmn Px
theorem admissible:radius∈Set.Ioo (0:ℝ≥0) BinaryIRSProfile.minRelativeDistance:=by
 norm_num[radius,claimedRadius,BinaryIRSProfile.minRelativeDistance]
theorem Rh5 {n:ℕ} (h:(Fintype.card BinaryIRSProfile.Index:ℝ)*(1-(radius:ℝ))≤n):
  BAu≤n:=by
 rw[BinaryIRSProfile.card_index] at h
 have h':(1476659:ℝ)<(2097152:ℝ)*(1-(radius:ℝ)):=by
  norm_num[radius,claimedRadius]
 exact_mod_cast h'.trans_le h
/--Eliminate a common positive Px before taking the last AEK. -/
private theorem Lx:
  (1297:ℕ)^12800*2^6478≤(1842:ℕ)^12800:=by decide+kernel
private theorem M5 {p q k:ℕ} (hq:0<q)
  (hbound:p^12800*2^k≤q^12800):
  ((p:ℝ≥0)/q)^128≤(2:ℝ≥0)^(-((k:ℝ)/100)):=by
 have hv:(0:ℝ≥0)<q:=by exact_mod_cast hq
 refine le_of_pow_le_pow_left₀ (n:=100) (by decide) zero_le ?_
 rw[← pow_mul,← NNReal.rpow_natCast ((2:ℝ≥0)^(-((k:ℝ)/100))) 100,
   ← NNReal.rpow_mul,show -((k:ℝ)/100)*(↑(100:ℕ):ℝ)= -(k:ℝ) by push_cast;ring,
   NNReal.rpow_neg (2:ℝ≥0) (k:ℝ),NNReal.rpow_natCast,inv_eq_one_div,div_pow,
   div_le_div_iff₀ (pow_pos hv _) (pow_pos (by norm_num) _),one_mul]
 exact_mod_cast hbound
theorem score:(1-radius)^BinaryIRSProfile.repetitions≤claimedError 6478:=by
 have BVC:radius≤1:=by
  change (545:ℝ≥0)/1842≤1
  rw[div_le_iff₀ (by positivity)]
  norm_num
 have hr:1-radius=(1297:ℝ≥0)/1842:=by
  apply NNReal.eq
  rw[NNReal.coe_sub BVC]
  norm_num[radius,claimedRadius]
 rw[hr]
 exact M5 (p:=1297) (q:=1842) (k:=6478) (by decide) Lx
end ProximityPrize.SubmissionBinaryLower.uzr
/-! The final protocol Cit at the 64.74-bit radius `79,382,143/2^28`,
following PR 694's scalar projection argument. The two hypotheses are the
line exact-BAu bound and the scalar-list bound at `A=1,476,980`. -/
namespace ProximityPrize.SubmissionBinaryLower.uAnq
open Polynomial MvPolynomial PolynomialDifferential ReedSolomon CoreDefinitions ProximityGap ToyProblem
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ukA
open scoped BigOperators NNReal Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
private abbrev A:ℕ:=uzr.BAu
private abbrev K3:ℕ:=uzr.Dmn
private abbrev K2:ℕ:=uzr.Px
private noncomputable abbrev radius:ℝ≥0:=uzr.radius
def GRV (L:ℕ):Prop:=
 ∀ (u:Idx→Fld) (T:Finset (Polynomial Fld)),
  (∀ p∈T,p.natDegree≤wY∧
   A≤(Finset.univ.filter fun i:Idx=>p.eval (BinaryIRSProfile.domain i)=u i).card)→
  T.card≤L
private lemma M8 {F ι α:Type*} [Field F] [Fintype F]
  [Fintype ι] [Nonempty ι] (T':Finset α) (P:α→ι→Polynomial F)
  (DeU:∀ c1∈T',∀ c2∈T',c1≠c2→∃ ab:ι,P c1 ab≠P c2 ab)
  (BVC:T'.card*(T'.card-1)<Fintype.card F):
  ∃ w:ι→F,Set.InjOn (fun c=>∑ ab:ι,Polynomial.C (w ab)*P c ab) (T':Set α):=by
 classical
 let W:=ι→F
 let badPair (c1 c2:α):Finset W:=
  Finset.univ.filter fun w:W=>
   (∑ ab:ι,Polynomial.C (w ab)*P c1 ab)=(∑ ab:ι,Polynomial.C (w ab)*P c2 ab)
 have Kj:∀ c1∈T',∀ c2∈T',c1≠c2→
   (badPair c1 c2).card*Fintype.card F≤Fintype.card W:=by
  intro c1 hc1 c2 hc2 UA
  obtain ⟨ab0,hab0⟩:=DeU c1 hc1 c2 hc2 UA
  let proj:W→({ ab:ι//ab≠ab0}→F):=fun w x=>w x.1
  have hinj:Set.InjOn proj (badPair c1 c2:Set W):=by
   intro w1 hw1 w2 hw2 hproj
   have h1:(∑ ab:ι,Polynomial.C (w1 ab)*(P c1 ab-P c2 ab))=0:=by
    have hm:=(Finset.mem_filter.mp (Finset.mem_coe.mp hw1)).2
    simp_rw[mul_sub];rw[Finset.sum_sub_distrib,sub_eq_zero];exact hm
   have h2:(∑ ab:ι,Polynomial.C (w2 ab)*(P c1 ab-P c2 ab))=0:=by
    have hm:=(Finset.mem_filter.mp (Finset.mem_coe.mp hw2)).2
    simp_rw[mul_sub];rw[Finset.sum_sub_distrib,sub_eq_zero];exact hm
   have CRv:(∑ ab:ι,Polynomial.C (w1 ab-w2 ab)*(P c1 ab-P c2 ab))=0:=by
    simp_rw[map_sub,sub_mul];rw[Finset.sum_sub_distrib,h1,h2,sub_self]
   rw[Finset.sum_eq_single ab0] at CRv
   ·have hzero:=(mul_eq_zero.mp CRv).resolve_right (sub_ne_zero.mpr hab0)
    have hw0:w1 ab0=w2 ab0:=sub_eq_zero.mp (Polynomial.C_eq_zero.mp hzero)
    funext ab
    by_cases h:ab=ab0
    ·rw[h,hw0]
    ·exact congrFun hproj ⟨ab,h⟩
   ·intro ab _ hne_ab
    have heq:w1 ab=w2 ab:=congrFun hproj ⟨ab,hne_ab⟩
    rw[heq,sub_self,map_zero,zero_mul]
   ·intro h;exact absurd (Finset.mem_univ _) h
  have hle:=Finset.card_le_card_of_injOn proj (fun _ _=>Finset.mem_univ _) hinj
  have LI:Fintype.card W=Fintype.card ({ ab:ι//ab≠ab0}→F)*Fintype.card F:=by
   simp only[W,Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_unique]
   have AGG:1≤Fintype.card ι:=Fintype.card_pos
   rw[← pow_succ,Nat.sub_add_cancel AGG]
  rw[LI]
  exact Nat.mul_le_mul_right _ (by simpa only [Finset.card_univ] using hle)
 let DcD:=(T' ×ˢ T').filter fun p=>p.1≠p.2
 have K8:DcD.card≤T'.card*(T'.card-1):=by
  have h1:DcD.card+T'.card=(T' ×ˢ T').card:=by
   have C7Q:Disjoint DcD ((T' ×ˢ T').filter fun p=>p.1=p.2):=by
    rw[Finset.disjoint_left];intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
   have LL:DcD ∪ ((T' ×ˢ T').filter fun p=>p.1=p.2)=T' ×ˢ T':=by
    ext p;simp only[DcD,Finset.mem_union,Finset.mem_filter]
    by_cases he:p.1=p.2<;>simp[he]
   have Ln:((T' ×ˢ T').filter fun p=>p.1=p.2).card=T'.card:=by
    rw[show ((T' ×ˢ T').filter fun p=>p.1=p.2)=T'.image (fun c=>(c,c)) from by
     ext ⟨a,b⟩;simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_image,Prod.mk.injEq]
     constructor
     ·rintro ⟨⟨ha,_⟩,rfl⟩;exact ⟨a,ha,rfl,rfl⟩
     ·rintro ⟨c,hc,rfl,rfl⟩;exact ⟨⟨hc,hc⟩,rfl⟩]
    exact Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).1)
   rw[← Ln,← Finset.card_union_of_disjoint C7Q,LL]
  rw[Finset.card_product] at h1
  cases hT:T'.card with
  | zero=>rw[hT] at h1;omega
  | succ k=>rw[hT] at h1;simp only[Nat.add_sub_cancel];nlinarith
 let Dnn:=DcD.biUnion fun p=>badPair p.1 p.2
 have OeZ:Dnn.card<Fintype.card W:=by
  have h1:Dnn.card*Fintype.card F≤DcD.card*Fintype.card W:=by
   calc
    Dnn.card*Fintype.card F
     ≤(∑ p∈DcD,(badPair p.1 p.2).card)*Fintype.card F:=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _=∑ p∈DcD,(badPair p.1 p.2).card*Fintype.card F:=Finset.sum_mul _ _ _
    _≤∑ _p∈DcD,Fintype.card W:=Finset.sum_le_sum fun p hp=>by
      have AEr:=Finset.mem_filter.mp hp
      have BCl:=Finset.mem_product.mp AEr.1
      exact Kj p.1 BCl.1 p.2 BCl.2 AEr.2
    _=DcD.card*Fintype.card W:=by simp
  have LR:0<Fintype.card W:=Fintype.card_pos
  have h2:DcD.card*Fintype.card W<Fintype.card F*Fintype.card W:=
   Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt K8 BVC) LR
  have h3:Dnn.card*Fintype.card F<Fintype.card W*Fintype.card F:=by linarith
  exact Nat.lt_of_mul_lt_mul_right h3
 have Lo:∃ w:W,w ∉ Dnn:=by
  by_contra A3f;push Not at A3f
  have AQ2:(Finset.univ:Finset W) ⊆ Dnn:=fun w _=>A3f w
  have:=Finset.card_le_card AQ2
  rw[Finset.card_univ] at this
  omega
 obtain ⟨w,hw⟩:=Lo
 refine ⟨w,fun c1 hc1 c2 hc2 heq=>?_⟩
 by_contra UA
 apply hw
 exact Finset.mem_biUnion.mpr ⟨(c1,c2),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc1,hc2⟩,UA⟩,
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩⟩
theorem SNB {L:ℕ} (L7:GRV L)
  (K5:(L+1)*L<Fintype.card Fld):
  Code.Lambda GSL (radius:ℝ)≤(L:ℕ∞):=by
 classical
 apply Code.Lambda_le_of_forall_finset_card_le
 intro Atw T hT
 by_contra hgt
 push Not at hgt
 obtain ⟨T',hT'sub,HXB⟩:=Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
 have ByL:∀ c∈T',∀ (a:Fin 2) (b:Fin BinaryIRSProfile.interleaving),
   ∃ p:Polynomial Fld,p.natDegree≤wY∧∀ i:Idx,p.eval (BinaryIRSProfile.domain i)=c i a b:=by
  intro c hc a b
  have AEr:c∈GSL:=(Code.mem_closeCodewordsRel_iff.mp (hT c (hT'sub hc))).1
  have B6i:(fun i=>c i a)∈(BinaryIRSProfile.code:Set _):=AEr a
  change (fun i=>c i a)∈ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
   BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving at B6i
  have ATm:(fun i=>c i a b)∈ReedSolomon.code BinaryIRSProfile.domain BinaryIRSProfile.baseDimension:=by
   rw[← BinaryIRSProfile.totalDimension_div_interleaving]
   exact B6i b
  rw[ReedSolomon.mem_code_iff_exists_polynomial] at ATm
  obtain ⟨p,FKS,Clg⟩:=ATm
  refine ⟨p,?_,?_⟩
  ·by_cases hp0:p=0
   ·simp[hp0]
   ·have hlt:p.natDegree<BinaryIRSProfile.baseDimension:=
     (Polynomial.natDegree_lt_iff_degree_lt hp0).2 FKS
    norm_num[BinaryIRSProfile.baseDimension,wY] at hlt ⊢;omega
  ·intro i
   have:=congrFun Clg i
   simpa [ReedSolomon.evalOnPoints] using this.symm
 let P (c:Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld)
   (ab:Fin 2 × Fin BinaryIRSProfile.interleaving):Polynomial Fld:=
  if hc:c∈T' then Classical.choose (ByL c hc ab.1 ab.2) else 0
 have DPy:∀ c∈T',∀ (ab:Fin 2 × Fin BinaryIRSProfile.interleaving),(P c ab).natDegree≤wY∧
   ∀ i:Idx,(P c ab).eval (BinaryIRSProfile.domain i)=c i ab.1 ab.2:=by
  intro c hc ab;simp only[P,dite_eq_left,hc];exact Classical.choose_spec (ByL c hc ab.1 ab.2)
 have DeU:∀ c1∈T',∀ c2∈T',c1≠c2→
   ∃ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,P c1 ab≠P c2 ab:=by
  intro c1 hc1 c2 hc2 UA
  by_contra A3f;push Not at A3f
  apply UA;funext i a b
  rw[← (DPy c1 hc1 (a,b)).2 i,← (DPy c2 hc2 (a,b)).2 i,A3f (a,b)]
 have BVC:T'.card*(T'.card-1)<Fintype.card Fld:=by
  rw[HXB,Nat.succ_eq_add_one,Nat.add_sub_cancel];exact K5
 have:Nonempty (Fin 2 × Fin BinaryIRSProfile.interleaving):=⟨(0,⟨0,by norm_num[BinaryIRSProfile.interleaving]⟩)⟩
 obtain ⟨w,hinj_comb⟩:=M8 T' P DeU BVC
 let K7:Idx→Fld:=fun i=>∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,w ab*Atw i ab.1 ab.2
 let comb (c:Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld):Polynomial Fld:=
  ∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,Polynomial.C (w ab)*P c ab
 let K6:Finset (Polynomial Fld):=T'.image comb
 have M9:K6.card=L+1:=by
  rw[Finset.card_image_of_injOn hinj_comb,HXB]
 have Ls:∀ q∈K6,q.natDegree≤wY∧
   A≤(Finset.univ.filter fun i:Idx=>q.eval (BinaryIRSProfile.domain i)=K7 i).card:=by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨c,hcT',rfl⟩
  refine ⟨?_,?_⟩
  ·refine (natDegree_sum_le _ _).trans (Finset.sup_le fun ab _=>?_)
   exact (natDegree_C_mul_le _ _).trans (DPy c hcT' ab).1
  ·have K4:=(Code.mem_closeCodewordsRel_iff.mp (hT c (hT'sub hcT'))).2
   rw[Code.relHammingDist_coe,BinaryIRSProfile.card_index] at K4
   have L5:A≤(Finset.univ.filter fun i:Idx=>c i=Atw i).card:=by
    have ACa:=Code.agree_add_hammingDist (u:=Atw) (v:=c)
    rw[BinaryIRSProfile.card_index] at ACa
    have MDz:((radius:ℝ≥0):ℝ)=(K3:ℝ)/(K2:ℝ):=by
     simp[radius,uzr.radius,claimedRadius,K3,K2]
    rw[MDz] at K4
    have GcF:(hammingDist Atw c:ℝ)≤(N:ℝ)*((K3:ℝ)/(K2:ℝ)):=by
     rw[div_le_iff₀ (by norm_num)] at K4
     rw[show ((2097152:ℕ):ℝ)=(N:ℝ) by norm_num[N],mul_comm] at K4
     exact K4
    have MM:hammingDist Atw c≤620492:=by
     have:(N:ℝ)*((K3:ℝ)/(K2:ℝ))<620493:=by
      norm_num[N,K3,K2]
     have:hammingDist Atw c<620493:=by exact_mod_cast (lt_of_le_of_lt GcF this)
     omega
    have L6:(Finset.univ.filter fun i:Idx=>c i=Atw i).card=
      2097152-hammingDist Atw c:=by
     have:(Finset.univ.filter fun i:Idx=>Atw i=c i).card+hammingDist Atw c=2097152:=by
      simpa [Code.agree] using ACa
     have heq:(Finset.univ.filter fun i:Idx=>c i=Atw i)=
       (Finset.univ.filter fun i:Idx=>Atw i=c i):=by
      ext i;simp[eq_comm]
     rw[heq];omega
    rw[L6];norm_num[A];omega
   refine L5.trans (Finset.card_le_card fun i hi=>?_)
   simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
   dsimp[comb,K7]
   change (evalRingHom (BinaryIRSProfile.domain i))
    (∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,Polynomial.C (w ab)*P c ab)=_
   rw[map_sum]
   apply Finset.sum_congr rfl;intro ab _
   change (Polynomial.C (w ab)*P c ab).eval (BinaryIRSProfile.domain i)=_
   rw[Polynomial.eval_mul,Polynomial.eval_C,(DPy c hcT' ab).2 i,hi]
 have hle:=L7 K7 K6 Ls
 omega
theorem Sfs {C6s DEm:ℕ}
  (AGG:0<C6s+DEm)
  (C6V:C6s+DEm≤2^64)
  (IuA:LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (C6s:ℝ))
  (LP:GRV DEm):
  ProtocolClaim 6478 K3 K2 where
 admissible:=uzr.admissible
 reduction:=by
  have K5:(DEm+1)*DEm<Fintype.card Fld:=by
   rw[show Fintype.card Fld=2^(192:ℕ) from BF64.card_ext3]
   have hle:DEm≤2^64:=by omega
   nlinarith
  have L9:A≤⌈(Fintype.card Idx:ℝ)*(1-(radius:ℝ))⌉₊:=uzr.Rh5 (Nat.le_ceil _)
  have Lw:mcaError (AffineLineGenerator Fld) BinaryIRSProfile.code (radius:ℝ)≤
    (C6s:ENNReal)/(Fintype.card Fld:ENNReal):=by
   calc
    _≤mcaError (AffineLineGenerator Fld) BinaryIRSProfile.baseCode (radius:ℝ):=by
      simpa [BinaryIRSProfile.code,BinaryIRSProfile.baseCode,
       ReedSolomon.Interleaved.irsCode,BinaryIRSProfile.totalDimension_div_interleaving] using
       (ProximityGap.mcaError_interleaved_le BinaryIRSProfile.baseCode
        BinaryIRSProfile.interleaving radius (by norm_num[BinaryIRSProfile.interleaving]))
    _≤ENNReal.ofReal ((C6s:ℝ)/(Fintype.card Fld:ℝ)):=by
      have hk:BinaryIRSProfile.baseDimension=wY+1:=by norm_num[BinaryIRSProfile.baseDimension,wY]
      simpa [BinaryIRSProfile.baseCode,hk] using
       mcaError_affineLine_le_of_exactAgreement BinaryIRSProfile.domain (C6s:ℝ) IuA (radius:ℝ) L9
    _=(C6s:ENNReal)/(Fintype.card Fld:ENNReal):=by
      rw[ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
       ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  have K9:(Code.Lambda GSL (radius:ℝ)).toNat≤DEm:=
   ENat.toNat_le_of_le_natCast (SNB LP K5)
  have LC:
    ((Code.Lambda GSL (radius:ℝ)).toNat:ENNReal)/(Fintype.card Fld:ENNReal)≤
     (DEm:ENNReal)/(Fintype.card Fld:ENNReal):=
   ENNReal.div_le_div_right (by exact_mod_cast K9) _
  have Lg:ToyProblem.certifiedGammaError BinaryIRSProfile.code radius≤
    (1:ℝ≥0)/2^(128:ℕ):=by
   rw[← ENNReal.coe_le_coe,coe_certifiedGammaError]
   push_cast
   calc
    mcaError (AffineLineGenerator Fld) BinaryIRSProfile.code (radius:ℝ)+
      ((Code.Lambda
       ((BinaryIRSProfile.code ^⋈ (Fin 2):
        ModuleCode Idx Fld (Fin 2→Fin BinaryIRSProfile.interleaving→Fld)):
        Set (Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld))
       (radius:ℝ)).toNat:ENNReal)/(Fintype.card Fld:ENNReal)
     ≤(C6s:ENNReal)/(Fintype.card Fld:ENNReal)+
      (DEm:ENNReal)/(Fintype.card Fld:ENNReal):=by
       apply add_le_add Lw;simpa [GSL] using LC
    _=((C6s+DEm:ℕ):ENNReal)/(Fintype.card Fld:ENNReal):=by
       rw[← ENNReal.add_div];push_cast;rfl
    _≤(1:ENNReal)/2^(128:ℕ):=by
       apply SRz AGG
       rw[show Fintype.card Fld=2^(192:ℕ) from BF64.card_ext3]
       calc
        (C6s+DEm)*2^128≤2^64*2^128:=Nat.mul_le_mul_right _ C6V
        _=2^192:=by norm_num
  have I8W:ToyProblem.certifiedGammaError BinaryIRSProfile.code radius≤reductionTarget:=
   Lg.trans (by norm_num[reductionTarget,ProximityGap.prizeThreshold,div_le_iff₀])
  have hr:claimedRadius K3 K2=radius:=rfl
  have hc:ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
    BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving=BinaryIRSProfile.code:=rfl
  rw[ToyProblem.Impl.IRS.certifiedGammaError,hr,hc]
  exact I8W
 score:=uzr.score
