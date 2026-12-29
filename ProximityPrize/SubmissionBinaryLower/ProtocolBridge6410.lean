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
noncomputable def uep {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F)) (z:F):
  BiPoly F:=
 Φ.map (Polynomial.mapRingHom (evalRingHom z))
noncomputable def ulR {F:Type*} [CommRing F]:
  BiPoly (Polynomial F) →+* DifferentialPolynomial (Polynomial F) 0:=
 eval₂RingHom
  (eval₂RingHom MvPolynomial.C (MvPolynomial.X none))
  (MvPolynomial.X (some 0))
lemma uAap {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F))
  (m:Option (Fin 1) →₀ ℕ):
  (ulR Φ).coeff m=(Φ.coeff (m (some 0))).coeff (m none):=by
 classical
 let a:=m none
 let b:=m (some 0)
 have hm_eq:m=Finsupp.single none a+Finsupp.single (some 0) b:=by
  ext x
  rcases x with _ | x
  ·simp[a]
  ·fin_cases x;simp[b]
 have hsum:ulR Φ =
   ∑ j∈Φ.support, ∑ i∈(Φ.coeff j).support,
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
 rw[hsum,MvPolynomial.coeff_sum]
 simp_rw[MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 have hfin_eq: ∀ j i,
   (Finsupp.single (none:Option (Fin 1)) i+Finsupp.single (some 0) j=m)↔(j=b∧i=a):=by
  intro j i
  constructor
  ·intro h
   have h1:=congrArg (fun f:Option (Fin 1) →₀ ℕ=> f (some 0)) h
   have h2:=congrArg (fun f:Option (Fin 1) →₀ ℕ=> f none) h
   simp only[Finsupp.add_apply,Finsupp.single_apply,reduceCtorEq, ↓reduceIte,zero_add,add_zero] at h1 h2
   exact ⟨h1,h2⟩
  ·rintro ⟨rfl,rfl⟩;exact hm_eq.symm
 simp_rw[hfin_eq]
 by_cases hb:b∈Φ.support
 ·rw[Finset.sum_eq_single b]
  ·by_cases ha:a∈(Φ.coeff b).support
   ·rw[Finset.sum_eq_single a]
    ·simp[a,b]
    ·intro i _ hne;simp[hne]
    ·intro h;exact absurd ha h
   ·have h0:(Φ.coeff b).coeff a=0:=by simpa [Polynomial.mem_support_iff] using ha
    rw[h0]
    apply Finset.sum_eq_zero;intro i hi
    have hne:i≠a:=fun h=> ha (h ▸ hi)
    simp[hne]
  ·intro j _ hne
   apply Finset.sum_eq_zero;intro i _;simp[hne]
  ·intro h;exact absurd hb h
 ·have h0:Φ.coeff b=0:=by simpa [Polynomial.mem_support_iff] using hb
  rw[h0,Polynomial.coeff_zero]
  apply Finset.sum_eq_zero;intro j hj
  apply Finset.sum_eq_zero;intro i _
  have hne:j≠b:=fun h=> hb (h ▸ hj)
  simp[hne]
lemma uAZ8 {F:Type*} [CommRing F] {Φ:BiPoly (Polynomial F)} (hΦ:Φ≠0):
  ulR Φ≠0:=by
 intro h0
 apply hΦ
 apply Polynomial.ext;intro j
 apply Polynomial.ext;intro i
 have hm:=congrArg (fun p:DifferentialPolynomial (Polynomial F) 0=>
  p.coeff (Finsupp.single none i+Finsupp.single (some 0) j)) h0
 rw[uAap] at hm
 simpa using hm
lemma uAcu {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F)):
  (ulR Φ).degreeOf (some 0)≤Φ.natDegree:=by
 rw[MvPolynomial.degreeOf_eq_sup]
 apply Finset.sup_le
 intro m hm
 have hne:(ulR Φ).coeff m≠0:=MvPolynomial.mem_support_iff.mp hm
 rw[uAap] at hne
 have hne_j:Φ.coeff (m (some 0))≠0:=fun h=> hne (by simp[h])
 exact le_natDegree_of_ne_zero hne_j
lemma uAan {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F))
  {H:ℕ} (hH: ∀ j i,((Φ.coeff j).coeff i).natDegree≤H):
  MvPolynomial.CoeffNatDegreeLE (ulR Φ) H:=by
 intro m
 rw[uAap]
 exact hH (m (some 0)) (m none)
theorem uAc9 {F:Type*} [CommRing F]
  (Φ:BiPoly (Polynomial F)) (z:F) (P:Polynomial F):
  differentialSpecialization (challengeSpecialization (ulR Φ) z) P =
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
   exact congrArg₂ (· + ·) hp hq
 | monomial j a=>
   induction a using Polynomial.induction_on' with
   | add r s hr hs=>
     have h1:Polynomial.monomial j (r+s)=Polynomial.monomial j r+Polynomial.monomial j s:=
      map_add (Polynomial.monomial j) r s
     rw[h1]
     have hm1:ulR (Polynomial.monomial j r+Polynomial.monomial j s) =
       ulR (Polynomial.monomial j r)+ulR (Polynomial.monomial j s):=map_add _ _ _
     have hm2:uep (Polynomial.monomial j r+Polynomial.monomial j s) z =
       uep (Polynomial.monomial j r) z+uep (Polynomial.monomial j s) z:=by
      unfold uep;simp[Polynomial.map_add]
     rw[hm1,hm2,Polynomial.eval_add]
     change differentialSpecializationHom P
      (MvPolynomial.map (Polynomial.aeval z).toRingHom
       (ulR (Polynomial.monomial j r)+ulR (Polynomial.monomial j s)))=_
     rw[map_add,map_add]
     exact congrArg₂ (· + ·) hr hs
   | monomial i c=>
     have hLHS:ulR (Polynomial.monomial j (Polynomial.monomial i c)) =
       MvPolynomial.C c*MvPolynomial.X none^i*MvPolynomial.X (some 0)^j:=by
      unfold ulR
      change Polynomial.eval₂ _ _ (Polynomial.monomial j (Polynomial.monomial i c))=_
      rw[Polynomial.eval₂_monomial]
      change Polynomial.eval₂ _ _ (Polynomial.monomial i c)*_=_
      rw[Polynomial.eval₂_monomial]
     have hRHS:(uep (Polynomial.monomial j (Polynomial.monomial i c)) z).eval P =
       (Polynomial.C (c.eval z)*Polynomial.X^i)*P^j:=by
      unfold uep
      rw[Polynomial.map_monomial]
      change (Polynomial.monomial j (Polynomial.map (Polynomial.evalRingHom z) (Polynomial.monomial i c))).eval P=_
      rw[Polynomial.map_monomial,Polynomial.eval_monomial,
       Polynomial.coe_evalRingHom,← Polynomial.C_mul_X_pow_eq_monomial]
     rw[hLHS,hRHS]
     simp[challengeSpecialization,differentialSpecialization,differentialSpecializationHom]
noncomputable abbrev SquaredCode:
  Set (Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld):=
 Code.interleavedCodeSet (κ:=Fin 2)
  (BinaryIRSProfile.code:Set (Idx→Fin BinaryIRSProfile.interleaving→Fld))
lemma uCZQ {m q t:ℕ} (hm:0 < m) (hq:m*2^t≤q):
  (m:ENNReal)/(q:ENNReal)≤1/2^t:=by
 have hm0:(m:ENNReal)≠0:=by exact_mod_cast hm.ne'
 have hmtop:(m:ENNReal) ≠ ⊤ :=ENNReal.natCast_ne_top m
 have hqE:((m*2^t:ℕ):ENNReal)≤(q:ENNReal):=by exact_mod_cast hq
 have hcast:((m*2^t:ℕ):ENNReal)=(m:ENNReal)*2^t:=by push_cast;ring
 calc
  (m:ENNReal)/(q:ENNReal)
   ≤ (m:ENNReal)/((m*2^t:ℕ):ENNReal):=ENNReal.div_le_div_left hqE _
  _=(m:ENNReal)/((m:ENNReal)*2^t):=by rw[hcast]
  _=(m:ENNReal)*1/((m:ENNReal)*2^t):=by rw[mul_one]
  _=1/2^t:=ENNReal.mul_div_mul_left 1 (2^t) hm0 hmtop
end ukA
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.uzr
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped NNReal
set_option maxRecDepth 65536
set_option exponentiation.threshold 14000
abbrev numerator:ℕ:=2728253386372618313
abbrev denominator:ℕ:=9223372036854575269
abbrev agreement:ℕ:=1476820
noncomputable abbrev radius:=claimedRadius numerator denominator
theorem admissible:radius∈Set.Ioo (0:ℝ≥0) BinaryIRSProfile.minRelativeDistance:=by
 norm_num[radius,claimedRadius,BinaryIRSProfile.minRelativeDistance]
theorem uBTO {n:ℕ} (h:(Fintype.card BinaryIRSProfile.Index:ℝ)*(1-(radius:ℝ))≤n):
  agreement≤n:=by
 rw[BinaryIRSProfile.card_index] at h
 have h':(1476819:ℝ)<(2097152:ℝ)*(1-(radius:ℝ)):=by
  norm_num[radius,claimedRadius]
 exact_mod_cast h'.trans_le h
/-- Eliminate a common positive denominator before taking the last power. -/
private theorem uBCu (x y a b t n : ℕ) (hb : 0 < b)
    (h : x * b ≤ y * a) (k : a ^ n * t ≤ b ^ n) :
    x ^ n * t ≤ y ^ n := by
  have h₁ := Nat.pow_le_pow_left h n
  rw [Nat.mul_pow, Nat.mul_pow] at h₁
  apply Nat.le_of_mul_le_mul_right (c := b ^ n) _ (Nat.pow_pos hb)
  calc
    x ^ n * t * b ^ n = x ^ n * b ^ n * t := Nat.mul_right_comm _ _ _
    _ ≤ y ^ n * a ^ n * t := Nat.mul_le_mul_right _ h₁
    _ = y ^ n * (a ^ n * t) := Nat.mul_assoc _ _ _
    _ ≤ y ^ n * b ^ n := Nat.mul_le_mul_left _ k

private theorem uDKW (p q a b c d r : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : p ^ 16 * 2 ^ 8 * b ≤ q ^ 16 * a)
    (k : a ^ 25 * 2 ^ 2 * d ≤ b ^ 25 * c)
    (l : c ^ 32 * 2 ^ r ≤ d ^ 32) :
    p ^ 12800 * 2 ^ (6400 + (64 + r)) ≤ q ^ 12800 := by
  have hk := uBCu (a ^ 25 * 2 ^ 2) (b ^ 25) c d (2 ^ r) 32 hd k l
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul] at hk
  have hp := uBCu (p ^ 16 * 2 ^ 8) (q ^ 16) a b (2 ^ (64 + r)) 800 hb h hk
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul] at hp
  exact hp

private theorem uCPG:
  (6495118650481956956:ℕ)^12800*2^6476≤(9223372036854575269:ℕ)^12800:=
  uDKW 6495118650481956956 9223372036854575269 936262863 1000000000 770912213 1000000000 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem uDKX {p q k:ℕ} (hq:0<q)
  (hbound:p^12800*2^k≤q^12800):
  ((p:ℝ≥0)/q)^128≤(2:ℝ≥0)^(-((k:ℝ)/100)):=by
 have hv:(0:ℝ≥0)<q:=by exact_mod_cast hq
 refine le_of_pow_le_pow_left₀ (n:=100) (by decide) zero_le ?_
 rw[← pow_mul,← NNReal.rpow_natCast ((2:ℝ≥0)^(-((k:ℝ)/100))) 100,
   ← NNReal.rpow_mul,show -((k:ℝ)/100)*(↑(100:ℕ):ℝ) = -(k:ℝ) by push_cast;ring,
   NNReal.rpow_neg (2:ℝ≥0) (k:ℝ),NNReal.rpow_natCast,inv_eq_one_div,div_pow,
   div_le_div_iff₀ (pow_pos hv _) (pow_pos (by norm_num) _),one_mul]
 exact_mod_cast hbound
theorem score:(1-radius)^BinaryIRSProfile.repetitions≤claimedError 6476:=by
 have hsmall:radius≤1:=by
  change (2728253386372618313:ℝ≥0)/9223372036854575269≤1
  rw[div_le_iff₀ (by positivity)]
  norm_num
 have hr:1-radius=(6495118650481956956:ℝ≥0)/9223372036854575269:=by
  apply NNReal.eq
  rw[NNReal.coe_sub hsmall]
  norm_num[radius,claimedRadius]
 rw[hr]
 exact uDKX (p:=6495118650481956956) (q:=9223372036854575269) (k:=6476) (by decide) uCPG
end ProximityPrize.SubmissionBinaryLower.uzr
/-! The final protocol bridge at the 64.76-bit radius,
following PR 694's scalar projection argument. The two hypotheses are the
line exact-agreement bound and the scalar-list bound at `A = 1,476,820`. -/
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
private abbrev A:ℕ:=uzr.agreement
private abbrev radNum:ℕ:=uzr.numerator
private abbrev radDen:ℕ:=uzr.denominator

def ScalarListAt (A L:ℕ):Prop:=
 ∀ (u:Idx→Fld) (T:Finset (Polynomial Fld)),
  (∀ p∈T,p.natDegree≤wY ∧
   A≤(Finset.univ.filter fun i:Idx=> p.eval (BinaryIRSProfile.domain i)=u i).card) →
  T.card≤L
abbrev ScalarListBound := ScalarListAt A
private lemma uDKx {F ι α:Type*} [Field F] [Fintype F]
  [Fintype ι] [Nonempty ι] (T':Finset α) (P:α→ι→Polynomial F)
  (hsep: ∀ c1∈T',∀ c2∈T',c1≠c2 → ∃ ab:ι,P c1 ab≠P c2 ab)
  (hsmall:T'.card*(T'.card-1)<Fintype.card F):
  ∃ w:ι→F,Set.InjOn (fun c=> ∑ ab:ι,Polynomial.C (w ab)*P c ab) (T':Set α):=by
 classical
 let W:=ι→F
 let badPair (c1 c2:α):Finset W:=
  Finset.univ.filter fun w:W=>
   (∑ ab:ι,Polynomial.C (w ab)*P c1 ab)=(∑ ab:ι,Polynomial.C (w ab)*P c2 ab)
 have hbad_card: ∀ c1∈T',∀ c2∈T',c1≠c2 →
   (badPair c1 c2).card*Fintype.card F≤Fintype.card W:=by
  intro c1 hc1 c2 hc2 hne
  obtain ⟨ab0,hab0⟩:=hsep c1 hc1 c2 hc2 hne
  let proj:W→({ ab:ι // ab≠ab0 }→F):=fun w x=> w x.1
  have hinj:Set.InjOn proj (badPair c1 c2:Set W):=by
   intro w1 hw1 w2 hw2 hproj
   have h1:(∑ ab:ι,Polynomial.C (w1 ab)*(P c1 ab-P c2 ab))=0:=by
    have hm:=(Finset.mem_filter.mp (Finset.mem_coe.mp hw1)).2
    simp_rw[mul_sub];rw[Finset.sum_sub_distrib,sub_eq_zero];exact hm
   have h2:(∑ ab:ι,Polynomial.C (w2 ab)*(P c1 ab-P c2 ab))=0:=by
    have hm:=(Finset.mem_filter.mp (Finset.mem_coe.mp hw2)).2
    simp_rw[mul_sub];rw[Finset.sum_sub_distrib,sub_eq_zero];exact hm
   have hdiff:(∑ ab:ι,Polynomial.C (w1 ab-w2 ab)*(P c1 ab-P c2 ab))=0:=by
    simp_rw[map_sub,sub_mul];rw[Finset.sum_sub_distrib,h1,h2,sub_self]
   rw[Finset.sum_eq_single ab0] at hdiff
   ·have hzero:=(mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab0)
    have hw0:w1 ab0=w2 ab0:=sub_eq_zero.mp (Polynomial.C_eq_zero.mp hzero)
    funext ab
    by_cases h:ab=ab0
    ·rw[h,hw0]
    ·exact congrFun hproj ⟨ab,h⟩
   ·intro ab _ hne_ab
    have heq:w1 ab=w2 ab:=congrFun hproj ⟨ab,hne_ab⟩
    rw[heq,sub_self,map_zero,zero_mul]
   ·intro h;exact absurd (Finset.mem_univ _) h
  have hle:=Finset.card_le_card_of_injOn proj (fun _ _=> Finset.mem_univ _) hinj
  have hcardW:Fintype.card W=Fintype.card ({ ab:ι // ab≠ab0 }→F)*Fintype.card F:=by
   simp only[W,Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_unique]
   have hpos:1≤Fintype.card ι:=Fintype.card_pos
   rw[← pow_succ,Nat.sub_add_cancel hpos]
  rw[hcardW]
  exact Nat.mul_le_mul_right _ (by simpa only [Finset.card_univ] using hle)
 let pairs:=(T' ×ˢ T').filter fun p=> p.1≠p.2
 have hpairs_card:pairs.card≤T'.card*(T'.card-1):=by
  have h1:pairs.card+T'.card=(T' ×ˢ T').card:=by
   have hdisj:Disjoint pairs ((T' ×ˢ T').filter fun p=> p.1=p.2):=by
    rw[Finset.disjoint_left];intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
   have hunion:pairs ∪ ((T' ×ˢ T').filter fun p=> p.1=p.2)=T' ×ˢ T':=by
    ext p;simp only[pairs,Finset.mem_union,Finset.mem_filter]
    by_cases he:p.1=p.2<;>simp[he]
   have hdiag:((T' ×ˢ T').filter fun p=> p.1=p.2).card=T'.card:=by
    rw[show ((T' ×ˢ T').filter fun p=> p.1=p.2)=T'.image (fun c=> (c,c)) from by
     ext ⟨a,b⟩;simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_image,Prod.mk.injEq]
     constructor
     ·rintro ⟨⟨ha,_⟩,rfl⟩;exact ⟨a,ha,rfl,rfl⟩
     ·rintro ⟨c,hc,rfl,rfl⟩;exact ⟨⟨hc,hc⟩,rfl⟩]
    exact Finset.card_image_of_injective _ (fun _ _ h=> (Prod.mk.inj h).1)
   rw[← hdiag,← Finset.card_union_of_disjoint hdisj,hunion]
  rw[Finset.card_product] at h1
  cases hT:T'.card with
  | zero=> rw[hT] at h1;omega
  | succ k=> rw[hT] at h1;simp only[Nat.add_sub_cancel];nlinarith
 let allBad:=pairs.biUnion fun p=> badPair p.1 p.2
 have hallBad_lt:allBad.card<Fintype.card W:=by
  have h1:allBad.card*Fintype.card F≤pairs.card*Fintype.card W:=by
   calc
    allBad.card*Fintype.card F
     ≤ (∑ p∈pairs,(badPair p.1 p.2).card)*Fintype.card F:=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p∈pairs,(badPair p.1 p.2).card*Fintype.card F:=Finset.sum_mul _ _ _
    _ ≤ ∑ _p∈pairs,Fintype.card W:=Finset.sum_le_sum fun p hp=> by
      have hmem:=Finset.mem_filter.mp hp
      have hprod:=Finset.mem_product.mp hmem.1
      exact hbad_card p.1 hprod.1 p.2 hprod.2 hmem.2
    _=pairs.card*Fintype.card W:=by simp
  have hWpos:0<Fintype.card W:=Fintype.card_pos
  have h2:pairs.card*Fintype.card W<Fintype.card F*Fintype.card W:=
   Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hpairs_card hsmall) hWpos
  have h3:allBad.card*Fintype.card F<Fintype.card W*Fintype.card F:=by linarith
  exact Nat.lt_of_mul_lt_mul_right h3
 have hex_w: ∃ w:W,w ∉ allBad:=by
  by_contra hall;push Not at hall
  have hsub:(Finset.univ:Finset W) ⊆ allBad:=fun w _=> hall w
  have:=Finset.card_le_card hsub
  rw[Finset.card_univ] at this
  omega
 obtain ⟨w,hw⟩:=hex_w
 refine ⟨w,fun c1 hc1 c2 hc2 heq=> ?_⟩
 by_contra hne
 apply hw
 exact Finset.mem_biUnion.mpr ⟨(c1,c2),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc1,hc2⟩,hne⟩,
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩⟩
theorem uCR1 {L A:ℕ} {radius : ℝ≥0}
  (threshold : ∀ n : ℕ, (2097152:ℝ) * (1 - (radius:ℝ)) ≤ n → A ≤ n)
  (hScalar:ScalarListAt A L)
  (hLsmall:(L+1)*L<Fintype.card Fld):
  Code.Lambda SquaredCode (radius:ℝ)≤(L:ℕ∞):=by
 classical
 apply Code.Lambda_le_of_forall_finset_card_le
 intro received T hT
 by_contra hgt
 push Not at hgt
 obtain ⟨T',hT'sub,hT'card⟩:=Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
 have hpoly: ∀ c∈T',∀ (a:Fin 2) (b:Fin BinaryIRSProfile.interleaving),
   ∃ p:Polynomial Fld,p.natDegree≤wY∧∀ i:Idx,p.eval (BinaryIRSProfile.domain i)=c i a b:=by
  intro c hc a b
  have hmem:c∈SquaredCode:=(Code.mem_closeCodewordsRel_iff.mp (hT c (hT'sub hc))).1
  have hrow:(fun i=> c i a)∈(BinaryIRSProfile.code:Set _):=hmem a
  change (fun i=> c i a)∈ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
   BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving at hrow
  have hbase:(fun i=> c i a b)∈ReedSolomon.code BinaryIRSProfile.domain BinaryIRSProfile.baseDimension:=by
   rw[← BinaryIRSProfile.totalDimension_div_interleaving]
   exact hrow b
  rw[ReedSolomon.mem_code_iff_exists_polynomial] at hbase
  obtain ⟨p,hpdeg,hpeq⟩:=hbase
  refine ⟨p, ?_, ?_⟩
  ·by_cases hp0:p=0
   ·simp[hp0]
   ·have hlt:p.natDegree<BinaryIRSProfile.baseDimension:=
     (Polynomial.natDegree_lt_iff_degree_lt hp0).2 hpdeg
    norm_num[BinaryIRSProfile.baseDimension,wY] at hlt ⊢;omega
  ·intro i
   have:=congrFun hpeq i
   simpa [ReedSolomon.evalOnPoints] using this.symm
 let P (c:Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld)
   (ab:Fin 2 × Fin BinaryIRSProfile.interleaving):Polynomial Fld:=
  if hc:c∈T' then Classical.choose (hpoly c hc ab.1 ab.2) else 0
 have hPspec: ∀ c∈T',∀ (ab:Fin 2 × Fin BinaryIRSProfile.interleaving),(P c ab).natDegree≤wY ∧
   ∀ i:Idx,(P c ab).eval (BinaryIRSProfile.domain i)=c i ab.1 ab.2:=by
  intro c hc ab;simp only[P,dite_eq_left,hc];exact Classical.choose_spec (hpoly c hc ab.1 ab.2)
 have hsep: ∀ c1∈T',∀ c2∈T',c1≠c2 →
   ∃ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,P c1 ab≠P c2 ab:=by
  intro c1 hc1 c2 hc2 hne
  by_contra hall;push Not at hall
  apply hne;funext i a b
  rw[← (hPspec c1 hc1 (a,b)).2 i,← (hPspec c2 hc2 (a,b)).2 i,hall (a,b)]
 have hsmall:T'.card*(T'.card-1)<Fintype.card Fld:=by
  rw[hT'card,Nat.succ_eq_add_one,Nat.add_sub_cancel];exact hLsmall
 have:Nonempty (Fin 2 × Fin BinaryIRSProfile.interleaving):=⟨(0,⟨0,by norm_num[BinaryIRSProfile.interleaving]⟩)⟩
 obtain ⟨w,hinj_comb⟩:=uDKx T' P hsep hsmall
 let u_w:Idx→Fld:=fun i=> ∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,w ab*received i ab.1 ab.2
 let comb (c:Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld):Polynomial Fld:=
  ∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,Polynomial.C (w ab)*P c ab
 let Qset:Finset (Polynomial Fld):=T'.image comb
 have hQcard:Qset.card=L+1:=by
  rw[Finset.card_image_of_injOn hinj_comb,hT'card]
 have hQok: ∀ q∈Qset,q.natDegree≤wY ∧
   A≤(Finset.univ.filter fun i:Idx=> q.eval (BinaryIRSProfile.domain i)=u_w i).card:=by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨c,hcT',rfl⟩
  refine ⟨?_, ?_⟩
  ·refine (natDegree_sum_le _ _).trans (Finset.sup_le fun ab _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (hPspec c hcT' ab).1
  ·have hdist:=(Code.mem_closeCodewordsRel_iff.mp (hT c (hT'sub hcT'))).2
   rw[Code.relHammingDist_coe,BinaryIRSProfile.card_index] at hdist
   have hge_agree:A≤(Finset.univ.filter fun i:Idx=> c i=received i).card:=by
    have hsum:=Code.agree_add_hammingDist (u:=received) (v:=c)
    rw[BinaryIRSProfile.card_index] at hsum
    rw [div_le_iff₀ (by norm_num)] at hdist
    have hcard_ag:(Finset.univ.filter fun i:Idx=> c i=received i).card =
      2097152-hammingDist received c:=by
     have:(Finset.univ.filter fun i:Idx=> received i=c i).card+hammingDist received c=2097152:=by
      simpa [Code.agree] using hsum
     have heq:(Finset.univ.filter fun i:Idx=> c i=received i) =
       (Finset.univ.filter fun i:Idx=> received i=c i):=by
      ext i;simp[eq_comm]
     rw[heq];omega
    apply threshold
    have counted : (Finset.univ.filter fun i:Idx=> c i=received i).card +
        hammingDist received c = 2097152 := by rw [hcard_ag]; omega
    have countedR := congrArg (Nat.cast : ℕ → ℝ) counted
    push_cast at countedR hdist
    linarith only [countedR, hdist]
   refine hge_agree.trans (Finset.card_le_card fun i hi=> ?_)
   simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
   dsimp[comb,u_w]
   change (evalRingHom (BinaryIRSProfile.domain i))
    (∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,Polynomial.C (w ab)*P c ab)=_
   rw[map_sum]
   apply Finset.sum_congr rfl;intro ab _
   change (Polynomial.C (w ab)*P c ab).eval (BinaryIRSProfile.domain i)=_
   rw[Polynomial.eval_mul,Polynomial.eval_C,(hPspec c hcT' ab).2 i,hi]
 have hle:=hScalar u_w Qset hQok
 omega
/-- The agreement threshold is the only dependence of both counting arguments
on the radius. Keep the real-valued score calculation independent. -/
theorem ofAgreement {A bits radNum radDen mcaCap listCap:ℕ}
  (hadm : claimedRadius radNum radDen ∈ Set.Ioo (0:ℝ≥0) BinaryIRSProfile.minRelativeDistance)
  (hscore : (1 - claimedRadius radNum radDen)^BinaryIRSProfile.repetitions ≤ claimedError bits)
  (threshold : ∀ n : ℕ, (2097152:ℝ) * (1 - (claimedRadius radNum radDen:ℝ)) ≤ n → A ≤ n)
  (hpos:0 < mcaCap+listCap)
  (hbudget:mcaCap+listCap≤2^64)
  (hLine:LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ))
  (hList:ScalarListAt A listCap):
  ProtocolClaim bits radNum radDen where
 admissible:=hadm
 reduction:=by
  let radius := claimedRadius radNum radDen
  have hLsmall:(listCap+1)*listCap<Fintype.card Fld:=by
   rw[show Fintype.card Fld=2^(192:ℕ) from BF64.card_ext3]
   have hle:listCap≤2^64:=by omega
   nlinarith
  have hthresh:A ≤ ⌈(Fintype.card Idx:ℝ)*(1-(radius:ℝ))⌉₊ :=by
   rw [BinaryIRSProfile.card_index]
   apply threshold
   exact Nat.le_ceil _
  have hmca:mcaError (AffineLineGenerator Fld) BinaryIRSProfile.code (radius:ℝ) ≤
    (mcaCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
   calc
    _≤mcaError (AffineLineGenerator Fld) BinaryIRSProfile.baseCode (radius:ℝ):=by
      simpa [BinaryIRSProfile.code,BinaryIRSProfile.baseCode,
       ReedSolomon.Interleaved.irsCode,BinaryIRSProfile.totalDimension_div_interleaving] using
       (ProximityGap.mcaError_interleaved_le BinaryIRSProfile.baseCode
        BinaryIRSProfile.interleaving radius (by norm_num[BinaryIRSProfile.interleaving]))
    _≤ENNReal.ofReal ((mcaCap:ℝ)/(Fintype.card Fld:ℝ)):=by
      have hk:BinaryIRSProfile.baseDimension=wY+1:=by norm_num[BinaryIRSProfile.baseDimension,wY]
      simpa [BinaryIRSProfile.baseCode,hk] using
       mcaError_affineLine_le_of_exactAgreement BinaryIRSProfile.domain (mcaCap:ℝ) hLine (radius:ℝ) hthresh
    _=(mcaCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
      rw[ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
       ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  have hLambdaNat:(Code.Lambda SquaredCode (radius:ℝ)).toNat≤listCap:=
   ENat.toNat_le_of_le_natCast (uCR1 threshold hList hLsmall)
  have hListE:
    ((Code.Lambda SquaredCode (radius:ℝ)).toNat:ENNReal)/(Fintype.card Fld:ENNReal) ≤
     (listCap:ENNReal)/(Fintype.card Fld:ENNReal):=
   ENNReal.div_le_div_right (by exact_mod_cast hLambdaNat) _
  have hcert:ToyProblem.certifiedGammaError BinaryIRSProfile.code radius ≤
    (1:ℝ≥0)/2^(128:ℕ):=by
   rw[← ENNReal.coe_le_coe,coe_certifiedGammaError]
   push_cast
   calc
    mcaError (AffineLineGenerator Fld) BinaryIRSProfile.code (radius:ℝ) +
      ((Code.Lambda
       ((BinaryIRSProfile.code ^⋈ (Fin 2):
        ModuleCode Idx Fld (Fin 2→Fin BinaryIRSProfile.interleaving→Fld)):
        Set (Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld))
       (radius:ℝ)).toNat:ENNReal)/(Fintype.card Fld:ENNReal)
     ≤ (mcaCap:ENNReal)/(Fintype.card Fld:ENNReal) +
      (listCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
       apply add_le_add hmca;simpa [SquaredCode] using hListE
    _=((mcaCap+listCap:ℕ):ENNReal)/(Fintype.card Fld:ENNReal):=by
       rw[← ENNReal.add_div];push_cast;rfl
    _≤(1:ENNReal)/2^(128:ℕ):=by
       apply uCZQ hpos
       rw[show Fintype.card Fld=2^(192:ℕ) from BF64.card_ext3]
       calc
        (mcaCap+listCap)*2^128≤2^64*2^128:=Nat.mul_le_mul_right _ hbudget
        _=2^192:=by norm_num
  have hred:ToyProblem.certifiedGammaError BinaryIRSProfile.code radius≤reductionTarget:=
   hcert.trans (by norm_num[reductionTarget,ProximityGap.prizeThreshold,div_le_iff₀])

  have hc:ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
    BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving=BinaryIRSProfile.code:=rfl
  rw[ToyProblem.Impl.IRS.certifiedGammaError,hc]
  exact hred
 score:=hscore

theorem uDAZ {mcaCap listCap:ℕ}
  (hpos:0 < mcaCap+listCap)
  (hbudget:mcaCap+listCap≤2^64)
  (hLine:LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ))
  (hList:ScalarListBound listCap):
  ProtocolClaim 6476 radNum radDen :=
 ofAgreement uzr.admissible uzr.score (by
  intro n hn
  apply uzr.uBTO
  rw [BinaryIRSProfile.card_index]
  exact hn) hpos hbudget hLine hList

set_option exponentiation.threshold 14000
set_option maxRecDepth 65536
/-- At the next centibit, the same protocol argument needs both counting
bounds at 1,476,740 agreements. No assumption about the previous radius
is used. -/
theorem nextOfAgreement {mcaCap listCap : ℕ}
    (hpos : 0 < mcaCap + listCap)
    (hbudget : mcaCap + listCap ≤ 2^64)
    (hLine : LineExactAgreementBound BinaryIRSProfile.domain (wY+1) 1476740 (mcaCap:ℝ))
    (hList : ScalarListAt 1476740 listCap) :
    ProtocolClaim 6477 2728605230093332830 9223372036853987797 := by
  refine ofAgreement ?_ ?_ ?_ hpos hbudget hLine hList
  · norm_num [claimedRadius, BinaryIRSProfile.minRelativeDistance]
  · have hs : claimedRadius 2728605230093332830 9223372036853987797 ≤ 1 := by
      unfold claimedRadius
      rw [div_le_iff₀ (by positivity)]
      norm_num
    have hr : 1 - claimedRadius 2728605230093332830 9223372036853987797 =
        (6494766806760654967 : ℝ≥0) / 9223372036853987797 := by
      apply NNReal.eq
      rw [NNReal.coe_sub hs]
      norm_num [claimedRadius]
    rw [hr]
    exact uzr.uDKX (p := 6494766806760654967) (q := 9223372036853987797)
      (k := 6477) (by decide)
      (uzr.uDKW 6494766806760654967 9223372036853987797 935451628 1000000000 754385566 1000000000 13
        (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro n hn
    have ht : (1476739:ℝ) < 2097152 *
        (1 - (claimedRadius 2728605230093332830 9223372036853987797 : ℝ)) := by
      norm_num [claimedRadius]
    exact_mod_cast ht.trans_le hn
