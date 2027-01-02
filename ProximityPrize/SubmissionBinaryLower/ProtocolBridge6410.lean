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
lemma fnR {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F))
  (m:Option (Fin 1)→₀ ℕ):
  (ulR Φ).coeff m=(Φ.coeff (m (some 0))).coeff (m none):=by
 classical
 let a:=m none
 let b:=m (some 0)
 have d:m=Finsupp.single none a+Finsupp.single (some 0) b:=by
  ext x
  rcases x with _ | x
  ·simp[a]
  ·fin_cases x;simp[b]
 have e:ulR Φ =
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
 rw[e,MvPolynomial.coeff_sum]
 simp_rw[MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 have c: ∀ j i,
   (Finsupp.single (none:Option (Fin 1)) i+Finsupp.single (some 0) j=m)↔(j=b/\i=a):=by
  intro j i
  constructor
  ·intro h
   have n:=congrArg (fun f:Option (Fin 1)→₀ ℕ=>f (some 0)) h
   have o:=congrArg (fun f:Option (Fin 1)→₀ ℕ=>f none) h
   simp only[Finsupp.add_apply,Finsupp.single_apply,reduceCtorEq, ↓reduceIte,zero_add,add_zero] at n o
   exact⟨n,o⟩
  ·rintro⟨rfl,rfl⟩;exact d.symm
 simp_rw[c]
 by_cases l:b∈Φ.support
 ·rw[Finset.sum_eq_single b]
  ·by_cases k:a∈(Φ.coeff b).support
   ·rw[Finset.sum_eq_single a]
    ·simp[a,b]
    ·intro i _ hne;simp[hne]
    ·intro h;exact absurd k h
   ·have g:(Φ.coeff b).coeff a=0:=by simpa [Polynomial.mem_support_iff] using k
    rw[g]
    apply Finset.sum_eq_zero;intro i p
    have hne:i≠a:=fun h=>k (h ▸ p)
    simp[hne]
  ·intro j _ hne
   apply Finset.sum_eq_zero;intro i _;simp[hne]
  ·intro h;exact absurd l h
 ·have g:Φ.coeff b=0:=by simpa [Polynomial.mem_support_iff] using l
  rw[g,Polynomial.coeff_zero]
  apply Finset.sum_eq_zero;intro j q
  apply Finset.sum_eq_zero;intro i _
  have hne:j≠b:=fun h=>l (h ▸ q)
  simp[hne]
lemma fmz {F:Type*} [CommRing F] {Φ:BiPoly (Polynomial F)} (a:Φ≠0):
  ulR Φ≠0:=by
 intro c
 apply a
 apply Polynomial.ext;intro j
 apply Polynomial.ext;intro i
 have b:=congrArg (fun p:DifferentialPolynomial (Polynomial F) 0=>
  p.coeff (Finsupp.single none i+Finsupp.single (some 0) j)) c
 rw[fnR] at b
 simpa using b
lemma fpM {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F)):
  (ulR Φ).degreeOf (some 0)<=Φ.natDegree:=by
 rw[MvPolynomial.degreeOf_eq_sup]
 apply Finset.sup_le
 intro m c
 have b:(ulR Φ).coeff m≠0:=MvPolynomial.mem_support_iff.mp c
 rw[fnR] at b
 have a:Φ.coeff (m (some 0))≠0:=fun h=>b (by simp[h])
 exact le_natDegree_of_ne_zero a
lemma fnQ {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F))
  {H:ℕ} (a: ∀ j i,((Φ.coeff j).coeff i).natDegree<=H):
  MvPolynomial.CoeffNatDegreeLE (ulR Φ) H:=by
 intro m
 rw[fnR]
 exact a (m (some 0)) (m none)
lemma fo5 {F:Type*} [CommRing F]
  (Φ:BiPoly (Polynomial F)) (z:F) (P:Polynomial F):
  differentialSpecialization (challengeSpecialization (ulR Φ) z) P =
   (uep Φ z).eval P:=by
 induction Φ using Polynomial.induction_on' with
 | add p q hp hq=>
   have e:ulR (p+q)=ulR p+ulR q:=map_add _ _ _
   have h:uep (p+q) z=uep p z+uep q z:=by
    unfold uep;simp[Polynomial.map_add]
   rw[e,h,Polynomial.eval_add]
   change differentialSpecializationHom P
    (MvPolynomial.map (Polynomial.aeval z).toRingHom (ulR p+ulR q))=_
   rw[map_add,map_add]
   exact congrArg₂ (· + ·) hp hq
 | monomial j a=>
   induction a using Polynomial.induction_on' with
   | add r s hr hs=>
     have e:Polynomial.monomial j (r+s)=Polynomial.monomial j r+Polynomial.monomial j s:=
      map_add (Polynomial.monomial j) r s
     rw[e]
     have f:ulR (Polynomial.monomial j r+Polynomial.monomial j s) =
       ulR (Polynomial.monomial j r)+ulR (Polynomial.monomial j s):=map_add _ _ _
     have g:uep (Polynomial.monomial j r+Polynomial.monomial j s) z =
       uep (Polynomial.monomial j r) z+uep (Polynomial.monomial j s) z:=by
      unfold uep;simp[Polynomial.map_add]
     rw[f,g,Polynomial.eval_add]
     change differentialSpecializationHom P
      (MvPolynomial.map (Polynomial.aeval z).toRingHom
       (ulR (Polynomial.monomial j r)+ulR (Polynomial.monomial j s)))=_
     rw[map_add,map_add]
     exact congrArg₂ (· + ·) hr hs
   | monomial i c=>
     have b:ulR (Polynomial.monomial j (Polynomial.monomial i c)) =
       MvPolynomial.C c*MvPolynomial.X none^i*MvPolynomial.X (some 0)^j:=by
      unfold ulR
      change Polynomial.eval₂ _ _ (Polynomial.monomial j (Polynomial.monomial i c))=_
      rw[Polynomial.eval₂_monomial]
      change Polynomial.eval₂ _ _ (Polynomial.monomial i c)*_=_
      rw[Polynomial.eval₂_monomial]
     have d:(uep (Polynomial.monomial j (Polynomial.monomial i c)) z).eval P =
       (Polynomial.C (c.eval z)*Polynomial.X^i)*P^j:=by
      unfold uep
      rw[Polynomial.map_monomial]
      change (Polynomial.monomial j (Polynomial.map (Polynomial.evalRingHom z) (Polynomial.monomial i c))).eval P=_
      rw[Polynomial.map_monomial,Polynomial.eval_monomial,
       Polynomial.coe_evalRingHom,<- Polynomial.C_mul_X_pow_eq_monomial]
     rw[b,d]
     simp[challengeSpecialization,differentialSpecialization,differentialSpecializationHom]
noncomputable abbrev cPv:
  Set (Idx->Fin 2->Fin BinaryIRSProfile.interleaving->Fld):=
 Code.interleavedCodeSet (κ:=Fin 2)
  (BinaryIRSProfile.code:Set (Idx->Fin BinaryIRSProfile.interleaving->Fld))
lemma l4V {m q t:ℕ} (e:0 < m) (f:m*2^t<=q):
  (m:ENNReal)/(q:ENNReal)<=1/2^t:=by
 have c:(m:ENNReal)≠0:=by exact_mod_cast e.ne'
 have b:(m:ENNReal) ≠ ⊤ :=ENNReal.natCast_ne_top m
 have d:((m*2^t:ℕ):ENNReal)<=(q:ENNReal):=by exact_mod_cast f
 have a:((m*2^t:ℕ):ENNReal)=(m:ENNReal)*2^t:=by push_cast;ring
 calc
  (m:ENNReal)/(q:ENNReal)
   <= (m:ENNReal)/((m*2^t:ℕ):ENNReal):=ENNReal.div_le_div_left d _
  _=(m:ENNReal)/((m:ENNReal)*2^t):=by rw[a]
  _=(m:ENNReal)*1/((m:ENNReal)*2^t):=by rw[mul_one]
  _=1/2^t:=ENNReal.mul_div_mul_left 1 (2^t) c b
end ukA
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.uzr
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped NNReal
set_option maxRecDepth 65536
set_option exponentiation.threshold 14000
abbrev bmp:ℕ:=79453695
abbrev denominator:ℕ:=268435456
abbrev agreement:ℕ:=1476421
noncomputable abbrev radius:=claimedRadius bmp denominator
lemma admissible:radius∈Set.Ioo (0:ℝ≥0) BinaryIRSProfile.minRelativeDistance:=by
 norm_num[radius,claimedRadius,BinaryIRSProfile.minRelativeDistance]
lemma lhh {n:ℕ} (h:(Fintype.card BinaryIRSProfile.Index:ℝ)*(1-(radius:ℝ))<=n):
  agreement<=n:=by
 rw[BinaryIRSProfile.card_index] at h
 have a:(1476420:ℝ)<(2097152:ℝ)*(1-(radius:ℝ)):=by
  norm_num[radius,claimedRadius]
 exact_mod_cast a.trans_le h
private lemma hPx (x y a b t n:ℕ) (e:0 < b)
    (h:x * b<=y * a) (k:a^n * t<=b^n):
    x^n * t<=y^n:=by
  have d:=Nat.pow_le_pow_left h n
  rw[Nat.mul_pow,Nat.mul_pow] at d
  apply Nat.le_of_mul_le_mul_right (c:=b^n) _ (Nat.pow_pos e)
  calc
    x^n * t * b^n=x^n * b^n * t:=Nat.mul_right_comm _ _ _
    _<=y^n * a^n * t:=Nat.mul_le_mul_right _ d
    _=y^n * (a^n * t):=Nat.mul_assoc _ _ _
    _<=y^n * b^n:=Nat.mul_le_mul_left _ k
private lemma ml7 (p q a b c d:ℕ) (g:0 < b) (j:0 < d)
  (h:p^16 * 2^8 * b<=q^16 * a)
  (k:a^25 * 2^2 * d<=b^25 * c)
  (l:c^32 * 2^17<=d^32):
  p^12800 * 2^6481<=q^12800:=by
 have e:=hPx (a^25 * 2^2) (b^25) c d (2^17) 32 j k l
 rw[Nat.mul_pow, <- Nat.pow_mul, <- Nat.pow_mul,Nat.mul_assoc, <- Nat.pow_add, <- Nat.pow_mul] at e
 have f:=hPx (p^16 * 2^8) (q^16) a b (2^81) 800 g h e
 rw[Nat.mul_pow, <- Nat.pow_mul, <- Nat.pow_mul,Nat.mul_assoc, <- Nat.pow_add, <- Nat.pow_mul] at f
 exact f
private lemma lYt:
 (188981761:ℕ)^12800*2^6481<=(268435456:ℕ)^12800:=
 ml7 188981761 268435456 93222378 100000000 69193360 100000000
  (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma ml8 {p q k:ℕ} (b:0<q)
  (a:p^12800*2^k<=q^12800):
  ((p:ℝ≥0)/q)^128<=(2:ℝ≥0)^(-((k:ℝ)/100)):=by
 have c:(0:ℝ≥0)<q:=by exact_mod_cast b
 refine le_of_pow_le_pow_left₀ (n:=100) (by decide) zero_le ?_
 rw[<- pow_mul,<- NNReal.rpow_natCast ((2:ℝ≥0)^(-((k:ℝ)/100))) 100,
   <- NNReal.rpow_mul,show -((k:ℝ)/100)*(↑(100:ℕ):ℝ)=-(k:ℝ) by push_cast;ring,
   NNReal.rpow_neg (2:ℝ≥0) (k:ℝ),NNReal.rpow_natCast,inv_eq_one_div,div_pow,
   div_le_div_iff₀ (pow_pos c _) (pow_pos (by norm_num) _),one_mul]
 exact_mod_cast a
lemma score:(1-radius)^BinaryIRSProfile.repetitions<=claimedError 6481:=by
 have a:radius<=1:=by
  change (79453695:ℝ≥0)/268435456<=1
  rw[div_le_iff₀ (by positivity)]
  norm_num
 have b:1-radius=(188981761:ℝ≥0)/268435456:=by
  apply NNReal.eq
  rw[NNReal.coe_sub a]
  norm_num[radius,claimedRadius]
 rw[b]
 exact ml8 (p:=188981761) (q:=268435456) (k:=6481) (by decide) lYt
end ProximityPrize.SubmissionBinaryLower.uzr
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
private abbrev ceP:ℕ:=uzr.bmp
private abbrev ceO:ℕ:=uzr.denominator
private noncomputable abbrev radius:ℝ≥0:=uzr.radius
def ScalarListBound (L:ℕ):Prop:=
 ∀ (u:Idx->Fld) (T:Finset (Polynomial Fld)),
  (∀ p∈T,p.natDegree<=wY /\
   A<=(Finset.univ.filter fun i:Idx=>p.eval (BinaryIRSProfile.domain i)=u i).card) ->
  T.card<=L
private lemma mmx {F ι α:Type*} [Field F] [Fintype F]
  [Fintype ι] [Nonempty ι] (j:Finset α) (P:α→ι->Polynomial F)
  (R: ∀ m∈j,∀ n∈j,m≠n -> ∃ e:ι,P m e≠P n e)
  (v:j.card*(j.card-1)<Fintype.card F):
  ∃ w:ι->F,Set.InjOn (fun c=> ∑ e:ι,Polynomial.C (w e)*P c e) (j:Set α):=by
 classical
 let W:=ι->F
 let f (m n:α):Finset W:=
  Finset.univ.filter fun w:W=>
   (∑ e:ι,Polynomial.C (w e)*P m e)=(∑ e:ι,Polynomial.C (w e)*P n e)
 have o: ∀ m∈j,∀ n∈j,m≠n ->
   (f m n).card*Fintype.card F<=Fintype.card W:=by
  intro m H n I hne
  obtain⟨ab0,hab0⟩:=R m H n I hne
  let E:W->({e:ι // e≠ab0}->F):=fun w x=>w x.1
  have O:Set.InjOn E (f m n:Set W):=by
   intro U wb V wc s
   have z:(∑ e:ι,Polynomial.C (U e)*(P m e-P n e))=0:=by
    have hm:=(Finset.mem_filter.mp (Finset.mem_coe.mp wb)).2
    simp_rw[mul_sub];rw[Finset.sum_sub_distrib,sub_eq_zero];exact hm
   have T:(∑ e:ι,Polynomial.C (V e)*(P m e-P n e))=0:=by
    have hm:=(Finset.mem_filter.mp (Finset.mem_coe.mp wc)).2
    simp_rw[mul_sub];rw[Finset.sum_sub_distrib,sub_eq_zero];exact hm
   have q:(∑ e:ι,Polynomial.C (U e-V e)*(P m e-P n e))=0:=by
    simp_rw[map_sub,sub_mul];rw[Finset.sum_sub_distrib,z,T,sub_self]
   rw[Finset.sum_eq_single ab0] at q
   ·have N:=(mul_eq_zero.mp q).resolve_right (sub_ne_zero.mpr hab0)
    have wa:U ab0=V ab0:=sub_eq_zero.mp (Polynomial.C_eq_zero.mp N)
    funext e
    by_cases h:e=ab0
    ·rw[h,wa]
    ·exact congrFun s ⟨e,h⟩
   ·intro e _ u
    have L:U e=V e:=congrFun s ⟨e,u⟩
    rw[L,sub_self,map_zero,zero_mul]
   ·intro h;exact absurd (Finset.mem_univ _) h
  have i:=Finset.card_le_card_of_injOn E (fun _ _=>Finset.mem_univ _) O
  have t:Fintype.card W=Fintype.card ({e:ι // e≠ab0}->F)*Fintype.card F:=by
   simp only[W,Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_unique]
   have Q:1<=Fintype.card ι:=Fintype.card_pos
   rw[<- pow_succ,Nat.sub_add_cancel Q]
  rw[t]
  exact Nat.mul_le_mul_right _ (by simpa only[Finset.card_univ] using i)
 let d:=(j×ˢ j).filter fun p=>p.1≠p.2
 have l:d.card<=j.card*(j.card-1):=by
  have z:d.card+j.card=(j×ˢ j).card:=by
   have K:Disjoint d ((j×ˢ j).filter fun p=>p.1=p.2):=by
    rw[Finset.disjoint_left];intro p z T
    exact(Finset.mem_filter.mp z).2 (Finset.mem_filter.mp T).2
   have y:d∪((j×ˢ j).filter fun p=>p.1=p.2)=j×ˢ j:=by
    ext p;simp only[d,Finset.mem_union,Finset.mem_filter]
    by_cases he:p.1=p.2<;>simp[he]
   have J:((j×ˢ j).filter fun p=>p.1=p.2).card=j.card:=by
    rw[show ((j×ˢ j).filter fun p=>p.1=p.2)=j.image (fun c=>(c,c)) from by
     ext ⟨a,b⟩;simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_image,Prod.mk.injEq]
     constructor
     ·rintro⟨⟨ha,_⟩,rfl⟩;exact⟨a,ha,rfl,rfl⟩
     ·rintro⟨c,hc,rfl,rfl⟩;exact⟨⟨hc,hc⟩,rfl⟩]
    exact Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).1)
   rw[<- J,<- Finset.card_union_of_disjoint K,y]
  rw[Finset.card_product] at z
  cases hT:j.card with
  | zero=>rw[hT] at z;omega
  | succ k=>rw[hT] at z;simp only[Nat.add_sub_cancel];nlinarith
 let g:=d.biUnion fun p=>f p.1 p.2
 have B:g.card<Fintype.card W:=by
  have z:g.card*Fintype.card F<=d.card*Fintype.card W:=by
   calc
    g.card*Fintype.card F
     <= (∑ p∈d,(f p.1 p.2).card)*Fintype.card F:=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p∈d,(f p.1 p.2).card*Fintype.card F:=Finset.sum_mul _ _ _
    _ <= ∑ _p∈d,Fintype.card W:=Finset.sum_le_sum fun p hp=>by
      have D:=Finset.mem_filter.mp hp
      have r:=Finset.mem_product.mp D.1
      exact o p.1 r.1 p.2 r.2 D.2
    _=d.card*Fintype.card W:=by simp
  have G:0<Fintype.card W:=Fintype.card_pos
  have T:d.card*Fintype.card W<Fintype.card F*Fintype.card W:=
   Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt l v) G
  have h3:g.card*Fintype.card F<Fintype.card W*Fintype.card F:=by linarith
  exact Nat.lt_of_mul_lt_mul_right h3
 have M: ∃ w:W,w ∉ g:=by
  by_contra A;push Not at A
  have S:(Finset.univ:Finset W)⊆g:=fun w _=>A w
  have:=Finset.card_le_card S
  rw[Finset.card_univ] at this
  omega
 obtain⟨w,hw⟩:=M
 refine⟨w,fun m H n I L=> ?_⟩
 by_contra hne
 apply hw
 exact Finset.mem_biUnion.mpr ⟨(m,n),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨H,I⟩,hne⟩,
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,L⟩⟩
lemma lY4 {L:ℕ} (m:ScalarListBound L)
  (l:(L+1)*L<Fintype.card Fld):
  Code.Lambda cPv (radius:ℝ)<=(L:ℕ∞):=by
 classical
 apply Code.Lambda_le_of_forall_finset_card_le
 intro d T hT
 by_contra H
 push Not at H
 obtain⟨T',hT'sub,hT'card⟩:=Finset.exists_subset_card_eq (Nat.succ_le_of_lt H)
 have r: ∀ c∈T',∀ (a:Fin 2) (b:Fin BinaryIRSProfile.interleaving),
   ∃ p:Polynomial Fld,p.natDegree<=wY/\∀ i:Idx,p.eval (BinaryIRSProfile.domain i)=c i a b:=by
  intro c E a b
  have I:c∈cPv:=(Code.mem_closeCodewordsRel_iff.mp (hT c (hT'sub E))).1
  have y:(fun i=>c i a)∈(BinaryIRSProfile.code:Set _):=I a
  change (fun i=>c i a)∈ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
   BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving at y
  have n:(fun i=>c i a b)∈ReedSolomon.code BinaryIRSProfile.domain BinaryIRSProfile.baseDimension:=by
   rw[<- BinaryIRSProfile.totalDimension_div_interleaving]
   exact y b
  rw[ReedSolomon.mem_code_iff_exists_polynomial] at n
  obtain⟨p,hpdeg,hpeq⟩:=n
  refine⟨p, ?_, ?_⟩
  ·by_cases J:p=0
   ·simp[J]
   ·have F:p.natDegree<BinaryIRSProfile.baseDimension:=
     (Polynomial.natDegree_lt_iff_degree_lt J).2 hpdeg
    norm_num[BinaryIRSProfile.baseDimension,wY] at F ⊢;omega
  ·intro i
   have:=congrFun hpeq i
   simpa [ReedSolomon.evalOnPoints] using this.symm
 let P (c:Idx->Fin 2->Fin BinaryIRSProfile.interleaving->Fld)
   (e:Fin 2×Fin BinaryIRSProfile.interleaving):Polynomial Fld:=
  if E:c∈T' then Classical.choose (r c E e.1 e.2) else 0
 have f: ∀ c∈T',∀ (e:Fin 2×Fin BinaryIRSProfile.interleaving),(P c e).natDegree<=wY /\
   ∀ i:Idx,(P c e).eval (BinaryIRSProfile.domain i)=c i e.1 e.2:=by
  intro c E e;simp only[P,dite_eq_left,E];exact Classical.choose_spec (r c E e.1 e.2)
 have M: ∀ O∈T',∀ Q∈T',O≠Q ->
   ∃ e:Fin 2×Fin BinaryIRSProfile.interleaving,P O e≠P Q e:=by
  intro O U Q V wa
  by_contra x;push Not at x
  apply wa;funext i a b
  rw[<- (f O U (a,b)).2 i,<- (f Q V (a,b)).2 i,x (a,b)]
 have s:T'.card*(T'.card-1)<Fintype.card Fld:=by
  rw[hT'card,Nat.succ_eq_add_one,Nat.add_sub_cancel];exact l
 have:Nonempty (Fin 2×Fin BinaryIRSProfile.interleaving):=⟨(0,⟨0,by norm_num[BinaryIRSProfile.interleaving]⟩)⟩
 obtain⟨w,hinj_comb⟩:=mmx T' P M s
 let D:Idx->Fld:=fun i=> ∑ e:Fin 2×Fin BinaryIRSProfile.interleaving,w e*d i e.1 e.2
 let t (c:Idx->Fin 2->Fin BinaryIRSProfile.interleaving->Fld):Polynomial Fld:=
  ∑ e:Fin 2×Fin BinaryIRSProfile.interleaving,Polynomial.C (w e)*P c e
 let k:Finset (Polynomial Fld):=T'.image t
 have R:k.card=L+1:=by
  rw[Finset.card_image_of_injOn hinj_comb,hT'card]
 have G: ∀ q∈k,q.natDegree<=wY /\
   A<=(Finset.univ.filter fun i:Idx=>q.eval (BinaryIRSProfile.domain i)=D i).card:=by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨c,o,rfl⟩
  refine⟨?_, ?_⟩
  ·refine(natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
   exact(natDegree_C_mul_le _ _).trans (f c o e).1
  ·have g:=(Code.mem_closeCodewordsRel_iff.mp (hT c (hT'sub o))).2
   rw[Code.relHammingDist_coe,BinaryIRSProfile.card_index] at g
   have h:A<=(Finset.univ.filter fun i:Idx=>c i=d i).card:=by
    have z:=Code.agree_add_hammingDist (u:=d) (v:=c)
    rw[BinaryIRSProfile.card_index] at z
    have K:((radius:ℝ≥0):ℝ)=(ceP:ℝ)/(ceO:ℝ):=by
     simp[radius,uzr.radius,claimedRadius,ceP,ceO]
    rw[K] at g
    have B:(hammingDist d c:ℝ)<=(N:ℝ)*((ceP:ℝ)/(ceO:ℝ)):=by
     rw[div_le_iff₀ (by norm_num)] at g
     rw[show ((2097152:ℕ):ℝ)=(N:ℝ) by norm_num[N],mul_comm] at g
     exact g
    have S:hammingDist d c<=620731:=by
     have:(N:ℝ)*((ceP:ℝ)/(ceO:ℝ))<620732:=by
      norm_num[N,ceP,ceO]
     have:hammingDist d c<620732:=by exact_mod_cast (lt_of_le_of_lt B this)
     omega
    have j:(Finset.univ.filter fun i:Idx=>c i=d i).card =
      2097152-hammingDist d c:=by
     have:(Finset.univ.filter fun i:Idx=>d i=c i).card+hammingDist d c=2097152:=by
      simpa [Code.agree] using z
     have W:(Finset.univ.filter fun i:Idx=>c i=d i) =
       (Finset.univ.filter fun i:Idx=>d i=c i):=by
      ext i;simp[eq_comm]
     rw[W];omega
    rw[j];norm_num[A];omega
   refine h.trans (Finset.card_le_card fun i hi=> ?_)
   simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
   dsimp[t,D]
   change (evalRingHom (BinaryIRSProfile.domain i))
    (∑ e:Fin 2×Fin BinaryIRSProfile.interleaving,Polynomial.C (w e)*P c e)=_
   rw[map_sum]
   apply Finset.sum_congr rfl;intro e _
   change (Polynomial.C (w e)*P c e).eval (BinaryIRSProfile.domain i)=_
   rw[Polynomial.eval_mul,Polynomial.eval_C,(f c o e).2 i,hi]
 have wb:=m D k G
 omega
lemma uDAZ {mcaCap listCap:ℕ}
  (hpos:0 < mcaCap+listCap)
  (hbudget:mcaCap+listCap<=2^64)
  (hLine:LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ))
  (hList:ScalarListBound listCap):
  ProtocolClaim 6481 ceP ceO where
 admissible:=uzr.admissible
 reduction:=by
  have hLsmall:(listCap+1)*listCap<Fintype.card Fld:=by
   rw[show Fintype.card Fld=2^(192:ℕ) from BF64.card_ext3]
   have hle:listCap<=2^64:=by omega
   nlinarith
  have hthresh:A <= ⌈(Fintype.card Idx:ℝ)*(1-(radius:ℝ))⌉₊ :=uzr.lhh (Nat.le_ceil _)
  have hmca:mcaError (AffineLineGenerator Fld) BinaryIRSProfile.code (radius:ℝ) <=
    (mcaCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
   calc
    _<=mcaError (AffineLineGenerator Fld) BinaryIRSProfile.baseCode (radius:ℝ):=by
      simpa [BinaryIRSProfile.code,BinaryIRSProfile.baseCode,
       ReedSolomon.Interleaved.irsCode,BinaryIRSProfile.totalDimension_div_interleaving] using
       (ProximityGap.mcaError_interleaved_le BinaryIRSProfile.baseCode
        BinaryIRSProfile.interleaving radius (by norm_num[BinaryIRSProfile.interleaving]))
    _<=ENNReal.ofReal ((mcaCap:ℝ)/(Fintype.card Fld:ℝ)):=by
      have hk:BinaryIRSProfile.baseDimension=wY+1:=by norm_num[BinaryIRSProfile.baseDimension,wY]
      simpa [BinaryIRSProfile.baseCode,hk] using
       mcaError_affineLine_le_of_exactAgreement BinaryIRSProfile.domain (mcaCap:ℝ) hLine (radius:ℝ) hthresh
    _=(mcaCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
      rw[ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
       ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  have hLambdaNat:(Code.Lambda cPv (radius:ℝ)).toNat<=listCap:=
   ENat.toNat_le_of_le_natCast (lY4 hList hLsmall)
  have hListE:
    ((Code.Lambda cPv (radius:ℝ)).toNat:ENNReal)/(Fintype.card Fld:ENNReal) <=
     (listCap:ENNReal)/(Fintype.card Fld:ENNReal):=
   ENNReal.div_le_div_right (by exact_mod_cast hLambdaNat) _
  have hcert:ToyProblem.certifiedGammaError BinaryIRSProfile.code radius <=
    (1:ℝ≥0)/2^(128:ℕ):=by
   rw[<- ENNReal.coe_le_coe,coe_certifiedGammaError]
   push_cast
   calc
    mcaError (AffineLineGenerator Fld) BinaryIRSProfile.code (radius:ℝ) +
      ((Code.Lambda
       ((BinaryIRSProfile.code ^⋈ (Fin 2):
        ModuleCode Idx Fld (Fin 2->Fin BinaryIRSProfile.interleaving->Fld)):
        Set (Idx->Fin 2->Fin BinaryIRSProfile.interleaving->Fld))
       (radius:ℝ)).toNat:ENNReal)/(Fintype.card Fld:ENNReal)
     <= (mcaCap:ENNReal)/(Fintype.card Fld:ENNReal) +
      (listCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
       apply add_le_add hmca;simpa [cPv] using hListE
    _=((mcaCap+listCap:ℕ):ENNReal)/(Fintype.card Fld:ENNReal):=by
       rw[<- ENNReal.add_div];push_cast;rfl
    _<=(1:ENNReal)/2^(128:ℕ):=by
       apply l4V hpos
       rw[show Fintype.card Fld=2^(192:ℕ) from BF64.card_ext3]
       calc
        (mcaCap+listCap)*2^128<=2^64*2^128:=Nat.mul_le_mul_right _ hbudget
        _=2^192:=by norm_num
  have hred:ToyProblem.certifiedGammaError BinaryIRSProfile.code radius<=reductionTarget:=
   hcert.trans (by norm_num[reductionTarget,ProximityGap.prizeThreshold,div_le_iff₀])
  have hr:claimedRadius ceP ceO=radius:=rfl
  have hc:ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
    BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving=BinaryIRSProfile.code:=rfl
  rw[ToyProblem.Impl.IRS.certifiedGammaError,hr,hc]
  exact hred
 score:=uzr.score
