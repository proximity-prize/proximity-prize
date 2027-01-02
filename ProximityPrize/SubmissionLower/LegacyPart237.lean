-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart233
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section ZMerged_R6960MarkedPhysicalRows
section Merged_R6960MarkedPoleFamily
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDn
open a6C (L)
open fAW (fAK)
open fAZ fAN fAX fA6 fAM
open fA7 fD7 Module Submodule LinearMap Algebra Polynomial Finset
open scoped Polynomial fAU.fA7 fAU.fDn BigOperators
local instance:DecidableEq L:=Classical.decEq _
variable (E:Type) [Field E] [Algebra fAK E]
local notation "ι" => algebraMap fAK E
def denominator (T:Finset L):Tor E:=∏z∈T,cut E true z
def mQk (T:Finset L) (s:Chart):E:=∏z∈T,algebraMap (fBf s) E (fCr s z)
def aga (i:ℕ) (T:Finset L) (v:E):Prop:=
 ∀s,Regular s i (mQk E T s*v)
theorem mQn (T:Finset L) (s:Chart):IsIntegral (fBf s) (mQk E T s):=by
 unfold mQk
 rw[←map_prod];exact isIntegral_algebraMap
private theorem mQp (z y:L):red E true z (cut E true y)=algebraMap L (ajz E true z) (z-y):=by
 have src:cut E true y=fCj E true false-algebraMap L (Tor E) y:=by
  apply Subtype.ext;exact map_sub (algebraMap fAK E) _ _
 rw[src,map_sub,fBC,map_sub]
 exact congrArg (fun a=>algebraMap L (ajz E true z) z-a)
  ((Ideal.Quotient.mkₐ L (fBd E true z)).commutes y)
private theorem mQo (T:Finset L) (z:L):
  Ideal.Quotient.mk (fBd E true z) (denominator E T)=algebraMap L (ajz E true z) (∏y∈T,(z-y)):=by
 rw[denominator,map_prod,map_prod]
 exact Finset.prod_congr rfl (fun y _=>mQp E z y)
theorem denom_zero (T:Finset L) (z:L) (hz:z∈T):
  Ideal.Quotient.mk (fBd E true z) (denominator E T)=0:=by
 rw[mQo,Finset.prod_eq_zero (f:=fun u:L=>z-u) hz (sub_self z),map_zero]
private theorem mQj {T:Finset L} {z:L} (mem:z∈T) (v:E):
  ((denominator E T:E))*(v/ι (divisor true z))=(denominator E (T.erase z):E)*v:=by
 have dn:(ι (divisor true z):E)≠0:=
  (map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBw true z)
 rw[show denominator E T=cut E true z*denominator E (T.erase z) from (Finset.mul_prod_erase _ _ mem).symm]
 change (ι (divisor true z)*(denominator E (T.erase z):E))*(v/ι (divisor true z))=_
 field_simp
private theorem mQl (i:ℕ) {T:Finset L} {z:L} (mem:z∈T) (s:Chart) (v:E)
  (reg:Regular s i v):Regular s i (mQk E T s*(v/ι (divisor true z))):=by
 let F:=localFrame s true
 have dn:(ι (divisor true z):E)≠0:=
  (map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBw true z)
 have bpf:F⁻¹∈fBf s:=by
  have h:fBh s.2 fCc∈fBf s:=Subring.subset_closure (Or.inr (Or.inr rfl))
  by_cases ht:s.2=true<;>simp[F,localFrame,fBc,coordinate,ht,fBh] at *<;>assumption
 have inv:IsIntegral (fBf s) (ι (F⁻¹):E):=isIntegral_algebraMap (x:=(⟨_,bpf⟩:fBf s))
 have eq:mQk E T s=ι (divisor true z)/ι F*mQk E (T.erase z) s:=by
  rw[show mQk E T s=algebraMap (fBf s) E (fCr s z)*mQk E (T.erase z) s from
   (Finset.mul_prod_erase _ _ mem).symm]
  change ι (fCr s z:fAK)*_=_
  rw[fCs,map_div₀]
 change IsIntegral _ ((fr s)⁻¹^i*(mQk E T s*(v/ι (divisor true z))))
 rw[eq]
 have algebra:(fr s)⁻¹^i*(ι (divisor true z)/ι F*mQk E (T.erase z) s*(v/ι (divisor true z)))=
   mQk E (T.erase z) s*ι F⁻¹*((fr s)⁻¹^i*v):=by
  rw[map_inv₀];field_simp [dn,(map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBO s true)]<;>ring
 rw[algebra];exact((mQn E _ _).mul inv).mul reg
private theorem mQI {J:Type} [Fintype J] (p:J→Chart→E) (s:Chart) (d:J→L):
  fEo p s d=∑j,(ι (constants (d j)))*p j s:=by
 classical
 simp[fEo,Basis.constr_apply_fintype,Algebra.smul_def];rfl
theorem mQs [FiniteDimensional fAK E] (i n:ℕ) (budget:ajS E i n)
  (T:Finset L) (nz:∀z∈T,z≠0) (J:T→Type) [∀z,Fintype (J z)]
  (v:∀z:T,J z→ajz E true z.val)
  (regular:∀(z:T) (j:J z),fD5 (E:=E) i z.val (v z j)) (independent:∀z,LinearIndependent L (v z)):
  ∃D:Submodule L ((Σz:T,J z)→L), ∃lift:D→ₗ[L]E,
   (∑z:T,Fintype.card (J z))≤n+finrank L D∧(∀d,aga E i T (lift d)) ∧
   (∀d,IsIntegral fCk (lift d)→d=0) ∧
   ∀d:D,∃w:Tor E,w.val=(denominator E T:E)*lift d ∧
    ∀z:T,red E true z.val w=(∏y∈T.erase z.val,(z.val-y))•(∑j:J z,(d.val ⟨z,j⟩)•v z j):=by
 classical
 let Id:=Σz:T,J z
 choose W reg values compat using fun u:Id=>fEt (E:=E) i u.1.val (nz _ u.1.property) (v u.1 u.2) (regular u.1 u.2)
 let p (j:Id) (s:Chart):E:=(W j s:E)/ι (divisor true j.1.val)
 obtain⟨D,lift,dim,part⟩:=fEm (J:=Id) (E:=E) i n budget p compat
 have kcF (d:D) (s:Chart): Regular s i (mQk E T s*lift d):=by
  let M:=mQk E T s
  let P:=fEo p s d.val
  have hc:IsIntegral (fBf s) ((fr s)⁻¹^i*(P-lift d)):=part d s
  have total:Regular s i (M*P):=by
   change IsIntegral _ ((fr s)⁻¹^i*(M*fEo p s d.val))
   rw[mQI,Finset.mul_sum,Finset.mul_sum]
   apply IsIntegral.sum;intro j _
   have sc:IsIntegral (fBf s) (ι (constants (d.val j)):E):=
    isIntegral_algebraMap (x:=(⟨_,fBm s (d.val j)⟩:fBf s))
   have term:=sc.mul (mQl E i j.1.property s (W j s:E) (reg j s))
   convert term using 1<;>ring
  convert total.sub ((mQn E T s).mul hc) using 1<;>ring
 have residues (d:D):∃w:Tor E,w.val=(denominator E T:E)*lift d ∧
   ∀z:T,red E true z.val w=(∏y∈T.erase z.val,(z.val-y))•(∑j:J z,(d.val ⟨z,j⟩)•v z j):=by
  let a:Chart:=(false,false)
  let rem:=fEo p a d.val-lift d
  have remInt:IsIntegral fCk rem:=fBV (fBg a) (by
   simpa[a,Regular,fr,localFrame,fBc] using part d a)
  let R:Tor E:=⟨rem,remInt⟩
  let w:Tor E:=(∑j:Id,d.val j•(denominator E (T.erase j.1.val)*W j a))-denominator E T*R
  have sum_eq:(denominator E T:E)*fEo p a d.val =
    ((∑j:Id,d.val j•(denominator E (T.erase j.1.val)*W j a):Tor E):E):=by
   rw[mQI,Finset.mul_sum]
   have castSum (f:Id→Tor E):((∑j,f j:Tor E):E)=∑j,(f j:E):=map_sum (Tor E).val f Finset.univ
   rw[castSum]
   apply Finset.sum_congr rfl;intro j _
   change (denominator E T:E)*(ι (constants (d.val j))*p j a)=ι (constants (d.val j))*(_*_)
   rw[mul_left_comm];exact congrArg (ι (constants (d.val j))*·) (mQj E j.1.property _)
  refine⟨w,?_,fun z=>?_⟩
  · change ((∑j:Id,d.val j•(denominator E (T.erase j.1.val)*W j a):Tor E):E)-(denominator E T:E)*rem=_
    rw[←sum_eq];dsimp[rem];ring
  · let π:=Ideal.Quotient.mk (fBd E true z.val)
    have acv:π (denominator E T)=0:=denom_zero E T z.val z.property
    change π w=_
    simp only[w,map_sub,map_mul,map_sum,acv,zero_mul,sub_zero]
    rw[Fintype.sum_sigma (fun j:Σz:T,J z=>π (d.val j•(denominator E (T.erase j.1.val)*W j a)))]
    rw[Finset.sum_eq_single z]
    · rw[Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (red E true z.val) (d.val ⟨z,j⟩•(denominator E (T.erase z.val)*W ⟨z,j⟩ a))=_
      rw[map_smul]
      change _•(π (denominator E (T.erase z.val)*W ⟨z,j⟩ a))=_
      rw[map_mul,show π (W ⟨z,j⟩ a)=v z j from values ⟨z,j⟩ a]
      have weight:=mQo E (T.erase z.val) z.val
      change π (denominator E (T.erase z.val))=_ at weight
      rw[weight,←Algebra.smul_def,smul_comm]
    · intro other _ ne
      apply Finset.sum_eq_zero;intro j _
      change red E true z.val (_•(denominator E (T.erase other.val)*W ⟨other,j⟩ a))=0
      rw[map_smul];change _•π (_*_)=0
      have vz:π (denominator E (T.erase other.val))=0:=
       denom_zero E _ _ (Finset.mem_erase.mpr ⟨Ne.symm (Subtype.val_injective.ne ne),z.property⟩)
      rw[map_mul,vz,zero_mul,smul_zero]
    · simp
 refine⟨D,lift,by simpa only[Id,Fintype.card_sigma] using dim,kcF,?_,residues⟩
 intro d noPole
 obtain⟨w,eq,test⟩:=residues d
 have exactValue:w=denominator E T*(⟨lift d,noPole⟩:Tor E):=Subtype.ext eq
 apply Subtype.ext
 funext j
 obtain⟨z,j⟩:=j
 have weight:(∏y∈T.erase z.val,(z.val-y))≠0:=Finset.prod_ne_zero_iff.mpr (fun y hy=>sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)
 have zero:=test z
 rw[exactValue] at zero
 change Ideal.Quotient.mk _ (_*_)=_ at zero
 rw[map_mul,denom_zero E T z.val z.property,zero_mul] at zero
 let c:=∏y∈T.erase z.val,(z.val-y)
 have asp:=congrArg (fun a:ajz E true z.val=>c⁻¹•a) zero.symm
 change c⁻¹•(c•(∑j:J z,d.val ⟨z,j⟩•v z j))=c⁻¹•0 at asp
 rw[smul_smul,inv_mul_cancel₀ weight,one_smul,smul_zero] at asp
 exact Fintype.linearIndependent_iff.mp (independent z) _ asp j
end fAU.fDn
end
end Merged_R6960MarkedPoleFamily
section Merged_R6960MarkedFunctionSpace
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDn
open a6C (L)
open fAW (fAK)
open fAZ fAN fAX fA6 fA7
open fD7 Module Submodule LinearMap Algebra Polynomial Finset
open scoped Polynomial fAU.fA7 fAU.fDn BigOperators
open fAU.fDn (mQn denom_zero)
open fAU.fA7 (fBB)
variable {E:Type} [Field E] [Algebra fAK E]
local notation "ι" => algebraMap fAK E
def dQB (i:ℕ) (T:Finset L) (ordinate:Tor E) (word:L→Tor E) (v:E):Prop:=
 aga E i T v∧ ∃u:Tor E,u.val=(denominator E T:E)*v ∧
  ∀z∈T,cut E true z∣(ordinate-word z)*u
private def k4r (n:ℕ):Tor E:=(fCj E false false)^n
private theorem mQK (T:Finset L) {j i:ℕ} (degree:j≤ i):aga E i T (k4r (E:=E) j:E):=by
 intro s
 have mem:fBh s.1 RatFunc.X∈fBf s:=Subring.subset_closure (Or.inr (Or.inl rfl))
 let Xv:E:=ι RatFunc.X
 have nn:Xv≠0:=(map_ne_zero_iff _ (algebraMap fAK E).injective).mpr RatFunc.X_ne_zero
 have agv:IsIntegral (fBf s) ((fr s:E)⁻¹^i*Xv^j):=by
  by_cases h:s.1=true
  · have z:IsIntegral (fBf s) Xv⁻¹:=by
     have p:IsIntegral (fBf s) (ι (fBh s.1 RatFunc.X):E):=
      isIntegral_algebraMap (x:=(⟨_,mem⟩:fBf s))
     simpa only[h,fBh,ite_true,map_inv₀] using p
    have eq:(fr s:E)=Xv:=by simp[fr,localFrame,fBc,coordinate,h,Xv]
    rw[eq,←Nat.sub_add_cancel degree,pow_add,mul_assoc,←mul_pow,inv_mul_cancel₀ nn,one_pow,mul_one]
    exact z.pow _
  · have eq:(fr s:E)=1:=by simp[fr,localFrame,fBc,coordinate,h]
    rw[eq,inv_one,one_pow,one_mul]
    have p:IsIntegral (fBf s) (ι (fBh s.1 RatFunc.X):E):=
     isIntegral_algebraMap (x:=(⟨_,mem⟩:fBf s))
    exact(show IsIntegral (fBf s) Xv by simpa[fBh,h,Xv] using p).pow _
 change IsIntegral _ ((fr s)⁻¹^i*(mQk E T s*Xv^j))
 rw[mul_left_comm];exact(fAU.fDn.mQn E T s).mul agv
private theorem mQL (a:ℕ):LinearIndependent L (fun j:Fin a=>(k4r (E:=E) j.val:E)):=by
 classical
 apply Fintype.linearIndependent_iff.mpr
 intro coeff eq j
 let P:(Polynomial L):=∑h:Fin a,Polynomial.monomial h.val (coeff h)
 let eval: (Polynomial L)→+*E:=(algebraMap fAK E).comp ((fAY.fB1 (false,false)).comp
  (Polynomial.mapRingHom (C:L→+*(Polynomial L))))
 have injective:Function.Injective eval:=(algebraMap fAK E).injective.comp
  ((fAY.fB4 _).comp (Polynomial.map_injective _ C_injective))
 have zero:eval P=0:=by
  rw[show eval P=∑h,eval (Polynomial.monomial h.val (coeff h)) from map_sum ..]
  apply Eq.trans _ eq
  apply Finset.sum_congr rfl;intro h _
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow]
  change ι (fAY.fB1 (false,false) ((C (coeff h)).map C)) *
   ι (fAY.fB1 (false,false) ((Polynomial.X:(Polynomial L)).map C))^h.val=_
  rw[Polynomial.map_C,map_X,fAY.fB3,fAY.fB2]
  rfl
 have poly:=(map_eq_zero_iff _ injective).mp zero
 have c:=congrArg (fun p:(Polynomial L)=>p.coeff j.val) poly
 simpa[P,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,←Fin.ext_iff] using c
theorem mQq [FiniteDimensional fAK E] (i n:ℕ) (budget:ajS E i n)
  (T:Finset L) (nz:∀z∈T,z≠0) (J:T→Type) [∀z,Fintype (J z)]
  (v:∀z:T,J z→ajz E true z.val) (regular:∀(z:T)(j:J z),fD5 (E:=E) i z.val (v z j))
  (independent:∀z,LinearIndependent L (v z))
  (ordinate:Tor E) (word:L→Tor E)
  (ag9:∀(z:T)(j:J z),red E true z.val (ordinate-word z.val)*v z j=0):
  ∃m:ℕ, ∃functions:Fin m→E,LinearIndependent L functions ∧
   (∀j,dQB i T ordinate word (functions j)) ∧
   (∑z:T,Fintype.card (J z))+(i+1)≤n+m:=by
 classical
 obtain⟨D,lift,size,regularLift,bjx,residue⟩:=mQs E i n budget T nz J v regular independent
 let B:=Module.finBasis L D
 have indep:LinearIndependent L (fun j=>lift (B j)):=
  B.linearIndependent.map' lift (LinearMap.ker_eq_bot'.mpr (fun d h=>bjx d (h ▸ isIntegral_zero)))
 let a:=i+1
 let u (j:Fin a):E:=(k4r (E:=E) j.val:E)
 let f:=Sum.elim u (fun j=>lift (B j))
 have li:LinearIndependent L f:=by
  refine LinearIndependent.sum_type (R:=L) (M:=E) (v:=u) (v':=fun j=>lift (B j))
   (mQL (E:=E) a) indep ?_
  rw[Submodule.disjoint_def]
  intro w agv afd
  have int:IsIntegral fCk w:=by
   clear afd
   induction agv using Submodule.span_induction with
   | mem v h=>obtain⟨j,rfl⟩:=h;exact(k4r (E:=E) j.val).property
   | zero=>exact isIntegral_zero
   | add _ _ _ _ h q=>exact h.add q
   | smul c v _ h=>
    have sc:IsIntegral fCk (ι (constants c):E):=isIntegral_algebraMap (x:=(⟨_,
     fBg (false,false) (fBm _ c)⟩:fCk))
    exact sc.mul h
  have le: Submodule.span L (Set.range (fun j=>lift (B j)))≤lift.range:=
   Submodule.span_le.mpr (fun _ ⟨j,eq⟩=>⟨B j,eq⟩)
  obtain⟨d,rfl⟩:=le afd
  rw[bjx d int,map_zero]
 have on (j):dQB i T ordinate word (f j):=by
  cases j with
  | inl j=>
   refine⟨mQK T (show j.val≤ i by have:=j.isLt;dsimp[a] at this;omega),
    denominator E T*k4r j.val,rfl,?_⟩
   intro z hz
   apply Ideal.mem_span_singleton.mp
   apply(Ideal.Quotient.eq_zero_iff_mem (I:=fBd E true z)).mp
   rw[map_mul,map_mul,fAU.fDn.denom_zero E T z hz,zero_mul,mul_zero]
  | inr j=>
   obtain⟨w,eq,redW⟩:=residue (B j)
   refine⟨regularLift (B j),w,eq,?_⟩
   intro z hz
   let zz:T:=⟨z,hz⟩
   apply Ideal.mem_span_singleton.mp
   apply(Ideal.Quotient.eq_zero_iff_mem (I:=fBd E true z)).mp
   rw[map_mul]
   change red E true z (ordinate-word z)*red E true z w=0
   rw[redW zz,mul_smul_comm,Finset.mul_sum]
   have sumzero:(∑l:J zz,red E true z (ordinate-word z)*((B j).val ⟨zz,l⟩•v zz l))=0:=by
    apply Finset.sum_eq_zero;intro l _
    rw[mul_smul_comm];change _•(red E true zz.val (ordinate-word zz.val)*v zz l)=0
    rw[ag9 zz l,smul_zero]
   rw[sumzero,smul_zero]
 let index:=Fintype.equivFin ((Fin a)⊕(Fin (finrank L D)))
 refine⟨_,fun i=>f (index.symm i),li.comp _ index.symm.injective,fun i=>on _,?_⟩
 simp only[Fintype.card_sum,Fintype.card_fin]
 exact(Nat.add_le_add_right size a).trans_eq (by omega)
end fAU.fDn
end
end Merged_R6960MarkedFunctionSpace
section Merged_R6960MarkedColumnPlace
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
namespace fAU.fDn
open a6C (L)
open fAW (fAK Scalar)
open fAZ fAM fA6 fA7 fD7
open Polynomial Finset Algebra
open scoped Polynomial BigOperators fAU.fA7 fAU.fDn
open scoped fAU.fAW
local instance:DecidableEq Scalar:=Classical.decEq _
local instance:DecidableEq fAK:=Classical.decEq _
local instance (priority:=2200):Algebra (Polynomial Scalar) fAK:=
 (inferInstance:Algebra (Polynomial Scalar) (RatFunc Scalar))
local instance (priority:=2200):SMul (Polynomial Scalar) fAK:=
 (inferInstance:Algebra (Polynomial Scalar) fAK).toSMul
open fAU.fDn (mL5 mLW)
variable {E Ω:Type} [Field E] [Field Ω] [Algebra fAK E] [Algebra fAK Ω]
variable [Algebra (Polynomial Scalar) Ω] [IsScalarTower (Polynomial Scalar) fAK Ω]
local notation "ι" => algebraMap fAK Ω
local notation "poly" => algebraMap (Polynomial Scalar) fAK
local notation "jo" => algebraMap (Polynomial Scalar) Ω
variable (c:L) (ev:E→+*Ω) (base:∀a,ev (algebraMap fAK E a)=algebraMap fAK Ω (fDL c a))
private theorem mQE (z:L):fDL c (divisor true z)=poly (Polynomial.X-C (inner z)):=by
 change fDL c (fCc-constants z)=_
 rw[map_sub,fDP,fDO,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C];rfl
private theorem mQB (T:Finset L):
  mMQ (T.image inner)=∏z∈T,(Polynomial.X-C (inner z)):=by
 classical
 exact Finset.prod_image (f:=fun z:Scalar=>Polynomial.X-C z) (fun _ _ _ _ h=>inner.injective h)
include base in
theorem mQv (T:Finset L) (b:Bool):
  ev (mQk E T (false,b))=jo (mMQ (T.image inner))/
   (if b then ι RatFunc.X else 1)^T.card:=by
 classical
 rw[mQk,map_prod,mQB,map_prod,←Finset.prod_const,←Finset.prod_div_distrib]
 apply Finset.prod_congr rfl;intro z _
 change ev (algebraMap fAK E (fCr (false,b) z:fAK))=_
 rw[base,fCs,map_div₀,map_div₀,mQE,←IsScalarTower.algebraMap_apply]
 cases b<;>simp[localFrame,fBc,coordinate,fDP]
include base in
theorem mQw {i:ℕ} {T:Finset L} {v:E} (reg:aga E i T v):
  IsIntegral (Polynomial Scalar) (jo (mMQ (T.image inner))*ev v):=by
 have h:IsIntegral (fBf (false,false)) (mQk E T (false,false)*v):=by
  simpa[Regular,fr,localFrame,fBc] using reg (false,false)
 have v':=mL1 c _ ev base (IsFractionRing.injective (Polynomial Scalar) fAK) (fun _ h=>mLl c h) h
 simpa only[map_mul,mQv c ev base,Bool.false_eq_true,ite_false,one_pow,div_one] using v'
include base in
theorem mQx [FiniteDimensional fAK Ω]
  [Algebra (mJO.mJG Scalar) Ω] [IsScalarTower (mJO.mJG Scalar) fAK Ω]
  {i:ℕ} {T:Finset L} {v:E} (reg:aga E i T v):
  IsIntegral (mJO.mJG Scalar) (ev v):=by
 classical
 let D:=mMQ (T.image inner)
 have d:D.natDegree=T.card:=(mMR _).trans (card_image_of_injective _ inner.injective)
 have h:IsIntegral (fBf (false,true)) (mQk E T (false,true)*v):=by
  simpa[Regular,fr,localFrame,fBc] using reg (false,true)
 have v':=mL1 c _ ev base (show Function.Injective (algebraMap (mJO.mJG Scalar) fAK)
  from Subtype.val_injective) (fun _ h=>mLK c h) h
 rw[map_mul,mQv c ev base,if_pos rfl] at v'
 have u:=fAU.fDn.mL5 (K:=Scalar) D (mMS _).ne_zero
 have inv:=fAU.fDn.mLW (E:=Ω) u.2
 rw[map_inv₀,map_div₀,←IsScalarTower.algebraMap_apply,map_pow,d] at inv
 have nz:jo D/(ι RatFunc.X)^T.card≠0:=by
  refine div_ne_zero ?_ (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap fAK Ω).injective).mpr RatFunc.X_ne_zero))
  rw[IsScalarTower.algebraMap_apply (Polynomial Scalar) fAK Ω]
  exact(map_ne_zero_iff _ (algebraMap fAK Ω).injective).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mMS _).ne_zero)
 change IsIntegral (mJO.mJG Scalar) ((jo D/(ι RatFunc.X)^T.card)*ev v) at v'
 have t:=inv.mul v';rwa[←mul_assoc,inv_mul_cancel₀ nz,one_mul] at t
private def mQi (c:L):(Polynomial Scalar):=C (algebraMap (Polynomial L) Scalar Polynomial.X+inner c)*Polynomial.X
private theorem mQD:fDL c (boundary (false,false) (true,true))=poly (mQi c):=by
 change fDL c (RatFunc.X*fCc)=_
 rw[map_mul,fDN,fDP,mQi,map_mul,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_add]
 rfl
include base in
theorem mQJ {z:Scalar} (P:mJH Scalar Ω z) (nz:z≠0) (v:Tor E):ev (v:E)∈P.V:=by
 classical
 obtain⟨n,regular⟩:=fBp (false,false) (v:E) v.property
 have fd:=mL1 c _ ev base (IsFractionRing.injective (Polynomial Scalar) fAK) (fun _ h=>mLl c h) regular
 let p:=mQi c
 have hn: (algebraMap (Polynomial L) Scalar Polynomial.X+inner c)≠0:=by
  change algebraMap (Polynomial L) Scalar Polynomial.X+algebraMap (Polynomial L) Scalar (C c)≠0
  rw[←map_add];exact(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_add_C_ne_zero _)
 have unit:IsUnit (P.lift p):=P.mL6 (by simpa[p,mQi] using mul_ne_zero hn nz)
 have aDU:=P.integral_mem fd
 rw[map_mul,map_pow,base,show opposite (false,false)=(true,true) from rfl,mQD,←P.value] at aDU
 obtain⟨u,hu⟩:=unit
 let dXJ: P.V:=↑(u⁻¹)^n
 have val:((dXJ:P.V):Ω)*(P.lift p:Ω)^n=1:=by
  rw[←hu];change ((↑(u⁻¹):P.V):Ω)^n*((↑u:P.V):Ω)^n=1
  have iu:((↑(u⁻¹):P.V):Ω)*((↑u:P.V):Ω)=1:=congrArg (fun w:P.V=>(w:Ω)) u.inv_mul
  rw[←mul_pow,iu,one_pow]
 change (P.lift p:Ω)^n*ev (v:E)∈P.V at aDU
 have m:=P.V.toSubring.mul_mem dXJ.property aDU
 rw[←mul_assoc,val,one_mul] at m
 exact m
def mQy (c:L) (ev:E→+*Ω) (base:∀a,ev (algebraMap fAK E a)=ι (fDL c a))
  (z:Scalar) (P:mJH Scalar Ω z) (nz:z≠0):Tor E→+*P.V:=
 (ev.comp (Tor E).val.toRingHom).codRestrict P.V.toSubring (mQJ c ev base P nz)
include base in
theorem mQu (z:L) (P:mJH Scalar Ω (inner z)) (nz:inner z≠0):
  mQy c ev base _ P nz (cut E true z)=P.pi:=by
 apply Subtype.ext
 change ev (algebraMap fAK E (divisor true z))=(P.lift (Polynomial.X-C (inner z)):Ω)
 rw[base,mQE,P.value]
include base in
theorem mQt (z:L) (P:mJH Scalar Ω (inner z)) (nz:inner z≠0)
  (u o w:Tor E) (killed:cut E true z∣(o-w)*u):
  P.pi∣(mQy c ev base _ P nz o-mQy c ev base _ P nz w)*mQy c ev base _ P nz u:=by
 have h:=map_dvd (mQy c ev base _ P nz) killed
 rwa[mQu,map_mul,map_sub] at h
end fAU.fDn
end
end Merged_R6960MarkedColumnPlace
section Merged_R6960MarkedPhysicalRows
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace fAU.fDn
open a6C (L)
open fAW (fAK Scalar)
open fAZ fA6 fA7 fD7
open Polynomial Finset Algebra Module
open scoped Polynomial BigOperators fAU.fA7 fAU.fDn
local instance:DecidableEq Scalar:=Classical.decEq _
local instance:DecidableEq fAK:=Classical.decEq _
local instance (priority:=2200):SMul (Polynomial Scalar) fAK:=
 (inferInstance:Algebra (Polynomial Scalar) fAK).toSMul
variable {E Ω I J:Type} [Field E] [Field Ω] [Algebra fAK E] [Algebra fAK Ω]
 [Algebra (Polynomial Scalar) Ω] [IsScalarTower (Polynomial Scalar) fAK Ω] [FiniteDimensional fAK Ω] [IsGalois fAK Ω]
 [Fintype I] [DecidableEq I]
local notation "G" => mJO.Aut Scalar Ω
local notation "ι" => algebraMap fAK Ω
local notation "jΩ" => algebraMap (Polynomial Scalar) Ω
private theorem mQF (T:Finset L):(denominator E T:E)=mQk E T (false,false):=by
 change (Tor E).val (∏z∈T,cut E true z)=_
 rw[map_prod,mQk];apply Finset.prod_congr rfl;intro z _
 change algebraMap fAK E (divisor true z)=algebraMap fAK E (fCr (false,false) z:fAK)
 rw[fCs,show localFrame (false,false) true=1 from rfl,div_one]
theorem mQh (T:Finset L) (i e:ℕ) (v:J→E) (o:Tor E) (word:L→Tor E)
  (kcB:∀j,dQB i T o word (v j))
  (c:I→L) (ev:I→(E→+*Ω)) (base:∀i a,ev i (algebraMap fAK E a)=ι (fDL (c i) a))
  (deg:∀i,(minpoly fAK (ev i (o:E))).natDegree=e)
  (q:I→(Polynomial (Polynomial Scalar))) (root:∀i,(q i).eval₂ (algebraMap (Polynomial Scalar) Ω) (ev i (o:E))=0)
  (z:L) (hz:z∈T) (nz:inner z≠0) (place:mJH Scalar Ω (inner z))
  (sep:∀i,((q i).map (evalRingHom (inner z))).Separable)
  (fixed:∀(g:G) i,g (ev i (word z:E))=ev i (word z:E)):
  ∃(A:G→Matrix I J place.V) (row:G→Finset I),
   (∀g i j,(A g i j:Ω)=g (jΩ (mMQ (T.image inner))*ev i (v j))) ∧
   (∀g,∀i∈row g,∀j,place.pi∣A g i j) ∧
   e*(∑g:G,(row g).card)=Fintype.card G*((e-1)*Fintype.card I):=by
 classical
 let emb (g:G) (i:I):=g.toRingHom.comp (ev i)
 have overBase (g:G) (i:I) (a:fAK):emb g i (algebraMap fAK E a)=ι (fDL (c i) a):=
  (congrArg g (base i a)).trans (g.commutes _)
 let loc (g:G) (i:I):Tor E→+*place.V:=mQy (c i) (emb g i) (overBase g i) _ place nz
 choose u val ann using fun j=>(kcB j).2
 let A (g:G):Matrix I J place.V:=fun i j=>loc g i (u j)
 have aS1 (g:G) (i:I) (j:J):(A g i j:Ω)=g (jΩ (mMQ (T.image inner))*ev i (v j)):=by
  change g (ev i (u j:E))=_
  rw[val,mQF,map_mul,mQv (c i) (ev i) (base i)]
  simp
 let y (i:I):Ω:=ev i (o:E)
 have locmem (i:I) (a:MulAction.orbit G (y i)):a.val∈place.V:=by
  obtain⟨g,eq⟩:=a.property
  rw[←eq]
  exact(loc g i o).property
 let ys (i:I) (a:MulAction.orbit G (y i)):place.V:=⟨a.val,locmem i a⟩
 let qs (i:I):=(q i).map place.lift
 have acv (i:I) (a:MulAction.orbit G (y i)):(qs i).eval (ys i a)=0:=by
  apply Subtype.val_injective (p:=fun t:Ω=>t∈place.V)
  change place.V.subtype ((qs i).eval (ys i a))=0
  rw[←Polynomial.eval₂_at_apply,show qs i=(q i).map place.lift from rfl,eval₂_map]
  have maps:place.V.subtype.comp place.lift=jΩ:=RingHom.ext (fun r=>
   (place.value r).trans (IsScalarTower.algebraMap_apply (Polynomial Scalar) fAK Ω r).symm)
  rw[maps]
  obtain⟨g,eq⟩:=a.property
  change (q i).eval₂ jΩ a.val=0
  rw[←eq]
  have coeff:g.toRingHom.comp jΩ=jΩ:=RingHom.ext (fun r=>by
   change g (jΩ r)=jΩ r;rw[IsScalarTower.algebraMap_apply (Polynomial Scalar) fAK Ω,g.commutes])
  have evq:=congrArg g.toRingHom (root i)
  rw[Polynomial.hom_eval₂,coeff,map_zero] at evq
  exact evq
 let words (i:I):place.V:=loc 1 i (word z)
 obtain⟨row,off,count⟩:=mJU e y deg place.V.subtype Subtype.val_injective qs
  (fun i=>place.separable (sep i)) ys (fun _ _=>rfl) acv words place.pi A (by
   intro g i j
   have eq:words i=loc g i (word z):=Subtype.ext (fixed g i).symm
   rw[eq]
   exact mQt (c i) (emb g i) (overBase g i) z place nz (u j) o (word z) (ann j z hz))
 exact⟨A,row,aS1,off,count⟩
end fAU.fDn
end
end Merged_R6960MarkedPhysicalRows
end ZMerged_R6960MarkedPhysicalRows
section ZMerged_R6960MarkedNativeNorm
section Merged_R6960MarkedFamilyFrame
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace fAU.fDn
open Polynomial Module Matrix Submodule Algebra
open scoped Polynomial Matrix BigOperators
variable {k E J:Type} [Field k] [Field E] [Fintype J]
local notation "F" => FractionRing (Polynomial k)
variable [Algebra (FractionRing (Polynomial k)) E] [Algebra k E] [IsScalarTower k (FractionRing (Polynomial k)) E]
local notation "ι" => algebraMap (Polynomial k) F
theorem mQr (v:J→E) (li:LinearIndependent k v):
  ∃r:ℕ,r=finrank F (span F (Set.range v)) ∧
   ∃(w:Fin r→E) (Q:Matrix (Fin r) J (Polynomial k)) (T:Matrix J (Fin r) (Polynomial k)) (pick:Fin r↪J),
    LinearIndependent F w ∧
    (∀j,v j=∑i,ι (Q i j)•w i)∧(∀i,w i=∑j,ι (T j i)•v j) ∧
    (Q.submatrix _root_.id pick).det≠0∧Fintype.card J≤r+(Q.submatrix _root_.id pick).det.natDegree:=by
 classical
 obtain⟨I,σ,inj,sp,ind⟩:=exists_linearIndependent' F v
 letI:Finite I:=Finite.of_injective σ inj
 letI:Fintype I:=Fintype.ofFinite I
 let r:=Fintype.card I
 let e:Fin r≃I:=(Fintype.equivFin I).symm
 let sel:Fin r↪J:=e.toEmbedding.trans ⟨σ,inj⟩
 have il:LinearIndependent F (fun i=>v (sel i)):=ind.comp e e.injective
 let U:=span F (Set.range (fun i=>v (sel i)))
 have auP:U=span F (Set.range v):=by
  rw[←sp];exact congrArg (span F) (e.surjective.range_comp (v ∘ σ))
 let b:Basis (Fin r) F U:=Basis.span il
 let f (j:J):U:=⟨v j,auP ▸ subset_span ⟨j,rfl⟩⟩
 let M:Matrix (Fin r) J F:=fun i j=>b.equivFun (f j) i
 let synth:(Fin r→F)→ₗ[F]E:=U.subtype.comp b.equivFun.symm.toLinearMap
 have evaluation (j:J):synth (M.col j)=v j:=by
  change ((b.equivFun.symm (b.equivFun (f j)):U):E)=_
  rw[LinearEquiv.symm_apply_apply]
 have base:M.submatrix _root_.id sel=1:=by
  ext i j
  change b.repr (f (sel j)) i=_
  have ej:f (sel j)=b j:=Subtype.ext (Basis.coe_span_apply il j).symm
  rw[ej,b.repr_self,Matrix.one_apply,Finsupp.single_apply]
  simp only[eq_comm]
 have liM:LinearIndependent k M.col:=
  LinearIndependent.of_comp (synth.restrictScalars k) (show LinearIndependent k (synth∘M.col) from
   (show synth∘M.col=v from funext evaluation).symm ▸ li)
 obtain⟨Q,T,B,pick,_,rep,back,nz,sz⟩:=mM0 M ⟨sel,by rw[base,Matrix.det_one];exact one_ne_zero⟩ liM
 have detB:B.det≠0:=by
  have eq:1=B.det*((Q.map ι).submatrix _root_.id sel).det:=by
   have h:=congrArg Matrix.det base.symm
   rw[rep,Matrix.submatrix_mul _ _ _root_.id _root_.id sel Function.bijective_id,Matrix.submatrix_id_id,Matrix.det_mul,Matrix.det_one] at h
   exact h
  exact fun h=>one_ne_zero (eq.trans (by rw[h,zero_mul]))
 let w (j:Fin r):E:=synth (B.col j)
 have sx:Function.Injective synth:=Subtype.val_injective.comp b.equivFun.symm.injective
 have ilB:LinearIndependent F B.col:=Matrix.linearIndependent_cols_iff_isUnit.mpr
  ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr detB))
 have sin {A D C:Type} [Fintype D] (N:Matrix A D F) (U':Matrix D C F) (j:C):
   (N*U').col j=∑l:D,U' l j•N.col l:=by
  ext i;rw[Finset.sum_apply];simp only[Matrix.col_apply,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
 refine⟨r,?_,w,Q,T,pick,ilB.map' synth (LinearMap.ker_eq_bot_of_injective sx),?_,?_,nz,?_⟩
 · rw[←auP,finrank_eq_card_basis b,Fintype.card_fin]
 · intro j
   calc v j=synth (M.col j):=(evaluation j).symm
     _=_:=by rw[rep,sin,map_sum];simp only[map_smul,Matrix.map_apply,w]
 · intro i
   change synth (B.col i)=_
   rw[back,sin,map_sum];simp only[map_smul,Matrix.map_apply,evaluation]
 · simpa only[Fintype.card_fin] using sz
end fAU.fDn
end
end Merged_R6960MarkedFamilyFrame
section Merged_R6960MarkedNativeNorm
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
namespace fAU.fDn
open a6C (L)
open fAW (Scalar fAK)
open fAZ fA6 fA7 fDk Polynomial Matrix Algebra Finset Module Submodule
open scoped Polynomial Matrix BigOperators fAU.fDn fAU.fA7
local instance:DecidableEq Scalar:=Classical.decEq _
local instance:DecidableEq fAK:=Classical.decEq _
local instance (priority:=2200):SMul (Polynomial Scalar) fAK:=(inferInstance:Algebra (Polynomial Scalar) fAK).toSMul
variable {E:Type} [Field E] [Algebra fAK E]
local notation "j" => algebraMap (Polynomial Scalar) fAK
local notation "aE" => algebraMap fAK E
def mQA:fA0.Plane L→+*fAK:=
 (fBf (reference true false)).subtype.comp (oriented true false).toRingHom
local notation "πp" => mQA
local instance (priority:=2300):Algebra Scalar fAK:=
 RatFunc.instAlgebraOfPolynomial Scalar Scalar
scoped instance mQG (E:Type) [Field E] [Algebra fAK E] : Algebra Scalar E :=
 ((algebraMap fAK E).comp RatFunc.C).toAlgebra
scoped instance mQH (E:Type) [Field E] [Algebra fAK E] : IsScalarTower Scalar fAK E :=
 IsScalarTower.of_algebraMap_eq (fun r=>rfl)
scoped instance mQm (E:Type) [Field E] [Algebra fAK E] : IsScalarTower L Scalar E :=
 IsScalarTower.of_algebraMap_eq (fun r=>rfl)
theorem mQz {J:Type} [Fintype J] (v:J→E) (li:LinearIndependent L v)
  (i:ℕ) (T:Finset L) (nz:∀z∈T,z≠0) (o:Tor E) (word:L→Tor E)
  (kcB:∀h,dQB i T o word (v h)) (b:PowerBasis fAK E) (simple:(minpoly fAK b.gen).Separable)
  (a:fAK) (an:a≠0) (ord:(o:E)=aE a*b.gen)
  (q:(Polynomial (fA0.Plane L))) (root:q.eval₂ ((algebraMap fAK E).comp πp) (o:E)=0)
  (sep:∀z∈T,(q.map (fDy z)).Separable)
  (baseWord:∀z∈T,∃w:fAK,(word z:E)=aE w):
  ∃(r d:ℕ),r=finrank Scalar (span Scalar (Set.range v))∧Fintype.card J≤r+d∧b.dim*d≤T.card*r:=by
 classical
 have:FiniteDimensional fAK E:=b.finite
 obtain⟨r,rank,w,Q,T₀,pick,wli,exp,back,nq,m⟩:=mQr v li
 obtain⟨p,ps,c,ev,horizontal,det⟩:=mLE (k:=L) mNV b simple w wli
 let Ω:=p.SplittingField
 let δ:=algebraMap fAK Ω
 letI:IsGalois fAK Ω:=IsGalois.of_separable_splitting_field (p:=p) ps
 let jeg:=algebraMap (Polynomial Scalar) Ω
 have extb (n:Fin r) (a:fAK):ev n (aE a)=δ (fDL (c n) a):=horizontal n a
 have cof (n:Fin r) (z:(Polynomial L)):ev n (algebraMap Scalar E (algebraMap (Polynomial L) Scalar z))=jeg (z.map inner):=by
  change ev n (aE (RatFunc.C _))=_
  rw[extb,mNq];exact(IsScalarTower.algebraMap_apply (Polynomial Scalar) fAK Ω _).symm
 let A:Matrix (Fin r) J Ω:=fun n t=>ev n (v t)
 let B:Matrix (Fin r) (Fin r) Ω:=fun n t=>ev n (w t)
 let inc:=jeg.comp (Polynomial.mapRingHom inner)
 have eqA:A=B*Q.map inc:=by
  ext n t;change ev n (v t)=_
  rw[exp,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl;intro h _
  rw[Algebra.smul_def,map_mul,cof,mul_comm];rfl
 have eqB:B=A*T₀.map inc:=by
  ext n t;change ev n (w t)=_
  rw[back,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl;intro h _
  rw[Algebra.smul_def,map_mul,cof,mul_comm];rfl
 let aaR:=T.image inner
 let place (z:Scalar):=mMh Scalar Ω z
 let qs (n:Fin r):=q.map (fDM (c n))
 have localRoot (n:Fin r):(qs n).eval₂ jeg (ev n (o:E))=0:=by
  have mapcoef:jeg.comp (fDM (c n))=(ev n).comp ((algebraMap fAK E).comp πp):=
   RingHom.ext (fun a=>(IsScalarTower.algebraMap_apply (Polynomial Scalar) fAK Ω _).trans
    ((congrArg δ (fDQ (c n) a)).symm.trans (extb n _).symm))
  rw[show qs n=q.map (fDM (c n)) from rfl,eval₂_map,mapcoef,←Polynomial.hom_eval₂,root,map_zero]
 have deg (n:Fin r):(minpoly fAK (ev n (o:E))).natDegree=b.dim:=by
  rw[ord];exact fDV b (fDL (c n)) (ev n) (extb n) a an
 have mQC (z:Scalar) (hz:z∈aaR):
   ∃(A':mJO.Aut Scalar Ω→Matrix (Fin r) J (place z).V) (rows:mJO.Aut Scalar Ω→Finset (Fin r)),
   (∀g n h,(A' g n h:Ω)=g (jeg (mMQ aaR)*A n h)) ∧
   (∀g,∀n∈rows g,∀h,(place z).pi∣A' g n h) ∧
   b.dim*(∑g,(rows g).card)=Fintype.card (mJO.Aut Scalar Ω)*((b.dim-1)*Fintype.card (Fin r)):=by
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  obtain⟨wx,wordValue⟩:=baseWord x hx
  apply mQh T i b.dim v o word kcB c ev extb deg qs localRoot x hx
   ((map_ne_zero_iff _ inner.injective).mpr (nz x hx)) (place (inner x))
  · intro n
    change ((q.map (fDM (c n))).map _).Separable
    rw[Polynomial.map_map,fDR,←Polynomial.map_map]
    exact(sep x hx).map
  · intro g n;rw[wordValue,extb,g.commutes]
 choose A' row aqq off freq using mQC
 let locals (z:Scalar):=if hz:z∈aaR then A' z hz else 0
 let rows (z:Scalar):=if hz:z∈aaR then row z hz else fun _=>∅
 have cost:=mKP inner aaR Q T₀ pick nq A B det eqA eqB
  (fun n h=>mQw (c n) (ev n) (extb n) (kcB h).1)
  (fun n h=>mQx (c n) (ev n) (extb n) (kcB h).1) b.dim (by
   have :=Module.finrank_pos (R:=fAK) (M:=E);rwa[b.finrank] at this)
  (fun z=>(place z).V) (fun z=>(place z).lift) (fun z=>(place z).V.subtype)
  (fun _=>Subtype.val_injective) (fun z=>RingHom.ext (place z).value) (fun z=>(place z).pi)
  (fun z _=>⟨(place z).mMH,(place z).mMI,rfl⟩) locals rows
  (fun z hz g n h=>by rw[show locals z=A' z hz from dif_pos hz];exact aqq z hz g n h)
  (fun z hz=>by simpa only[locals,rows,dif_pos hz] using off z hz)
  (fun z hz=>by simpa only[rows,dif_pos hz] using freq z hz)
 exact⟨r,_,rank,m,by simpa only[aaR,card_image_of_injective _ inner.injective,Fintype.card_fin] using cost⟩
end fAU.fDn
end
end Merged_R6960MarkedNativeNorm
end ZMerged_R6960MarkedNativeNorm
end
