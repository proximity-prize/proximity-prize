import ProximityPrize.SubmissionLower.CropWeight
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.TrivSqZeroExt.Basic
import ArkLib.Data.MvPolynomial.WeightAtMost
import Mathlib.Algebra.MvPolynomial.Polynomial
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala6971.Order2.Seal83
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
noncomputable section
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open scoped Polynomial BigOperators Differential nonZeroDivisors
structure RingDeriv(R:Type*) [CommRing R] where
 toFun:R→R
 map_add':∀x y,toFun (x+y)=toFun x+toFun y
 map_mul':∀x y,toFun (x*y)=x*toFun y+y*toFun x
instance {R:Type*} [CommRing R]:FunLike (RingDeriv R) R R where
 coe:=RingDeriv.toFun
 coe_injective f g h:=by cases f;cases g;congr
namespace RingDeriv
variable{R:Type*} [CommRing R](δ:RingDeriv R)
@[simp] theorem map_add (x y:R):δ (x+y)=δ x+δ y:=δ.map_add' x y
theorem leibniz(x y:R):δ (x*y)=x*δ y+y*δ x:=δ.map_mul' x y
@[simp] theorem map_zero:δ 0=0:=by
 have h:=δ.map_add 0 0;rw[add_zero] at h
 exact add_left_cancel (a:=δ 0) (by rw[add_zero];exact h.symm)
@[simp] theorem map_one:δ 1=0:=by
 have h:=δ.leibniz 1 1;rw[one_mul,one_mul] at h
 exact add_left_cancel (a:=δ 1) (by rw[add_zero];exact h.symm)
theorem map_sum{ι:Type*}(S:Finset ι)(f:ι→R):
  δ (∑i∈S,f i)= ∑i∈S,δ (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[δ.map_zero]
 | insert a S ha ih=>rw[Finset.sum_insert ha,δ.map_add,ih,Finset.sum_insert ha]
theorem map_pow(x:R)(n:ℕ):δ (x^n)=(n:R)*x^(n-1)*δ x:=by
 induction n with
 | zero=>simp[δ.map_one]
 | succ n ih=>
  rw[pow_succ,δ.leibniz,ih]
  cases n with
  | zero=>simp
  | succ m=>simp only[Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one];rw[pow_succ];ring
end RingDeriv
private def liftDerivFracJet{R:Type*} [CommRing R][IsDomain R](δ:RingDeriv R):
  FractionRing R →+* TrivSqZeroExt (FractionRing R) (FractionRing R):=
 let inc:=algebraMap R (FractionRing R)
 let jetR:R →+* TrivSqZeroExt (FractionRing R) (FractionRing R):=
  { toFun:=fun a=>(inc a,inc (δ a))
    map_zero':=by apply TrivSqZeroExt.ext<;>simp[inc]
    map_one':=by apply TrivSqZeroExt.ext<;>simp[inc]
    map_add':=fun a b=>by
     apply TrivSqZeroExt.ext
     · exact map_add inc a b
     · change inc (δ (a+b))=inc (δ a)+inc (δ b)
       rw[δ.map_add,map_add]
    map_mul':=fun a b=>by
     apply TrivSqZeroExt.ext
     · exact map_mul inc a b
     · change inc (δ (a*b))=inc a*inc (δ b)+inc (δ a)*inc b
       rw[δ.leibniz,map_add,map_mul,map_mul,mul_comm (inc b)] }
 IsLocalization.lift (M:=nonZeroDivisors R) (g:=jetR) fun d=>
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (show IsUnit (inc d.val) from
   ((map_ne_zero_iff inc (IsFractionRing.injective R (FractionRing R))).mpr
    (nonZeroDivisors.ne_zero d.property)).isUnit)
def liftDerivFrac{R:Type*} [CommRing R][IsDomain R]
  (δ:RingDeriv R):RingDeriv (FractionRing R):=by
 let jetF:=liftDerivFracJet δ
 have hfst:∀x:FractionRing R,(jetF x).fst=x:=by
  let fst:TrivSqZeroExt (FractionRing R) (FractionRing R) →+* FractionRing R:=
   (TrivSqZeroExt.fstHom (FractionRing R) (FractionRing R) (FractionRing R)).toRingHom
  have heq:fst.comp jetF=RingHom.id _:=by
   apply IsLocalization.ringHom_ext (nonZeroDivisors R)
   apply RingHom.ext;intro a
   change (liftDerivFracJet δ (algebraMap R (FractionRing R) a)).fst=algebraMap R (FractionRing R) a
   rw[liftDerivFracJet,IsLocalization.lift_eq];rfl
  exact RingHom.congr_fun heq
 exact
  { toFun:=fun x=>(jetF x).snd
    map_add':=fun x y=>by rw[map_add];rfl
    map_mul':=fun x y=>by
     rw[map_mul]
     change (jetF x).fst*(jetF y).snd+(jetF x).snd*(jetF y).fst=_
     rw[hfst x,hfst y,mul_comm (jetF x).snd y] }
theorem liftDerivFrac_alg{R:Type*} [CommRing R][IsDomain R]
  (δ:RingDeriv R)(a:R):
  liftDerivFrac δ (algebraMap R (FractionRing R) a)=algebraMap R (FractionRing R) (δ a):=by
 change (liftDerivFracJet δ (algebraMap R (FractionRing R) a)).snd=_
 rw[liftDerivFracJet,IsLocalization.lift_eq]
 rfl
def polyCoeffDeriv{R:Type*} [CommRing R](δ:RingDeriv R):RingDeriv (Polynomial R) where
 toFun P:=P.sum fun n c=>Polynomial.monomial n (δ c)
 map_add' P Q:=by
  apply Polynomial.ext;intro n
  have hS:∀(T:Polynomial R),
    (T.sum fun m c=>Polynomial.monomial m (δ c)).coeff n=δ (T.coeff n):=by
   intro T
   rw[Polynomial.sum_def,Polynomial.finsetSum_coeff]
   by_cases hn:n∈T.support
   · rw[Finset.sum_eq_single n]
     · simp
     · intro b _ hne;simp[Polynomial.coeff_monomial,hne]
     · intro h;exact(h hn).elim
   · rw[Polynomial.notMem_support_iff.mp hn,δ.map_zero]
     apply Finset.sum_eq_zero;intro b hb
     have hne:b≠n:=fun h=>hn (h ▸ hb)
     simp[Polynomial.coeff_monomial,hne]
  rw[Polynomial.coeff_add,hS (P+Q),hS P,hS Q,Polynomial.coeff_add,δ.map_add]
 map_mul' P Q:=by
  apply Polynomial.ext;intro n
  have hS:∀(T:Polynomial R) (k:ℕ),
    (T.sum fun m c=>Polynomial.monomial m (δ c)).coeff k=δ (T.coeff k):=by
   intro T k
   rw[Polynomial.sum_def,Polynomial.finsetSum_coeff]
   by_cases hk:k∈T.support
   · rw[Finset.sum_eq_single k]
     · simp
     · intro b _ hne;simp[Polynomial.coeff_monomial,hne]
     · intro h;exact(h hk).elim
   · rw[Polynomial.notMem_support_iff.mp hk,δ.map_zero]
     apply Finset.sum_eq_zero;intro b hb
     have hne:b≠k:=fun h=>hk (h ▸ hb)
     simp[Polynomial.coeff_monomial,hne]
  rw[hS (P*Q) n,Polynomial.coeff_add,mul_comm Q (P.sum _),Polynomial.coeff_mul,
   Polynomial.coeff_mul,Polynomial.coeff_mul,δ.map_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro uv _
  simp only[hS,δ.leibniz]
  ring
theorem polyCoeffDeriv_coeff{R:Type*} [CommRing R](δ:RingDeriv R)
  (P:Polynomial R)(n:ℕ):(polyCoeffDeriv δ P).coeff n=δ (P.coeff n):=by
 change (P.sum fun m c=>Polynomial.monomial m (δ c)).coeff n=_
 rw[Polynomial.sum_def,Polynomial.finsetSum_coeff]
 by_cases hn:n∈P.support
 · rw[Finset.sum_eq_single n]
   · simp
   · intro b _ hne;simp[Polynomial.coeff_monomial,hne]
   · intro h;exact(h hn).elim
 · rw[Polynomial.notMem_support_iff.mp hn,δ.map_zero]
   apply Finset.sum_eq_zero;intro b hb
   have hne:b≠n:=fun h=>hn (h ▸ hb)
   simp[Polynomial.coeff_monomial,hne]
end
end Koala6971.Order2.Seal83
namespace Koala7054.Contact
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
section
variable(δ:RingDeriv R)
section
def vary(f:MvPolynomial ι R):MvPolynomial ι R:=
 ∑a∈f.support,MvPolynomial.monomial a (δ (f.coeff a))
lemma vary_coeff(f:MvPolynomial ι R)(a:ι →₀ ℕ):
  (vary δ f).coeff a=δ (f.coeff a):=by
 classical
 rw[vary,MvPolynomial.coeff_sum]
 by_cases ha:a∈f.support
 · rw[Finset.sum_eq_single_of_mem a ha]
   · simp
   · intro b _ hne
     simp[MvPolynomial.coeff_monomial,hne,Ne.symm hne]
 · rw[MvPolynomial.notMem_support_iff.mp ha,δ.map_zero]
   refine Finset.sum_eq_zero fun b hb=> ?_
   have hne:b≠a:=fun e=>ha (e ▸ hb)
   simp[MvPolynomial.coeff_monomial,hne,Ne.symm hne]
def varyD(δ:RingDeriv R):RingDeriv (MvPolynomial ι R) where
 toFun:=vary δ
 map_add' f g:=by
  ext a
  rw[MvPolynomial.coeff_add,vary_coeff,vary_coeff,vary_coeff,MvPolynomial.coeff_add,δ.map_add]
 map_mul' f g:=by
  classical
  ext a
  rw[MvPolynomial.coeff_add,vary_coeff,MvPolynomial.coeff_mul,
   δ.map_sum,MvPolynomial.coeff_mul,mul_comm g,MvPolynomial.coeff_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _=> ?_
  rw[δ.leibniz,vary_coeff,vary_coeff,mul_comm (g.coeff e.2)]
end
section
lemma varyD_coeff(f:MvPolynomial ι R)(a:ι →₀ ℕ):
  (varyD δ f).coeff a=δ (f.coeff a):=vary_coeff _ _ _
lemma varyD_C(x:R):
  varyD δ (MvPolynomial.C x:MvPolynomial ι R)=MvPolynomial.C (δ x):=by
 classical
 ext a
 rw[varyD_coeff,MvPolynomial.coeff_C,MvPolynomial.coeff_C]
 split_ifs<;>simp
def partialD(i:ι):RingDeriv (MvPolynomial ι R) where
 toFun:=MvPolynomial.pderiv i
 map_add':=fun a b=>map_add _ _ _
 map_mul' a b:=by rw[Derivation.leibniz];rfl
abbrev seedD(i:Fin 2):RingDeriv SeedPoly:=partialD i
abbrev src(i:Fin 2):RingDeriv Source2:=varyD (polyCoeffDeriv (seedD i))
abbrev outD(i:Fin 2):RingDeriv RawSource2:=
 varyD (polyCoeffDeriv (liftDerivFrac (seedD i)))
lemma varyD_map{R':Type} [CommRing R']{δ':RingDeriv R'}
  (φ:R →+* R')(h:∀a,δ' (φ a)=φ (δ a))(f:Polynomial R):
  polyCoeffDeriv δ' (Polynomial.map φ f)=Polynomial.map φ (polyCoeffDeriv δ f):=by
 ext a
 rw[polyCoeffDeriv_coeff,Polynomial.coeff_map,Polynomial.coeff_map,polyCoeffDeriv_coeff,h]
lemma seedD_const(i:Fin 2)(x:L):seedD i (MvPolynomial.C x)=0:=by
 exact MvPolynomial.pderiv_C
end
end
section
variable{B:Type} [CommRing B]
def linD(a:R)(D:RingDeriv R):RingDeriv R where
 toFun x:=a*D x
 map_add' x y:=by rw[D.map_add,mul_add]
 map_mul' x y:=by rw[D.leibniz];ring
def plusD(D E:RingDeriv R):RingDeriv R where
 toFun x:=D x+E x
 map_add' x y:=by rw[D.map_add,E.map_add];ring
 map_mul' x y:=by rw[D.leibniz,E.leibniz];ring
lemma linD_eq(a:R)(D:RingDeriv R)(x:R):linD a D x=a*D x:=rfl
lemma plusD_eq(D E:RingDeriv R)(x:R):plusD D E x=D x+E x:=rfl
theorem transfer(φ:MvPolynomial ι R →+* B)
  (D:RingDeriv (MvPolynomial ι R))(E:RingDeriv B)(a:B)
  (hC:∀c,a*φ (D (MvPolynomial.C c))=E (φ (MvPolynomial.C c)))
  (hX:∀i,a*φ (D (MvPolynomial.X i))=E (φ (MvPolynomial.X i)))
  (P:MvPolynomial ι R):
  a*φ (D P)=E (φ P):=by
 induction P using MvPolynomial.induction_on with
 | C k=>exact hC _
 | add x y hx hy=>
  rw[D.map_add,map_add,mul_add,hx,hy,map_add,E.map_add]
 | mul_X x i hx=>
  rw[D.leibniz,map_add,map_mul,map_mul,map_mul,E.leibniz,←hx,←hX]
  ring
lemma dvd_diff(D:RingDeriv R){H f:R}{n:ℕ}
  (hz:D H=0)(h:H^n∣f):H^n∣D f:=by
 obtain⟨g,rfl⟩:=h
 rw[D.leibniz,D.map_pow,hz,mul_zero,mul_zero,add_zero]
 exact dvd_mul_right _ _
lemma dvd_transfer(φ:MvPolynomial ι R →+* B)
  (D:RingDeriv (MvPolynomial ι R))(E:RingDeriv B){H:B}
  (hD:∀P,H^3*φ (D P)=E (φ P))
  (hz:E H=0)(hne:H≠0)[IsDomain B]
  {P:MvPolynomial ι R}{n:ℕ}(h:H^n∣φ P):
  H^(n-3)∣φ (D P):=by
 by_cases ht:3≤n
 · rw[←mul_dvd_mul_iff_left (pow_ne_zero 3 hne)]
   rw[hD,←pow_add,Nat.add_sub_of_le ht]
   exact dvd_diff E hz h
 · simp[Nat.sub_eq_zero_of_le (le_of_not_ge ht)]
end
section
abbrev Triple(R:Type) [CommRing R]:=MvPolynomial (Fin 3) R
def corner(a b c:Triple R)(i:Fin 3):RingDeriv (Triple R):=
 ![plusD (linD (a^2) (partialD 0))
   (plusD (linD (-(a*b)) (partialD 1)) (linD (b^2-a*c) (partialD 2))),
  plusD (linD (a^2) (partialD 1)) (linD (-(a*b)) (partialD 2)),
  linD (a^2) (partialD 2)] i
lemma partialD_val(i:ι)(f:MvPolynomial ι R):partialD i f=pderiv i f:=rfl
lemma corner_C(a b c:Triple R)(i:Fin 3)(x:R):
  corner a b c i (MvPolynomial.C x)=0:=by
 fin_cases i<;>simp[corner,plusD_eq,linD_eq,partialD_val]
def triMap(a b c l m n:R)(j:Fin 3):Triple R:=
 ![MvPolynomial.C a*MvPolynomial.X 0+MvPolynomial.C l,
  MvPolynomial.C a*MvPolynomial.X 1+MvPolynomial.C b*MvPolynomial.X 0+MvPolynomial.C m,
  MvPolynomial.C a*MvPolynomial.X 2+MvPolynomial.C b*MvPolynomial.X 1 +
   MvPolynomial.C c*MvPolynomial.X 0+MvPolynomial.C n] j
lemma corner_X(a b c l m n:R)(i j:Fin 3):
  corner (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) i
   (triMap a b c l m n j)=if j=i then MvPolynomial.C a^3 else 0:=by
 fin_cases i<;>fin_cases j <;>
  simp[corner,plusD_eq,linD_eq,partialD_val,triMap,Derivation.leibniz,
   smul_eq_mul,MvPolynomial.pderiv_X,Pi.single_apply]<;>ring
end
section
def repair(a b c:R)(t:Fin 3→Triple R):RingDeriv (Triple R):=
 let D:=corner (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
 plusD (linD (t 0) (D 0)) (plusD (linD (t 1) (D 1)) (linD (t 2) (D 2)))
lemma repair_C(a b c:R)(t:Fin 3→Triple R)(x:R):
  repair a b c t (MvPolynomial.C x)=0:=by simp[repair,plusD_eq,linD_eq,corner_C]
lemma repair_X(a b c l m n:R)(t:Fin 3→Triple R)(j:Fin 3):
  repair a b c t (triMap a b c l m n j)=MvPolynomial.C a^3*t j:=by
 fin_cases j<;>simp[repair,plusD_eq,linD_eq,corner_X,mul_comm]
variable{B:Type} [CommRing B][IsDomain R]
lemma tri_dvd(φ:Triple B →+* Triple R)
  (D:RingDeriv (Triple B))(E:RingDeriv (Triple R))(a b c l m n:R)
  (ha:a≠0)(hz:E (MvPolynomial.C a)=0)
  (hC:∀x,φ (D (MvPolynomial.C x))=E (φ (MvPolynomial.C x)))
  (hφ:∀x, ∃r,φ (MvPolynomial.C x)=MvPolynomial.C r)
  (hX:∀j,φ (MvPolynomial.X j)=triMap a b c l m n j)
  {P:Triple B}{s:ℕ}(hp:MvPolynomial.C a^s∣φ P):
  MvPolynomial.C a^(s-3)∣φ (D P):=by
 let t:Fin 3→Triple R:=fun j=>φ (D (MvPolynomial.X j))-E (φ (MvPolynomial.X j))
 let V:=plusD (linD (MvPolynomial.C a^3) E) (repair a b c t)
 refine dvd_transfer φ D V (transfer φ D V _ ?_ ?_) ?_
  (MvPolynomial.C_ne_zero.mpr ha) hp
 · intro x
   obtain⟨r,hr⟩:=hφ x
   rw[hC,hr]
   simp[V,plusD_eq,linD_eq,repair_C]
 · intro j
   rw[plusD_eq,linD_eq,hX,repair_X]
   dsimp[t]
   rw[hX]
   ring
 · simp[V,plusD_eq,linD_eq,hz,repair_C]
end
end
end
section
set_option maxHeartbeats 390000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{H:Polynomial L}{l:Polynomial SeedField}{P:Source2}{n:ℕ}
abbrev block(H:Polynomial L):=H.map (algebraMap L SeedField)
abbrev shift(H:Polynomial L) (l:Polynomial SeedField):Source2 →+* RawSource2:=
 (forward2Gen H l).toRingHom
lemma shift_C(H:Polynomial L)(l:Polynomial SeedField)(x:Polynomial SeedPoly):
  shift H l (MvPolynomial.C x)=MvPolynomial.C (x.map (algebraMap SeedPoly SeedField)):=by
 unfold shift forward2Gen;exact MvPolynomial.eval₂Hom_C _ _ x
lemma shift_X(H:Polynomial L)(l:Polynomial SeedField)(j:Fin 3):
  shift H l (MvPolynomial.X j) =
   triMap (block H) (block H).derivative (hasse2 (block H)) l l.derivative (hasse2 l) j:=by
 unfold shift forward2Gen;exact MvPolynomial.eval₂Hom_X' _ _ j
lemma block_ne(ha:H≠0):block H≠0:=
 Polynomial.map_ne_zero ha
lemma outD_block(i:Fin 2)(H:Polynomial L):
  outD i (MvPolynomial.C (block H))=0:=by
 rw[outD,varyD_C]
 suffices polyCoeffDeriv (liftDerivFrac (seedD i)) (block H)=0 by rw[this,map_zero]
 ext a
 rw[polyCoeffDeriv_coeff,block,Polynomial.coeff_map,Polynomial.coeff_zero,
  IsScalarTower.algebraMap_apply L SeedPoly SeedField,liftDerivFrac_alg,
  MvPolynomial.algebraMap_eq,seedD_const,map_zero]
def validAt(H:Polynomial L)(l:Polynomial SeedField)(n:ℕ)(P:Source2):=
 MvPolynomial.C (block H)^n∣shift H l P
theorem validAt.seed(h:validAt H l n P)(ha:H≠0)(i:Fin 2):
  validAt H l (n-3) (src i P):=by
 apply tri_dvd (shift H l) (src i) (outD i) _ _ _ _ _ _ (block_ne ha)
  (outD_block i H) _ _ (shift_X H l) h
 · intro x
   rw[src,varyD_C,shift_C,shift_C,outD,varyD_C,
    varyD_map (seedD i) _ (liftDerivFrac_alg (seedD i))]
 · exact fun x=>⟨_,shift_C H l x⟩
end
end
section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{H:Polynomial L}{l:Polynomial SeedField}{P:Source2}{n:ℕ}
variable{h g:ℕ}{D:PoleData h}{Crt:CRTLift D}{i:Fin 2}
lemma hasse_seed(i:Fin 2)(P:Source2):
  sourceHasse2 i 1 P=src i P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 rw[src,varyD_coeff,polyCoeffDeriv_coeff]
 apply MvPolynomial.ext;intro s
 change coeffAt2 (sourceHasse2 i 1 P) e a s=(MvPolynomial.pderiv i ((P.coeff e).coeff a)).coeff s
 rw[nai6,seedCoeff_coeff_eq,MvPolynomial.coeff_pderiv,Nat.choose_one_right,
  Nat.cast_add,Nat.cast_one,mul_comm]
lemma hasse_id(i:Fin 2)(P:Source2):
  sourceHasse2 i 0 P=P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 apply MvPolynomial.ext;intro s
 change coeffAt2 (sourceHasse2 i 0 P) e a s=_
 rw[nai6,seedCoeff_coeff_eq]
 simp
lemma keep_slice(hv:P∈singleBlockPoleSliceSpace Crt i n g)(a:ℕ):
  (src (otherBlock i))^[a] P∈singleBlockPoleSliceSpace Crt i n g:=by
 induction a with
 | zero=>exact hv
 | succ k ih=>
  rw[Function.iterate_succ_apply', ←hasse_seed]
  exact sourceHasse2_other_mem_singleBlockPoleSliceSpace Crt i n g 1 ih
lemma seed_comm(i j:Fin 2):Function.Commute (src i) (src j):=by
 intro P
 simpa only[hasse_seed] using sourceHasse2_comm i j 1 1 P
end
end
section
set_option maxHeartbeats 490000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{H:Polynomial L}{l:Polynomial SeedField}{P:Source2}{n:ℕ}
variable{h g:ℕ}{D:PoleData h}{Crt:CRTLift D}{i:Fin 2}
lemma validAt.seed_pow(hv:validAt H l n P)(ha:H≠0)(i:Fin 2)(a:ℕ):
  validAt H l (n-3*a) ((src i)^[a] P):=by
 induction a with
 | zero=>simpa only[mul_zero,Nat.sub_zero,Function.iterate_zero_apply] using hv
 | succ a ih=>
  rw[Function.iterate_succ_apply',Nat.mul_succ,←Nat.sub_sub]
  exact ih.seed ha i
abbrev mixed(a b:ℕ) (P:Source2):=(src 1)^[b] ((src 0)^[a] P)
end
end
end Koala7054.Contact
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7054.Contact
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 510000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{h g n:ℕ}{D:PoleData h}{Crt:CRTLift D}{i:Fin 2}{P:Source2}
lemma step_seed(i:Fin 2)(a:ℕ)(P:Source2):
  src i (sourceHasse2 i a P)=(a+1)•sourceHasse2 i (a+1) P:=by
 rw[←hasse_seed]
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro b
 apply MvPolynomial.ext;intro s
 change coeffAt2 (sourceHasse2 i 1 (sourceHasse2 i a P)) e b s =
  coeffAt2 ((a+1)•sourceHasse2 i (a+1) P) e b s
 rw[←Nat.cast_smul_eq_nsmul L,Koala6971.Order2.coeffAt2_smul,
  nai6,seedCoeff_coeff_eq,Nat.choose_one_right]
 change _*coeffAt2 (sourceHasse2 i a P) e b (s+Finsupp.single i 1)=_
 rw[nai6,seedCoeff_coeff_eq,nai6,seedCoeff_coeff_eq,
  Finsupp.add_apply,Finsupp.single_eq_same,add_assoc s,←Finsupp.single_add,
  add_comm 1 a,←add_assoc,←mul_assoc,←mul_assoc,←Nat.cast_mul,←Nat.cast_mul]
 have hk:=Nat.choose_mul_succ_eq (s i+a) a
 rw[show s i+a+1-a=s i+1 by omega,mul_comm _ (s i+a+1),
  Nat.add_one_mul_choose_eq] at hk
 rw[show s i+1+a=s i+a+1 by omega,mul_comm (s i+1),←hk,mul_comm _ (a+1)]
lemma nsmul_src(i:Fin 2)(a:ℕ)(P:Source2):
  src i (a•P)=a•src i P:=by
 induction a with
 | zero=>simp
 | succ a ih=>rw[succ_nsmul,(src i).map_add,ih,succ_nsmul]
lemma iter_seed(i:Fin 2)(a:ℕ)(P:Source2):
  (src i)^[a] P=a.factorial•sourceHasse2 i a P:=by
 induction a with
 | zero=>simp[hasse_id]
 | succ a ih=>
  rw[Function.iterate_succ_apply',ih,nsmul_src,step_seed,smul_smul,
   Nat.factorial_succ,mul_comm]
lemma validAt.of_high(hv:P∈singleBlockPoleSliceSpace Crt i n g)
  {a:ℕ}(ha:a≤g):
  validAt (D.block i) (singleLift i Crt) n ((src i)^[a] P):=by
 have hq:=mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hv
 have h0:MvPolynomial.C ((block (D.block i))^n)∣shift (D.block i)
   (singleLift i Crt) (sourceHasse2 i a P):=hq a ha
 rw[map_pow] at h0
 rw[validAt,iter_seed,map_nsmul,nsmul_eq_mul]
 exact dvd_mul_of_dvd_right h0 _
lemma first_high(hv:P∈singleBlockPoleSliceSpace Crt 0 n g)
  {a:ℕ}(ha:a≤g)(b l j:ℕ):
  validAt (D.block 0) (singleLift 0 Crt) (n-3*l) (mixed l j (mixed a b P)):=by
 rw[mixed,(seed_comm 1 0).iterate_iterate j l,mixed,←Function.iterate_add_apply,
  (seed_comm 1 0).iterate_iterate (j+b) a P]
 exact(validAt.of_high (keep_slice hv (j+b)) ha).seed_pow (D.monic 0).ne_zero 0 l
lemma second_high(hv:P∈singleBlockPoleSliceSpace Crt 1 n g)
  {b:ℕ}(hb:b≤g)(a l j:ℕ):
  validAt (D.block 1) (singleLift 1 Crt) (n-3*j) (mixed l j (mixed a b P)):=by
 rw[mixed,mixed,(seed_comm 0 1).iterate_iterate l b,←Function.iterate_add_apply (src 0) l a P]
 exact(validAt.of_high (keep_slice hv (l+a)) hb).seed_pow (D.monic 1).ne_zero 1 j
end
end
section
set_option maxHeartbeats 1380000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open Koala6971.Order2 (cubic_remainder_dvd)
abbrev atL(P:Source2) (z:K) (sℓ:Polynomial L):Polynomial L:=
 MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z)) ![sℓ,sℓ.derivative,hasse2 sℓ] P
theorem contact_lift{word:I→ L}{m:ℕ}{P:Source2}(hP:P∈physical2 word m)
  (z:K)(S:Polynomial L)(k:I)(hhit:(S).eval (nodeL k)=word k):
  (Polynomial.X-Polynomial.C (nodeL k))^m∣atL P z S:=by
 let x:=nodeL k
 let r:=word k
 let sL:=S
 let t:Polynomial L:=Polynomial.X-Polynomial.C x
 let η:Polynomial L:=sL-Polynomial.C r-t*sL.derivative+t^2*hasse2 sL
 have hη:t^3∣η:=cubic_remainder_dvd sL x r hhit
 let baseEv:Polynomial SeedPoly →+* Polynomial L:=
  Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) t
 let evPhys:Source2 →+* Polynomial L:=
  MvPolynomial.eval₂Hom baseEv ![η,sL.derivative,hasse2 sL]
 have hcomp:evPhys (atPhysical2 x r P)=atL P z S:=by
  have hbase_comp:∀q:Polynomial SeedPoly,
    baseEv (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
     (Polynomial.X (R:=SeedPoly)+Polynomial.C (MvPolynomial.C x))
     (fun _=>Commute.all _ _) q)=q.map (evalSeedAt z):=by
   intro q
   induction q using Polynomial.induction_on' with
   | add p₁ p₂ hp₁ hp₂=>simp only[map_add,Polynomial.map_add,hp₁,hp₂]
   | monomial n c=>
    rw[Polynomial.eval₂AlgHom_apply,Polynomial.eval₂_monomial]
    change baseEv (Polynomial.C c*(Polynomial.X+Polynomial.C (MvPolynomial.C x))^n) =
     (Polynomial.monomial n c).map (evalSeedAt z)
    simp only[map_mul,map_pow,map_add,baseEv,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C,Polynomial.eval₂_X,RingHom.comp_apply,Polynomial.map_monomial,t]
    have hce:evalSeedAt z (MvPolynomial.C x)=x:=by simp[evalSeedAt]
    rw[hce,sub_add_cancel,Polynomial.C_mul_X_pow_eq_monomial]
  have hhom:evPhys.comp (atPhysical2 x r).toRingHom =
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
     ![sL,sL.derivative,hasse2 sL]:=by
   apply MvPolynomial.ringHom_ext
   · intro q
     have h1:atPhysical2 x r (MvPolynomial.C q) =
       MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
        (Polynomial.X (R:=SeedPoly)+Polynomial.C (MvPolynomial.C x))
        (fun _=>Commute.all _ _) q):=by
      simp only[atPhysical2,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
       MvPolynomial.map_C,AlgHom.coe_restrictScalars',MvPolynomial.aeval_C,
       Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
      rfl
     change evPhys (atPhysical2 x r (MvPolynomial.C q))=_
     rw[h1]
     simp only[evPhys,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom]
     exact hbase_comp q
   · intro j
     fin_cases j
     · have h1:atPhysical2 x r (MvPolynomial.X 0) =
         MvPolynomial.C (Polynomial.C (MvPolynomial.C r))+MvPolynomial.X 0 +
          MvPolynomial.C (Polynomial.X (R:=SeedPoly))*MvPolynomial.X 1 -
          MvPolynomial.C ((Polynomial.X (R:=SeedPoly))^2)*MvPolynomial.X 2:=by
        simp[atPhysical2]
       simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero]
       change evPhys (atPhysical2 x r (MvPolynomial.X 0))=sL
       rw[h1]
       simp only[evPhys,map_sub,map_add,map_mul,map_pow,MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
        Matrix.cons_val_two,Matrix.tail_cons,baseEv,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,Polynomial.eval₂_X,RingHom.comp_apply,η]
       have hcr:evalSeedAt z (MvPolynomial.C r)=r:=by simp[evalSeedAt]
       rw[hcr];ring
     · simp[atPhysical2,evPhys]
     · simp[atPhysical2,evPhys]
  exact RingHom.congr_fun hhom P
 rw[←hcomp]
 let Q:=atPhysical2 x r P
 change t^m∣evPhys Q
 rw[Q.as_sum,map_sum]
 apply Finset.dvd_sum
 intro e _
 change t^m∣MvPolynomial.eval₂Hom baseEv ![η,sL.derivative,hasse2 sL] (MvPolynomial.monomial e (Q.coeff e))
 rw[MvPolynomial.eval₂Hom_monomial]
 have he:baseEv (Q.coeff e)= ∑a∈(Q.coeff e).support,
   Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a))*t^a:=by
  dsimp only[baseEv]
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum]
  rfl
 rw[he,Finset.sum_mul]
 apply Finset.dvd_sum
 intro a _
 by_cases hlt:a+3*e 0< m
 · have hzero:(Q.coeff e).coeff a=0:=by
    apply MvPolynomial.ext
    intro u
    simpa[coeffAt2,Q] using hP k e a u hlt
   simp[hzero]
 · have hge:m≤a+3*e 0:=by omega
   have hprod:t^(3*e 0)∣e.prod (fun j n=>(![η,sL.derivative,hasse2 sL] j)^n):=by
    rw[Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three]
    simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
     Matrix.cons_val_two,Matrix.tail_cons]
    rw[pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hη (e 0)) _) _
   have hmul:t^(a+3*e 0) ∣
     Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a))*t^a *
      e.prod (fun j n=>(![η,sL.derivative,hasse2 sL] j)^n):=by
    rw[pow_add,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left (t^a) hprod) _
   exact(pow_dvd_pow t hge).trans hmul
end
end
section
set_option maxHeartbeats 590000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable{τ:ℕ}
private def LineBound(τ:ℕ)(F:Polynomial (Polynomial Geom))(b:ℕ):Prop:=
 ∀j,(F.coeff j).natDegree≤b+τ*j
private theorem lineBound_mul{F G:Polynomial (Polynomial Geom)}{a b:ℕ}
  (hF:LineBound τ F a)(hG:LineBound τ G b):LineBound τ (F*G) (a+b):=by
 intro j
 rw[Polynomial.coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro ij hij
 have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
 refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
 rw[←hsum,Nat.mul_add]
 omega
private theorem lineBound_C(f:Polynomial Geom){a:ℕ}(hf:f.natDegree≤a):
  LineBound τ (Polynomial.C f) a:=by
 intro j
 by_cases h:j=0
 · simpa[h] using hf
 · simp[Polynomial.coeff_C,h]
private theorem lineBound_prod{ι:Type*}(A:Finset ι)
  (f:ι→ Polynomial (Polynomial Geom))(b:ι→ℕ)(hf:∀i∈A,LineBound τ (f i) (b i)):
  LineBound τ (∏i∈A,f i) (∑i∈A,b i):=by
 classical
 induction A using Finset.induction_on with
 | empty=>simpa using lineBound_C (τ:=τ) (1:Polynomial Geom) (a:=0) (by simp)
 | insert i A hi ih=>
  rw[Finset.prod_insert hi,Finset.sum_insert hi]
  exact lineBound_mul (hf i (Finset.mem_insert_self _ _))
   (ih fun k hk=>hf k (Finset.mem_insert_of_mem hk))
private theorem lineBound_pow{f:Polynomial (Polynomial Geom)}{b:ℕ}
  (hf:LineBound τ f b)(n:ℕ):LineBound τ (f^n) (b*n):=by
 induction n with
 | zero=>simpa using lineBound_C (τ:=τ) (1:Polynomial Geom) (a:=0) (by simp)
 | succ n ih=>
  rw[pow_succ,Nat.mul_succ]
  exact lineBound_mul ih hf
theorem line_degree{k:ℕ}(hk:2≤k)(Q:Row 3)(T U:Polynomial Geom)(t:ℕ)
  (hQ:∀a∈Q.support,(Q.coeff a).natDegree + ∑i∈a.support,(k-i.val)*a i≤t)(hT:T.natDegree≤k)(hU:U.natDegree≤k+τ)
  (j:ℕ): ((line Q T U).coeff j).natDegree≤t+τ*j:=by
 let b (i:Fin 3):ℕ:=k-i.val
 let F (i:Fin 3):Polynomial (Polynomial Geom):=
  Polynomial.C (K1_13.jet T i)+Polynomial.C (K1_13.jet U i)*Polynomial.X
 have hF (i:Fin 3):LineBound τ (F i) (b i):=by
  intro j0
  have ht: (K1_13.jet T i).natDegree≤b i:=
   (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
  have hu: (K1_13.jet U i).natDegree≤b i+τ:=by
   refine(natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
   have hi:=i.isLt
   change k+τ-i.val≤(k-i.val)+τ
   omega
  change ((F i).coeff j0).natDegree≤b i+τ*j0
  rw[show F i=_ from rfl,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
  by_cases h0:j0=0
  · simpa[h0] using ht
  · by_cases h1:j0=1
    · simpa[h1] using hu
    · simp[h0,h1]
 unfold line
 rw[MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro a ha
 have hterm:=lineBound_mul (lineBound_C (Q.coeff a) le_rfl)
  (lineBound_prod a.support (fun i=>F i^a i) (fun i=>b i*a i)
   (fun i _=>lineBound_pow (hF i) (a i))) j
 exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)
end
end
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
lemma coeff_dvd(F:Polynomial (Polynomial L)){q:Polynomial L}(hq:q≠0)
  (h:∀c:L,q∣F.eval (Polynomial.C c))(j:ℕ):q∣F.coeff j:=by
 by_cases h0:F.coeff j=0
 · rw[h0];exact dvd_zero _
 rw[IsAlgClosed.dvd_iff_roots_le_roots hq h0,Multiset.le_iff_count]
 intro x
 rw[Polynomial.count_roots,Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff h0]
 exact coeff_contact F x _ (fun c=>(Polynomial.pow_rootMultiplicity_dvd q x).trans (h c)) j
abbrev specialize(P:Source2) (z:K):Row 3:=
 MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P
lemma atJet_eq(P:Source2)(z:K)(T:Polynomial L):
  atJet (specialize P z) T=atL P z T:=by
 change MvPolynomial.eval (jet T) (MvPolynomial.map _ P)=_
 rw[MvPolynomial.eval_map]
 have jets:jet T (n:=3)= ![T,T.derivative,hasse2 T]:=by
  funext i
  fin_cases i<;>simp[jet,hasse2,Polynomial.hasseDeriv_one]
 rw[jets]
 rfl
lemma spread(k:ℕ)(hk:2≤k)(e:Fin 3 →₀ ℕ):
  (∑i∈e.support,(k-i.val)*e i)+jetOrder2 e=grade2 e*k:=by
 change e.sum (fun i a=>(k-i.val)*a)+_=_
 rw[Finsupp.sum_fintype _ _ (by intro i;simp),Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,jetOrder2,grade2]
 have h1:=Nat.sub_add_cancel (show 1≤k by omega)
 have h2:=Nat.sub_add_cancel hk
 nlinarith [congrArg (fun x=>x*e 1) h1,congrArg (fun x=>x*e 2) h2]
end
end
section
set_option maxHeartbeats 530000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:Source2}
lemma degree_row(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (z:K)(e:Fin 3 →₀ ℕ)(he:e∈(specialize P z).support):
  ((specialize P z).coeff e).natDegree + ∑i∈e.support,(k-i.val)*e i≤W-1:=by
 rw[MvPolynomial.mem_support_iff,specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom] at he
 rw[specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom]
 set d0:=((P.coeff e).map (evalSeedAt z)).natDegree
 have hnz:((P.coeff e).map (evalSeedAt z)).coeff d0≠0:=
  Polynomial.leadingCoeff_ne_zero.mpr he
 rw[Polynomial.coeff_map] at hnz
 have hne:(P.coeff e).coeff d0≠0:=fun h=>hnz (by rw[h,map_zero])
 have hmem_s:((P.coeff e).coeff d0).support.Nonempty:=MvPolynomial.support_nonempty.mpr hne
 obtain⟨s,hs⟩:=hmem_s
 have hel:triWeightedEligible D w t u A₀ A₁ k W e d0 s:=by
  by_contra hnot;exact MvPolynomial.mem_support_iff.mp hs (hP e d0 s hnot)
 have hb:=hel.2.2
 have hs:=spread k hk e
 omega
lemma loss_degree(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(z:K){T U:Polynomial L}(hT:T.natDegree≤k)
  (hU:U.natDegree≤k+τ)(j:ℕ):
  ((line (specialize P z) T U).coeff j).natDegree<W+τ*j:=by
 have hq:=line_degree hk _ T U (W-1) (degree_row hP hk z) hT hU j
 omega
lemma mixed_amb(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(a b:ℕ):
  mixed a b P∈TriWeightedAmbient D w t u A₀ A₁ k W:=by
 have each (i:Fin 2) (m:ℕ) (Q:Source2)
   (hq:Q∈TriWeightedAmbient D w t u A₀ A₁ k W):
   (src i)^[m] Q∈TriWeightedAmbient D w t u A₀ A₁ k W:=by
  induction m with
  | zero=>exact hq
  | succ m ih=>
   rw[Function.iterate_succ_apply', ←hasse_seed]
   exact sourceHasse2_mem_triWeightedAmbient _ _ ih
 exact each 1 b _ (each 0 a _ hP)
lemma mixed_phys{word:I→ L}(hP:P∈physical2 word m)(a b:ℕ):
  mixed a b P∈physical2 word m:=by
 have each (i:Fin 2) (r:ℕ) (Q:Source2) (hq:Q∈physical2 word m):
   (src i)^[r] Q∈physical2 word m:=by
  induction r with
  | zero=>exact hq
  | succ m ih=>
   rw[Function.iterate_succ_apply', ←hasse_seed]
   exact nqD3 _ _ _ _ ih
 exact each 1 b _ (each 0 a _ hP)
end
end
section
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:Source2}
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
theorem along(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈physical2 word S)(hdeg:(liftPoly f).natDegree≤k)
  (hits:Finset I)(hcard:T≤hits.card)
  (hhits:∀j∈hits,(liftPoly f).eval (nodeL j)=word j)
  {H B:Polynomial L}(hH:H≠0)(hB:B≠0)(hnode:∀j,B.eval (nodeL j)≠0)
  (hPole:∀F,H∣F-liftPoly f→B∣atL P z F)
  (hsize:T+H.natDegree+2≤k+τ)
  (hcost:W+τ*m≤S*T+B.natDegree):
  OrderAt (specialize P z) (liftPoly f) (m+1):=by
 obtain⟨A,hsub,hcardA⟩:=Finset.exists_subset_card_eq hcard
 let R:=locator nodeL A
 have hR:R≠0:=(locator_monic nodeL A).ne_zero
 apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
 intro V hV j hj
 let U:=R*H*V
 let F:=line (specialize P z) (liftPoly f) U
 have hU:U.natDegree≤k+τ:=by
  have hlen:R.natDegree=T:=(locator_natDegree _ _).trans hcardA
  exact Polynomial.natDegree_mul_le.trans (by
   rw[Polynomial.natDegree_mul hR hH,hlen]
   omega)
 have hA (i:I) (hi:i∈A):
   (Polynomial.X-Polynomial.C (nodeL i))^S∣F.coeff j:=by
  apply coeff_contact F _ _
  intro c
  rw[show F=_ from rfl,eval_line,atJet_eq]
  apply contact_lift hp
  have hzero:R.eval (nodeL i)=0:=locator_eval_zero nodeL A i hi
  simp only[Polynomial.eval_add,Polynomial.eval_smul,U,Polynomial.eval_mul,hzero,zero_mul,
   smul_zero,add_zero]
  exact hhits i (hsub hi)
 have hpole:B∣F.coeff j:=by
  apply coeff_dvd F hB
  intro c
  rw[show F=_ from rfl,eval_line,atJet_eq]
  apply hPole
  rw[add_sub_cancel_left,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
 change F.coeff j=0
 by_contra hne
 have hjm:j≤ m:=Nat.le_of_lt_succ hj
 have hlt:(F.coeff j).natDegree<S*T+B.natDegree:=
  (loss_degree hP hk hW z hdeg hU j).trans_le
   ((Nat.add_le_add_left (Nat.mul_le_mul_left τ hjm) W).trans hcost)
 obtain⟨q,hq⟩:=hpole
 have hnq:q≠0:=fun e=>hne (by rw[hq,e,mul_zero])
 rw[hq,Polynomial.natDegree_mul hB hnq] at hlt
 have hinj:Function.Injective nodeL:=(algebraMap K L).injective.comp node.injective
 apply hnq
 apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
 · intro i hi
   have cop:IsCoprime (Polynomial.X-Polynomial.C (nodeL i)) B:=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
     rw[Polynomial.dvd_iff_isRoot];exact hnode i)
   exact cop.pow_left.dvd_of_dvd_mul_left (hq ▸ hA i hi)
 · rw[hcardA];omega
end
end
end Koala7054.Contact
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7054.Contact
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
theorem shifted_pole{h Lpole:ℕ}{D:PoleData h}(Crt:CRTLift D)
  (i:Fin 2){P0:Source2}(hP:validAt (D.block i) (singleLift i Crt) Lpole P0)
  {z:K}{S:Polynomial K}(hres:MarkResidues D z S)(F:Polynomial L)
  (hF:D.block i∣F-liftPoly S):
  (D.block i)^Lpole∣atL P0 z F:=by
 have hP0:(MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):RawSource2) ∣
   forward2Gen (D.block i) (singleLift i Crt) P0:=by rw[map_pow];exact hP
 have hdvd:(Crt.denominator i).eval (seedPair z i)≠0:=
  Crt.regular i (seedPair z i) (hres i).1
 let evSingle:Polynomial L:=
  ((Crt.denominator i).eval (seedPair z i))⁻¹ •
   (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))
 have hcong:D.block i∣liftPoly S-evSingle:=by
  have hi:=(hres i).2
  have hcop:=(hres i).1
  have hcr:D.block i∣residueAt D i (seedPair z i) *
    (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
    Polynomial.C ((Crt.denominator i).eval (seedPair z i)*seedPair z i)*D.offset i:=by
   obtain⟨q,hq⟩:=Crt.congruence i
   refine⟨q.map (Polynomial.evalRingHom (seedPair z i)), ?_⟩
   have h1:=congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z i))) hq
   simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C] at h1
   have hfix:(Polynomial.evalRingHom (seedPair z i)).comp Polynomial.C=RingHom.id L:=by
    ext a;simp
   simpa[residueAt,hfix] using h1
  have hscaled:D.block i∣residueAt D i (seedPair z i) *
    (Polynomial.C ((Crt.denominator i).eval (seedPair z i))*liftPoly S -
     (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))):=by
   have hmul:=dvd_mul_of_dvd_right hi (Polynomial.C ((Crt.denominator i).eval (seedPair z i)))
   have hsub:=dvd_sub hmul hcr
   have hring:residueAt D i (seedPair z i) *
     (Polynomial.C ((Crt.denominator i).eval (seedPair z i))*liftPoly S -
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) =
     Polynomial.C ((Crt.denominator i).eval (seedPair z i)) *
      (residueAt D i (seedPair z i)*liftPoly S+Polynomial.C (seedPair z i)*D.offset i) -
     (residueAt D i (seedPair z i)*(Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
      Polynomial.C ((Crt.denominator i).eval (seedPair z i)*seedPair z i)*D.offset i):=by
    rw[map_mul];ring
   rw[hring];exact hsub
  have hmuli:=hcop.symm.dvd_of_dvd_mul_left hscaled
  have hinv:=dvd_mul_of_dvd_right hmuli (Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹)
  have heq:liftPoly S-evSingle =
    Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹ *
     (Polynomial.C ((Crt.denominator i).eval (seedPair z i))*liftPoly S -
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))):=by
   dsimp only[evSingle]
   rw[Polynomial.smul_eq_C_mul,mul_sub, ←mul_assoc, ←map_mul,inv_mul_cancel₀ hdvd,
    map_one,one_mul]
  rw[heq];exact hinv
 have hcong':D.block i∣F-evSingle:=by
  simpa only[sub_add_sub_cancel] using dvd_add hF hcong
 obtain⟨Q,hQ⟩:=hcong'
 have hsL:F=D.block i*Q+evSingle:=by rw[←hQ,sub_add_cancel]
 let Rz:Subring SeedField:=
  { carrier:={x | ∃a b:SeedPoly,evalSeedAt z b≠0 ∧
     x=algebraMap SeedPoly SeedField a/algebraMap SeedPoly SeedField b}
    mul_mem':=by
     rintro _ _ ⟨a₁,b₁,hb₁,rfl⟩ ⟨a₂,b₂,hb₂,rfl⟩
     exact⟨a₁*a₂,b₁*b₂,by rw[map_mul];exact mul_ne_zero hb₁ hb₂,
      by rw[map_mul,map_mul];ring⟩
    one_mem':=⟨1,1,by simp,by simp⟩
    add_mem':=by
     rintro _ _ ⟨a₁,b₁,hb₁,rfl⟩ ⟨a₂,b₂,hb₂,rfl⟩
     have hb₁':algebraMap SeedPoly SeedField b₁≠0:=fun h=>
      hb₁ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
     have hb₂':algebraMap SeedPoly SeedField b₂≠0:=fun h=>
      hb₂ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
     refine⟨a₁*b₂+a₂*b₁,b₁*b₂,by rw[map_mul];exact mul_ne_zero hb₁ hb₂, ?_⟩
     rw[map_add,map_mul,map_mul,map_mul];field_simp [hb₁',hb₂']
    zero_mem':=⟨0,1,by simp,by simp⟩
    neg_mem':=by
     rintro _ ⟨a,b,hb,rfl⟩
     exact⟨-a,b,hb,by rw[map_neg,neg_div]⟩ }
 have hspec_wd (a₁ b₁ a₂ b₂:SeedPoly) (hb₁:evalSeedAt z b₁≠0) (hb₂:evalSeedAt z b₂≠0)
   (heq:algebraMap SeedPoly SeedField a₁/algebraMap SeedPoly SeedField b₁ =
    algebraMap SeedPoly SeedField a₂/algebraMap SeedPoly SeedField b₂):
   evalSeedAt z a₁/evalSeedAt z b₁=evalSeedAt z a₂/evalSeedAt z b₂:=by
  have hb₁':algebraMap SeedPoly SeedField b₁≠0:=fun h=>
   hb₁ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
  have hb₂':algebraMap SeedPoly SeedField b₂≠0:=fun h=>
   hb₂ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
  have hmul:algebraMap SeedPoly SeedField (a₁*b₂)=algebraMap SeedPoly SeedField (a₂*b₁):=by
   rw[map_mul,map_mul];exact(div_eq_div_iff hb₁' hb₂').mp heq
  have hpoly:a₁*b₂=a₂*b₁:=IsFractionRing.injective SeedPoly SeedField hmul
  have hev:evalSeedAt z a₁*evalSeedAt z b₂=evalSeedAt z a₂*evalSeedAt z b₁:=by
   simpa[map_mul] using congrArg (evalSeedAt z) hpoly
  exact(div_eq_div_iff hb₁ hb₂).mpr hev
 let specZ:Rz →+* L:=
  { toFun:=fun x=>evalSeedAt z x.2.choose/evalSeedAt z x.2.choose_spec.choose
    map_one':=by
     have h:=hspec_wd _ _ 1 1 (one_mem Rz).choose_spec.choose_spec.1 (by simp)
      ((one_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
     simpa using h
    map_mul':=fun x y=>by
     have h:=hspec_wd _ _ (x.2.choose*y.2.choose)
      (x.2.choose_spec.choose*y.2.choose_spec.choose)
      (mul_mem x.2 y.2).choose_spec.choose_spec.1
      (by rw[map_mul];exact mul_ne_zero x.2.choose_spec.choose_spec.1 y.2.choose_spec.choose_spec.1)
      ((mul_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
       have hx:=x.2.choose_spec.choose_spec.2
       have hy:=y.2.choose_spec.choose_spec.2
       calc (x:SeedField)*(y:SeedField)
         = (algebraMap SeedPoly SeedField x.2.choose/algebraMap SeedPoly SeedField x.2.choose_spec.choose) *
          (algebraMap SeedPoly SeedField y.2.choose/algebraMap SeedPoly SeedField y.2.choose_spec.choose):=
           congrArg₂ (· * ·) hx hy
        _=_:=by rw[map_mul,map_mul];ring))
     simpa[map_mul,div_mul_div_comm] using h
    map_zero':=by
     have h:=hspec_wd _ _ 0 1 (zero_mem Rz).choose_spec.choose_spec.1 (by simp)
      ((zero_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
     simpa using h
    map_add':=fun x y=>by
     have hb₁:=x.2.choose_spec.choose_spec.1
     have hb₂:=y.2.choose_spec.choose_spec.1
     have hb₁':algebraMap SeedPoly SeedField x.2.choose_spec.choose≠0:=fun h=>
      hb₁ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
     have hb₂':algebraMap SeedPoly SeedField y.2.choose_spec.choose≠0:=fun h=>
      hb₂ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
     have h:=hspec_wd _ _
      (x.2.choose*y.2.choose_spec.choose+y.2.choose*x.2.choose_spec.choose)
      (x.2.choose_spec.choose*y.2.choose_spec.choose)
      (add_mem x.2 y.2).choose_spec.choose_spec.1
      (by rw[map_mul];exact mul_ne_zero hb₁ hb₂)
      ((add_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
       have hx:=x.2.choose_spec.choose_spec.2
       have hy:=y.2.choose_spec.choose_spec.2
       calc (x:SeedField)+(y:SeedField)
         = (algebraMap SeedPoly SeedField x.2.choose/algebraMap SeedPoly SeedField x.2.choose_spec.choose) +
          (algebraMap SeedPoly SeedField y.2.choose/algebraMap SeedPoly SeedField y.2.choose_spec.choose):=
           congrArg₂ (· + ·) hx hy
        _=_:=by rw[map_add,map_mul,map_mul,map_mul];field_simp [hb₁',hb₂']))
     rw[h,map_add,map_mul,map_mul,map_mul];field_simp [hb₁,hb₂] }
 let toRzSeed:SeedPoly →+* Rz:=
  { toFun:=fun a=>⟨algebraMap SeedPoly SeedField a,⟨a,1,by simp,by simp⟩⟩
    map_one':=by apply Subtype.ext;simp
    map_mul':=fun _ _=>by apply Subtype.ext;simp
    map_zero':=by apply Subtype.ext;simp
    map_add':=fun _ _=>by apply Subtype.ext;simp }
 let toRzL:L →+* Rz:=toRzSeed.comp MvPolynomial.C
 have hspec_alg (a:SeedPoly):specZ (toRzSeed a)=evalSeedAt z a:=by
  have h:=hspec_wd _ _ a 1 (toRzSeed a).2.choose_spec.choose_spec.1 (by simp)
   ((toRzSeed a).2.choose_spec.choose_spec.2.symm.trans (by simp[toRzSeed]))
  change evalSeedAt z _/evalSeedAt z _=evalSeedAt z a
  simpa using h
 have hspec_L (c:L):specZ (toRzL c)=c:=by
  simpa[toRzL,evalSeedAt] using hspec_alg (MvPolynomial.C c)
 have hden_mem:(seedInField i (Crt.denominator i))⁻¹∈Rz:=by
  refine⟨1,(Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_, ?_⟩
  · rw[evalSeedAt,Polynomial.hom_eval₂]
    have h1:(MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C=RingHom.id L:=by
     ext c;simp
    have h2:(MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i:SeedPoly)=seedPair z i:=by
     simp
    rw[h1,h2];exact hdvd
  · rw[map_one,one_div];congr 1
    rw[seedInField,Polynomial.aeval_def,Polynomial.hom_eval₂]
    have hcomp:(algebraMap SeedPoly SeedField).comp MvPolynomial.C=algebraMap L SeedField:=by
     ext c;exact(IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
    rw[hcomp]
 let HRz:Polynomial Rz:=(D.block i).map toRzL
 let liftRz:Polynomial Rz:=
  (⟨(seedInField i (Crt.denominator i))⁻¹,hden_mem⟩:Rz) •
   (Crt.numerator i).map (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X i)))
 have hHRz_map:HRz.map Rz.subtype=(D.block i).map (algebraMap L SeedField):=by
  rw[Polynomial.map_map]
  apply congrArg (fun φ:L →+* SeedField=>(D.block i).map φ)
  ext c;exact(IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
 have hHRz_spec:HRz.map specZ=D.block i:=by
  rw[Polynomial.map_map,show specZ.comp toRzL=RingHom.id L from RingHom.ext hspec_L,Polynomial.map_id]
 have hliftRz_map:liftRz.map Rz.subtype=singleLift i Crt:=by
  simp only[liftRz,singleLift,Polynomial.map_smul,Polynomial.map_map]
  congr 1
  exact congrArg (fun φ:Polynomial L →+* SeedField=>(Crt.numerator i).map φ) (RingHom.ext fun f=>by
   change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i)))=seedInField i f
   rw[Polynomial.hom_eval₂,seedInField,Polynomial.aeval_def];rfl)
 have hliftRz_spec:liftRz.map specZ=evSingle:=by
  simp only[liftRz,evSingle,Polynomial.map_smul,Polynomial.map_map]
  congr 1
  · have hsf:seedInField i (Crt.denominator i) =
      algebraMap SeedPoly SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)):=by
     rw[seedInField,Polynomial.aeval_def,Polynomial.hom_eval₂]
     have hcomp:(algebraMap SeedPoly SeedField).comp MvPolynomial.C=algebraMap L SeedField:=by
      ext c;exact(IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
     rw[hcomp]
    have hev:evalSeedAt z ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
      (Crt.denominator i).eval (seedPair z i):=by
     rw[evalSeedAt,Polynomial.hom_eval₂]
     have h1:(MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C=RingHom.id L:=by
      ext c;simp
     have h2:(MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i:SeedPoly)=seedPair z i:=by
      simp
     rw[h1,h2];rfl
    have h1:=hspec_wd _ _ 1 ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i))
     hden_mem.choose_spec.choose_spec.1 (by rw[hev];exact hdvd)
     (hden_mem.choose_spec.choose_spec.2.symm.trans (by rw[hsf,map_one,one_div]))
    change evalSeedAt z _/evalSeedAt z _=_
    simpa[hev] using h1
  · exact congrArg (fun φ:Polynomial L →+* L=>(Crt.numerator i).map φ) (RingHom.ext fun f=>by
     change specZ (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i)))=f.eval (seedPair z i)
     rw[Polynomial.hom_eval₂]
     have h1:specZ.comp toRzL=RingHom.id L:=RingHom.ext hspec_L
     have h2:specZ (toRzSeed (MvPolynomial.X i))=seedPair z i:=by
      simpa[toRzSeed,evalSeedAt] using hspec_alg (MvPolynomial.X i)
     rw[h1,h2];rfl)
 let PRz:MvPolynomial (Fin 3) (Polynomial Rz):=
  forward2Raw HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) P0)
 have hPRz_map:MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz =
   forward2Gen (D.block i) (singleLift i Crt) P0:=by
  have hhom:((MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)).comp
     ((forward2Raw HRz liftRz).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom toRzSeed)))) =
    (forward2Gen (D.block i) (singleLift i Crt)).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro p
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_C]
     change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
       (forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p))) =
      forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C p)
     have h1:forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p)) =
       MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p):=by
      unfold forward2Raw;rw[MvPolynomial.aeval_C];rfl
     have h2:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C p) =
       MvPolynomial.C (p.map (algebraMap SeedPoly SeedField)):=by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_;rw[MvPolynomial.eval₂Hom_C];rfl
     rw[h1,h2,MvPolynomial.map_C]
        -- Compare just the coefficient maps before applying the constant embedding.
     refine congrArg (MvPolynomial.C (σ:=Fin 3) (R:=Polynomial SeedField)) ?_
     rw[Polynomial.coe_mapRingHom,Polynomial.coe_mapRingHom,Polynomial.map_map]
     rfl
   · intro j
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_X]
     change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
       (forward2Raw HRz liftRz (MvPolynomial.X j)) =
      forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X j)
     fin_cases j
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 0)) =
        forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0)
       have h1:forward2Raw HRz liftRz (MvPolynomial.X 0) =
         MvPolynomial.C HRz*MvPolynomial.X 0+MvPolynomial.C liftRz:=by
        unfold forward2Raw;rw[MvPolynomial.aeval_X];rfl
       have h2:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 0 +
          MvPolynomial.C (singleLift i Crt):=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_X,
        Polynomial.coe_mapRingHom,hHRz_map,hliftRz_map]
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 1)) =
        forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1)
       have h1:forward2Raw HRz liftRz (MvPolynomial.X 1) =
         MvPolynomial.C HRz*MvPolynomial.X 1+MvPolynomial.C HRz.derivative*MvPolynomial.X 0 +
          MvPolynomial.C liftRz.derivative:=by
        unfold forward2Raw;rw[MvPolynomial.aeval_X];rfl
       have h2:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 1 +
          MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative*MvPolynomial.X 0 +
          MvPolynomial.C (singleLift i Crt).derivative:=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_add,map_mul,map_mul,MvPolynomial.map_C,MvPolynomial.map_C,
        MvPolynomial.map_C,MvPolynomial.map_X,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
        ←Polynomial.derivative_map, ←Polynomial.derivative_map,hHRz_map,hliftRz_map]
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 2)) =
        forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2)
       have h1:forward2Raw HRz liftRz (MvPolynomial.X 2) =
         MvPolynomial.C HRz*MvPolynomial.X 2+MvPolynomial.C HRz.derivative*MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 HRz)*MvPolynomial.X 0+MvPolynomial.C (hasse2 liftRz):=by
        unfold forward2Raw;rw[MvPolynomial.aeval_X];rfl
       have h2:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 2 +
          MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative*MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 ((D.block i).map (algebraMap L SeedField)))*MvPolynomial.X 0 +
          MvPolynomial.C (hasse2 (singleLift i Crt)):=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_add,map_add,map_mul,map_mul,map_mul,MvPolynomial.map_C,
        MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_X,
        MvPolynomial.map_X,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
        ←Polynomial.derivative_map, ←hasse2_map, ←hasse2_map,hHRz_map,hliftRz_map]
  exact RingHom.congr_fun hhom P0
 have hHRz_monic:(HRz^Lpole).Monic:=((D.monic i).map toRzL).pow Lpole
 have hdvd_Rz:MvPolynomial.C (HRz^Lpole)∣PRz:=by
  have hcoeff:∀e,HRz^Lpole∣PRz.coeff e:=by
   intro e
   obtain⟨W0,hW0⟩:=hP0
   have hsf:((D.block i).map (algebraMap L SeedField))^Lpole∣(forward2Gen (D.block i) (singleLift i Crt) P0).coeff e:=by
    rw[hW0,MvPolynomial.coeff_C_mul];exact dvd_mul_right _ _
   rw[←hPRz_map,MvPolynomial.coeff_map] at hsf
   have hrem:(PRz.coeff e) %ₘ (HRz^Lpole)=0:=by
    apply Polynomial.map_injective Rz.subtype Subtype.val_injective
    rw[Polynomial.map_zero,Polynomial.map_modByMonic _ hHRz_monic,Polynomial.map_pow,hHRz_map]
    exact(Polynomial.modByMonic_eq_zero_iff_dvd (((D.monic i).map (algebraMap L SeedField)).pow Lpole)).mpr hsf
   exact(Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mp hrem
  refine⟨∑e∈PRz.support,MvPolynomial.monomial e ((PRz.coeff e) /ₘ (HRz^Lpole)), ?_⟩
  apply MvPolynomial.ext;intro e
  rw[MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum]
  simp only[MvPolynomial.coeff_monomial,Finset.sum_ite_eq',MvPolynomial.mem_support_iff]
  split_ifs with he
  · have hd:=(Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mpr (hcoeff e)
    have hdiv:=Polynomial.modByMonic_add_div (PRz.coeff e) (HRz^Lpole)
    rw[hd,zero_add] at hdiv;exact hdiv.symm
  · simp[show PRz.coeff e=0 by simpa using he]
 let evQ:MvPolynomial (Fin 3) (Polynomial Rz) →+* Polynomial L:=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom specZ) ![Q,Q.derivative,hasse2 Q]
 have hevQ_PRz:evQ PRz=atL P0 z F:=by
  have hhom:evQ.comp ((forward2Raw HRz liftRz).toRingHom.comp
     (MvPolynomial.map (Polynomial.mapRingHom toRzSeed))) =
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
     ![F,(F).derivative,hasse2 (F)]:=by
   apply MvPolynomial.ringHom_ext
   · intro f
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_C]
     have h1:forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
       MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f):=by
      unfold forward2Raw;rw[MvPolynomial.aeval_C];rfl
     change evQ (forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f))) =
      MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
       ![F,(F).derivative,hasse2 (F)] (MvPolynomial.C f)
     rw[h1,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,
      Polynomial.coe_mapRingHom,Polynomial.coe_mapRingHom,Polynomial.map_map]
     exact congrArg (fun φ:SeedPoly →+* L=>f.map φ) (RingHom.ext fun a=>hspec_alg a)
   · intro j
     fin_cases j
     · simp[forward2Raw,evQ,hHRz_spec,hliftRz_spec,hsL]
     · simp[forward2Raw,evQ, ←Polynomial.derivative_map,hHRz_spec,hliftRz_spec,hsL,
        Polynomial.derivative_add,Polynomial.derivative_mul];ring
     · simp[forward2Raw,evQ, ←Polynomial.derivative_map, ←hasse2_map,hHRz_spec,
        hliftRz_spec,hsL,hasse2_add,hasse2_mul]
  exact RingHom.congr_fun hhom P0
 rw[←hevQ_PRz]
 have hd:=map_dvd evQ hdvd_Rz
 simpa[evQ,Polynomial.map_pow,hHRz_spec] using hd
end
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:Source2}
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b g n v:ℕ}{Dpole:PoleData h}{Crt:CRTLift Dpole}
theorem two_cost(n h a b:ℕ):
  2*h*n≤(n-3*a)*h+(n-3*b)*h+3*h*(a+b):=by
 have h₀:=Nat.mul_le_mul_right h (show n≤(n-3*a)+3*a by omega)
 have h₁:=Nat.mul_le_mul_right h (show n≤(n-3*b)+3*b by omega)
 nlinarith
theorem two_order{r l G:ℕ}
  (hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈physical2 word S)(hdeg:(liftPoly f).natDegree≤k)
  (hits:Finset I)(hcard:T≤hits.card)
  (hhits:∀j∈hits,(liftPoly f).eval (nodeL j)=word j)
  (hres:MarkResidues Dpole z f)(hnode:∀i j,(Dpole.block i).eval (nodeL j)≠0)
  (h0:P∈singleBlockPoleSliceSpace Crt 0 n g)
  (h1:P∈singleBlockPoleSliceSpace Crt 1 n G)
  (hr:r≤g)(hl:l≤G)
  (hsize:T+2*h+2≤k+τ)
  (hbase:W+v≤S*T+2*h*n)
  (hcost:τ*m+3*h*(a+b)≤v):
  OrderAt (specialize (mixed a b (mixed r l P)) z) (liftPoly f) (m+1):=by
 let H:=poleProduct Dpole
 let B:=Dpole.block 0^(n-3*a)*Dpole.block 1^(n-3*b)
 have m0:=(Dpole.monic 0).ne_zero
 have m1:=(Dpole.monic 1).ne_zero
 have hH:H≠0:=mul_ne_zero m0 m1
 have hB:B≠0:=mul_ne_zero (pow_ne_zero _ m0) (pow_ne_zero _ m1)
 apply along (τ:=τ) (mixed_amb (mixed_amb hP r l) a b) hk hW (mixed_phys (mixed_phys hp r l) a b) hdeg hits hcard hhits hH hB
 · intro j
   rw[show B=_ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
   exact mul_ne_zero (pow_ne_zero _ (hnode 0 j)) (pow_ne_zero _ (hnode 1 j))
 · intro F hF
   apply(Dpole.coprime.pow (m:=n-3*a) (n:=n-3*b)).mul_dvd
   · exact shifted_pole Crt 0 (first_high h0 hr l a b) hres F ((dvd_mul_right _ _).trans hF)
   · exact shifted_pole Crt 1 (second_high h1 hl r a b) hres F ((dvd_mul_left _ _).trans hF)
 · change T+(Dpole.block 0*Dpole.block 1).natDegree+2≤k+τ
   rw[Polynomial.natDegree_mul m0 m1,
    Dpole.degree 0,Dpole.degree 1];omega
 · rw[show B=_ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ m0) (pow_ne_zero _ m1),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree 0,Dpole.degree 1]
   have:=two_cost n h a b
   omega
end
end
end Koala7054.Contact
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
variable{R:Type} [CommRing R]
def JetD(x y z:R):RingDeriv (Triple R):=
 plusD (linD (MvPolynomial.C x) (partialD 0))
  (plusD (linD (MvPolynomial.C y) (partialD 1)) (linD (MvPolynomial.C z) (partialD 2)))
lemma jetD_C(x y z c:R):JetD x y z (MvPolynomial.C c)=0:=by
 simp[JetD,plusD_eq,linD_eq,partialD_val]
lemma jetD_X(x y z:R)(i:Fin 3):
  JetD x y z (MvPolynomial.X i)=MvPolynomial.C (![x,y,z] i):=by
 fin_cases i<;>simp[JetD,plusD_eq,linD_eq,partialD_val,MvPolynomial.pderiv_X,Pi.single_apply]
lemma jetD_tri(x y z a b c l m n:R)(i:Fin 3):
  JetD x y z (triMap a b c l m n i)=MvPolynomial.C
   (![a*x,a*y+b*x,a*z+b*y+c*x] i):=by
 fin_cases i<;>simp[triMap,RingDeriv.leibniz,jetD_X,jetD_C]
lemma coeffDeriv_C(D:RingDeriv R)(a:R):
  polyCoeffDeriv D (Polynomial.C a)=Polynomial.C (D a):=by
 ext i
 simp only[polyCoeffDeriv_coeff,Polynomial.coeff_C]
 split_ifs<;>simp
lemma coeffDeriv_hasse(D:RingDeriv R)(i:ℕ)(f:Polynomial R):
  polyCoeffDeriv D (Polynomial.hasseDeriv i f)=Polynomial.hasseDeriv i (polyCoeffDeriv D f):=by
 have hnat (n:ℕ):D (n:R)=0:=by
  induction n with
  | zero=>simp
  | succ n ih=>simp[ih]
 ext j
 simp only[polyCoeffDeriv_coeff,Polynomial.hasseDeriv_coeff,D.leibniz,hnat,mul_zero,add_zero]
abbrev ambient(U:Polynomial L):=U.map (algebraMap L SeedPoly)
abbrev tangent(U:Polynomial L):RingDeriv Source2:=
 JetD (ambient U) (ambient U.derivative) (ambient (hasse2 U))
def seed(a:SeedPoly):Source2:=MvPolynomial.C (Polynomial.C a)
def adjust(i:Fin 2)(a:SeedPoly)(U:Polynomial L):RingDeriv Source2:=
 plusD (tangent U) (linD (seed a) (src i))
abbrev dS(i:Fin 2):RingDeriv (Polynomial SeedField):=
 polyCoeffDeriv (liftDerivFrac (seedD i))
lemma dS_block(i:Fin 2)(H:Polynomial L):dS i (block H)=0:=by
 ext n
 rw[polyCoeffDeriv_coeff,block,Polynomial.coeff_map,Polynomial.coeff_zero,
  IsScalarTower.algebraMap_apply L SeedPoly SeedField,liftDerivFrac_alg,
  MvPolynomial.algebraMap_eq,seedD_const,map_zero]
lemma varyD_X{ι:Type}(D:RingDeriv R)(i:ι):
  varyD D (MvPolynomial.X i)=0:=by
 ext d
 rw[varyD_coeff,MvPolynomial.coeff_X,MvPolynomial.coeff_zero]
 split_ifs<;>simp
abbrev scalar(a:SeedPoly):Polynomial SeedField:=Polynomial.C (algebraMap SeedPoly SeedField a)
lemma shift_ambient(H:Polynomial L)(G:Polynomial SeedField)(U:Polynomial L):
  shift H G (MvPolynomial.C (ambient U))=MvPolynomial.C (block U):=by
 rw[shift_C,ambient,Polynomial.map_map]
 have he:(algebraMap SeedPoly SeedField).comp (algebraMap L SeedPoly)=algebraMap L SeedField:=
  RingHom.ext fun a=>(IsScalarTower.algebraMap_apply L SeedPoly SeedField a).symm
 rw[he]
lemma shift_seed(H:Polynomial L)(G:Polynomial SeedField)(a:SeedPoly):
  shift H G (seed a)=MvPolynomial.C (scalar a):=by
 rw[seed,shift_C,Polynomial.map_C]
lemma outD_tri(i:Fin 2)(H:Polynomial L)(G:Polynomial SeedField)(j:Fin 3):
  outD i (shift H G (MvPolynomial.X j))=MvPolynomial.C
   (![dS i G,(dS i G).derivative,hasse2 (dS i G)] j):=by
 have hd (P:Polynomial SeedField):dS i P.derivative=(dS i P).derivative:=by
  simpa only[Polynomial.hasseDeriv_one] using coeffDeriv_hasse (liftDerivFrac (seedD i)) 1 P
 have hh (P:Polynomial SeedField):dS i (hasse2 P)=hasse2 (dS i P):=
  coeffDeriv_hasse _ 2 P
 have hc (P:Polynomial SeedField):outD i (MvPolynomial.C P)=MvPolynomial.C (dS i P):=
  varyD_C _ _
 have hx (k:Fin 3):outD i (MvPolynomial.X k)=0:=varyD_X _ _
 have hz:hasse2 (0:Polynomial SeedField)=0:=map_zero (Polynomial.hasseDeriv 2)
 rw[shift_X]
 fin_cases j<;>simp[triMap,RingDeriv.leibniz,hc,hx,hd,hh,dS_block,hz]
lemma adjust_transfer(i:Fin 2)(a:SeedPoly)(H U T:Polynomial L)(G:Polynomial SeedField)
  (x y z:Polynomial SeedField)
  (he:block H*x=block T*(block U-scalar a*dS i G))
  (hf:block H*y+(block H).derivative*x =
   block T*(block U.derivative-scalar a*(dS i G).derivative))
  (hg:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block T*(block (hasse2 U)-scalar a*hasse2 (dS i G))):
  ∃E:RingDeriv RawSource2,
   (∀K:Polynomial L,E (MvPolynomial.C (block K))=0) ∧
   ∀P,MvPolynomial.C (block T)*shift H G (adjust i a U P)=E (shift H G P):=by
 let E:=plusD (JetD x y z) (linD (MvPolynomial.C (block T)*MvPolynomial.C (scalar a)) (outD i))
 refine⟨E,fun K=>by simp[E,plusD_eq,linD_eq,jetD_C,outD_block],?_⟩
 refine transfer (shift H G) (adjust i a U) E (MvPolynomial.C (block T)) ?_ ?_
 · intro c
   have hs:shift H G (src i (MvPolynomial.C c))= outD i (shift H G (MvPolynomial.C c)):=by
    rw[src,varyD_C,shift_C,shift_C,outD,varyD_C,
     varyD_map (seedD i) _ (liftDerivFrac_alg (seedD i))]
   rw[adjust,plusD_eq,linD_eq,tangent,jetD_C,zero_add,map_mul,hs,shift_seed,shift_C]
   simp[E,plusD_eq,linD_eq,jetD_C,mul_assoc]
 · intro j
   have hi:src i (MvPolynomial.X j)=0:=varyD_X _ _
   unfold E
   rw[adjust,plusD_eq,linD_eq,hi,mul_zero,add_zero,tangent,jetD_X,
    plusD_eq,linD_eq,outD_tri,shift_X,jetD_tri]
   have hz {A:Type} (x y z:A): ![x,y,z] ⟨0,by decide⟩=x:=rfl
   have ho {A:Type} (x y z:A): ![x,y,z] ⟨1,by decide⟩=y:=rfl
   have ht {A:Type} (x y z:A): ![x,y,z] ⟨2,by decide⟩=z:=rfl
   fin_cases j<;>simp only[hz,ho,ht] <;>
    rw[shift_ambient]<;>first | rw[he] | rw[hf] | rw[hg]
   all_goals simp only[map_mul,map_sub];ring
def protectedAt(H:Polynomial L)(G:Polynomial SeedField)(n:ℕ)
  (T:Polynomial L)(P:Source2):=
 MvPolynomial.C (block H)^n∣MvPolynomial.C (block T)*shift H G P
lemma protectedAt.start{H:Polynomial L}{G:Polynomial SeedField}{n:ℕ}{P:Source2}
  (h:validAt H G n P):protectedAt H G n 1 P:=by
 unfold protectedAt
 simpa[block,validAt] using h
lemma protectedAt.iter{H T K:Polynomial L}{G:Polynomial SeedField}{n:ℕ}
  {P:Source2}(h:protectedAt H G n K P)
  {D:RingDeriv Source2}{E:RingDeriv RawSource2}
  (hf:∀R:Polynomial L,E (MvPolynomial.C (block R))=0)
  (he:∀P,MvPolynomial.C (block T)*shift H G (D P)=E (shift H G P))(m:ℕ):
  protectedAt H G n (K*T^m) (D^[m] P):=by
 induction m with
 | zero=>simpa using h
 | succ m ih=>
  have hh:=dvd_diff E (hf H) ih
  rw[E.leibniz,hf,←he,mul_zero,add_zero,←mul_assoc] at hh
  rw[Function.iterate_succ_apply',protectedAt]
  simpa only[pow_succ,←mul_assoc,block,Polynomial.map_mul,map_mul] using hh
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
variable{H K₀ M U T R D:Polynomial L}{G:Polynomial SeedField}{n:ℕ}
variable{P:Source2}{i:Fin 2}{a:SeedPoly}
/-- Preserve the factor M of H when the seed and the jet agree there. -/
lemma protectedAt.move(h:protectedAt H G n T P)
  (hH:H=M*K₀)(ha:block M∣block U-scalar a*dS i G)(j:ℕ):
  protectedAt H G n (T*(K₀^3)^j) ((adjust i a U)^[j] P):=by
 obtain⟨N,hN⟩:=ha
 have hN₁:block U.derivative-scalar a*(dS i G).derivative =
   block M*N.derivative+(block M).derivative*N:=by
  have he:=congrArg Polynomial.derivative hN
  rw[map_sub,Polynomial.derivative_mul,scalar,Polynomial.derivative_C,
   zero_mul,zero_add,Polynomial.derivative_mul,block,Polynomial.derivative_map] at he
  exact he.trans (add_comm _ _)
 have hN₂:block (hasse2 U)-scalar a*hasse2 (dS i G) =
   block M*hasse2 N+(block M).derivative*N.derivative+hasse2 (block M)*N:=by
  have he:=congrArg hasse2 hN
  rw[show ∀x y:Polynomial SeedField,hasse2 (x-y)=hasse2 x-hasse2 y
   from fun x y=>map_sub (Polynomial.hasseDeriv 2) x y,hasse2_mul,scalar,
   Polynomial.derivative_C,hasse2_C,zero_mul,add_zero,zero_mul,add_zero,hasse2_mul,
   block,hasse2_map] at he
  exact he
 let k:=block K₀
 let x:=k^2*N
 let y:=k^2*N.derivative-k*k.derivative*N
 let z:=k^2*hasse2 N-k*k.derivative*N.derivative+(k.derivative^2-k*hasse2 k)*N
 have hd:block H=block M*k:=by rw[hH];exact Polynomial.map_mul _
 have ht:block (K₀^3)=k^3:=Polynomial.map_pow _ _
 have hh:block H*x=block (K₀^3)*(block U-scalar a*dS i G):=by
  rw[hd,ht,hN]
  unfold x
  ring
 have hh₁:block H*y+(block H).derivative*x =
   block (K₀^3)*(block U.derivative-scalar a*(dS i G).derivative):=by
  rw[hd,ht,hN₁,Polynomial.derivative_mul]
  unfold x y
  ring
 have hh₂:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block (K₀^3)*(block (hasse2 U)-scalar a*hasse2 (dS i G)):=by
  rw[hd,ht,hN₂,Polynomial.derivative_mul,hasse2_mul]
  unfold x y z
  ring
 obtain⟨_,he,hf⟩:=adjust_transfer i a H U (K₀^3) G x y z hh hh₁ hh₂
 exact h.iter he hf j
/-- R clears the logarithmic derivatives. Its degree controls the seed cost. -/
structure Clears(H R:Polynomial L):Prop where
 regular:H≠0
 first:H∣R*H.derivative
 second:H∣R^2*hasse2 H
lemma protectedAt.seed_step(h:protectedAt H G n T P)
  (hc:Clears H R)(i:Fin 2)(j:ℕ):
  protectedAt H G n (T*(H*R^2)^j) ((src i)^[j] P):=by
 obtain⟨B,hB⟩:=hc.first
 obtain⟨C,hC⟩:=hc.second
 let r:=block R
 let b:=block B
 let c:=block C
 have h₁:r*(block H).derivative=block H*b:=by
  rw[block,Polynomial.derivative_map]
  simpa only[r,b,block,Polynomial.map_mul] using congrArg block hB
 have h₂:r^2*hasse2 (block H)=block H*c:=by
  rw[block,hasse2_map]
  simpa only[r,c,block,Polynomial.map_mul,Polynomial.map_pow] using congrArg block hC
 have ht:block (H*R^2)=block H*r^2:=by simp[block,r,Polynomial.map_mul,Polynomial.map_pow]
 let F:=dS i G
 let x:= -(r^2*F)
 let y:= -(r^2*F.derivative-r*b*F)
 let z:= -(r^2*hasse2 F-r*b*F.derivative+(b^2-c)*F)
 have hs:scalar 1=1:=by simp[scalar]
 have hz:block 0=0:=by simp[block]
 have hz':hasse2 (0:Polynomial L)=0:=map_zero (Polynomial.hasseDeriv 2)
 have ha:block H*x=block (H*R^2)*(block 0-scalar 1*dS i G):=by
  rw[ht,hz,hs]
  unfold x F
  ring
 have hb:block H*y+(block H).derivative*x =
   block (H*R^2)*(block (0:Polynomial L).derivative-scalar 1*(dS i G).derivative):=by
  rw[ht,map_zero,hz,hs]
  unfold x y F
  linear_combination -(r*dS i G)*h₁
 have hd:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block (H*R^2)*(block (hasse2 0)-scalar 1*hasse2 (dS i G)):=by
  rw[ht,hz',hz,hs]
  unfold x y z F
  linear_combination (b*dS i G-r*(dS i G).derivative)*h₁-dS i G*h₂
 obtain⟨E,he,hf⟩:=adjust_transfer i 1 H 0 (H*R^2) G x y z ha hb hd
 have hsame (Q:Source2):adjust i 1 0 Q=src i Q:=by
  simp[adjust,seed,tangent,ambient,JetD,plusD_eq,linD_eq,hz']
 simp_rw [hsame] at hf
 exact h.iter he hf j
lemma atL.mul_ambient(P:Source2)(z:K)(S U:Polynomial L):
  atL (MvPolynomial.C (ambient U)*P) z S=U*atL P z S:=by
 rw[atL,map_mul,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,ambient,
  Polynomial.map_map]
 have he:(evalSeedAt z).comp (algebraMap L SeedPoly)=RingHom.id L:=by
  ext x
  simp[evalSeedAt,MvPolynomial.algebraMap_eq]
 rw[he,Polynomial.map_id]
lemma protectedAt.atValue{h:ℕ}{D:PoleData h}{Crt:CRTLift D}{z:K}
  {f:Polynomial K}(hp:protectedAt (D.block i) (singleLift i Crt) n T P)
  (hr:MarkResidues D z f):
  (D.block i)^n∣T*atL P z (liftPoly f):=by
 have hv:validAt (D.block i) (singleLift i Crt) n (MvPolynomial.C (ambient T)*P):=by
  rw[validAt,map_mul,shift_ambient]
  exact hp
 rw[←atL.mul_ambient]
 exact shifted_pole Crt i hv hr _ (by simp)
def SplitAt(H:Polynomial L)(C b:ℕ):Prop:=
 ∃R K:Polynomial L, ∃S:Finset L,Clears H R∧R≠0 ∧
  H.natDegree+2*R.natDegree≤C∧K.natDegree≤b ∧
  H=K * ∏x∈S,(Polynomial.X-Polynomial.C x)∧ ∀x∈S,K.eval x≠0
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
open K1_14_1 (seedInField)
variable{h:ℕ}{D:PoleData h}{z:K}{f:Polynomial K}
lemma seed_ne_zero(i:Fin 2)(Crt:CRTLift D)(hr:MarkResidues D z f):
  seedInField i (Crt.denominator i)≠0:=by
 let e:Polynomial L →+* SeedPoly:=Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
 have he:(algebraMap SeedPoly SeedField).comp e=(seedInField i).toRingHom:=by
  apply Polynomial.ringHom_ext<;>simp[e,seedInField,Polynomial.aeval_def,
   RingHom.comp_apply,MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_apply L SeedPoly SeedField]
 have hev:(MvPolynomial.eval (seedPair z)).comp e=Polynomial.evalRingHom (seedPair z i):=by
  apply Polynomial.ringHom_ext<;>simp[e,RingHom.comp_apply]
 intro hn
 have hz:e (Crt.denominator i)=0:=by
  apply IsFractionRing.injective SeedPoly SeedField
  rw[map_zero,←RingHom.comp_apply,he]
  exact hn
 apply Crt.regular i (seedPair z i) (hr i).1
 change Polynomial.evalRingHom (seedPair z i) (Crt.denominator i)=0
 rw[←hev,RingHom.comp_apply,hz,map_zero]
abbrev vSeed(i:Fin 2):=scalar (MvPolynomial.X i)
lemma seed_relation(i:Fin 2)(Crt:CRTLift D)(hr:MarkResidues D z f):
  block (D.block i) ∣
   (block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
    vSeed i*block (D.offset i):=by
 let N:=(Crt.numerator i).map (seedInField i).toRingHom
 let d:=seedInField i (Crt.denominator i)
 let B:=block (D.constant i)+vSeed i*block (D.slope i)
 have he:(seedInField i).toRingHom.comp Polynomial.C=algebraMap L SeedField:=
  RingHom.ext fun x=>(seedInField i).commutes x
 have heX:(seedInField i).toRingHom Polynomial.X=algebraMap SeedPoly SeedField (MvPolynomial.X i):=by
  change seedInField i Polynomial.X=_
  simp[seedInField]
 have hc:block (D.block i)∣B*N+Polynomial.C d*vSeed i*block (D.offset i):=by
  obtain⟨q,hq⟩:=Crt.congruence i
  refine⟨q.map (seedInField i).toRingHom,?_⟩
  have hm:=congrArg (Polynomial.map (seedInField i).toRingHom) hq
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C,he,
   map_mul,heX] at hm
  exact hm
 have hd:d≠0:=seed_ne_zero i Crt hr
 rw[singleLift,Polynomial.smul_eq_C_mul]
 have hm:B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i) =
   Polynomial.C d⁻¹*(B*N+Polynomial.C d*vSeed i*block (D.offset i)):=by
  rw[mul_add,←mul_assoc,←mul_assoc (Polynomial.C d⁻¹) _ (block (D.offset i)),
   ←mul_assoc (Polynomial.C d⁻¹) _ (vSeed i),←map_mul,inv_mul_cancel₀ hd,map_one]
  ring
 change block (D.block i)∣B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i)
 rw[hm]
 exact hc.mul_left _
lemma seed_diff(i:Fin 2)(Crt:CRTLift D)(hr:MarkResidues D z f):
  block (D.block i) ∣
   (block (D.constant i)+vSeed i*block (D.slope i))^2*dS i (singleLift i Crt)+
    block (D.offset i)*block (D.constant i):=by
 have hc:=seed_relation i Crt hr
 have hd:block (D.block i)∣dS i
   ((block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
    vSeed i*block (D.offset i)):=by
  obtain⟨q,hq⟩:=hc
  rw[hq,RingDeriv.leibniz,dS_block,mul_zero,add_zero]
  exact dvd_mul_right _ _
 have hv:dS i (vSeed i)=1:=by
  rw[vSeed,scalar,dS,coeffDeriv_C,liftDerivFrac_alg]
  simp[seedD,partialD_val,MvPolynomial.pderiv_X]
 simp only[RingDeriv.map_add,RingDeriv.leibniz,dS_block,hv,mul_zero,mul_one,zero_add,add_zero] at hd
 let B:=block (D.constant i)+vSeed i*block (D.slope i)
 convert dvd_sub (hd.mul_left B) (hc.mul_left (block (D.slope i))) using 1
 unfold B
 ring
lemma simple_match(i:Fin 2)(Crt:CRTLift D)(hr:MarkResidues D z f)
  (x:L)(hx:(D.block i).eval x=0)(U:Polynomial L):
  ∃a:SeedPoly,block (Polynomial.X-Polynomial.C x) ∣
    block U-scalar a*dS i (singleLift i Crt):=by
 let J:=algebraMap L SeedField
 let C:=(D.constant i).eval x
 let O:=(D.offset i).eval x
 let d:=(D.slope i).eval x
 let B:SeedPoly:=MvPolynomial.C C+MvPolynomial.X i*MvPolynomial.C d
 have hn:O*C≠0:=by
  intro hn
  obtain⟨q,r,hq⟩:=D.determinant i
  have he:=congrArg (Polynomial.eval x) hq
  simp only[Polynomial.eval_add,Polynomial.eval_mul,hx,Polynomial.eval_one] at he
  change q.eval x*(O*C)+r.eval x*0=1 at he
  simp[hn] at he
 have hd:=Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (seed_diff i Crt hr)
  (show(block (D.block i)).eval (J x)=0 by
   rw[block,Polynomial.eval_map_apply,hx,map_zero])
 let g:=(dS i (singleLift i Crt)).eval (J x)
 have hb:(algebraMap SeedPoly SeedField B)^2*g= -(J (O*C)):=by
  apply eq_neg_of_add_eq_zero_left
  have hj (y:L):algebraMap SeedPoly SeedField (MvPolynomial.C y)=J y:=by
   rw[show J y=algebraMap L SeedField y by rfl,
    IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
  simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,vSeed,scalar,
   Polynomial.eval_C,block,J,Polynomial.eval_map_apply] at hd
  simp only[B,map_add,map_mul,hj]
  exact hd
 refine⟨MvPolynomial.C (-(U.eval x)/(O*C))*B^2,?_⟩
 rw[block,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.dvd_iff_isRoot,
  Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,scalar,Polynomial.eval_C,
  block,Polynomial.eval_map_apply,map_mul,map_pow]
 have hj (y:L):algebraMap SeedPoly SeedField (MvPolynomial.C y)=J y:=by
  rw[show J y=algebraMap L SeedField y by rfl,
   IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
 rw[hj,mul_assoc,hb,←map_neg,←map_mul,div_mul_eq_mul_div,neg_mul_neg,
  mul_div_cancel_right₀ _ hn,sub_self]
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
variable{i:Fin 2}{U:Polynomial L}{a:SeedPoly}
lemma src_ambient(i:Fin 2)(U:Polynomial L):src i (MvPolynomial.C (ambient U))=0:=by
 rw[src,varyD_C]
 have h:polyCoeffDeriv (seedD i) (ambient U)=0:=by
  ext n
  rw[polyCoeffDeriv_coeff,ambient,Polynomial.coeff_map,MvPolynomial.algebraMap_eq,
   seedD_const,Polynomial.coeff_zero]
 rw[h,map_zero]
lemma src_comm(i:Fin 2)(U:Polynomial L):Function.Commute (src i) (tangent U):=by
 intro Q
 induction Q using MvPolynomial.induction_on with
 | C c=>
  rw[tangent,jetD_C,RingDeriv.map_zero,src,varyD_C,jetD_C]
 | add A B ha hb=>
  simp only[RingDeriv.map_add,ha,hb]
 | mul_X A j ha=>
  have hc:src i (tangent U (MvPolynomial.X j))=0:=by
   rw[tangent,jetD_X]
   fin_cases j<;>exact src_ambient i _
  have hx:src i (MvPolynomial.X j)=0:=varyD_X _ _
  simp only[RingDeriv.leibniz,RingDeriv.map_add,hc,hx,mul_zero,zero_mul,zero_add,
   add_zero,ha]
  ring
lemma iter_add(D:RingDeriv Source2)(n:ℕ)(A B:Source2):
  D^[n] (A+B)=D^[n] A+D^[n] B:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[Function.iterate_succ_apply',ih,RingDeriv.map_add]
lemma adjust_seed(i:Fin 2)(a b:SeedPoly)(U:Polynomial L)(Q:Source2):
  adjust i a U (seed b*Q) =
   seed b*tangent U Q+seed (a*seedD i b)*Q+seed (a*b)*src i Q:=by
 have ht:tangent U (seed b)=0:=jetD_C _ _ _ _
 have hs:src i (seed b)=seed (seedD i b):=by
  rw[seed,src,varyD_C,coeffDeriv_C]
  rfl
 have hm (u v:SeedPoly):seed (u*v)=seed u*seed v:=by simp[seed]
 rw[adjust,plusD_eq,linD_eq,RingDeriv.leibniz,RingDeriv.leibniz,ht,hs,hm,hm]
 ring
def Lower(z:K)(F U:Polynomial L)(i:Fin 2)(j:ℕ)(Q:Source2):=
 ∀u v:ℕ,u<j→u+v≤j→atL ((tangent U)^[u] ((src i)^[v] Q)) z F=0
lemma adjusted_eval{z:K}{F:Polynomial L}{j:ℕ}{Q:Source2}
  (hl:Lower z F U i j Q)(a b:SeedPoly):
  atL ((adjust i a U)^[j] (seed b*Q)) z F=atL (seed b) z F*atL ((tangent U)^[j] Q) z F:=by
 induction j generalizing Q b with
 | zero=>exact map_mul (MvPolynomial.eval₂Hom _ _) _ _
 | succ j ih=>
  have hq:Lower z F U i j Q:=fun u v hu hv=>hl u v (by omega) (by omega)
  have ht:Lower z F U i j (tangent U Q):=by
   intro u v hu hv
   rw[(src_comm i U).iterate_left v,←Function.iterate_succ_apply]
   exact hl _ _ (by omega) (by omega)
  have hs:Lower z F U i j (src i Q):=by
   intro u v hu hv
   rw[←Function.iterate_succ_apply]
   exact hl _ _ (by omega) (by omega)
  have hz:atL ((tangent U)^[j] Q) z F=0:=hl j 0 (by omega) (by omega)
  have hs':atL ((tangent U)^[j] (src i Q)) z F=0:=hl j 1 (by omega) (by omega)
  have ha (A B:Source2):atL (A+B) z F=atL A z F+atL B z F:=by
   rw[atL,map_add]
  rw[Function.iterate_succ_apply,adjust_seed,iter_add,iter_add,ha,ha,
   ih ht,ih hq,ih hs,hz,hs',mul_zero,mul_zero,add_zero,add_zero,Function.iterate_succ_apply]
lemma Lower.eq{z:K}{F:Polynomial L}{j:ℕ}{Q:Source2}
  (hl:Lower z F U i j Q)(a:SeedPoly):
  atL ((adjust i a U)^[j] Q) z F=atL ((tangent U)^[j] Q) z F:=by
 simpa only[seed,map_one,one_mul,atL] using adjusted_eval hl a 1
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
variable {h n C b : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}
variable {z : K} {f : Polynomial K} {P : Source2} {T U : Polynomial L} {j : ℕ}
lemma protectedAt.atMovingFactor
    (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) (hl : Lower z (liftPoly f) U i j P)
    {M N : Polynomial L} (he : D.block i = M*N) (hc : IsCoprime M N)
    {a : SeedPoly} (ha : block M ∣ block U - scalar a*dS i (singleLift i Crt)) :
    M^n ∣ T*atL ((tangent U)^[j] P) z (liftPoly f) := by
  have hv := (hp.move he ha j).atValue hr
  rw [hl.eq,he,mul_pow,mul_right_comm T] at hv
  exact (hc.pow_right.pow).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hv)
abbrev pt (x : L) := Polynomial.X - Polynomial.C x
lemma protectedAt.atMoving
    (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) (hl : Lower z (liftPoly f) U i j P)
    {M : Polynomial L} {S : Finset L} (he : D.block i = M*∏ x ∈ S, pt x)
    (hc : ∀ x ∈ S, M.eval x ≠ 0) (hu : M ∣ U) :
    (D.block i)^n ∣ T*atL ((tangent U)^[j] P) z (liftPoly f) := by
  have hcop (x : L) (hx : x ∈ S) : IsCoprime (pt x) M :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot];exact hc x hx)
  have hcop' (x y : L) (hne : x ≠ y) : IsCoprime (pt x) (pt y) :=
    Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) hne
  rw [he,mul_pow]
  apply (IsCoprime.prod_left hcop).symm.pow.mul_dvd
  · apply hp.atMovingFactor hr hl he (IsCoprime.prod_left hcop).symm (a:=0)
    simpa [scalar,block] using map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hu
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime (fun x _ y _ hxy => (hcop' x y hxy).pow)
  intro x hx
  have hx' : D.block i = pt x * (M * ∏ y ∈ S.erase x, pt y) := by
    rw [he,← Finset.mul_prod_erase _ _ hx,mul_left_comm]
  have hxx : (D.block i).eval x = 0 := by rw [hx',Polynomial.eval_mul];simp [pt]
  obtain ⟨a,ha⟩ := simple_match i Crt hr x hxx U
  apply hp.atMovingFactor hr hl hx' _ ha
  exact (hcop x hx).mul_right (IsCoprime.prod_right
    (fun y hy => hcop' x y (Finset.mem_erase.mp hy).1.symm))
structure Motion (H : Polynomial L) (C b : ℕ) where
  R : Polynomial L
  M : Polynomial L
  S : Finset L
  clear : Clears H R
  rne : R ≠ 0
  cost : H.natDegree + 2*R.natDegree ≤ C
  size : M.natDegree ≤ b
  split : H = M * ∏ x ∈ S, pt x
  regular : ∀ x ∈ S, M.eval x ≠ 0
lemma SplitAt.motion {H : Polynomial L} (hs : SplitAt H C b) : Nonempty (Motion H C b) := by
  obtain ⟨R,M,S,hc,hr,hd,hm,he,hx⟩ := hs
  exact ⟨⟨R,M,S,hc,hr,hd,hm,he,hx⟩⟩
variable {H : Polynomial L}
lemma Motion.ne (m : Motion H C b) : m.M ≠ 0 :=
  fun e => m.clear.regular (by rw [m.split,e,zero_mul])
def Motion.weight (m : Motion H C b) (a : ℕ) := (H*m.R^2)^a
lemma Motion.weight_ne (m : Motion H C b) (a : ℕ) : m.weight a ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero m.clear.regular (pow_ne_zero _ m.rne))
lemma Motion.weight_cost (m : Motion H C b) (a : ℕ) : (m.weight a).natDegree ≤ C*a := by
  rw [weight,Polynomial.natDegree_pow,Polynomial.natDegree_mul m.clear.regular (pow_ne_zero _ m.rne),
    Polynomial.natDegree_pow,mul_comm C]
  exact Nat.mul_le_mul_left _ m.cost
lemma Motion.controls (m : Motion (D.block i) C b)
    (hv : validAt (D.block i) (singleLift i Crt) n P)
    (a : ℕ) (hr : MarkResidues D z f) (hu : m.M ∣ U)
    (hl : Lower z (liftPoly f) U i j ((src i)^[a] P)) :
    (D.block i)^n ∣ m.weight a*atL ((tangent U)^[j] ((src i)^[a] P)) z (liftPoly f) := by
  have hp := (protectedAt.start hv).seed_step m.clear i a
  rw [one_mul] at hp
  exact hp.atMoving hr hl m.split m.regular hu
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
open K1_13 (jet)
open P0_9_4 (line eval_line)
abbrev traceAt(z:K) (F U:Polynomial L):
  Source2 →+* Polynomial (Polynomial L):=
 (MvPolynomial.eval₂Hom Polynomial.C (fun i:Fin 3=>
  Polynomial.C (jet F i)+Polynomial.C (jet U i)*Polynomial.X)).comp
   (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)))
lemma traceAt_C(z:K)(F U:Polynomial L)(A:Polynomial SeedPoly):
  traceAt z F U (MvPolynomial.C A)=Polynomial.C (A.map (evalSeedAt z)):=by
 rw[traceAt,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
 rfl
lemma traceAt_ambient(z:K)(F U V:Polynomial L):
  traceAt z F U (MvPolynomial.C (ambient V))=Polynomial.C V:=by
 rw[traceAt_C,ambient,Polynomial.map_map]
 have he:(evalSeedAt z).comp (algebraMap L SeedPoly)=RingHom.id L:=by
  ext x
  simp[evalSeedAt,MvPolynomial.algebraMap_eq]
 rw[he,Polynomial.map_id]
lemma traceAt_X(z:K)(F U:Polynomial L)(j:Fin 3):
  traceAt z F U (MvPolynomial.X j) =
   Polynomial.C (jet F j)+Polynomial.C (jet U j)*Polynomial.X:=by
 rw[traceAt,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
def derivD:RingDeriv (Polynomial (Polynomial L)) where
 toFun:=Polynomial.derivative
 map_add':=fun _ _=>map_add _ _ _
 map_mul' A B:=by rw[Polynomial.derivative_mul];ring
lemma tangent_line(z:K)(F U:Polynomial L)(P:Source2):
  line (specialize (tangent U P) z) F U=(line (specialize P z) F U).derivative:=by
 have hc (A:Polynomial SeedPoly):
   1*traceAt z F U (tangent U (MvPolynomial.C A)) =
    derivD (traceAt z F U (MvPolynomial.C A)):=by
  rw[tangent,jetD_C,map_zero,mul_zero,traceAt_C]
  exact(Polynomial.derivative_C).symm
 have hx (j:Fin 3):
   1*traceAt z F U (tangent U (MvPolynomial.X j)) =
    derivD (traceAt z F U (MvPolynomial.X j)):=by
  rw[tangent,jetD_X,one_mul,traceAt_X]
  have he (A:Polynomial (Polynomial L)):derivD A=A.derivative:=rfl
  rw[he,map_add,Polynomial.derivative_C,Polynomial.derivative_mul,Polynomial.derivative_C,
   zero_mul,zero_add,zero_add,Polynomial.derivative_X,mul_one]
  have hs: ![ambient U,ambient U.derivative,ambient (hasse2 U)] j =
    ambient (jet U j):=by fin_cases j<;>simp[jet,hasse2,Polynomial.hasseDeriv_one]
  rw[hs,traceAt_ambient]
 have h:=transfer (traceAt z F U) (tangent U) derivD 1 hc hx P
 rw[one_mul] at h
 exact h
lemma tangent_value(z:K)(F U:Polynomial L)(P:Source2)(j:ℕ):
  atL ((tangent U)^[j] P) z F =
   Polynomial.C (j.factorial:L)*(line (specialize P z) F U).coeff j:=by
 have ht (n:ℕ):line (specialize ((tangent U)^[n] P) z) F U =
   Polynomial.derivative^[n] (line (specialize P z) F U):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw[Function.iterate_succ_apply',tangent_line,ih,Function.iterate_succ_apply']
 have h0:=eval_line (specialize ((tangent U)^[j] P) z) F U 0
 rw[zero_smul,add_zero,atJet_eq,ht,map_zero,←Polynomial.coeff_zero_eq_eval_zero,
  Polynomial.coeff_iterate_derivative,Nat.zero_add,Nat.descFactorial_self,nsmul_eq_mul] at h0
 rw[←h0,map_natCast]
lemma factorial_regular{j:ℕ}(hj:j<p):IsUnit (Polynomial.C (j.factorial:L)):=by
 let:CharP L p:=charP_of_injective_ringHom (algebraMap K L).injective p
 have hp:=CharP.char_is_prime_of_two_le K p (by decide)
 have hn:(j.factorial:L)≠0:=fun hz=>(not_le_of_gt hj)
  (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff L p _).mp hz))
 exact(isUnit_iff_ne_zero.mpr hn).map Polynomial.C
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
open Koala6971.Order2 (physical2)
open K1 (node)
open K1_13 (OrderAt)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable{D w t u A₀ A₁ k W m τ C q:ℕ}{P:Source2}
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b n v j:ℕ}{Dpole:PoleData h}{Crt:CRTLift Dpole}
variable{U:Polynomial L}
lemma lower_price{r l:ℕ}(hc:C≤τ)(he:r+l≤j)
  (hcost:τ*j+C*(a+b)≤v):
  τ*r+C*(l+a+b)≤v∧τ*r+C*(a+(l+b))≤v:=by
 have hu:=Nat.mul_le_mul_left τ he
 have ht:=Nat.mul_le_mul_right l hc
 simp only[Nat.mul_add] at *
 omega
lemma pole_order(m₀:Motion (Dpole.block 0) C q)(m₁:Motion (Dpole.block 1) C q)
  (hres:MarkResidues Dpole z f)
  (h0:P∈singleBlockPoleSliceSpace Crt 0 n 0)
  (h1:P∈singleBlockPoleSliceSpace Crt 1 n 0)
  (hu:m₀.M*m₁.M∣U)(hc:C≤τ)(hcost:τ*j+C*(a+b)≤v)
  (ih:∀r<j, ∀l d,τ*r+C*(l+d)≤v →
   atL ((tangent U)^[r] (mixed l d P)) z (liftPoly f)=0):
  ((Dpole.block 0)^n*(Dpole.block 1)^n) ∣
   (m₀.weight a*m₁.weight b)*atL ((tangent U)^[j] (mixed a b P)) z (liftPoly f):=by
 apply Dpole.coprime.pow.mul_dvd
 · have hkeep:=keep_slice h0 b
   rw[show K1_14_1.otherBlock 0=1 by decide] at hkeep
   have he:=validAt.of_high hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   rw[mixed,(seed_comm 1 0).iterate_iterate b a,mul_comm (m₀.weight a),mul_assoc]
   apply dvd_mul_of_dvd_right _ _
   apply m₀.controls he a hres ((dvd_mul_right _ _).trans hu)
   intro r l hr hl
   rw[←Function.iterate_add_apply,(seed_comm 0 1).iterate_iterate (l+a) b]
   exact ih r hr (l+a) b (lower_price hc hl hcost).1
 · have hkeep:=keep_slice h1 a
   rw[show K1_14_1.otherBlock 1=0 by decide] at hkeep
   have he:=validAt.of_high hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   rw[mul_assoc]
   apply dvd_mul_of_dvd_right _ _
   apply m₁.controls he b hres ((dvd_mul_left _ _).trans hu)
   intro r l hr hl
   rw[←Function.iterate_add_apply]
   exact ih r hr a (l+b) (lower_price hc hl hcost).2
lemma zero_order(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈physical2 word S)(hdeg:(liftPoly f).natDegree≤k)
  (A:Finset I)(hA:A.card=T)
  (hhits:∀j∈A,(liftPoly f).eval (nodeL j)=word j)
  {B R:Polynomial L}(hB:B≠0)(hR:R≠0)(hnode:∀j,B.eval (nodeL j)≠0)
  (hu:locator nodeL A∣U)(hsize:U.natDegree≤k+τ)
  (hpole:B∣R*atL ((tangent U)^[j] P) z (liftPoly f))
  (hcost:W+τ*j+R.natDegree≤S*T+B.natDegree):
  atL ((tangent U)^[j] P) z (liftPoly f)=0:=by
 let F:=line (specialize P z) (liftPoly f) U
 let Q:=atL ((tangent U)^[j] P) z (liftPoly f)
 have he:Q=Polynomial.C (j.factorial:L)*F.coeff j:=tangent_value _ _ _ _ _
 have hc (i:I) (hi:i∈A):
   (Polynomial.X-Polynomial.C (nodeL i))^S∣R*Q:=by
  rw[he]
  apply dvd_mul_of_dvd_right _ _
  apply dvd_mul_of_dvd_right _ _
  apply coeff_contact F _ _
  intro c
  rw[show F=_ from rfl,eval_line,atJet_eq]
  apply contact_lift hp
  have hz:U.eval (nodeL i)=0:=Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hu
   (locator_eval_zero nodeL A i hi)
  simp only[Polynomial.eval_add,Polynomial.eval_smul,hz,smul_zero,add_zero]
  exact hhits i hi
 change Q=0
 by_contra hne
 have hlt:(R*Q).natDegree<S*T+B.natDegree:=by
  have hf:(F.coeff j).natDegree<W+τ*j:=loss_degree hP hk hW z hdeg hsize j
  have hq:Q.natDegree≤(F.coeff j).natDegree:=by
   rw[he]
   apply Polynomial.natDegree_mul_le.trans
   rw[Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_mul_le.trans_lt
  omega
 obtain⟨Q₁,hY⟩:=hpole
 change R*Q=B*Q₁ at hY
 have hn:Q₁≠0:=fun e=>mul_ne_zero hR hne (by rw[hY,e,mul_zero])
 rw[hY,Polynomial.natDegree_mul hB hn] at hlt
 have hinj:Function.Injective nodeL:=(algebraMap K L).injective.comp node.injective
 apply hn
 apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
 · intro i hi
   have cop:IsCoprime (Polynomial.X-Polynomial.C (nodeL i)) B:=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
     rw[Polynomial.dvd_iff_isRoot];exact hnode i)
   exact cop.pow_left.dvd_of_dvd_mul_left (hY ▸ hc i hi)
 · rw[hA];omega
theorem order_motion(m₀:Motion (Dpole.block 0) C q)(m₁:Motion (Dpole.block 1) C q)
  (hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈physical2 word S)(hdeg:(liftPoly f).natDegree≤k)
  (hits:Finset I)(hcard:T≤hits.card)
  (hhits:∀j∈hits,(liftPoly f).eval (nodeL j)=word j)
  (hres:MarkResidues Dpole z f)(hnode:∀i j,(Dpole.block i).eval (nodeL j)≠0)
  (h0:P∈singleBlockPoleSliceSpace Crt 0 n 0)
  (h1:P∈singleBlockPoleSliceSpace Crt 1 n 0)
  (hsize:T+2*q+2≤k+τ)(hl:6≤C)(hc:C≤τ)(hv:v<6*p)
  (hbase:W+v≤S*T+2*h*n)
  (hcost:τ*m+C*(a+b)≤v):
  OrderAt (specialize (mixed a b P) z) (liftPoly f) (m+1):=by
 let H:=m₀.M*m₁.M
 let B:=Dpole.block 0^n*Dpole.block 1^n
 have hn₀:=(Dpole.monic 0).ne_zero
 have hn₁:=(Dpole.monic 1).ne_zero
 have hH:H≠0:=mul_ne_zero m₀.ne m₁.ne
 have hB:B≠0:=mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
 have hd:B.natDegree=2*h*n:=by
  rw[show B=_ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
   Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
  ring
 have hn (i:I):B.eval (nodeL i)≠0:=by
  rw[show B=_ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
 obtain⟨A,hsub,hcardA⟩:=Finset.exists_subset_card_eq hcard
 let R:=locator nodeL A
 have hR:R≠0:=(locator_monic nodeL A).ne_zero
 apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
 intro V hV j hj
 let U:=R*H*V
 have hU:U.natDegree≤k+τ:=by
  have hlen:R.natDegree=T:=(locator_natDegree _ _).trans hcardA
  have hlen':H.natDegree≤2*q:=
   Polynomial.natDegree_mul_le.trans (by have:=m₀.size;have:=m₁.size;omega)
  exact Polynomial.natDegree_mul_le.trans (by
   rw[Polynomial.natDegree_mul hR hH,hlen]
   omega)
 have hr:R∣U:=dvd_mul_of_dvd_left (dvd_mul_right _ _) _
 have hh:H∣U:=dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have hz (s:ℕ):∀l d,τ*s+C*(l+d)≤v →
   atL ((tangent U)^[s] (mixed l d P)) z (liftPoly f)=0:=by
  induction s using Nat.strong_induction_on with
  | ind s ih=>
   intro l d hs
   apply zero_order (mixed_amb hP l d) hk hW (mixed_phys hp l d) hdeg A hcardA
    (fun i hi=>hhits i (hsub hi)) hB (mul_ne_zero (m₀.weight_ne l) (m₁.weight_ne d))
    hn hr hU (pole_order m₀ m₁ hres h0 h1 hh hc hs ih)
   rw[hd,Polynomial.natDegree_mul (m₀.weight_ne l) (m₁.weight_ne d)]
   have:=m₀.weight_cost l
   have:=m₁.weight_cost d
   rw[Nat.mul_add] at hs
   omega
 have hjm:j≤ m:=Nat.le_of_lt_succ hj
 have hjt:=Nat.mul_le_mul_left τ hjm
 have hjp:j<p:=by
  have:=Nat.mul_le_mul_right j (hl.trans hc)
  omega
 have he:=hz j a b (by omega)
 rw[tangent_value] at he
 exact(mul_eq_zero.mp he).resolve_left (factorial_regular hjp).ne_zero
end
end Atlas71.Lift
end
