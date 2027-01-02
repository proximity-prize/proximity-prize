-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart168
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.TrivSqZeroExt.Basic
import ArkLib.Data.MvPolynomial.WeightAtMost
import Mathlib.Algebra.MvPolynomial.Polynomial
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dZX.dZY.kbM
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
noncomputable section
open K1 (I K p)
open a6C (L FX Seeds Equation Jet triangle)
open dZW (dZ0 dZR ftJ)
open lNM (jetDegree a8L jetDegree_le lPv)
open scoped Polynomial BigOperators Differential nonZeroDivisors
structure kbL(R:Type*) [CommRing R] where
 toFun:R→R
 map_add':∀x y,toFun (x+y)=toFun x+toFun y
 map_mul':∀x y,toFun (x*y)=x*toFun y+y*toFun x
instance {R:Type*} [CommRing R]:FunLike (kbL R) R R where
 coe:=kbL.toFun
 coe_injective f g h:=by cases f;cases g;congr
namespace kbL
variable{R:Type*} [CommRing R](δ:kbL R)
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
end kbL
private def mA5{R:Type*} [CommRing R][IsDomain R](δ:kbL R):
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
def keb{R:Type*} [CommRing R][IsDomain R]
  (δ:kbL R):kbL (FractionRing R):=by
 let fsQ:=mA5 δ
 have hfst:∀x:FractionRing R,(fsQ x).fst=x:=by
  let fst:TrivSqZeroExt (FractionRing R) (FractionRing R) →+* FractionRing R:=
   (TrivSqZeroExt.fstHom (FractionRing R) (FractionRing R) (FractionRing R)).toRingHom
  have heq:fst.comp fsQ=RingHom.id _:=by
   apply IsLocalization.ringHom_ext (nonZeroDivisors R)
   apply RingHom.ext;intro a
   change (mA5 δ (algebraMap R (FractionRing R) a)).fst=algebraMap R (FractionRing R) a
   rw[mA5,IsLocalization.lift_eq];rfl
  exact RingHom.congr_fun heq
 exact
  { toFun:=fun x=>(fsQ x).snd
    map_add':=fun x y=>by rw[map_add];rfl
    map_mul':=fun x y=>by
     rw[map_mul]
     change (fsQ x).fst*(fsQ y).snd+(fsQ x).snd*(fsQ y).fst=_
     rw[hfst x,hfst y,mul_comm (fsQ x).snd y] }
theorem kec{R:Type*} [CommRing R][IsDomain R]
  (δ:kbL R)(a:R):
  keb δ (algebraMap R (FractionRing R) a)=algebraMap R (FractionRing R) (δ a):=by
 change (mA5 δ (algebraMap R (FractionRing R) a)).snd=_
 rw[mA5,IsLocalization.lift_eq]
 rfl
def kfm{R:Type*} [CommRing R](δ:kbL R):kbL (Polynomial R) where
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
theorem kfn{R:Type*} [CommRing R](δ:kbL R)
  (P:Polynomial R)(n:ℕ):(kfm δ P).coeff n=δ (P.coeff n):=by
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
end dZX.dZY.kbM
namespace dRp.adI
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
section
variable(δ:kbL R)
section
def acw(f:MvPolynomial ι R):MvPolynomial ι R:=
 ∑a∈f.support,MvPolynomial.monomial a (δ (f.coeff a))
lemma acy(f:MvPolynomial ι R)(a:ι →₀ ℕ):
  (acw δ f).coeff a=δ (f.coeff a):=by
 classical
 rw[acw,MvPolynomial.coeff_sum]
 by_cases ha:a∈f.support
 · rw[Finset.sum_eq_single_of_mem a ha]
   · simp
   · intro b _ hne
     simp[MvPolynomial.coeff_monomial,hne,Ne.symm hne]
 · rw[MvPolynomial.notMem_support_iff.mp ha,δ.map_zero]
   refine Finset.sum_eq_zero fun b hb=> ?_
   have hne:b≠a:=fun e=>ha (e ▸ hb)
   simp[MvPolynomial.coeff_monomial,hne,Ne.symm hne]
def mBl(δ:kbL R):kbL (MvPolynomial ι R) where
 toFun:=acw δ
 map_add' f g:=by
  ext a
  rw[MvPolynomial.coeff_add,acy,acy,acy,MvPolynomial.coeff_add,δ.map_add]
 map_mul' f g:=by
  classical
  ext a
  rw[MvPolynomial.coeff_add,acy,MvPolynomial.coeff_mul,
   δ.map_sum,MvPolynomial.coeff_mul,mul_comm g,MvPolynomial.coeff_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _=> ?_
  rw[δ.leibniz,acy,acy,mul_comm (g.coeff e.2)]
end
section
lemma mBn(f:MvPolynomial ι R)(a:ι →₀ ℕ):
  (mBl δ f).coeff a=δ (f.coeff a):=acy _ _ _
lemma mBm(x:R):
  mBl δ (MvPolynomial.C x:MvPolynomial ι R)=MvPolynomial.C (δ x):=by
 classical
 ext a
 rw[mBn,MvPolynomial.coeff_C,MvPolynomial.coeff_C]
 split_ifs<;>simp
def mBa(i:ι):kbL (MvPolynomial ι R) where
 toFun:=MvPolynomial.pderiv i
 map_add':=fun a b=>map_add _ _ _
 map_mul' a b:=by rw[Derivation.leibniz];rfl
abbrev mBg(i:Fin 2):kbL ftJ:=mBa i
abbrev src(i:Fin 2):kbL dZ1:=mBl (kfm (mBg i))
abbrev mA8(i:Fin 2):kbL fuu:=
 mBl (kfm (keb (mBg i)))
lemma mBo{R':Type} [CommRing R']{δ':kbL R'}
  (φ:R →+* R')(h:∀a,δ' (φ a)=φ (δ a))(f:Polynomial R):
  kfm δ' (Polynomial.map φ f)=Polynomial.map φ (kfm δ f):=by
 ext a
 rw[kfn,Polynomial.coeff_map,Polynomial.coeff_map,kfn,h]
lemma mBh(i:Fin 2)(x:L):mBg i (MvPolynomial.C x)=0:=by
 exact MvPolynomial.pderiv_C
end
end
section
variable{B:Type} [CommRing B]
def mA6(a:R)(D:kbL R):kbL R where
 toFun x:=a*D x
 map_add' x y:=by rw[D.map_add,mul_add]
 map_mul' x y:=by rw[D.leibniz];ring
def mBc(D E:kbL R):kbL R where
 toFun x:=D x+E x
 map_add' x y:=by rw[D.map_add,E.map_add];ring
 map_mul' x y:=by rw[D.leibniz,E.leibniz];ring
lemma mA7(a:R)(D:kbL R)(x:R):mA6 a D x=a*D x:=rfl
lemma mBd(D E:kbL R)(x:R):mBc D E x=D x+E x:=rfl
theorem transfer(φ:MvPolynomial ι R →+* B)
  (D:kbL (MvPolynomial ι R))(E:kbL B)(a:B)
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
lemma mA3(D:kbL R){H f:R}{n:ℕ}
  (hz:D H=0)(h:H^n∣f):H^n∣D f:=by
 obtain⟨g,rfl⟩:=h
 rw[D.leibniz,D.map_pow,hz,mul_zero,mul_zero,add_zero]
 exact dvd_mul_right _ _
lemma mA4(φ:MvPolynomial ι R →+* B)
  (D:kbL (MvPolynomial ι R))(E:kbL B){H:B}
  (hD:∀P,H^3*φ (D P)=E (φ P))
  (hz:E H=0)(hne:H≠0)[IsDomain B]
  {P:MvPolynomial ι R}{n:ℕ}(h:H^n∣φ P):
  H^(n-3)∣φ (D P):=by
 by_cases ht:3≤n
 · rw[←mul_dvd_mul_iff_left (pow_ne_zero 3 hne)]
   rw[hD,←pow_add,Nat.add_sub_of_le ht]
   exact mA3 E hz h
 · simp[Nat.sub_eq_zero_of_le (le_of_not_ge ht)]
end
section
abbrev Triple(R:Type) [CommRing R]:=MvPolynomial (Fin 3) R
def corner(a b c:Triple R)(i:Fin 3):kbL (Triple R):=
 ![mBc (mA6 (a^2) (mBa 0))
   (mBc (mA6 (-(a*b)) (mBa 1)) (mA6 (b^2-a*c) (mBa 2))),
  mBc (mA6 (a^2) (mBa 1)) (mA6 (-(a*b)) (mBa 2)),
  mA6 (a^2) (mBa 2)] i
lemma mBb(i:ι)(f:MvPolynomial ι R):mBa i f=pderiv i f:=rfl
lemma mA1(a b c:Triple R)(i:Fin 3)(x:R):
  corner a b c i (MvPolynomial.C x)=0:=by
 fin_cases i<;>simp[corner,mBd,mA7,mBb]
def mBj(a b c l m n:R)(j:Fin 3):Triple R:=
 ![MvPolynomial.C a*MvPolynomial.X 0+MvPolynomial.C l,
  MvPolynomial.C a*MvPolynomial.X 1+MvPolynomial.C b*MvPolynomial.X 0+MvPolynomial.C m,
  MvPolynomial.C a*MvPolynomial.X 2+MvPolynomial.C b*MvPolynomial.X 1 +
   MvPolynomial.C c*MvPolynomial.X 0+MvPolynomial.C n] j
lemma mA2(a b c l m n:R)(i j:Fin 3):
  corner (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) i
   (mBj a b c l m n j)=if j=i then MvPolynomial.C a^3 else 0:=by
 fin_cases i<;>fin_cases j <;>
  simp[corner,mBd,mA7,mBb,mBj,Derivation.leibniz,
   smul_eq_mul,MvPolynomial.pderiv_X,Pi.single_apply]<;>ring
end
section
def repair(a b c:R)(t:Fin 3→Triple R):kbL (Triple R):=
 let D:=corner (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
 mBc (mA6 (t 0) (D 0)) (mBc (mA6 (t 1) (D 1)) (mA6 (t 2) (D 2)))
lemma mBe(a b c:R)(t:Fin 3→Triple R)(x:R):
  repair a b c t (MvPolynomial.C x)=0:=by simp[repair,mBd,mA7,mA1]
lemma mBf(a b c l m n:R)(t:Fin 3→Triple R)(j:Fin 3):
  repair a b c t (mBj a b c l m n j)=MvPolynomial.C a^3*t j:=by
 fin_cases j<;>simp[repair,mBd,mA7,mA2,mul_comm]
variable{B:Type} [CommRing B][IsDomain R]
lemma mBk(φ:Triple B →+* Triple R)
  (D:kbL (Triple B))(E:kbL (Triple R))(a b c l m n:R)
  (ha:a≠0)(hz:E (MvPolynomial.C a)=0)
  (hC:∀x,φ (D (MvPolynomial.C x))=E (φ (MvPolynomial.C x)))
  (hφ:∀x, ∃r,φ (MvPolynomial.C x)=MvPolynomial.C r)
  (hX:∀j,φ (MvPolynomial.X j)=mBj a b c l m n j)
  {P:Triple B}{s:ℕ}(hp:MvPolynomial.C a^s∣φ P):
  MvPolynomial.C a^(s-3)∣φ (D P):=by
 let t:Fin 3→Triple R:=fun j=>φ (D (MvPolynomial.X j))-E (φ (MvPolynomial.X j))
 let V:=mBc (mA6 (MvPolynomial.C a^3) E) (repair a b c t)
 refine mA4 φ D V (transfer φ D V _ ?_ ?_) ?_
  (MvPolynomial.C_ne_zero.mpr ha) hp
 · intro x
   obtain⟨r,hr⟩:=hφ x
   rw[hC,hr]
   simp[V,mBd,mA7,mBe]
 · intro j
   rw[mBd,mA7,hX,mBf]
   dsimp[t]
   rw[hX]
   ring
 · simp[V,mBd,mA7,hz,mBe]
end
end
end
section
set_option maxHeartbeats 390000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{H:Polynomial L}{l:Polynomial SeedField}{P:dZ1}{n:ℕ}
abbrev block(H:Polynomial L):=H.map (algebraMap L SeedField)
abbrev shift(H:Polynomial L) (l:Polynomial SeedField):dZ1 →+* fuu:=
 (fuv H l).toRingHom
lemma aoz(H:Polynomial L)(l:Polynomial SeedField)(x:Polynomial ftJ):
  shift H l (MvPolynomial.C x)=MvPolynomial.C (x.map (algebraMap ftJ SeedField)):=by
 unfold shift fuv;exact MvPolynomial.eval₂Hom_C _ _ x
lemma aoA(H:Polynomial L)(l:Polynomial SeedField)(j:Fin 3):
  shift H l (MvPolynomial.X j) =
   mBj (block H) (block H).derivative (hasse2 (block H)) l l.derivative (hasse2 l) j:=by
 unfold shift fuv;exact MvPolynomial.eval₂Hom_X' _ _ j
lemma mA0(ha:H≠0):block H≠0:=
 Polynomial.map_ne_zero ha
lemma mA9(i:Fin 2)(H:Polynomial L):
  mA8 i (MvPolynomial.C (block H))=0:=by
 rw[mA8,mBm]
 suffices kfm (keb (mBg i)) (block H)=0 by rw[this,map_zero]
 ext a
 rw[kfn,block,Polynomial.coeff_map,Polynomial.coeff_zero,
  IsScalarTower.algebraMap_apply L ftJ SeedField,kec,
  MvPolynomial.algebraMap_eq,mBh,map_zero]
def khl(H:Polynomial L)(l:Polynomial SeedField)(n:ℕ)(P:dZ1):=
 MvPolynomial.C (block H)^n∣shift H l P
theorem khl.seed(h:khl H l n P)(ha:H≠0)(i:Fin 2):
  khl H l (n-3) (src i P):=by
 apply mBk (shift H l) (src i) (mA8 i) _ _ _ _ _ _ (mA0 ha)
  (mA9 i H) _ _ (aoA H l) h
 · intro x
   rw[src,mBm,aoz,aoz,mA8,mBm,
    mBo (mBg i) _ (kec (mBg i))]
 · exact fun x=>⟨_,aoz H l x⟩
end
end
section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{H:Polynomial L}{l:Polynomial SeedField}{P:dZ1}{n:ℕ}
variable{h g:ℕ}{D:dZ0 h}{Crt:dZR D}{i:Fin 2}
lemma kdO(i:Fin 2)(P:dZ1):
  kgc i 1 P=src i P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 rw[src,mBn,kfn]
 apply MvPolynomial.ext;intro s
 change ftM (kgc i 1 P) e a s=(MvPolynomial.pderiv i ((P.coeff e).coeff a)).coeff s
 rw[kco,kfT,MvPolynomial.coeff_pderiv,Nat.choose_one_right,
  Nat.cast_add,Nat.cast_one,mul_comm]
lemma fux(i:Fin 2)(P:dZ1):
  kgc i 0 P=P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 apply MvPolynomial.ext;intro s
 change ftM (kgc i 0 P) e a s=_
 rw[kco,kfT]
 simp
lemma kd3(hv:P∈ful Crt i n g)(a:ℕ):
  (src (ke9 i))^[a] P∈ful Crt i n g:=by
 induction a with
 | zero=>exact hv
 | succ k ih=>
  rw[Function.iterate_succ_apply', ←kdO]
  exact mvv Crt i n g 1 ih
lemma kfZ(i j:Fin 2):Function.Commute (src i) (src j):=by
 intro P
 simpa only[kdO] using mvt i j 1 1 P
end
end
section
set_option maxHeartbeats 490000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{H:Polynomial L}{l:Polynomial SeedField}{P:dZ1}{n:ℕ}
variable{h g:ℕ}{D:dZ0 h}{Crt:dZR D}{i:Fin 2}
lemma khl.mBi(hv:khl H l n P)(ha:H≠0)(i:Fin 2)(a:ℕ):
  khl H l (n-3*a) ((src i)^[a] P):=by
 induction a with
 | zero=>simpa only[mul_zero,Nat.sub_zero,Function.iterate_zero_apply] using hv
 | succ a ih=>
  rw[Function.iterate_succ_apply',Nat.mul_succ,←Nat.sub_sub]
  exact ih.seed ha i
abbrev mixed(a b:ℕ) (P:dZ1):=(src 1)^[b] ((src 0)^[a] P)
end
end
end dRp.adI
