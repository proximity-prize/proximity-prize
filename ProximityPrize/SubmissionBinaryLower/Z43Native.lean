import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGateMiddle41
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem order43_cap (M J E source:F[X]) (i:ℕ)
  (hlin: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
  (hloc:J=M*E+source) (b:ℕ)
  (e:E.natDegree≤b) (s:source.natDegree≤b):
  (hasseD i J E).natDegree≤E.natDegree+b:=by
 let ℓ:=2^(0:ℕ)
 have hid:=hasseD_pow_locator_identity M J E source 0 i (by simpa using hloc)
 change (hasseD i J E)^ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have hdeg1:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    ≤ ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have hdeg_sum:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=hasseDeriv_linearized_natDegree_le_zero M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E)^ℓ).natDegree≤E.natDegree+b:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le hdeg1 hdeg2)
  have hden:ℓ*E.natDegree≤b:=by simpa [ℓ] using e
  exact max_le (ha.trans (by omega)) (hdeg3.trans (by omega))
 simpa [ℓ] using htot
theorem order43_frob (P U:F[X]) (k i:ℕ) (hi:i≤2^k):
  hasseDeriv i (P^(2^k)*U) =
   P^(2^k)*hasseDeriv i U +
    if i=2^k then P.derivative^(2^k)*U else 0:=by
 have hp:0<2^k:=by positivity
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 rw[Finset.sum_range_succ']
 simp only[hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero]
 rw[add_comm]
 congr 1
 split_ifs with h
 ·rw[Finset.sum_eq_single_of_mem (i-1) (Finset.mem_range.mpr (by omega))]
  ·have h1:i-1+1=1*2^k:=by omega
   rw[h1,hasseDeriv_pow_two_pow_mul,hasseDeriv_one,one_mul,h,Nat.sub_self,
    hasseDeriv_zero,LinearMap.id_apply]
  ·intro a ha han
   have hh:=Finset.mem_range.mp ha
   rw[hasseDeriv_pow_two_pow_of_not_dvd k (a+1)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),zero_mul]
 ·apply Finset.sum_eq_zero
  intro a ha
  have hh:=Finset.mem_range.mp ha
  rw[hasseDeriv_pow_two_pow_of_not_dvd k (a+1)
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),zero_mul]
theorem order43_step (x:F) (J E:F[X]) (hn:J≠0) (hu:E.eval x≠0)
  (k:ℕ) (hd:2^k∣J.rootMultiplicity x) (hz:hasseD (2^k) J E=0):
  2^(k+1)∣J.rootMultiplicity x:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu':U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff hn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr (show IsRoot U x from h))
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=hd
 by_contra hb
 have ho:d % 2=1:=by
  by_contra hc
  apply hb
  refine ⟨d/2, ?_⟩
  rw[hd,pow_succ,mul_assoc]
  exact congrArg (fun a:ℕ=> 2^k*a) (show d=2*(d/2) by omega)
 let T:=X-C x
 let A:=T^(d/2)
 have heq:J=A^(2^(k+1))*(T^(2^k)*U):=by
  change J=(T^(d/2))^(2^(k+1))*(T^(2^k)*U)
  rw[← mul_assoc,← pow_mul,← pow_add]
  have hh:d/2*2^(k+1)+2^k=J.rootMultiplicity x:=by
   rw[hd,pow_succ]
   calc
    _=2^k*(2*(d/2)+1):=by ring
    _=_:=congrArg (fun a:ℕ=> 2^k*a) (by omega)
  rw[hh]
  exact hU
 have hnA:A^(2^(k+1))≠0:=by
  intro hc
  rw[heq,hc,zero_mul] at hn
  contradiction
 have hlt:2^k<2^(k+1):=by
  have hp:0<2^k:=by positivity
  rw[pow_succ];omega
 unfold hasseD at hz
 rw[heq,order43_frob _ _ (k+1) _ hlt.le,ite_eq_right hlt.ne,add_zero,
  order43_frob _ _ k _ le_rfl,ite_eq_left rfl] at hz
 have ht:T.derivative=1:=by simp[T]
 rw[ht,one_pow,one_mul,mul_left_comm E,mul_assoc (A^_),← mul_add] at hz
 have hcancel:=(mul_eq_zero.mp hz).resolve_left hnA
 have hp:2^k≠0:=by positivity
 have hx:=congrArg (eval x) hcancel
 simp[T,eval_mul,eval_pow,eval_add,eval_sub,zero_pow hp,hu,hu'] at hx
theorem order43_div (x:F) (J E:F[X]) (hn:J≠0) (hu:E.eval x≠0)
  (k:ℕ) (hz: ∀ i:ℕ,i<k→hasseD (2^i) J E=0):
  2^k∣J.rootMultiplicity x:=by
 induction k with
 | zero=> simp
 | succ k ih=> exact order43_step x J E hn hu k (ih fun i hi=> hz i (by omega)) (hz k (by omega))
theorem order43_loss (x:F) (U:F[X]) (n i:ℕ):
  (X-C x)^(n-i)∣hasseDeriv i ((X-C x)^n*U):=by
 induction n generalizing i with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ',mul_assoc]
  cases i with
  | zero=> simp only[Nat.sub_zero,hasseDeriv_zero,LinearMap.id_apply,← mul_assoc,← pow_succ'];exact dvd_mul_right _ _
  | succ i=>
   rw[hasseDeriv_mul]
   apply Finset.dvd_sum
   rintro ⟨a,b⟩ hab
   have h:a+b=i+1:=Finset.mem_antidiagonal.mp hab
   change (X-C x)^(n+1-(i+1))∣hasseDeriv a (X-C x)*hasseDeriv b ((X-C x)^n*U)
   rcases a with _|(_|a)
   ·have hb:b=i+1:=by omega
    rw[hasseDeriv_zero,LinearMap.id_apply,hb]
    apply dvd_trans (pow_dvd_pow _ (show n+1-(i+1)≤n-(i+1)+1 by omega))
    rw[pow_succ']
    exact mul_dvd_mul dvd_rfl (ih _)
   ·have hb:b=i:=by omega
    rw[hb,Nat.succ_sub_succ_eq_sub]
    exact dvd_mul_of_dvd_right (ih _) _
   ·rw[map_sub,hasseDeriv_X _ (by omega),hasseDeriv_C _ _ (by omega)]
    simp
theorem order43_R (x:F) (J E:F[X]) (i:ℕ) (hn:hasseD i J E≠0):
  J.rootMultiplicity x≤(hasseD i J E).rootMultiplicity x+i:=by
 apply Nat.sub_le_iff_le_add.mp
 apply (le_rootMultiplicity_iff hn).mpr
 obtain ⟨U,hu⟩:=pow_rootMultiplicity_dvd J x
 apply dvd_add
 ·apply dvd_mul_of_dvd_right
  have hh:=order43_loss x U (J.rootMultiplicity x) i
  rwa [← hu] at hh
 ·exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd J x)) _
end CharTwoHasse
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
section
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
theorem z43_second {F:Type*} [Field F] [CharP F 2] (x:F) (A B D:F[X])
  (An:A≠0) (eq:A=B+D)
  (lt:A.rootMultiplicity x<B.rootMultiplicity x):
  D≠0∧A.rootMultiplicity x=D.rootMultiplicity x:=by
 have eq2:D=A+B:=by
  rw[eq,add_comm B,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have h:=rootMultiplicity_add (p:=B) (q:=D) x (by rw[←eq];exact An)
 rw[←eq] at h
 have dn:D≠0:=by
  intro hn
  rw[hn,add_zero] at eq
  exact lt.ne (congrArg (fun P:F[X]=> P.rootMultiplicity x) eq)
 have h2:=rootMultiplicity_add (p:=A) (q:=B) x (by rw[←eq2];exact dn)
 rw[←eq2] at h2
 exact ⟨dn,by omega⟩
theorem z43_fourth {F:Type*} [Field F] [CharP F 2] (x μ:F) (a c d v W M:F[X])
  (hn:μ≠0) (an:a≠0) (cn:c≠0) (dn:d≠0) (wn:W≠0) (mn:M≠0)
  (eq:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (lt:a.rootMultiplicity x+c.rootMultiplicity x<W.rootMultiplicity x+M.rootMultiplicity x):
  (c.rootMultiplicity x) % 4=(a.rootMultiplicity x) % 4:=by
 have hn':=C_ne_zero.mpr hn
 have n4:d^4≠0:=pow_ne_zero 4 dn
 have n:=mul_ne_zero hn' (mul_ne_zero (mul_ne_zero an cn) n4)
 have e:=rootMultiplicity_mul (x:=x) n
 rw[rootMultiplicity_C_ne_zero _ hn,zero_add,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an cn) n4),
   rootMultiplicity_mul (mul_ne_zero an cn),rootMultiplicity_pow_eq _ dn] at e
 have h:=rootMultiplicity_mul (x:=x) (mul_ne_zero (mul_ne_zero wn mn) n4)
 rw[rootMultiplicity_mul (mul_ne_zero wn mn),rootMultiplicity_pow_eq _ dn] at h
 obtain ⟨vn4,hv⟩:=z43_second x _ _ _ n eq (by rw[e,h];omega)
 have vn:v≠0:=by
  intro z
  apply vn4
  rw[z,zero_pow (by decide),mul_zero,mul_zero]
 rw[e,rootMultiplicity_mul vn4,rootMultiplicity_C_ne_zero _ hn,zero_add,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 4 vn)),
  rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ vn] at hv
 omega
noncomputable def z43_poly {F:Type*} [Field F] (s:Finset F):F[X]:=
 ∏ x∈s,(X-C x)
theorem z43_poly_n {F:Type*} [Field F] (s:Finset F):
  z43_poly s≠0:=
 Finset.prod_ne_zero_iff.mpr fun _ _=> X_sub_C_ne_zero _
theorem z43_poly_deg {F:Type*} [Field F] (s:Finset F):
  (z43_poly s).natDegree=s.card:=
 natDegree_finsetProd_X_sub_C_eq_card s (fun a=> a)
theorem z43_poly_ord {F:Type*} [Field F] (s:Finset F) (x:F):
  (z43_poly s).rootMultiplicity x=if x∈s then 1 else 0:=by
 induction s using Finset.induction_on with
 | empty=> simp[z43_poly]
 | @insert a s ha ih=>
  have h:z43_poly (insert a s)=(X-C a)*z43_poly s:=Finset.prod_insert ha
  rw[h,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) (z43_poly_n s)),ih,
   rootMultiplicity_X_sub_C]
  by_cases he:x=a
  ·simp[he,ha]
  ·simp[he]
theorem z43_dvd {F:Type*} [Field F] [IsAlgClosed F] {p q:F[X]} (pn:p≠0)
  (qn:q≠0) (hh: ∀ x:F,p.rootMultiplicity x≤q.rootMultiplicity x):p∣q:=by
 apply ((IsAlgClosed.splits p).dvd_iff_roots_le_roots pn qn).mpr
 rw[Multiset.le_iff_count]
 intro x
 rw[count_roots,count_roots]
 exact hh x
theorem z43_gradient {F:Type*} [Field F] [CharP F 2] (a c M W P₀ V Z₀ U₀ H:F[X])
  (fr:P₀=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P₀*Z₀^12*U₀^7=a*M^11*H):
  a^2*M^10*(M*(H*U₀)).derivative=W^5*Z₀^12*U₀^8:=by
 have g:(a*P₀).derivative=W^5:=by
  rw[show a*P₀=a^2*V^4+a*c*W^4 by rw[fr];ring,
    derivative_add,derivative_mul,derivative_mul,char2_derivative_sq,
    char2_derivative_pow4,char2_derivative_pow4,grad]
  ring
 have h:a^2*M^10*(M*(H*U₀))=a*P₀*Z₀^12*U₀^8:=by
  linear_combination -(a*U₀)*factor
 have d0: ∀ (P:F[X]) (k:ℕ),(P^(2*k)).derivative=0:=by
  intro P k
  rw[mul_comm,pow_mul,char2_derivative_sq]
 have dz:(Z₀^12).derivative=0:=d0 Z₀ 6
 have du:(U₀^8).derivative=0:=d0 U₀ 4
 have dm:(M^10).derivative=0:=d0 M 5
 have d:=congrArg derivative h
 rw[derivative_mul,derivative_mul,char2_derivative_sq,dm] at d
 conv_rhs at d=> rw[derivative_mul,derivative_mul,g,dz,du]
 simpa only [zero_mul,mul_zero,zero_add,add_zero] using d
end
section
def z43clean (A m:ℕ):Prop:=
 0<A∧∃ w:ℕ,A≤w∧m+2*A+2=5*w ∧
  w % 4=(2*A+2) % 4∧(A<w→A % 4=1)
def z43other (A m:ℕ):Prop:=
 m≤3*A∨(4∣A∧∃ q:ℕ,m=3*A+20*q)
theorem z43_unit1 {F:Type*} [Field F] (p:F[X]) (x:F)
  (hp:p≠0) (h1:p.rootMultiplicity x=1):
  p.derivative.eval x≠0:=by
 have hdvd:(X-C x)^1∣p:=h1 ▸ pow_rootMultiplicity_dvd p x
 rw[pow_one] at hdvd
 rcases hdvd with ⟨q,hq⟩
 have hqn:q.eval x≠0:=by
  intro hqz
  have hqdvd:X-C x∣q:=dvd_iff_isRoot.mpr hqz
  have h2:(X-C x)^2∣p:=by
   rw[hq,sq]
   exact mul_dvd_mul_left _ hqdvd
  have hle:=(Polynomial.le_rootMultiplicity_iff hp).mpr h2
  omega
 have hev:p.derivative.eval x≠0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  exact hqn
 exact hev
end
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem z43_normal {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (y:K) (x:L):
  let A:=((D.gj 2).map ι).rootMultiplicity x
  let T₀:=((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x
  let u:=(Ndom.map ι).rootMultiplicity x
  w % 4=(2*A+2*u) % 4 ∧
  A+T₀-1≤w∧(A+T₀=1→w=0) ∧
  (A+T₀<w+u→T₀ % 4=A % 4):=by
 obtain ⟨μ,d,r,hμn,hdn,hrn,hWform,hcy⟩:=zero_middle_normal_form_clear43 S mid R T normal
 have hWn:(D.gj 2*D.gj 0).derivative≠0:=(zero_middle_resultant_identity S mid 0).2.2.1
 have hmap_ne: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hW_mod: ∀ x:L,
   ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity x+2*(Ndom.map ι).rootMultiplicity x) % 4:=by
  intro x
  have hM:=congrArg (Polynomial.map ι) hWform
  simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at hM
  have hrm:=congrArg (fun p:L[X]=> p.rootMultiplicity x) hM
  have hLne:(D.gj 2*D.gj 0).derivative.map ι≠0:=hmap_ne _ hWn
  have hdne:(d.map ι)^4≠0:=pow_ne_zero 4 (hmap_ne d hdn)
  have hμL:ι μ≠0:=fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
  have hcne:C (ι μ)≠0:=C_ne_zero.mpr hμL
  have hane:((D.gj 2).map ι)^2≠0:=pow_ne_zero 2 (hmap_ne _ D.g2_ne_zero)
  have hMne:(Ndom.map ι)^2≠0:=pow_ne_zero 2 (hmap_ne Ndom Ndom_ne_zero)
  have hrne:(r.map ι)^4≠0:=pow_ne_zero 4 (hmap_ne r hrn)
  rw[rootMultiplicity_mul (mul_ne_zero hLne hdne),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hcne hane) hMne) hrne),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hcne hane) hMne),
   rootMultiplicity_mul (mul_ne_zero hcne hane),
   rootMultiplicity_pow_eq _ (hmap_ne d hdn),
   rootMultiplicity_pow_eq _ (hmap_ne _ D.g2_ne_zero),
   rootMultiplicity_pow_eq _ (hmap_ne Ndom Ndom_ne_zero),
   rootMultiplicity_pow_eq _ (hmap_ne r hrn),
   rootMultiplicity_C_ne_zero _ hμL,zero_add] at hrm
  clear * - hrm;omega
 have hW_deriv_prop: ∀ (y:K) (x:L),
   ((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x-1 ≤
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x ∧
   (((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x=1 →
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x=0):=by
  intro y x
  have hAC:=(zero_middle_resultant_identity S mid y).2.1
  have hCn:=(zero_middle_resultant_identity S mid y).2.2.2.1
  have hPne:(D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι≠0:=
   hmap_ne _ (mul_ne_zero D.g2_ne_zero hCn)
  have hPmul:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).rootMultiplicity x =
    ((D.gj 2).map ι).rootMultiplicity x+((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x:=by
   rw[Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (hmap_ne _ D.g2_ne_zero) (hmap_ne _ hCn))]
  have hPd:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).derivative =
    (D.gj 2*D.gj 0).derivative.map ι:=by
   rw[derivative_map,hAC]
  refine ⟨?_, ?_⟩
  ·rw[← hPmul,← hPd]
   exact rootMultiplicity_derivative_ge _ x (hPd.symm ▸ hmap_ne _ hWn)
  ·intro h1
   rw[← hPd]
   exact rootMultiplicity_derivative_eq_zero_of_one _ x hPne (hPmul.trans h1)
 dsimp only
 refine ⟨hW_mod x,(hW_deriv_prop y x).1,(hW_deriv_prop y x).2,?_⟩
 obtain ⟨d₀,v,dn,eq⟩:=hcy y
 have em:=congrArg (Polynomial.map ι) eq
 conv_rhs at em=> rw[Polynomial.map_add]
 simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at em
 have hnμ:ι μ≠0:=fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
 exact z43_fourth x _ _ _ _ _ _ _ hnμ (hmap_ne _ D.g2_ne_zero)
  (hmap_ne _ (zero_middle_resultant_identity S mid y).2.2.2.1)
  (hmap_ne _ dn) (hmap_ne _ hWn) (hmap_ne _ Ndom_ne_zero) em
noncomputable def z43_node:I ↪ L:=⟨fun i=> ι (BinaryIRSProfile.domain i),
  fun _ _ e=> BinaryIRSProfile.domain.injective (ι.injective e)⟩
noncomputable def z43_sites (D:KerD45Data) (k:ℕ):Finset L:=
 (Finset.univ.filter fun i=> D.k i=k).map z43_node
theorem z43_site (D:KerD45Data) (k:ℕ) (i:I):
  z43_node i∈z43_sites D k↔D.k i=k:=by
 simp only[z43_sites,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
  z43_node.injective.eq_iff,exists_eq_right]
theorem z43_zero (D:KerD45Data):(z43_sites D 0).card=D.n0:=by
 unfold z43_sites KerD45Data.n0
 rw[Finset.card_map]
theorem z43_first (D:KerD45Data):(z43_sites D 1).card=D.n1:=by
 unfold z43_sites KerD45Data.n1
 rw[Finset.card_map]
theorem z43_M:(Ndom.map ι).natDegree=2097152:=by
 rw[natDegree_map_eq_of_injective ι.injective]
 exact locator_degree
private theorem linearMap53 (p:K[X]) (h:B6401Params.IsLinearized p):
  ∀ i,(p.map ι).coeff i≠0 → ∃ k:ℕ,i=2^k:=by
 intro i hi
 apply h i
 intro z
 exact hi (by rw[coeff_map,z,map_zero])
theorem z43_linear: ∀ i,(Ndom.map ι).coeff i≠0 → ∃ k:ℕ,i=2^k:=by
 have h:=(B6401Params.subDomPoly_linearized_and_coeff1 21 le_rfl).1
 rw[B6401Params.subDomPoly_21] at h
 exact linearMap53 Ndom h
theorem z43_out_num (A c w f:ℕ) (hmod:w % 4=(2*A) % 4)
  (hlo:A+c-1≤w) (h1:A+c=1→w=0)
  (hc:A+c<w→c % 4=A % 4)
  (hl:min (5*A) (min (A+4*c) (c+4*w))≤f):
  A≤f∧(A=f → ∀ m,2*A+m=5*w→z43other A m):=by
 refine ⟨(arith_outside _ _ _ hlo hmod h1).trans hl,?_⟩
 intro hf m hm
 by_cases le:w≤A
 ·exact Or.inl (by clear * - le hm;omega)
 right
 have ha:4∣A:=by
  by_cases hz:A=0
  ·clear * - hz;omega
  have cz:c=0:=by clear * - hz hl hf le;omega
  have hh:=hc (by clear * - cz le;omega)
  clear * - cz hh;omega
 exact ⟨ha,(w-A)/4,by clear * - ha hmod hm le;omega⟩
theorem z43_out {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (x:L) (away: ∀ i,z43_node i≠x):
  let A:=((D.gj 2).map ι).rootMultiplicity x
  let f:=(D.ResY.map ι).rootMultiplicity x
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x
  A≤f∧(A=f → ∀ m,2*A+m=5*w→z43other A m):=by
 have u:=z43_normal S mid R T normal 0 x
 dsimp only at u
 rw[rootMultiplicity_Ndom_outside x away,mul_zero,add_zero,add_zero] at u
 have l:=ord_ResY_lower_bound S mid 0 x 0 0 (by simp) (by simp)
 simp only[mul_zero,add_zero] at l
 exact z43_out_num _ _ _ _ u.1 u.2.1 u.2.2.1 u.2.2.2 l
theorem z43_in_num (A c w f m:ℕ) (hmod:w % 4=(2*A+2) % 4)
  (hlo:A+c-1≤w) (h1:A+c=1→w=0)
  (hc:A+c<w+1→c % 4=A % 4) (hC:1≤c)
  (hl:min (5*A+8) (min (A+4*c) (c+4*w))≤f) (hf:f=A+4)
  (hm:2*A+10+m=5*w+8):z43clean A m:=by
 have cs:c=1:=by clear * - hC hlo hl hf;omega
 have ha:0<A:=by
  by_contra! h
  have hw:=h1 (by clear * - cs h;omega)
  clear * - hw hm;omega
 refine ⟨ha,w,by clear * - hlo cs;omega,by clear * - hm;omega,hmod,?_⟩
 intro hgt
 have hu:=hc (by clear * - cs hgt;omega)
 clear * - cs hu;omega
noncomputable def z43bonus (D:KerD45Data) (i:I):ℕ:=
 (if D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then 1 else 0) +
 (if 3≤D.k i then 16 else 0)
