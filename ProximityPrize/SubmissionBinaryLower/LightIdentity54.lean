import ProximityPrize.SubmissionBinaryLower.Light54
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
open scoped BigOperators
attribute [local irreducible] Ndom
noncomputable section
namespace Light54

section
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "W" => FractionRing F[X]
local notation "∂" => rationalDerivative
theorem zw (a b c p q P U:W) (qn:q≠0)
 (ab:∂ (a*b)=q^2) (ac:∂ (a*c)=p^2)
 (eq:U*∂ (a*P^4+b*P^2+c)=(a*P^4+b*P^2+c)*∂ U):
 (b*(P+p/q))^2*(q^2*U)=(a*P^4+b*P^2+c)*b*(q^2*U+a*∂ (b*U)):=by
 let h:=a*P^4+b*P^2+c
 have z:(b*(P+p/q))^2*(q^2*U)=b^2*((q*P+p)^2*U):=by
  field_simp
 have d:∂ (a*h)=(q*P+p)^2:=by
  rw [show a*h=(a*P^2)^2+(a*b)*P^2+a*c by dsimp [h];ring,
   rationalDerivative_add,rationalDerivative_add,rationalDerivative_square,rationalDerivative_mul,
   ab,ac,rationalDerivative_square,mul_zero,add_zero,zero_add,add_pow_char _ _ 2,mul_pow]
 have e:(q*P+p)^2*U=h*∂ (a*U):=by
  rw [←d,rationalDerivative_mul,rationalDerivative_mul]
  change U*∂ h=h*∂ U at eq
  linear_combination a*eq
 have f:q^2*U+a*∂ (b*U)=b*∂ (a*U):=by
  rw [←ab,rationalDerivative_mul,rationalDerivative_mul,rationalDerivative_mul]
  linear_combination (norm:=ring) a*U*(CharTwo.add_self_eq_zero (∂ b))
 rw [z,e,f]
 dsimp [h]
 ring
theorem hplus (a b c P V:W):
 a*V^4+b*V^2+c=(a*P^4+b*P^2+c)+b*(V+P)^2+a*(V+P)^4:=by
 rw [show (V+P)^4=((V+P)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination -(a*P^4+b*P^2)*(CharTwo.add_self_eq_zero (1:W))
theorem qsum (b V P p q:W):
 ∂ (b*(V+p/q))=∂ (b*(V+P))+∂ (b*(P+p/q)):=by
 rw [←rationalDerivative_add,←mul_add,add_assoc,←add_assoc P P,CharTwo.add_self_eq_zero,zero_add]
theorem capU (x:F) {a b h v U:W} (an:a≠0) (bn:b≠0) (hn:h≠0) (vn:v≠0)
 (ev:v=h+b*U^2+a*U^4) (hh:ord x v<ord x h) :
 U≠0∧(ord x b+2*ord x U≤ord x v∨ord x a+4*ord x U≤ord x v):=by
 have un:U≠0:=by
  intro z
  simp [z] at ev
  rw [ev] at hh
  exact lt_irrefl _ hh
 refine ⟨un,?_⟩
 have bu:=mul_ne_zero bn (pow_ne_zero 2 un)
 have au:=mul_ne_zero an (pow_ne_zero 4 un)
 have t:h+b*U^2+a*U^4≠0:=ev▸vn
 have mid:h+b*U^2=0∨min (ord x h) (ord x (b*U^2))≤ord x (h+b*U^2):=by
  by_cases z:h+b*U^2=0
  ·exact .inl z
  exact .inr (general_ord_add_lower x z (.inr le_rfl) (.inr le_rfl))
 have l:=general_ord_add_lower x t mid (.inr le_rfl)
 rw [←ev,ord_mul x bn (pow_ne_zero 2 un),ord_mul x an (pow_ne_zero 4 un),
  ord_pow x un,ord_pow x un] at l
 norm_num only [Nat.cast_ofNat] at l
 omega
theorem bound (x:F) {a b c V P p q:W} (an:a≠0) (bn:b≠0) (qn:q≠0)
 (ab:∂ (a*b)=q^2) (ac:∂ (a*c)=p^2)
 (eq:(V+P)*∂ (a*P^4+b*P^2+c)=(a*P^4+b*P^2+c)*∂ (V+P))
 (hn:a*P^4+b*P^2+c≠0) (vn:a*V^4+b*V^2+c≠0)
 (dn:∂ (b*(V+p/q))≠0) (O:ℤ)
 (hv:ord x (a*V^4+b*V^2+c)≤O) (ds:ord x (∂ (b*(V+p/q)))<O)
 (rb:4*ord x q-2*ord x a+ord x (a*V^4+b*V^2+c)-ord x b≤2*O+1)
 (ra:8*ord x q-5*ord x a+ord x (a*V^4+b*V^2+c)≤4*O+3):
 ord x (a*P^4+b*P^2+c)≤O∨ord x (a*P^4+b*P^2+c)+ord x b≤2*O ∨
 (∂ (b*(V+P))≠0∧ord x (∂ (b*(V+P)))<O):=by
 by_cases low:ord x (a*P^4+b*P^2+c)≤O
 ·exact .inl low
 by_cases med:ord x (a*P^4+b*P^2+c)+ord x b≤2*O
 ·exact .inr (.inl med)
 right;right
 by_contra bad
 let h:=a*P^4+b*P^2+c
 let U:=V+P
 let phiZ:=b*(P+p/q)
 have dl:∂ (b*U)=0∨O≤ord x (∂ (b*U)):=by
  by_cases z:∂ (b*U)=0
  ·exact .inl z
  exact .inr (le_of_not_gt fun t=>bad ⟨z,t⟩)
 obtain ⟨un,up⟩:=capU x an bn hn vn (hplus a b c P V) (hv.trans_lt (lt_of_not_ge low))
 have qu:=mul_ne_zero (pow_ne_zero 2 qn) un
 have la:a*∂ (b*U)=0∨ord x (q^2*U)≤ord x (a*∂ (b*U)):=by
  by_cases z:∂ (b*U)=0
  ·exact .inl (by rw [z,mul_zero])
  have lo:=dl.resolve_left z
  right
  rw [ord_mul x an z,ord_mul x (pow_ne_zero 2 qn) un,ord_pow x qn]
  norm_num only [Nat.cast_ofNat]
  dsimp only [U] at lo ⊢
  omega
 have nz:∂ phiZ≠0:=by
  intro t
  rw [qsum b V P,show ∂ (b*(P+p/q))=0 from t,add_zero] at ds dn
  exact not_le.mpr ds (dl.resolve_left dn)
 have zn:phiZ≠0:=fun z=>nz (by rw [z,general_derivative_zero])
 have id:phiZ^2*(q^2*U)=h*b*(q^2*U+a*∂ (b*U)):=zw a b c p q P U qn ab ac eq
 have rn:q^2*U+a*∂ (b*U)≠0:=by
  intro z
  rw [z,mul_zero] at id
  exact mul_ne_zero (pow_ne_zero 2 zn) qu id
 have add:=general_ord_add_lower x rn (.inr le_rfl) la
 rw [min_self] at add
 have r:=congrArg (ord x) id
 rw [ord_mul x (pow_ne_zero 2 zn) qu,ord_pow x zn,ord_mul x (mul_ne_zero hn bn) rn,ord_mul x hn bn] at r
 norm_num only [Nat.cast_ofNat] at r
 dsimp only [U] at r add
 have lg:O+1≤ord x phiZ:=by omega
 have zlo:=rational_derivative_lower_of_bound x zn nz (O+1) lg
 rw [qsum b V P] at dn ds
 have l:=general_ord_add_lower x dn dl (.inr (show O≤ord x (∂ phiZ) by omega))
 rw [min_self] at l
 exact not_le.mpr ds l
