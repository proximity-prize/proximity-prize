import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 500000
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
theorem uDiF (D V S Y zd z a Z G yd f W C₄:E)
  (Vn:V≠0) (Sn:S≠0) (Yn:Y≠0) (fn:f≠0) (Wn:W≠0)
  (zp:z^4=zd) (cp:C₄^4=V*S*Y) (dw:D=f*W)
  (rel:V*S*Y+zd*(D*V)^4=zd*a*Z^2*S^2/V+(G/D)*S*Y*yd*f*V):
  (z*(D*V)/C₄+1)^4=zd*a*Z^2*S/(V^2*Y)+G*yd/W:=by
 have expand (U:E):(U+1)^4=U^4+1:=by
  simp only[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,one_pow]
 have non:=mul_ne_zero (mul_ne_zero Vn Sn) Yn
 rw[expand,div_pow,mul_pow,zp,cp]
 calc
  _=(V*S*Y+zd*(D*V)^4)/(V*S*Y):=by rw[add_div,div_self non,add_comm]
  _=(zd*a*Z^2*S^2/V+(G/D)*S*Y*yd*f*V)/(V*S*Y):=by rw[rel]
  _=_:=by
   rw[dw]
   field_simp
   <;> ring
omit [CharP F 2] in
theorem uBPB (x:F) (D V S Y zd z C₄:E)
  (Dn:D≠0) (Vn:V≠0) (Sn:S≠0) (Yn:Y≠0) (zn:z≠0) (cn:C₄≠0)
  (zp:z^4=zd) (cp:C₄^4=V*S*Y):
  4*ord x (z*(D*V)/C₄)=ord x zd+4*ord x D+3*ord x V-ord x S-ord x Y:=by
 have oz:=congrArg (ord x) zp
 have oc:=congrArg (ord x) cp
 rw[ord_pow x zn] at oz
 rw[ord_pow x cn,ord_mul x (mul_ne_zero Vn Sn) Yn,ord_mul x Vn Sn] at oc
 rw[ord_div x (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn,
  ord_mul x zn (mul_ne_zero Dn Vn),ord_mul x Dn Vn]
 push_cast at oz oc
 linarith only[oz,oc]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucx
open ProximityPrize.SubmissionBinaryLower.FQ
/- Jet price rows can have much larger coefficients than the initial family.
   The same no-carry test checks every chunk at this larger base. -/
def u2n (_n : Nat) : Int := 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336

noncomputable def okay73 (n : Nat) (c : C) : Bool :=
  @C.casesOn (fun _ => Bool) c (fun rs ws =>
    fin (u2n n) (run (geoList (u2n n) n (u2n n)) rs ws))

noncomputable def ucv (n : Nat) (cs : List C) : Bool :=
  @List.rec C (fun _ => Bool) true (fun c _ ih => okay73 n c && ih) cs

theorem uCcL (n : Nat) : okay73 n dflt = true := by
  show fin (u2n n) (run (geoList (u2n n) n (u2n n)) [.le (.k 1) (.k 0)] [1]) = true
  generalize geoList (u2n n) n (u2n n) = l
  rfl

theorem uBAN (n : Nat) : ∀ (cs : List C) (i : Nat), ucv n cs = true → okay73 n (getC cs i) = true
  | [], _, _ => uCcL n
  | c :: cs, i, h => by
    have h' : (okay73 n c && ucv n cs) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => exact h'.1
    | succ j => exact uBAN n cs j h'.2

theorem uDG1 (env : List Int) (n : Nat) (B : Int) (rs : List R) (ws : List Int)
    (hs : All env rs) (hlen : env.length = n)
    (hc : fin B (run (geoList B n B) rs ws) = true) : False := by
  apply uAkm env n B rs ws hs hlen
  rw [checkB_eq, uAwN]
  exact hc

theorem uq3 (env : List Int) (n : Nat) (cs : List C) (h : ucv n cs = true) (i : Nat)
    (hs : All env (getC cs i).rs) (hlen : env.length = n) : False := by
  have hc := uBAN n cs i h
  revert hs hc
  cases getC cs i with
  | mk rs ws =>
    intro hs hc
    exact uDG1 env n (u2n n) rs ws hs hlen hc


theorem ung (env : List Int) (n : Nat) (cs : List C) (h : ucv n cs = true) (i : Nat)
    (hlen : env.length = n) : ApplyRows env (getC cs i).rs :=
  curryRows env _ (fun hs => uq3 env n cs h i hs hlen)

theorem f1 {x0 : Int} {cs : List C} (h : ucv 1 cs = true) (i : Nat) :
    ApplyRows [x0] (getC cs i).rs :=
  ung [x0] 1 cs h i rfl

theorem f2 {x0 x1 : Int} {cs : List C} (h : ucv 2 cs = true) (i : Nat) :
    ApplyRows [x0, x1] (getC cs i).rs :=
  ung [x0, x1] 2 cs h i rfl

theorem f3 {x0 x1 x2 : Int} {cs : List C} (h : ucv 3 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2] (getC cs i).rs :=
  ung [x0, x1, x2] 3 cs h i rfl

theorem f4 {x0 x1 x2 x3 : Int} {cs : List C} (h : ucv 4 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3] (getC cs i).rs :=
  ung [x0, x1, x2, x3] 4 cs h i rfl

theorem f5 {x0 x1 x2 x3 x4 : Int} {cs : List C} (h : ucv 5 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4] 5 cs h i rfl

theorem f6 {x0 x1 x2 x3 x4 x5 : Int} {cs : List C} (h : ucv 6 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5] 6 cs h i rfl

theorem f7 {x0 x1 x2 x3 x4 x5 x6 : Int} {cs : List C} (h : ucv 7 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6] 7 cs h i rfl

theorem f8 {x0 x1 x2 x3 x4 x5 x6 x7 : Int} {cs : List C} (h : ucv 8 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7] 8 cs h i rfl

theorem f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8 : Int} {cs : List C} (h : ucv 9 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8] 9 cs h i rfl

theorem f10 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Int} {cs : List C} (h : ucv 10 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] 10 cs h i rfl

theorem f11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Int} {cs : List C} (h : ucv 11 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] 11 cs h i rfl

theorem f12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Int} {cs : List C} (h : ucv 12 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] 12 cs h i rfl

theorem f13 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Int} {cs : List C} (h : ucv 13 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] 13 cs h i rfl

theorem f14 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Int} {cs : List C} (h : ucv 14 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] 14 cs h i rfl

theorem f15 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Int} {cs : List C} (h : ucv 15 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] 15 cs h i rfl

theorem f16 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Int} {cs : List C} (h : ucv 16 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 16 cs h i rfl

theorem f17 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : Int} {cs : List C} (h : ucv 17 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] 17 cs h i rfl

theorem f18 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : Int} {cs : List C} (h : ucv 18 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] 18 cs h i rfl

theorem f19 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : Int} {cs : List C} (h : ucv 19 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18] 19 cs h i rfl

theorem f20 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : Int} {cs : List C} (h : ucv 20 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19] 20 cs h i rfl

theorem f21 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : Int} {cs : List C} (h : ucv 21 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] 21 cs h i rfl

theorem f22 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 : Int} {cs : List C} (h : ucv 22 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21] 22 cs h i rfl

theorem f23 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : Int} {cs : List C} (h : ucv 23 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22] 23 cs h i rfl

theorem f24 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : Int} {cs : List C} (h : ucv 24 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23] 24 cs h i rfl

theorem f25 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : Int} {cs : List C} (h : ucv 25 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] 25 cs h i rfl

theorem f26 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : Int} {cs : List C} (h : ucv 26 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] (getC cs i).rs :=
  ung [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] 26 cs h i rfl

end ProximityPrize.SubmissionBinaryLower.ucx
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
theorem uv8 (p q:F[X]) (qn:ι q≠0):
  rationalDerivative (ι p/ι q)=ι (p*q).derivative/(ι q)^2:=by
 rw[uv7 _ _ qn,ufU,ufU,
  derivative_mul,map_add,map_mul,map_mul]
theorem uq2 (x:F) {v:E} (vn:v≠0) (h:ord x v%2=1):
  rationalDerivative v≠0∧ord x (rationalDerivative v)=ord x v-1:=by
 obtain ⟨p,q,qreg,repr⟩:=IsFractionRing.div_surjective F[X] v
 have qn:=nonZeroDivisors.ne_zero qreg
 have pn:p≠0:=fun z=> vn (by rw[← repr,z,map_zero,zero_div])
 have nz (p:F[X]) (pn:p≠0):ι p≠0:=fun z=> pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have or:=uAV0 (x:=x) pn qn repr.symm
 rw[or] at h
 have hm:(p*q).rootMultiplicity x%2=1:=by
  rw[rootMultiplicity_mul (mul_ne_zero pn qn)]
  omega
 obtain ⟨nzD,ordD⟩:=(u4G x (p*q) (mul_ne_zero pn qn)).1 hm
 have rationalD:rationalDerivative v=ι (p*q).derivative/(ι q)^2:=by
  rw[← repr,uv8 _ _ (nz _ qn)]
 refine ⟨rationalD ▸ div_ne_zero (nz _ nzD) (pow_ne_zero 2 (nz _ qn)),?_⟩
 rw[rationalD,ord_div x (nz _ nzD) (pow_ne_zero 2 (nz _ qn))]
 rw[ord_pow _ (nz _ qn),ord_algebraMap,ord_algebraMap,or,ordD,rootMultiplicity_mul (mul_ne_zero pn qn)]
 omega
theorem ugV (x:F) {v:E} (vn:v≠0) (dn:rationalDerivative v≠0):
  ord x v-ord x v%2≤ ord x (rationalDerivative v):=by
 obtain ⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] v
 have qne:=nonZeroDivisors.ne_zero qn
 have pne:p≠0:=fun z=> vn (by rw[← repr,z,map_zero,zero_div])
 have nz (f:F[X]) (hn:f≠0):ι f≠0:=fun z=> hn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have dp:(p*q).derivative≠0:=fun z=> dn (by
  rw[← repr,uv8 _ _ (nz _ qne),z,map_zero,zero_div])
 have d:=(uAc0 x (p*q) (mul_ne_zero pne qne) dp).1
 rw[rootMultiplicity_mul (mul_ne_zero pne qne)] at d
 rw[← repr,uv8 _ _ (nz _ qne),ord_div x (nz _ dp) (pow_ne_zero 2 (nz _ qne)),
  ord_pow x (nz _ qne),ord_algebraMap,ord_algebraMap,uo4 _ pne qne]
 omega
theorem uhJ (v:E):rationalDerivative (v^2)=0:=by
 rw[pow_two,ugO,mul_comm (rationalDerivative v) v]
 exact CharTwo.add_self_eq_zero _
theorem u5L (v:E):rationalDerivative (v^4)=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,uhJ]
theorem uDF8 (v:E):rationalDerivative (v^3)=v^2*rationalDerivative v:=by
 rw[show (3:ℕ)=2+1 by decide,pow_add,pow_one,ugO,uhJ,zero_mul,zero_add]
theorem u8Q (x:F) (p q:F[X]) (qne:q≠0)
  (flat:q.derivative=0) (n:ℕ) (divides:(X-C x)^n*q∣p.derivative):
  rationalDerivative (ι p/ι q)=0∨(n:ℤ)≤ ord x (rationalDerivative (ι p/ι q)):=by
 have qn:ι q≠0:=fun z=> qne ((IsFractionRing.injective F[X] E) (by simpa using z))
 have d:rationalDerivative (ι p/ι q)=ι p.derivative/ι q:=by
  rw[uv7 _ _ qn,ufU,ufU,flat,
   map_zero,mul_zero,add_zero]
  field_simp
 by_cases pn:p.derivative=0
 ·exact Or.inl (by rw[d,pn,map_zero,zero_div])
 refine Or.inr ?_
 obtain ⟨U,hU⟩:=divides
 have Un:U≠0:=fun z=> pn (by rw[hU,z,mul_zero])
 have h:=congrArg (Polynomial.rootMultiplicity x) hU
 have zn:=pow_ne_zero n (X_sub_C_ne_zero x)
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero zn qne) Un),
  rootMultiplicity_mul (mul_ne_zero zn qne),rootMultiplicity_X_sub_C_pow] at h
 rw[d,uo4 x pn qne]
 omega
omit [PerfectRing F 2] in
theorem u2Z (x:F) {a b c:E} (an:a≠0) (bn:b≠0) (cn:c≠0)
  (h₁:ord x a<ord x b) (h₂:ord x a<ord x c):ord x (a+b+c)=ord x a:=by
 rw[add_assoc]
 by_cases z:b+c=0
 ·rw[z,add_zero]
 have h:=ulG x bn cn z
 exact (uiJ x an z (by omega)).2
end
section
set_option maxRecDepth 4200
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
open Polynomial
local notation "E" => FractionRing F[X]
omit [PerfectRing F 2] in
private theorem uAZ2 (a b c V M d e R:E) (dn:d≠0) (rn:R≠0)
  (eq:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8):
  c=a*R^4*(((V+M*e^2*R/d^2)/R)^4+M^3)+b*V^2:=by
 rw[eq,div_pow,show (V+M*e^2*R/d^2)^4=V^4+(M*e^2*R/d^2)^4 from
  add_pow_char_pow V (M*e^2*R/d^2) 2 2]
 field_simp
 ring
theorem uAul (x:F) (U M lam:E) (mn:M≠0) (ln:lam≠0)
  (mo:ord x M=0) (lo:ord x lam=0) (md:rationalDerivative M=lam):
  U^4+M^3≠0∧ord x (U^4+M^3)≤1:=by
 have e:rationalDerivative (U^4+M^3)=M^2*lam:=by
  rw[ufR,u5L,uDF8,md,zero_add]
 have dn:rationalDerivative (U^4+M^3)≠0:=e ▸ mul_ne_zero (pow_ne_zero 2 mn) ln
 have n:U^4+M^3≠0:=by
  intro z
  apply dn
  rw[z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have h:=ugV x n dn
 rw[e,ord_mul _ (pow_ne_zero 2 mn) ln,ord_pow _ mn,mo,lo] at h
 exact ⟨n,by omega⟩
omit [CharP F 2] [PerfectRing F 2] in
private theorem uBAV (x:F) (U M:E) (mn:M≠0) (mo:ord x M=1):
  U^4+M^3≠0∧ord x (U^4+M^3)≤3:=by
 have m:ord x (M^3)=3:=by rw[ord_pow _ mn,mo];norm_num
 by_cases un:U=0
 ·simpa only [un,zero_pow (by decide:4≠0),zero_add,m] using
   (show M^3≠0∧(3:ℤ)≤3 from ⟨pow_ne_zero 3 mn,le_rfl⟩)
 have u:=ord_pow x un 4
 by_cases h:ord x (U^4)< ord x (M^3)
 ·obtain ⟨n,e⟩:=uiJ x (pow_ne_zero 4 un) (pow_ne_zero 3 mn) h
  exact ⟨n,by omega⟩
 ·have lt:ord x (M^3)< ord x (U^4):=by omega
  obtain ⟨n,e⟩:=uiJ x (pow_ne_zero 3 mn) (pow_ne_zero 4 un) lt
  rw[add_comm] at n e
  exact ⟨n,by omega⟩
omit [CharP F 2] [PerfectRing F 2] in
private theorem uAjP (x:F) (U M:E) (un:U≠0) (mn:M≠0)
  (mo:ord x M=1):ord x (U^4+M^3)=min (4*ord x U) 3:=by
 have m:ord x (M^3)=3:=by rw[ord_pow _ mn,mo];norm_num
 have u:ord x (U^4)=4*ord x U:=by rw[ord_pow _ un];norm_num
 by_cases h:4*ord x U<3
 ·have lt:ord x (U^4)< ord x (M^3):=by omega
  rw[(uiJ x (pow_ne_zero 4 un) (pow_ne_zero 3 mn) lt).2,u,min_eq_left h.le]
 ·have lt:ord x (M^3)< ord x (U^4):=by omega
  rw[add_comm,(uiJ x (pow_ne_zero 3 mn) (pow_ne_zero 4 un) lt).2,m,min_eq_right (by omega)]
omit [CharP F 2] [PerfectRing F 2] in
private theorem uAXo (x:F) (a b c:E) (an:a≠0) (bn:b≠0)
  (sum:c=a+b) (low:ord x a< ord x c):ord x a=ord x b:=by
 by_contra! h
 rcases lt_or_gt_of_ne h with ls|ls
 ·have e:=(uiJ x an bn ls).2
  rw[←sum] at e
  omega
 ·have e:=(uiJ x bn an ls).2
  rw[add_comm,←sum] at e
  omega
theorem uBVB (x:F) (a b c V M d e R lam:E) (yn τ:ℤ)
  (an:a≠0) (bn:b≠0) (vn:V≠0) (Mn:M≠0) (dn:d≠0) (rn:R≠0) (ln:lam≠0)
  (Munit:ord x M=0) (lunit:ord x lam=0) (md:rationalDerivative M=lam)
  (bo:0≤ ord x b) (co:0≤ ord x c) (pole:ord x R<0)
  (rshape:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)
  (wr:5*(-ord x V)≤ ord x a+ord x b-yn+8*τ)
  (parity:(ord x a+ord x b-yn)%2=0) (ynBound:0≤ yn∧yn≤1):
  3*(-ord x R)≤ ord x a∨20*(-ord x R)+3*ord x b-3*yn≤7*ord x a+16*τ:=by
 let U:=(V+M*e^2*R/d^2)/R
 let Xi:=U^4+M^3
 obtain ⟨zn,zo⟩:=uAul x U M lam Mn ln Munit lunit md
 change Xi≠0 at zn
 change ord x Xi≤1 at zo
 have form:c=a*R^4*Xi+b*V^2:=uAZ2 a b c V M d e R dn rn rshape
 have aXi:ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi:=by
  rw[ord_mul _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,ord_mul _ an (pow_ne_zero 4 rn),ord_pow _ rn]
  ring
 have bV:ord x (b*V^2)=ord x b+2*ord x V:=by rw[ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn];ring
 by_cases large:3*(-ord x R)≤ ord x a
 ·exact Or.inl large
 have low:ord x (a*R^4*Xi)< ord x c:=by rw[aXi];omega
 have tie:=uAXo x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
  (mul_ne_zero bn (pow_ne_zero 2 vn)) form low
 rw[aXi,bV] at tie
 have bill:20*(-ord x R)≤7*ord x a-3*ord x b+5*ord x Xi-2*yn+16*τ:=by omega
 by_cases yy:yn=0
 ·have xiEven:ord x Xi%2=0:=by omega
  exact Or.inr (by omega)
 ·exact Or.inr (by omega)
theorem uBVF (pole leading:ℤ) (pos:0< pole) (row:20*pole≤7*leading+3):
  11*pole≤4*leading:=by
 by_cases large:4≤ pole
 ·omega
 have h:pole=1∨pole=2∨pole=3:=by omega
 rcases h with h|h|h<;>rw[h] at row ⊢<;>omega
omit [PerfectRing F 2] in
theorem uAZ1 (x:F) (a b c V M d e R:E) (c₀ e₀:ℤ)
  (an:a≠0) (bn:b≠0) (vn:V≠0) (Mn:M≠0) (dn:d≠0) (rn:R≠0)
  (Mon:ord x M=1) (co:c₀≤ ord x c)
  (form:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)
  (wr:5*(-ord x V)+e₀≤ ord x a+ord x b-1):
  4*(-ord x R)+c₀-3≤ ord x a ∨
   20*(-ord x R)≤7*ord x a-3*(ord x b-1)+10-2*e₀:=by
 let U:=(V+M*e^2*R/d^2)/R
 let Xi:=U^4+M^3
 obtain ⟨zn,zo⟩:=uBAV x U M Mn Mon
 change Xi≠0 at zn
 change ord x Xi≤3 at zo
 have C:c=a*R^4*Xi+b*V^2:=uAZ2 a b c V M d e R dn rn form
 have aXi:ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi:=by
  rw[ord_mul _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,ord_mul _ an (pow_ne_zero 4 rn),ord_pow _ rn]
  ring
 have bV:ord x (b*V^2)=ord x b+2*ord x V:=by rw[ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn];ring
 by_cases high:c₀≤ ord x (a*R^4*Xi)
 ·rw[aXi] at high
  exact Or.inl (by omega)
 have low:ord x (a*R^4*Xi)< ord x c:=by omega
 have tie:=uAXo x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
  (mul_ne_zero bn (pow_ne_zero 2 vn)) C low
 rw[aXi,bV] at tie
 exact Or.inr (by omega)
def BetaNodeRootOrder (a H ρ τ m c₀:ℤ):Prop:=
 ∃ F₀:ℤ,
  ((-m-ρ<1-2*τ∧F₀=a-4*m) ∨
   (1-2*τ< -m-ρ∧F₀=a+4+4*ρ-8*τ) ∨
   (-m-ρ=1-2*τ∧a+4+4*ρ-8*τ≤ F₀∧F₀≤ a+4*ρ+3)) ∧
  ((c₀≤ F₀∧c₀≤1+H-2*m)∨F₀=1+H-2*m)
omit [PerfectRing F 2] in
theorem uBVE (x:F) (a b c V M d e R:E) (c₀:ℤ)
  (an:a≠0) (bn:b≠0) (vn:V≠0) (Mn:M≠0) (dn:d≠0) (en:e≠0) (rn:R≠0)
  (Mon:ord x M=1) (eUnit:ord x e=0) (dr:0< ord x d) (co:c₀≤ ord x c)
  (form:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8):
  BetaNodeRootOrder (ord x a) (ord x b-1) (ord x R) (ord x d) (-ord x V) c₀:=by
 let U₁:=V/R
 let U₂:=M*e^2/d^2
 let U:=(V+M*e^2*R/d^2)/R
 let Xi:=U^4+M^3
 have Ueq:U=U₁+U₂:=by unfold U U₁ U₂;field_simp
 have u₁n:U₁≠0:=div_ne_zero vn rn
 have u₂n:U₂≠0:=div_ne_zero (mul_ne_zero Mn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn)
 have u₁:ord x U₁=ord x V-ord x R:=ord_div x vn rn
 have u₂:ord x U₂=1-2*ord x d:=by
  unfold U₂
  rw[ord_div _ (mul_ne_zero Mn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn),
   ord_mul _ Mn (pow_ne_zero 2 en),ord_pow _ en,ord_pow _ dn,Mon,eUnit]
  ring
 obtain ⟨zn,zo⟩:=uBAV x U M Mn Mon
 change Xi≠0 at zn
 change ord x Xi≤3 at zo
 have sum:c=a*R^4*Xi+b*V^2:=uAZ2 a b c V M d e R dn rn form
 have FOrd:ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi:=by
  rw[ord_mul _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,ord_mul _ an (pow_ne_zero 4 rn),ord_pow _ rn]
  ring
 have BOrd:ord x (b*V^2)=ord x b+2*ord x V:=by rw[ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn];ring
 refine ⟨ord x (a*R^4*Xi),?_,?_⟩
 ·rcases lt_trichotomy (ord x U₁) (ord x U₂) with h|h|h
  ·obtain ⟨n,e⟩:=uiJ x u₁n u₂n h
   have Un:U≠0:=Ueq.symm ▸ n
   have small:4*ord x U≤3:=by rw[Ueq,e];omega
   have xi:ord x Xi=4*ord x U:=by
    unfold Xi
    rw[uAjP x U M Un Mn Mon,min_eq_left small]
   rw[FOrd,xi,Ueq,e]
   exact Or.inl ⟨by omega,by omega⟩
  ·have lo:4*(1-2*ord x d)≤ ord x Xi:=by
    by_cases u:U=0
    ·unfold Xi
     rw[u,zero_pow (by decide:4≠0),zero_add,ord_pow _ Mn,Mon]
     omega
    have r:min (ord x U₁) (ord x U₂)≤ ord x U:=
     Ueq.symm ▸ ulG x u₁n u₂n (Ueq ▸ u)
    unfold Xi
    rw[uAjP x U M u Mn Mon]
    omega
   rw[FOrd]
   exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
  ·obtain ⟨n,e⟩:=uiJ x u₂n u₁n h
   rw[add_comm] at n e
   have Un:U≠0:=Ueq.symm ▸ n
   have small:4*ord x U≤3:=by rw[Ueq,e];omega
   have xi:ord x Xi=4*ord x U:=by
    unfold Xi
    rw[uAjP x U M Un Mn Mon,min_eq_left small]
   rw[FOrd,xi,Ueq,e]
   exact Or.inr (Or.inl ⟨by omega,by omega⟩)
 ·by_cases hi:c₀≤ ord x (a*R^4*Xi)
  ·by_cases hj:c₀≤1+(ord x b-1)-2*(-ord x V)
   ·exact Or.inl ⟨hi,hj⟩
   have low:ord x (b*V^2)< ord x c:=by rw[BOrd];omega
   have swap:c=b*V^2+a*R^4*Xi:=sum.trans (add_comm _ _)
   have tie:=uAXo x _ _ _ (mul_ne_zero bn (pow_ne_zero 2 vn))
    (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn) swap low
   rw[BOrd] at tie
   omega
  ·have low:ord x (a*R^4*Xi)< ord x c:=by omega
   have tie:=uAXo x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
    (mul_ne_zero bn (pow_ne_zero 2 vn)) sum low
   rw[BOrd] at tie
   exact Or.inr (by omega)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
