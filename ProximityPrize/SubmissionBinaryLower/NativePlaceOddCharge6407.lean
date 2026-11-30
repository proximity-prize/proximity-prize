import Mathlib.Algebra.Order.Ring.Int
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false

inductive OddChargeSite
  | exterior | zero | tangent | finite | regularTwo | exceptionalTwo | three

namespace OddChargeSite

def isNode : OddChargeSite → ℤ
  | exterior => 0
  | _ => 1

def contact : OddChargeSite → ℤ
  | exterior | zero => 0
  | tangent | finite => 1
  | regularTwo | exceptionalTwo => 2
  | three => 3

def base : OddChargeSite → ℤ
  | exterior | zero => 0
  | tangent | finite => 1
  | regularTwo | exceptionalTwo => 11
  | three => 29

def allowance : OddChargeSite → ℤ
  | exterior | regularTwo => 0
  | zero | three => 20
  | tangent => -4
  | finite => 12
  | exceptionalTwo => 16

def content (site : OddChargeSite) (a b c : ℤ) : ℤ :=
  match site with
  | exterior => if 0 < a ∧ 0 < b ∧ 0 < c then 10 else 0
  | _ => 0

def fibre (site : OddChargeSite) (a b c : ℤ) : Prop :=
  match site with
  | exterior | zero => True
  | tangent => (a = 0 ∨ b = 0) ∧ 2 ≤ c
  | finite | exceptionalTwo => 1 ≤ a ∧ 1 ≤ b
  | regularTwo => a = 0
  | three => a = 1

end OddChargeSite

def orderTriangle (a b c : ℤ) : Prop := min a b ≤ c ∧ min a c ≤ b ∧ min b c ≤ a

def derivativeOrd (u du : ℤ) : Prop :=
  u - u % 2 ≤ du ∧ (u % 2 = 1 → du = u - 1)

private theorem exterior1B (q j R res : ℤ) (j_eq : j=1+2*R)
    (resultant : res=10*j-2*q) (dq : 2*q=0) (base : 0≤res) : 10≤res := by omega

private theorem exterior1C (b q p V j R v res : ℤ)
    (j_eq : j=1+2*R) (v_eq : v=p-q)
    (tri : min 0 (1+4*V) ≤ b+2*v) (resultant : res=b+10*j-2*q)
    (dq : derivativeOrd (1+b) (2*q)) (dp : p=0) (cp : 0≤2*p+V)
    (base : 0≤res) : 10≤res := by
  unfold derivativeOrd at dq
  omega

private theorem exterior3B (c q p r V j v res : ℤ) (cn : 0≤c) (rn : 0≤r)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ j)
    (t₁ : min (3+4*V) (2*v) ≤ c) (t₂ : min c (3+4*V) ≤ 2*v)
    (resultant : res=10*j-2*q) (dq : 2≤2*q)
    (dp : 3+c-(3+c)%2≤2*p) (dr : derivativeOrd c (2*r))
    (cr : 0≤2*r+V) : 3≤res := by
  unfold derivativeOrd at dr
  omega

private theorem exterior3C (b q p r V j v res : ℤ) (bn : 0≤b) (rn : 0≤r)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ j) (t : min 0 (3+4*V) ≤ b+2*v)
    (resultant : res=b+10*j-2*q) (dq : 3+b-(3+b)%2≤2*q) (dp : 2≤2*p)
    (cp : 0≤2*p+V) : 3≤res := by omega

private theorem tangent_charge (b c q p r V j v res : ℤ) (bn : 0≤b) (qn : 0≤q) (cn : 2≤c)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ 1+j) (t : min c (4*V) ≤ b+2*v)
    (resultant : res=b+10+10*j-2*q) (dp : c-c%2≤2*p) (dr : b+c-(b+c)%2≤2*r)
    (cp : 2≤2*p+V) : 3≤res := by omega

private theorem tangent_leading3_charge (c q p r V j v res : ℤ) (cn : 2≤c)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ 1+j) (t : min c (3+4*V) ≤ 2*v)
    (resultant : res=10+10*j-2*q) (dq : 2≤2*q) (cr : 2≤2*r+V) : 6≤res := by omega

private theorem exception_charge (b c q p r V j v res : ℤ) (bn : 1≤b) (cn : 3≤c)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ 1+j)
    (t₁ : min c (b+2*v) ≤ 1+4*V) (t₂ : min c (1+4*V) ≤ b+2*v)
    (resultant : res=b+10+10*j-2*q) (dq : 1+b-(1+b)%2≤2*q)
    (dp : 1+c-(1+c)%2≤2*p) (dr : b+c-(b+c)%2≤2*r)
    (cp : min 5 c ≤ 2*p+V) (cr : min (b+4) (c+2) ≤ 2*r+V) : 13≤res := by omega

set_option maxHeartbeats 1700000 in
/-- Local comparison for the 27-fold bound. All coefficient and Wronskian
orders are finite, so this statement has no convention concerning zero inputs. -/
theorem odd_leading_charge (site : OddChargeSite) (a b c q p r V R v₀ res j : ℤ)
    (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c) (qn : 0 ≤ q) (pn : 0 ≤ p) (rn : 0 ≤ r)
    (j_eq : j = a+2*R) (r_eq : r = q+2*V) (v_eq : v₀ = p-q)
    (triK : orderTriangle (q+V) p (site.isNode+j))
    (triC : orderTriangle c (a+4*V) (b+2*v₀))
    (resultant : res = b+10*site.isNode+10*j-2*q)
    (resultant_content : 5*min a (min b c) ≤ res)
    (dq : derivativeOrd (a+b) (2*q)) (dp : derivativeOrd (a+c) (2*p))
    (dr : derivativeOrd (b+c) (2*r))
    (cp : min (a+2*site.contact) (c+max 0 (2*site.contact-4)) ≤ 2*p+V)
    (cr : min (b+2*site.contact) (c+max 0 (2*site.contact-2)) ≤ 2*r+V)
    (horizontalC : 2*site.contact - 1 ≤ c) (horizontalB : 2*site.contact - 3 ≤ b)
    (fibre : site.fibre a b c) (base : site.base ≤ res) :
    27*(a%2) ≤ 7*a+2*(res-site.base)+site.content a b c+site.allowance := by
  cases site <;> simp only [OddChargeSite.isNode, OddChargeSite.contact, OddChargeSite.base,
    OddChargeSite.allowance, OddChargeSite.content, OddChargeSite.fibre, orderTriangle] at *
  case exterior =>
    have k : min (q+V) p ≤ j := by simpa using triK.1
    have cpos : 0 ≤ (if 0<a ∧ 0<b ∧ 0<c then (10:ℤ) else 0) := by split <;> omega
    by_cases a₁ : a = 1
    · subst a
      by_cases b₀ : b = 0
      · subst b
        have d : 2*q=0 := dq.2 (by decide)
        have h := exterior1B q j R res j_eq (by omega) d base
        omega
      by_cases c₀ : c = 0
      · subst c
        have d : p=0 := by have := dp.2 (by decide); omega
        have cp₀ : 0≤2*p+V := by simpa using cp
        have h := exterior1C b q p V j R v₀ res j_eq v_eq triC.1 (by omega) dq d cp₀ base
        omega
      have hbc : 0 < (1:ℤ) ∧ 0 < b ∧ 0 < c := by omega
      rw [if_pos hbc]
      have h : 5 ≤ res := by omega
      omega
    by_cases a₃ : a = 3
    · subst a
      by_cases b₀ : b = 0
      · subst b
        have d : 2≤2*q := by have := dq.1; omega
        have cr₀ : 0≤2*r+V := by omega
        have h := exterior3B c q p r V j v₀ res cn rn r_eq v_eq k
          (by simpa using triC.2.2) (by simpa using triC.1) (by omega) d dp.1
          (by simpa using dr) cr₀
        omega
      by_cases c₀ : c = 0
      · subst c
        have d : 2≤2*p := by have := dp.1; omega
        have cp₀ : 0≤2*p+V := by simpa using cp
        have h := exterior3C b q p r V j v₀ res bn rn r_eq v_eq k triC.1
          (by omega) dq.1 d cp₀
        omega
      have hbc : 0 < (3:ℤ) ∧ 0 < b ∧ 0 < c := by omega
      rw [if_pos hbc]
      omega
    clear triK triC dq dp dr cp cr resultant_content
    omega
  case zero =>
    clear triK triC dq dp dr cp cr resultant_content
    omega
  case tangent =>
    obtain ⟨ha | hb, hc⟩ := fibre
    · subst a
      have cp₂ : 2≤2*p+V := by omega
      have d := tangent_charge b c q p r V j v₀ res bn qn hc r_eq v_eq (by simpa using triK.1)
        (by simpa using triC.1) (by omega) (by simpa using dp.1) dr.1 cp₂
      omega
    · subst b
      by_cases ha : a=1
      · subst a
        have d : 2*q=0 := dq.2 (by decide)
        omega
      by_cases h3 : a=3
      · subst a
        have dq' : 2≤2*q := by have := dq.1; omega
        have cr' : 2≤2*r+V := by omega
        have d := tangent_leading3_charge c q p r V j v₀ res hc r_eq v_eq
          (by simpa using triK.1) (by simpa using triC.1) (by omega) dq' cr'
        omega
      by_cases h0 : a=0
      · subst a
        have cp₂ : 2≤2*p+V := by omega
        have d := tangent_charge 0 c q p r V j v₀ res (by decide) qn hc r_eq v_eq
          (by simpa using triK.1) (by simpa using triC.1) (by omega)
          (by simpa using dp.1) (by simpa using dr.1) cp₂
        omega
      clear triK triC dq dp dr cp cr resultant_content
      omega
  case finite =>
    obtain ⟨ha,hb⟩ := fibre
    clear triK triC dq dp dr cp cr
    omega
  case regularTwo =>
    rw [fibre]
    omega
  case exceptionalTwo =>
    obtain ⟨ha,hb⟩ := fibre
    by_cases a₁ : a=1
    · subst a
      have cpn : min 5 c ≤ 2*p+V := by simpa using cp
      have crn : min (b+4) (c+2) ≤ 2*r+V := by simpa using cr
      have h := exception_charge b c q p r V j v₀ res hb (by omega) r_eq v_eq
        (by simpa using triK.1) triC.2.1 triC.1 (by omega) dq.1 dp.1 dr.1 cpn crn
      omega
    clear triK triC dq dp dr cp cr resultant_content
    omega
  case three =>
    rw [fibre]
    omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
