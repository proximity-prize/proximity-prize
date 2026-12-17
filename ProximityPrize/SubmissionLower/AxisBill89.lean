import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank
import ProximityPrize.SubmissionLower.Mix87OctCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}

def envelope : Shape := ⟨2978,4145,900,491000⟩
def plan : Shape := ⟨2980,4145,900,491000⟩
def box : Fin 2 → ℕ := ![454500,36500]
def area : ℕ := 454501 * 36501
def budget : ℕ := 835500000
def bill (d e k i:ℕ) : ℕ :=
  if i<k then 36501+d*900-2*d*i-e*(k-i)
  else if i=k then (36501-d*i)*(901-i) else 0
def high (d e k:ℕ) : ℕ := ∑ i ∈ range (36500 / d+1), bill d e k i
def tailBill (d e k t:ℕ) : ℕ :=
  ∑ i ∈ Ico t (36500 / d+1), bill d e k i
def low (c r a l k:ℕ) : ℕ :=
  let t:=k-r
  (454501-a*t)*(36501-l*t)*(∑ i ∈ range (901-t), (4146-c*t-i))
def twin (k:ℕ) : ℕ :=
  ∑ i ∈ range 901, if k ≤ i / 2 + 35 then 4146-i else 0

def e0 (d:ℕ) : ℕ := cond (Nat.ble (2*d) 1370) 1370 (2*d)
def sqTop (d e l:ℕ) : ℕ :=
   let b:=36501+900*d
   (l+1)*(3*b*b+2*d*d*l*(2*l+1))+e*(6*36501*901*l+d*l*(l+1)*(2*l+1))
def sqPaid (d e l:ℕ) : ℕ :=
   let b:=36501+900*d
   (l+1)*(6*d*b*l)+e*(3*(36501+901*d)*l*(l+1))

def safeQ (d:ℕ) : Bool :=
  let e:=e0 d
  let l:=36500/d
  Nat.ble (sqTop d e l) (sqPaid d e l + 6*e*7300000000)
def safeAll : ℕ → Bool
 | 0 => safeQ 78
 | n+1 => cond (safeQ (79+n)) (safeAll n) false

theorem certified93 (d:ℕ) (lo:78≤d) (hi:d≤514) : safeQ d=true := by
  have aux (n:ℕ) (ok:safeAll n=true) (cap:d≤78+n) : safeQ d=true := by
    induction n with
    | zero => rw [show d=78 by omega];exact ok
    | succ n ih =>
      rw [safeAll] at ok
      cases h:safeQ (79+n) <;> simp [h] at ok
      by_cases last:d=79+n
      · rw [last];assumption
      exact ih ok (by omega)
  have yes : safeAll 436 = true := by decide +kernel
  exact aux 436 yes (by omega)

def term (d e i:ℕ) : ℕ :=
  3*(36501+900*d-2*d*i)^2 + (if i=0 then 0 else 6*e*(36501-d*i)*(901-i))

theorem maxLevel {d:ℕ} (p:78≤d) : 36500 / d ≤ 467 := by
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul (by omega)]
  omega

private theorem telescopes (d e:ℕ) (p:78≤d) (l:ℕ) (cap:l≤36500 / d) :
    (∑ i∈range (l+1), term d e i)+sqPaid d e l=sqTop d e l := by
  induction l with
  | zero => simp [term,sqPaid,sqTop];ring
  | succ l ih =>
    have deg:d*(l+1)≤36500:=by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp cap
    have short:l+1≤901 := le_trans cap ((maxLevel p).trans (by decide))
    have top:2*d*(l+1)≤36501+900*d:=by
      have:=Nat.mul_le_mul_right d ((cap.trans (maxLevel p)))
      nlinarith
    rw [sum_range_succ]
    have prev:=ih (by omega)
    rw [term,if_neg (by omega)]
    unfold sqTop sqPaid at *
    dsimp only at *
    zify [deg,short,top,show d*(l+1)≤36501 by omega] at prev ⊢
    linear_combination prev

theorem terms_bound (d:ℕ) (p:78≤d) (hi:d≤514) :
    ∑ i∈ range (36500 / d+1), term d (e0 d) i ≤ 6*(e0 d)*7300000000 := by
  have eq:=telescopes d (e0 d) p _ le_rfl
  have h:=certified93 d p hi
  simp only [safeQ,Nat.ble_eq] at h
  have bound:=h
  omega

end Research6966.AxisWitness89
end

