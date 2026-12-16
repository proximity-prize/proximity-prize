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
def plan : Shape := ⟨2978,4145,900,491000⟩
def box : Fin 2 → ℕ := ![431000,60000]
def area : ℕ := 431001 * 60001
def budget : ℕ := 909500000
def bill (d e k i:ℕ) : ℕ :=
  if i<k then 60001+d*900-2*d*i-e*(k-i)
  else if i=k then (60001-d*i)*(901-i) else 0
def high (d e k:ℕ) : ℕ := ∑ i ∈ range (60000 / d+1), bill d e k i
def tailBill (d e k t:ℕ) : ℕ :=
  ∑ i ∈ Ico t (60000 / d+1), bill d e k i
def low (c r a l k:ℕ) : ℕ :=
  let t:=k-r
  (431001-a*t)*(60001-l*t)*(∑ i ∈ range (901-t), (4146-c*t-i))
def twin (k:ℕ) : ℕ :=
  ∑ i ∈ range 901, if k ≤ i / 2 + 28 then 4146-i else 0

def e0 (d:ℕ) : ℕ := cond (Nat.ble (2*d) 2100) 2100 (2*d)
def sqTop (d e l:ℕ) : ℕ :=
   let b:=60001+900*d
   (l+1)*(3*b*b+2*d*d*l*(2*l+1))+e*(6*60001*901*l+d*l*(l+1)*(2*l+1))
def sqPaid (d e l:ℕ) : ℕ :=
   let b:=60001+900*d
   (l+1)*(6*d*b*l)+e*(3*(60001+901*d)*l*(l+1))

def safeQ (d:ℕ) : Bool :=
  let e:=e0 d
  let l:=60000/d
  Nat.ble (sqTop d e l) (sqPaid d e l + 6*e*13890000000)
def safeAll : ℕ → Bool
 | 0 => safeQ 160
 | n+1 => cond (safeQ (161+n)) (safeAll n) false

private theorem tested (d:ℕ) (lo:160≤d) (hi:d≤6000) :
    sqTop d (e0 d) (60000 / d) ≤ sqPaid d (e0 d) (60000 / d) + 6*(e0 d)*13890000000 := by
  have aux (n:ℕ) (ok:safeAll n=true) (cap:d≤160+n) : safeQ d=true := by
    induction n with
    | zero => rw [show d=160 by omega];exact ok
    | succ n ih =>
      rw [safeAll] at ok
      cases h:safeQ (161+n) <;> simp [h] at ok
      by_cases last:d=161+n
      · rw [last];assumption
      exact ih ok (by omega)
  have yes : safeAll 5840 = true := by decide +kernel
  exact Nat.ble_eq.mp (aux 5840 yes (by omega))

def term (d e i:ℕ) : ℕ :=
  3*(60001+900*d-2*d*i)^2 + (if i=0 then 0 else 6*e*(60001-d*i)*(901-i))

theorem maxLevel {d:ℕ} (p:160≤d) : 60000 / d ≤ 562 := by
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul (by omega)]
  omega

private theorem telescopes (d e:ℕ) (p:160≤d) (l:ℕ) (cap:l≤60000 / d) :
    (∑ i∈range (l+1), term d e i)+sqPaid d e l=sqTop d e l := by
  induction l with
  | zero => simp [term,sqPaid,sqTop];ring
  | succ l ih =>
    have deg:d*(l+1)≤60000:=by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp cap
    have short:l+1≤901 := le_trans cap ((maxLevel p).trans (by decide))
    have top:2*d*(l+1)≤60001+900*d:=by
      have:=Nat.mul_le_mul_right d ((cap.trans (maxLevel p)))
      nlinarith
    rw [sum_range_succ]
    have prev:=ih (by omega)
    rw [term,if_neg (by omega)]
    unfold sqTop sqPaid at *
    dsimp only at *
    zify [deg,short,top,show d*(l+1)≤60001 by omega] at prev ⊢
    linear_combination prev

theorem terms_bound (d:ℕ) (p:160≤d) (hi:d≤6000) :
    ∑ i∈ range (60000 / d+1), term d (e0 d) i ≤ 6*(e0 d)*13890000000 := by
  have eq:=telescopes d (e0 d) p _ le_rfl
  have bound:=tested d p hi
  omega

end Research6966.AxisWitness89
end

