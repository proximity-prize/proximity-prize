import ProximityPrize.SubmissionLower.Bound86
import ProximityPrize.SubmissionLower.DuoBudget

/- Numeric prices of chart and exhausted quotient rows. -/
set_option autoImplicit false
namespace Duo
open TaperDebit

def guardSpans : List ℕ :=
  [31696,31184,30672,30160,29648,29136,28624,28112,27600]
def paidSpans (d a : ℕ) := guardSpans.filter fun t => decide (d+a < t)
def chartBill (d y z u v a c f : ℕ) : ℕ :=
  let x := 32160-d
  let U := max u (c/2)
  let V := max v ((c+f)/2)
  Koala6979.Proof07.Prefix.rectFast x y z - one x y z U - two x y z V -
    debit d y z U V (paidSpans d a) 32161 - Koala6979.Proof07.Prefix.rectFast a c f

def chartCost (d y u v B J «Z» : ℕ) : ℕ :=
  let x := 32160-d
  let z := v/2
  if x ≤ B ∧ y ≤ J ∧ z ≤ «Z» then 0 else
  chartBill d y z u v (min x B) (min (min x B) (min y J)) (min z «Z»)

def exhaustedLoss (x y z u v i : ℕ) : ℕ :=
  if y ≤ x ∧ 0 < i then
    let l:=min (min (i-1) z) (min (y/3) (min u (v/2)))
    (x-y+1)*(y-3*l+1)*((l+2)*(l+1)/2)
  else 0

def exhaustedCost (d y u v i : ℕ) : ℕ :=
  let x := 32160-d
  let z := v/2
  if x < i ∨ y < 2*i then 0 else
  Koala6979.Proof07.Prefix.rectFast x y z - one x y z u - two x y z v - exhaustedLoss x y z u v i

def guardCost (b j d «X» «Y» «Z» i : ℕ) : ℕ :=
  let y := 13920-i*j
  let v := 7679-2*i
  let u := max (6049-i) (y-v-1)
  if «Z» = 0 then exhaustedCost (i*b) y u v i else
  let c := Koala6979.Part41.box86 ⟨«X»,«Y»,«Z»⟩ (i+d-3)
  chartCost (i*b) y u v c.b c.j c.t

def guardTest (b j d «X» «Y» «Z» n : ℕ) : Bool :=
  decide ((32160 < (n+1)*b ∨ 13920 < (n+1)*j) ∧
    d*Duo.count + running (guardCost b j d «X» «Y» «Z») n < Duo.bound)
end Duo
