import ProximityPrize.SubmissionLower.Proof07Single

/-! Exact, constant-size formulas for the counts in Part27. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Koala6979.Proof07
noncomputable section
namespace Prefix
open Finset Part27
open scoped BigOperators

def pairs (y:ℕ):= (y/2+1)*((y+1)/2+1)
def moment (y:ℕ):= ∑ d ∈ range (y/3+1),d*pairs (y-3*d)

theorem count2 (y:ℕ): (∑ c ∈ range (y/2+1),(y-2*c+1)) = pairs y:=by
  have h: (∑ c ∈ range (y/2+1),(y-2*c+1)) + 2*(∑ c ∈ range (y/2+1),c) =
      (y/2+1)*(y+1):=by
    rw [mul_sum,← sum_add_distrib]
    have he (c:ℕ) (hc:c ∈ range (y/2+1)):y-2*c+1+2*c = y+1:=by
      rw [mem_range] at hc
      omega
    rw [sum_congr rfl he,sum_const,card_range,smul_eq_mul]
  have hs (k:ℕ):2*(∑ c ∈ range (k+1),c) = (k+1)*k:=by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,mul_add,ih]
      ring
  rw [hs] at h
  have hh:pairs y + (y/2+1)*(y/2) = (y/2+1)*(y+1):=by
    unfold pairs
    rw [← mul_add,show (y+1)/2+1+y/2 = y+1 by omega]
  omega

private theorem count1 (c d n:ℕ) :
    2*(∑ b ∈ range (n+1),(d+c+b)) = (2*(d+c)+n)*(n+1):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

theorem count3 (y:ℕ) :
    triples y = ∑ d ∈ range (y/3+1),pairs (y-3*d):=by
  unfold triples
  exact sum_congr rfl fun _ _ => count2 _

theorem length_identity (y:ℕ):2*lengths y + moment y = y*triples y:=by
  unfold lengths moment
  rw [count3,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [mem_range] at hd
  rw [← count2,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  rw [mem_range] at hc
  rw [count1,← add_mul,show 2*(d+c)+(y-3*d-2*c)+d = y by omega]

private theorem shift6 (y:ℕ) :
    triples (y+6) = pairs (y+6)+pairs (y+3)+triples y ∧
    moment (y+6) = pairs (y+3)+2*triples y+moment y:=by
  rw [count3,count3 y]
  unfold moment
  have hl: (y+6)/3+1 = 2+(y/3+1):=by omega
  have hs (d:ℕ):y+6-3*(2+d) = y-3*d:=by omega
  have he:y+6-3*1 = y+3:=by omega
  have first_two (u:ℕ → ℕ): (∑ i ∈ range 2,u i) = u 0 + u 1:=by
    rw [sum_range_succ]
    simp
  constructor
  · rw [hl,sum_range_add,first_two]
    simp only [mul_zero,Nat.sub_zero,hs,he]
  · rw [hl,sum_range_add,first_two]
    simp only [mul_zero,zero_mul,one_mul,zero_add,Nat.sub_zero,hs,he]
    simp only [add_mul,sum_add_distrib,← mul_sum,add_assoc]

/- Six times the count and six times the d-moment, with y = 6n+r. -/
def c6 (r n:ℕ):=
  6*(if r < 3 then pairs r else pairs r+pairs (r-3)) +
  n*(33+21*r+3*r*r+n*(63+18*r+36*n))

def d6 (r n:ℕ):=
  (if r < 3 then 0 else 6*pairs (r-3)) +
  n*((match r with | 0 => 0 | 1 => 3 | 2 => 12 | 3 => 33 | 4 => 60 | _ => 99) +
    n*(6+12*r+3*r*r+n*(24+12*r+18*n)))

private theorem pair_shift (n r k:ℕ) :
    pairs (6*n+r+k) = (3*n+(r+k)/2+1)*(3*n+(r+k+1)/2+1):=by
  unfold pairs
  rw [show (6*n+r+k)/2 = 3*n+(r+k)/2 by omega,
    show (6*n+r+k+1)/2 = 3*n+(r+k+1)/2 by omega]

private theorem quasi (r:ℕ) (hr:r < 6) (n:ℕ) :
    6*triples (6*n+r) = c6 r n ∧ 6*moment (6*n+r) = d6 r n:=by
  induction n with
  | zero =>
    rw [mul_zero,zero_add,count3]
    unfold moment
    interval_cases r <;> decide +kernel
  | succ n ih =>
    rw [show 6*(n+1)+r = 6*n+r+6 by ring,(shift6 (6*n+r)).1,(shift6 (6*n+r)).2,
      mul_add 6 _ (triples _),mul_add 6 _ (moment _),ih.1,ih.2,
      mul_add 6 _ (2*triples _),mul_left_comm 6 2,ih.1,pair_shift n r 6,pair_shift n r 3]
    interval_cases r <;> constructor <;> norm_num [c6,d6,pairs] <;> ring

def countFast (y:ℕ):=c6 (y%6) (y/6) / 6
def lenFast (y:ℕ):= (y*countFast y - d6 (y%6) (y/6) / 6)/2

theorem fast_closed (y:ℕ):triples y = countFast y ∧ lengths y = lenFast y:=by
  have h:=quasi (y%6) (Nat.mod_lt _ (by decide)) (y/6)
  rw [Nat.div_add_mod] at h
  have hc:triples y = countFast y:=by unfold countFast; omega
  have hl:=length_identity y
  rw [hc] at hl
  exact ⟨hc,by unfold lenFast; omega⟩

def rectFast (x y z:ℕ):=
  let u:=max x y
  let raw:= (u+1)*countFast y - lenFast y
  if 3*(z+1) ≤ y then
    let v:=y-3*(z+1)
    raw - ((u-z)*countFast v - lenFast v)
  else raw

theorem rect_eq (x y z:ℕ): (rectangle x y z).card = rectFast x y z:=by
  rw [rectangle_card]
  simp only [rectangleCount,rectFast,(fast_closed _).1,(fast_closed _).2]

def simplexFast (x:ℕ):= (x+4)*(x+3)*(x+2)*(x+1)/24

theorem choose_eq (x:ℕ): (x+4).choose 4 = simplexFast x:=by
  have h1:=Nat.choose_succ_right_eq (x+4) 1
  have h2:=Nat.choose_succ_right_eq (x+4) 2
  have h3:=Nat.choose_succ_right_eq (x+4) 3
  rw [Nat.choose_one_right,show x+4-1 = x+3 by omega] at h1
  rw [show x+4-2 = x+2 by omega] at h2
  rw [show x+4-3 = x+1 by omega] at h3
  have he:24*(x+4).choose 4 = (x+4)*(x+3)*(x+2)*(x+1):=by
    nlinarith only [h3,congrArg (fun a:ℕ => a*(x+1)) h2,
      congrArg (fun a:ℕ => a*(x+2)*(x+1)) h1]
  unfold simplexFast
  omega

def perFast (x y z r:ℕ):=
  if x < r ∨ y < 2*r then 0 else
    let loss:=if y ≤ x ∧ 0 < r then
        let l:=min (min z (y/3)) (r-1)
        (x-y+1)*(y-3*l+1)*((l+2)*(l+1)/2)
      else 0
    min sourceSize (min (simplexFast x) (rectFast x y z - loss))

theorem per_eq (x y z r:ℕ):perLayer x y z r = perFast x y z r:=by
  simp only [perLayer,sharpBox,perFast,rect_eq,choose_eq,Nat.choose_two_right,
    show ∀ l:ℕ,l+2-1 = l+1 from fun l => by omega]
  split
  · simp
  split <;> simp

def layerFast (b j i:ℕ):=
  let t:=i * max 1 (j-2*b)
  if 4320 < t then 0 else perFast (32160-i*b) (13920-i*j) (4320-t) (i+7)

/-- Bounded natural recursion keeps the kernel check independent of
the huge literal rectangle finsets. -/
def subtotal (b j n:ℕ):ℕ:=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i s => s + layerFast b j (i+1)) n

theorem prefix_eq (b j n:ℕ):prefixBound b j n = 10*sourceSize + subtotal b j n:=by
  unfold prefixBound
  congr 1
  induction n with
  | zero => simp [subtotal]
  | succ n ih =>
    rw [sum_range_succ,ih]
    change subtotal b j n + layerBound b j (n+1) =
      subtotal b j n + layerFast b j (n+1)
    simp only [layerBound,per_eq,lastCap,lastDebit,totalCap,indexCap,layerFast]

theorem short17:prefixBound 17 9 1077 < mass:=by
  rw [prefix_eq]
  decide +kernel

theorem short23:prefixBound 23 8 1339 < mass:=by
  rw [prefix_eq]
  decide +kernel

theorem short18:prefixBound 18 9 1264 < mass:=by
  rw [prefix_eq]
  decide +kernel

theorem short11:prefixBound 11 10 1158 < mass:=by
  rw [prefix_eq]
  decide +kernel

theorem short12:prefixBound 12 10 1158 < mass:=by
  rw [prefix_eq]
  decide +kernel

end Prefix

open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Part19 (Messages6979)
variable {w:Word} {Γ:Finset K1.K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {E:GenJets}

theorem Retained.crossing (D:Retained hm) (L:Part27.Layers E 17 9 D.T)
    (box: ∀ k,∀ W ∈ L.row k,K1_13.InBox (shape4 W) Part41.bank)
    (hb: (shape4 E).b = 17) (hj: (shape4 E).j = 9) (ht:1 ≤ (shape4 E).t) :
    D.paid.card ≤ 2522406492244601:=
  D.payment_17_9 L box Prefix.short17 hb hj ht

theorem Retained.exhausted (D:Retained hm) {b j:ℕ} (L:Part27.Layers E b j D.T)
    (state: (b = 23 ∧ j = 8) ∨ (b = 18 ∧ j = 9) ∨
      (b = 11 ∧ j = 10) ∨ (b = 12 ∧ j = 10)):D.paid = ∅ :=by
  rcases state with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact D.endpoints L Prefix.short23 (by decide)
  · exact D.endpoints L Prefix.short18 (by decide)
  · exact D.endpoints L Prefix.short11 (by decide)
  · exact D.endpoints L Prefix.short12 (by decide)

end
end Koala6979.Proof07
