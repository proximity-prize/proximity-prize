-- Pure-Nat evaluators and cached cornerB4 over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical statements preserved identically.
import ProximityPrize.SubmissionLower.CroppedCost
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem count_eq (w : ℕ) : count w = momentN 0 w := by
  rw [←moment_eq (by decide)]
  simp [count]

theorem total_deg (w : ℕ) :
    (∑ x ∈ sheets w,(prefixDegree x:ℤ)) = momentN 1 w := by
  rw [←moment_eq (by decide)]
  simp only [pow_one,Nat.cast_sum]

theorem slope_eq (w : ℕ) :
    slope w = (w:ℤ)*count w - momentN 1 w := by
  have hh : (∑ x ∈ sheets w,(x.1:ℤ)) = ∑ x ∈ sheets w,(x.2.2.2:ℤ) := by
    let sw : Cell → Cell := fun (b,c,d,s) => (s,c,d,b)
    have h : ∀ x ∈ sheets w, sw x ∈ sheets w := by
      rintro ⟨b,c,d,s⟩ hx
      rw [sheet_mem] at hx
      rw [show sw (b,c,d,s)=(s,c,d,b) by rfl,sheet_mem]
      omega
    refine sum_nbij' sw sw h h ?_ ?_ ?_ <;> rintro ⟨b,c,d,s⟩ _ <;> rfl
  have hm : (w:ℤ)*count w = ∑ _ ∈ sheets w,(w:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [eq_sub_iff_add_eq,←total_deg,hm,slope]
  have hz := sub_eq_zero.mpr hh
  rw [←sum_sub_distrib] at hz
  conv_rhs => rw [←add_zero (∑ _ ∈ sheets w,(w:ℤ)),←hz]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d,s⟩ hx
  rw [sheet_mem] at hx
  simp only [degMark,prefixDegree]
  omega

theorem r_eq (w : ℕ) :
    (∑ x ∈ cells w,(x.1:ℤ)) + ∑ x ∈ pos w,(x.1:ℤ) =
      slope w - momentN 1 w := by
  have hm : M 3*G 2*G 2*G 1*(1+R 1) = G 1*G 2*M 3*G 1 := by
    rw [oneTwo]; ring
  have h0 : R 0 = 1 := rune_zero
  have hc (a : ℕ) : pick w 0 (M 3 * G 2 * G 2 * G 1 * R a) =
      ∑ x ∈ face w a 3 2 2 1, (x.1:ℤ) := by
    simpa only [seq_one,seq_nat (by decide : 0<3),natZ,unitZ,mul_one,R] using
      marks (by decide : 0<3) (by decide : 0<2) (by decide : 0<2) (by decide : 0<1)
        w a natZ unitZ unitZ unitZ
  have hd : pick w 0 (G 1*G 2*M 3*G 1*R 0) = ∑ x ∈ sheets w,(x.2.2.1:ℤ) := by
    simpa only [seq_one,seq_nat (by decide : 0<3),natZ,unitZ,one_mul,mul_one,R,sheets] using
      marks (by decide : 0<1) (by decide : 0<2) (by decide : 0<3) (by decide : 0<1)
        w 0 unitZ unitZ natZ unitZ
  have h := congrArg (pick w 0) hm
  have ht := hc 0
  rw [h0,mul_one] at ht hd
  rw [mul_add,mul_one,map_add,ht,hc,hd] at h
  have hx := mapT w 1 0 (fun x => (x.1:ℤ))
  rw [pos_iff] at hx
  rw [hx] at h
  refine h.trans ?_
  rw [slope,←total_deg,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [prefixDegree,degMark]
  omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def skew (x : Cell) : ℤ := (x.2.2.1:ℤ)-x.2.1
def flipYZ : Cell → Cell := fun (r,y,z,u) => (r,z,y,u)

theorem skew_sum {S : Finset Cell} (h : ∀ x ∈ S, flipYZ x ∈ S) :
    ∑ x ∈ S,skew x = 0 := by
  have hh : (∑ x ∈ S,(x.2.2.1:ℤ)) = ∑ x ∈ S,(x.2.1:ℤ) := by
    refine sum_nbij' flipYZ flipYZ h h ?_ ?_ ?_ <;> rintro ⟨r,y,z,u⟩ _ <;> rfl
  unfold skew
  rw [sum_sub_distrib,hh,sub_self]

theorem flip_cell (n : ℕ) : ∀ x ∈ cells n,flipYZ x ∈ cells n := by
  rintro ⟨r,y,z,u⟩ hx
  rw [cells_mem] at hx
  rw [flipYZ,cells_mem]
  omega

theorem flip_pos (n : ℕ) : ∀ x ∈ pos n,flipYZ x ∈ pos n := by
  rintro ⟨r,y,z,u⟩ hx
  rw [pos,mem_filter] at hx ⊢
  exact ⟨flip_cell n _ hx.1,hx.2⟩

theorem tails_high (hh : 2*e+2*n≤x) :
    tails n e x = ((x:ℤ)-2*e-n)*count n - (slope n - momentN 1 n) := by
  let L := (x:ℤ)-2*e-n
  have ha : (∑ p ∈ cells n,tailA x e p) =
      L*(∑ _ ∈ cells n,(1:ℤ)) - ∑ p ∈ cells n,(p.1:ℤ) +
      (∑ p ∈ cells n,skew p) + ∑ p ∈ cells n,bias p := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [cells_mem] at hp
    simp only [mul_one,L,tailA,skew,bias]
    omega
  have hb : (∑ p ∈ pos n,tailB x e p) =
      L*(∑ _ ∈ pos n,(1:ℤ)) - ∑ p ∈ pos n,(p.1:ℤ) +
      (∑ p ∈ pos n,skew p) - ∑ p ∈ pos n,bias p := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [pos,mem_filter,cells_mem] at hp
    simp only [mul_one,L,tailB,skew,bias]
    omega
  rw [tails,ha,hb,bias_shift,skew_sum (flip_cell _),skew_sum (flip_pos _),←r_eq,←count_sum]
  unfold L
  ring

theorem correction_high (hh : 2*k+2*n≤x) :
    (correction n k x:ℤ) =
      (k+1:ℤ)*(((x:ℤ)-k-n)*count n - (slope n - momentN 1 n)) := by
  rw [←tails_eq]
  have he (e : ℕ) (he : e ∈ range (k+1)) :
      tails n e x = origin (x+1) e*count n-((n:ℤ)*count n+slope n-momentN 1 n) := by
    rw [tails_high (by rw [mem_range] at he;omega),origin]
    push_cast
    ring
  rw [sum_congr rfl he,sum_sub_distrib,←sum_mul,origin_sum,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

noncomputable def add3 (k : ℕ) (p : Shape) : Shape := p + Finsupp.single 3 k
noncomputable def sub3 (k : ℕ) (p : Shape) : Shape := p - Finsupp.single 3 k

theorem slot3 (p : Shape) (k : ℕ) : add3 k p 3 = p 3 + k := by
  simp [add3]

theorem add3_degree (p : Shape) (k : ℕ) : (add3 k p).degree = p.degree + k := by
  simp [add3,Finsupp.degree_single]

theorem add3_order (p : Shape) (k : ℕ) : ord (add3 k p) = ord p + 3*k := by
  rw [ord_eq,ord_eq,slot3]
  simp only [add3,Finsupp.add_apply,Finsupp.single_apply]
  norm_num
  omega

theorem sub3_add3 (p : Shape) (k : ℕ) : sub3 k (add3 k p) = p := by
  exact add_tsub_cancel_right _ _

theorem add3_sub3 (p : Shape) (h : k ≤ p 3) : add3 k (sub3 k p) = p := by
  apply tsub_add_cancel_of_le
  intro j
  by_cases hj : j=3
  · subst j
    simpa using h
  · simp [Ne.symm hj]

theorem entries_split (hw : 3*k+n+3=w) (ha : k<a) {M : Type} [AddCommMonoid M]
    (f : Shape → M) :
    ∑ p ∈ Contact.entries a w w,f p = ∑ p ∈ Contact.entries a w k,f p +
      ∑ p ∈ Contact.entries (a-k-1) n n,f (add3 (k+1) p) := by
  have he : (Contact.entries a w w).filter (fun p => p 3 ≤ k) = Contact.entries a w k := by
    ext p
    simp only [mem_filter,entry]
    omega
  rw [←sum_filter_add_sum_filter_not (Contact.entries a w w) (fun p => p 3 ≤ k),he]
  congr 1
  symm
  have hd (p : Shape) (hp : p ∈ (Contact.entries a w w).filter fun p => ¬ p 3 ≤ k) :
      add3 (k+1) (sub3 (k+1) p)=p := add3_sub3 p (by have := (mem_filter.mp hp).2;omega)
  refine sum_nbij' (add3 (k+1)) (sub3 (k+1)) ?_ ?_ (fun _ _ => sub3_add3 ..) hd ?_
  · intro p hp
    simp only [mem_filter,entry,slot3,add3_degree,add3_order] at hp ⊢
    omega
  · intro p hp
    have h := hd p hp
    have ho := add3_order (sub3 (k+1) p) (k+1)
    have he := add3_degree (sub3 (k+1) p) (k+1)
    rw [h] at ho he
    rw [entry]
    rw [mem_filter,entry] at hp
    have hv := ord_eq (sub3 (k+1) p)
    omega
  · intro p _
    rfl

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem size_int (ha : w≤a) :
    (sizeBox a w:ℤ) = ((a:ℤ)+1)*count w - momentN 1 w := by
  have hh : sizeBox a w+momentN 1 w=(a+1)*count w := by
    rw [size_sheet,←moment_eq (by decide)]
    have he : (a+1)*count w = ∑ _ ∈ sheets w,(a+1) := by
      rw [sum_const,smul_eq_mul,mul_comm]; rfl
    rw [he,←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have := (prefix_le hp).trans ha
    rw [pow_one]
    omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hh

theorem cost_high (ha : 2*w≤a) (hw : 3*k+n+3=w) (hm : m=a+2*w) :
    (cost a w k m:ℤ) = (cost a w w m:ℤ)-cost (a-k-1) n n m +
      (k+1:ℤ)*sizeBox (a-k-1) n := by
  have he : (arg w m a k:ℤ)-k-n = (m:ℤ)-a-1 := by
    unfold arg;omega
  rw [cost_formula ha (by omega) (by omega) hw,middle,
    correction_high (by unfold arg;omega),he,size_int (by omega : n≤a-k-1)]
  rw [show ((a-k-1:ℕ):ℤ)=(a:ℤ)-k-1 by omega]
  ring

theorem columns_high (ha : 2*w≤a) (hw : 3*k+n+3=w) (hd : d*a≤m) :
    (columns a w k d m:ℤ) = (columns a w w d m:ℤ) - columns (a-k-1) n n d m +
      d*(k+1:ℤ)*sizeBox (a-k-1) n := by
  have ht : columns a w w d m + d*(k+1)*sizeBox (a-k-1) n =
      columns a w k d m + columns (a-k-1) n n d m := by
    have hs : d*(k+1)*sizeBox (a-k-1) n =
        ∑ _ ∈ Contact.entries (a-k-1) n n,d*(k+1) := by
      rw [sum_const,smul_eq_mul,mul_comm];rfl
    unfold columns
    rw [entries_split hw (by omega),hs,add_assoc,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hb := (entry.mp hp).1
    have hc := (Nat.mul_le_mul_left d (show p.degree + (k+1)≤a by omega)).trans hd
    rw [add3_degree,Nat.mul_add]
    rw [Nat.mul_add] at hc
    omega
  have ht' := congrArg (Nat.cast : ℕ → ℤ) ht
  push_cast at ht'
  omega

theorem balance (ha : 2*w≤a) (hw : 3*k+n+3=w) (hm : m=a+2*w)
    (hf : costFast a w m = m*massFast a w-1*degFast a w)
    (ht : costFast (a-k-1) n m = m*massFast (a-k-1) n-1*degFast (a-k-1) n) :
    cost a w k m ≤ columns a w k 1 m := by
  apply Int.ofNat_le.mp
  rw [cost_high ha hw hm,columns_high ha hw (by omega),
    cost_fast (by omega : w≤a),cost_fast (by omega : n≤a-k-1),hf,ht,
    linear_fast (by omega : w≤a) (by omega),linear_fast (by omega : n≤a-k-1) (by omega)]
  simp only [Nat.cast_one,one_mul]
  exact le_rfl

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}


def price (a w k m : ℕ) : ℤ :=
  let K := k+1
  let n := w-3*K
  (costFast a w m:ℤ) - costFast (a-K) n m +
    K*(((m:ℤ)-K)*momentN 0 n-((n:ℤ)*momentN 0 n-momentN 1 n))

noncomputable def errorFix (a w k m : ℕ) := correction (w-3*(k+1)) k (arg w m a k)

theorem price_eq (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) (ht : 3*w≤2*m+k) :
    (cost a w k m:ℤ) = price a w k m - errorFix a w k m := by
  rw [cost_formula ha hm ht (n:=w-3*(k+1)) (by omega),middle,price,errorFix,
    cost_fast (by omega : w≤a),cost_fast (by omega : w-3*(k+1)≤a-k-1),slope_eq,count_eq]
  simp only [Nat.sub_sub,Nat.cast_add,Nat.cast_one]

def charge (a w k m : ℕ) := error (arg w m a k)

theorem bracket (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) (ht : 3*w≤2*m+k) :
    price a w k m - charge a w k m ≤ (cost a w k m:ℤ) ∧
    (cost a w k m:ℤ) ≤ price a w k m := by
  rw [price_eq ha hw hm ht,charge,errorFix]
  have := correction_le (w-3*(k+1)) k (arg w m a k)
  omega

def pricePos (a w k m : ℕ) : ℕ :=
  let K := k + 1
  let n := w - 3 * K
  costFast a w m + K * (m * momentN 0 n + momentN 1 n)

def priceNeg (a w k m : ℕ) : ℕ :=
  let K := k + 1
  let n := w - 3 * K
  costFast (a - K) n m + K * ((K + n) * momentN 0 n)

theorem price_eq_sub (a w k m : ℕ) :
    price a w k m = (pricePos a w k m : ℤ) - (priceNeg a w k m : ℤ) := by
  unfold price pricePos priceNeg
  dsimp only
  push_cast
  ring

def pass (a w k m : ℕ) : Bool :=
  (2 * w).ble a && (3 * (k + 1)).ble w && (4 * w).ble (3 * m) && (3 * w).ble (2 * m + k)

def testFee (a w k b m e δ j : ℕ) : Bool :=
  let v := m - e * j
  let z := m - (e + 1) * j
  pass a w k v && pass (a - b) (w - 6) (k - 2) z &&
    (pricePos a w k v + priceNeg (a - b) (w - 6) (k - 2) z + charge (a - b) (w - 6) (k - 2) z).ble
      (δ + pricePos (a - b) (w - 6) (k - 2) z + priceNeg a w k v)

theorem checked_price (h : pass a w k m = true) :
    price a w k m - charge a w k m ≤ (cost a w k m:ℤ) ∧
    (cost a w k m:ℤ) ≤ price a w k m := by
  simp only [pass, Bool.and_eq_true, Nat.ble_eq] at h
  exact bracket h.1.1.1 h.1.1.2 h.1.2 h.2

theorem checked_fee {δ : ℕ} (h : testFee a w k b m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-6) (k-2) (m-(e+1)*j) := by
  simp only [testFee, Bool.and_eq_true, Nat.ble_eq] at h
  have h1 := (checked_price h.1.1).2
  have h2 := (checked_price h.1.2).1
  rw [price_eq_sub] at h1 h2
  omega

end Aster71.Trim
end
