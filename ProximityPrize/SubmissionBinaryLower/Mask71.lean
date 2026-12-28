import ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.IntSum67.M71
open Int.Internal.Linear
open Lean (RArray)

def right (u : Formula) : Nat → Formula
 | 0 => u
 | n+1 => pick true (right u n)
def get (g : Store) (i : Nat) : Formula :=
 let j := i/128
 let u := right (g (i%128)) (j/2)
 bif Nat.beq (j%2) 0 then u else pick false u

def mark (i : Nat) : Nat := bif Nat.ble 128 i then 1 <<< i else 0
def erase (x i : Nat) : Nat := x ^^^ (x &&& (1 <<< i))
def holds (c : Context) (g : Store) (x : Nat) : Prop :=
 ∀ i, x.testBit i → seen c (get g i)

variable {c : Context} {g : Store} {x y : Nat}
theorem union (h : holds c g (x ||| y)) : holds c g x ∧ holds c g y :=
 ⟨fun i e => h i (by simp [e]),fun i e => h i (by simp [e])⟩

theorem restore {i : Nat} (h : holds c g (erase x i)) (s : seen c (get g i)) :
 holds c g x := by
 intro j hj
 by_cases e : i=j
 · exact e ▸ s
 apply h
 have hi : (1 <<< i : Nat).testBit j = false := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e]
 simp [erase, hi, hj]

theorem obtain_one (a : known c g) (i : Nat) (h : holds c g (mark i)) :
 seen c (get g i) := by
 by_cases b : 128 ≤ i
 · apply h
   simp [mark, b, Nat.shiftLeft_eq]
 have u : i / 128 = 0 := by omega
 have v : i % 128 = i := by omega
 simpa [get,u,v,right] using a i

def node (i : Nat) := (i%128) + 256*(i/128)
theorem choose_one (i : Nat) (s : seen c (get g (node i))) :
 seen c (get g (node i + 128)) ∨ seen c (get g (node i + 256)) := by
 have h₀ : node i%128 = i%128 := by unfold node;omega
 have h₁ : (node i+128)%128 = i%128 := by unfold node;omega
 have h₂ : (node i+256)%128 = i%128 := by unfold node;omega
 have h₃ : node i/128 = 2*(i/128) := by unfold node;omega
 have h₄ : (node i+128)/128 = 2*(i/128)+1 := by unfold node;omega
 have h₅ : (node i+256)/128 = 2*(i/128)+2 := by unfold node;omega
 have h₆ : (2*(i/128)+1)%2 = 1 := by omega
 have h₇ : (2*(i/128)+1)/2 = i/128 := by omega
 have h₈ : (2*(i/128)+2)/2 = i/128+1 := by omega
 have h₉ : (2*(i/128)+2)%2 = 0 := by omega
 have hₐ : 2*(i/128)%2 = 0 := by omega
 have h_b : 2*(i/128)/2 = i/128 := by omega
 simp only [get,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hₐ,h_b,right] at s ⊢
 change seen c (right (g (i%128)) (i/128)) at s
 change seen c (pick false (right (g (i%128)) (i/128))) ∨
    seen c (pick true (right (g (i%128)) (i/128)))
 generalize right (g (i%128)) (i/128) = u at *
 cases u <;> simp [pick,seen] at * <;> exact s

def addr (z : Nat) : Nat := z / 2 % 2048
def item (g : Store) (b z : Nat) : Code :=
 mul (Int.ofNat ((z % (1 <<< b)) / 4096))
   (row (project (Nat.beq (z%2) 1) (get g (addr z))))
noncomputable def amount (g : Store) (b n k : Nat) : Code :=
 Nat.rec (motive := fun _ => Code) (atom 0)
  (fun i acc => inc (item g b (k >>> (i*b))) acc) n
def need (b n k : Nat) : Nat :=
 Nat.rec (motive := fun _ => Nat) 0
  (fun i acc => mark (addr (k >>> (i*b))) ||| acc) n

theorem avail (a : known c g) (b n k : Nat) (h : holds c g (need b n k)) :
 Can c (amount g b n k) := by
 induction n with
 | zero => exact zero_ok _
 | succ n ih =>
   change holds c g (mark (addr (k >>> (n*b))) ||| need b n k) at h
   obtain ⟨u,v⟩:=union h
   change Can c (inc (item g b (k >>> (n*b))) (amount g b n k))
   exact combine _ (extract (obtain_one a _ u) _) (ih v)
def required : Proof → Nat
 | .step i p q => mark (node i) ||| (erase (required p) (node i+128) ||| erase (required q) (node i+256))
 | .sum b n k => need b n k
 | .c h k => need (11 + (h >>> 17) + 1) (h % 128) (uAWu 11 h k)
noncomputable def check (g : Store) : Proof → Bool
 | .step _ p q => check g p && check g q
 | .sum b n k => over (amount g b n k)
 | .c h k => over (amount g (11 + (h >>> 17) + 1) (h % 128) (uAWu 11 h k))
theorem no (a : known c g) (p : Proof) (h : holds c g (required p)) (ok : check g p) : False := by
 induction p with
 | sum b n k => exact excess (avail a b n k h) ok
 | c h0 k0 => exact excess (avail a _ _ _ h) ok
 | step i p q hp hq =>
   rw [check, Bool.and_eq_true] at ok
   rw [required] at h
   obtain ⟨u,v⟩:=union h
   obtain ⟨l,r⟩:=union v
   exact (choose_one i (obtain_one a _ u)).elim
    (fun t => hp (restore l t) ok.1) (fun t => hq (restore r t) ok.2)

/-- Fast single-pass pre-encoded `Mask71` checker (pure `Nat`, pure recursors, zero `brecOn`). -/
noncomputable def rightEnc (u : EncF) (n : Nat) : EncF :=
  @Nat.rec (fun _ => EncF) u (fun _ ih => pickEnc true ih) n

noncomputable def getEncM (et : RArray EncF) (i : Nat) : EncF :=
  let j := Nat.shiftRight i 7
  let u := rightEnc (rget et (Nat.land i 127)) (Nat.shiftRight j 1)
  @Bool.casesOn (fun _ => EncF) (Nat.beq (Nat.land j 1) 0) (pickEnc false u) u

noncomputable def getEncMC (et : RArray EncF) (i : Nat) : EncF :=
  @Nat.casesOn (fun _ => EncF) i (getEncM et 0) (fun j => getEncM et (Nat.succ j))

noncomputable def markF (i : Nat) : Nat :=
  @Bool.casesOn (fun _ => Nat) (Nat.ble 128 i) 0 (Nat.shiftLeft 1 i)

noncomputable def eraseF (x i : Nat) : Nat :=
  Nat.xor x (Nat.land x (Nat.shiftLeft 1 i))

noncomputable def nodeF (i : Nat) : Nat :=
  Nat.add (Nat.land i 127) (Nat.shiftLeft (Nat.shiftRight i 7) 8)

noncomputable def payLoopM (et : RArray EncF) (b mask n : Nat) :
    Nat → Nat → Nat → Nat → Nat → Option Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Option Nat)
    (fun _ p neg r acc =>
      @Bool.casesOn (fun _ => Option Nat) (overNat p neg r) none (some acc))
    (fun _ ih rem p neg r acc =>
      let a := Nat.shiftRight (Nat.land rem mask) 12
      let s := Nat.beq (Nat.land rem 1) 1
      let ad := Nat.land (Nat.shiftRight rem 1) 2047
      let acc' := Nat.lor acc (markF ad)
      @NCode.casesOn (fun _ => Option Nat) (projEnc s (getEncMC et ad)) fun vn vm vr =>
        @Bool.casesOn (fun _ => Option Nat) vn
          (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) acc')
          (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) acc'))
    n

noncomputable def checkReqM (et : RArray EncF) (p : Proof) : Option Nat :=
  @Proof.rec (fun _ => Option Nat)
    (fun i _ _ ihl ihr =>
      @Option.casesOn Nat (fun _ => Option Nat) ihl none fun ml =>
        @Option.casesOn Nat (fun _ => Option Nat) ihr none fun mr =>
          let ni := nodeF i
          some (Nat.lor (markF ni) (Nat.lor (eraseF ml (Nat.add ni 128)) (eraseF mr (Nat.add ni 256)))))
    (fun b n k => payLoopM et b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 0)
    (fun h k => let b := Nat.add (Nat.add 11 (Nat.shiftRight h 17)) 1; payLoopM et b (Nat.sub (Nat.shiftLeft 1 b) 1) (Nat.land h 127) (uAWu 11 h k) 0 0 0 0)
    p

noncomputable def checkFastAux (et : RArray EncF) (p : Proof) : Bool :=
  @Option.casesOn Nat (fun _ => Bool) (checkReqM et p) false (fun m => Nat.beq m 0)

noncomputable def checkFast (t : RArray Formula) (p : Proof) : Bool :=
  checkFastAux (encTree t) p

def holdsEnc (c : Context) (et : RArray EncF) (x : Nat) : Prop :=
  ∀ i, x.testBit i → seenEnc c (getEncM et i)

theorem markF_eq (i : Nat) : markF i = mark i := by
  unfold markF mark
  cases Nat.ble 128 i <;> rfl

theorem eraseF_eq (x i : Nat) : eraseF x i = erase x i := rfl

theorem nodeF_eq (i : Nat) : nodeF i = node i := by
  unfold nodeF node
  change (i &&& 127) + ((i >>> 7) <<< 8) = i % 128 + 256 * (i / 128)
  have h1 : i &&& 127 = i % 128 := by
    have := Nat.and_two_pow_sub_one_eq_mod i 7
    simpa using this
  have h2 : i >>> 7 = i / 128 := by rw [Nat.shiftRight_eq_div_pow]
  have h3 : (i / 128) <<< 8 = 256 * (i / 128) := by rw [Nat.shiftLeft_eq]; ring
  rw [h1, h2, h3]

theorem getEncMC_eq (et : RArray EncF) (i : Nat) : getEncMC et i = getEncM et i := by
  cases i <;> rfl

theorem restoreEnc {c : Context} {et : RArray EncF} {x i : Nat}
    (h : holdsEnc c et (erase x i)) (s : seenEnc c (getEncM et i)) : holdsEnc c et x := by
  intro j hj
  by_cases e : i = j
  · exact e ▸ s
  apply h
  have hi : (1 <<< i : Nat).testBit j = false := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_of_ne e]
  simp [erase, hi, hj]

theorem obtain_one_enc {c : Context} {et : RArray EncF} (a : presentEnc c et) (i : Nat)
    (h : holdsEnc c et (mark i)) : seenEnc c (getEncM et i) := by
  by_cases b : 128 ≤ i
  · apply h
    simp [mark, b, Nat.shiftLeft_eq]
  have hj : Nat.shiftRight i 7 = 0 := by
    change i >>> 7 = 0; rw [Nat.shiftRight_eq_div_pow]; omega
  unfold getEncM
  rw [hj]
  exact rget_present a _

theorem choose_one_enc {c : Context} {et : RArray EncF} (i : Nat)
    (s : seenEnc c (getEncM et (node i))) :
    seenEnc c (getEncM et (node i + 128)) ∨ seenEnc c (getEncM et (node i + 256)) := by
  have land127 : ∀ m : Nat, Nat.land m 127 = m % 128 := fun m => by
    change m &&& 127 = m % 128; simpa using Nat.and_two_pow_sub_one_eq_mod m 7
  have land1 : ∀ m : Nat, Nat.land m 1 = m % 2 := fun m => by
    change m &&& 1 = m % 2; simpa using Nat.and_two_pow_sub_one_eq_mod m 1
  have shr7 : ∀ m : Nat, Nat.shiftRight m 7 = m / 128 := fun m => by
    change m >>> 7 = m / 128; rw [Nat.shiftRight_eq_div_pow]
  have shr1 : ∀ m : Nat, Nat.shiftRight m 1 = m / 2 := fun m => by
    change m >>> 1 = m / 2; rw [Nat.shiftRight_eq_div_pow]
  have h0 : node i % 128 = i % 128 := by unfold node; omega
  have h1 : (node i + 128) % 128 = i % 128 := by unfold node; omega
  have h2 : (node i + 256) % 128 = i % 128 := by unfold node; omega
  have h3 : node i / 128 = 2 * (i / 128) := by unfold node; omega
  have h4 : (node i + 128) / 128 = 2 * (i / 128) + 1 := by unfold node; omega
  have h5 : (node i + 256) / 128 = 2 * (i / 128) + 2 := by unfold node; omega
  have h6 : (2 * (i / 128) + 1) % 2 = 1 := by omega
  have h7 : (2 * (i / 128) + 1) / 2 = i / 128 := by omega
  have h8 : (2 * (i / 128) + 2) / 2 = i / 128 + 1 := by omega
  have h9 : (2 * (i / 128) + 2) % 2 = 0 := by omega
  have ha : (2 * (i / 128)) % 2 = 0 := by omega
  have hb : (2 * (i / 128)) / 2 = i / 128 := by omega
  unfold getEncM at s ⊢
  simp only [land127, land1, shr7, shr1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb] at s ⊢
  change seenEnc c (rightEnc (rget et (i % 128)) (i / 128)) at s
  change seenEnc c (pickEnc false (rightEnc (rget et (i % 128)) (i / 128))) ∨
    seenEnc c (pickEnc true (rightEnc (rget et (i % 128)) (i / 128)))
  exact pickEnc_sound s

theorem payLoopM_succ (et : RArray EncF) (b mask n rem p neg r acc : Nat) :
    payLoopM et b mask (n + 1) rem p neg r acc =
      let a := Nat.shiftRight (Nat.land rem mask) 12
      let s := Nat.beq (Nat.land rem 1) 1
      let ad := Nat.land (Nat.shiftRight rem 1) 2047
      let acc' := Nat.lor acc (markF ad)
      @NCode.casesOn (fun _ => Option Nat) (projEnc s (getEncMC et ad)) (fun vn vm vr =>
        @Bool.casesOn (fun _ => Option Nat) vn
          (payLoopM et b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) acc')
          (payLoopM et b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) acc')) := rfl

theorem payStepM_sound {c : Context} {et : RArray EncF} (ha : presentEnc c et)
    (b mask n rem p neg r acc M a ad : Nat) (s : Bool)
    (ih : ∀ (rem' p' neg' r' acc' : Nat),
      payLoopM et b mask n rem' p' neg' r' acc' = some M →
      (∀ i, acc'.testBit i → M.testBit i) ∧
      (holdsEnc c et M → Can c ⟨(p' : Int) - neg', r'⟩ → False))
    (h : (@NCode.casesOn (fun _ => Option Nat) (projEnc s (getEncMC et ad)) fun vn vm vr =>
      @Bool.casesOn (fun _ => Option Nat) vn
        (payLoopM et b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) (Nat.lor acc (markF ad)))
        (payLoopM et b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) (Nat.lor acc (markF ad)))) = some M) :
    (∀ i, acc.testBit i → M.testBit i) ∧
    (holdsEnc c et M → Can c ⟨(p : Int) - neg, r⟩ → False) := by
  cases hv : projEnc s (getEncMC et ad) with
  | mk vn vm vr =>
    rw [hv] at h
    cases vn with
    | false =>
      have hih := ih _ _ _ _ _ h
      constructor
      · intro i hi
        apply hih.1
        change (acc ||| markF ad).testBit i = true
        simp [hi]
      · intro hM hc
        have hmark : holdsEnc c et (mark ad) := fun i hi => hM i (hih.1 i (by
          change (acc ||| markF ad).testBit i = true; rw [markF_eq]; simp [hi]))
        have hef : seenEnc c (getEncMC et ad) := by rw [getEncMC_eq]; exact obtain_one_enc ha ad hmark
        have hp := projEnc_sound hef s
        have hcomb := @combine_ncode c p neg r a (projEnc s (getEncMC et ad)) hc hp
        rw [hv] at hcomb
        exact hih.2 hM (hcomb.1 rfl)
    | true =>
      have hih := ih _ _ _ _ _ h
      constructor
      · intro i hi
        apply hih.1
        change (acc ||| markF ad).testBit i = true
        simp [hi]
      · intro hM hc
        have hmark : holdsEnc c et (mark ad) := fun i hi => hM i (hih.1 i (by
          change (acc ||| markF ad).testBit i = true; rw [markF_eq]; simp [hi]))
        have hef : seenEnc c (getEncMC et ad) := by rw [getEncMC_eq]; exact obtain_one_enc ha ad hmark
        have hp := projEnc_sound hef s
        have hcomb := @combine_ncode c p neg r a (projEnc s (getEncMC et ad)) hc hp
        rw [hv] at hcomb
        exact hih.2 hM (hcomb.2 rfl)

theorem payLoopM_sound {c : Context} {et : RArray EncF} (ha : presentEnc c et) (b mask : Nat) :
    ∀ (n rem p neg r acc M : Nat),
      payLoopM et b mask n rem p neg r acc = some M →
      (∀ i, acc.testBit i → M.testBit i) ∧
      (holdsEnc c et M → Can c ⟨(p : Int) - neg, r⟩ → False)
  | 0, _, p, neg, r, acc, M, h => by
    change (@Bool.casesOn (fun _ => Option Nat) (overNat p neg r) none (some acc)) = some M at h
    cases ho : overNat p neg r with
    | false => rw [ho] at h; exact nomatch h
    | true =>
      rw [ho] at h
      have hM : acc = M := Option.some.inj h
      subst hM
      exact ⟨fun _ hi => hi, fun _ hc => overNat_sound hc ho⟩
  | n + 1, rem, p, neg, r, acc, M, h => by
    rw [payLoopM_succ] at h
    exact payStepM_sound ha b mask n rem p neg r acc M _ _ _
      (fun rem' p' neg' r' acc' => payLoopM_sound ha b mask n rem' p' neg' r' acc' M) h

theorem checkReqM_sound {c : Context} {et : RArray EncF} (ha : presentEnc c et) :
    ∀ (p : Proof) (M : Nat), checkReqM et p = some M → holdsEnc c et M → False
  | .sum b n k, M, h, hM =>
    (payLoopM_sound ha b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 0 M h).2 hM (zero_ok c)
  | .c h1 k1, M, h, hM => by
    unfold checkReqM at h
    exact (payLoopM_sound ha _ _ _ _ 0 0 0 0 M h).2 hM (zero_ok c)
  | .step i l r, M, h, hM => by
    change (@Option.casesOn Nat (fun _ => Option Nat) (checkReqM et l) none fun ml =>
      @Option.casesOn Nat (fun _ => Option Nat) (checkReqM et r) none fun mr =>
        let ni := nodeF i
        some (Nat.lor (markF ni) (Nat.lor (eraseF ml (Nat.add ni 128)) (eraseF mr (Nat.add ni 256))))) = some M at h
    cases hl : checkReqM et l with
    | none => rw [hl] at h; exact nomatch h
    | some ml =>
      rw [hl] at h
      cases hr : checkReqM et r with
      | none => rw [hr] at h; exact nomatch h
      | some mr =>
        rw [hr] at h
        have hEq := Option.some.inj h
        subst hEq
        have hM' : holdsEnc c et (mark (node i) ||| (erase ml (node i + 128) ||| erase mr (node i + 256))) := by
          intro j hj
          apply hM j
          change (markF (nodeF i) ||| (eraseF ml (nodeF i + 128) ||| eraseF mr (nodeF i + 256))).testBit j = true
          rw [markF_eq, eraseF_eq, eraseF_eq, nodeF_eq]
          exact hj
        have hU : holdsEnc c et (mark (node i)) := fun j hj => hM' j (by simp [hj])
        have hL : holdsEnc c et (erase ml (node i + 128)) := fun j hj => hM' j (by simp [hj])
        have hR : holdsEnc c et (erase mr (node i + 256)) := fun j hj => hM' j (by simp [hj])
        exact (choose_one_enc i (obtain_one_enc ha _ hU)).elim
          (fun t => checkReqM_sound ha l ml hl (restoreEnc hL t))
          (fun t => checkReqM_sound ha r mr hr (restoreEnc hR t))

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : checkFast t p) : False := by
  unfold checkFast checkFastAux at cert
  cases hm : checkReqM (encTree t) p with
  | none => rw [hm] at cert; exact nomatch cert
  | some M =>
    rw [hm] at cert
    have h0 : M = 0 := Nat.beq_eq.mp cert
    subst h0
    exact checkReqM_sound (encTree_present h) p 0 hm (fun _ hi => by simp at hi)
end ProximityPrize.SubmissionBinaryLower.IntSum67.M71
