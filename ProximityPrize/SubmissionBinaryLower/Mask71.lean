import ProximityPrize.SubmissionBinaryLower.IntSum67
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.IntSum67.M71
open Int.Internal.Linear
open Lean (RArray)
def right (u : Formula) : Nat -> Formula
 | 0 => u
 | n+1 => pick true (right u n)
def get (g : Store) (i : Nat) : Formula :=
 let j := i/128
 let u := right (g (i%128)) (j/2)
 bif Nat.beq (j%2) 0 then u else pick false u
def mark (i : Nat) : Nat := bif Nat.ble 128 i then 1 <<< i else 0
def erase (x i : Nat) : Nat := x ^^^ (x &&& (1 <<< i))
def holds (c : Context) (g : Store) (x : Nat) : Prop :=
 ∀ i, x.testBit i -> seen c (get g i)
variable {c : Context} {g : Store} {x y : Nat}
theorem union (h : holds c g (x ||| y)) : holds c g x /\ holds c g y :=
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
 by_cases b : 128 <= i
 · apply h
   simp [mark, b, Nat.shiftLeft_eq]
 have u : i / 128 = 0 := by omega
 have v : i % 128 = i := by omega
 simpa [get,u,v,right] using a i
def node (i : Nat) := (i%128) + 256*(i/128)
theorem choose_one (i : Nat) (s : seen c (get g (node i))) :
 seen c (get g (node i + 128)) \/ seen c (get g (node i + 256)) := by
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
 change seen c (pick false (right (g (i%128)) (i/128))) \/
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
def required : Proof -> Nat
 | .step i p q => mark (node i) ||| (erase (required p) (node i+128) ||| erase (required q) (node i+256))
 | .sum b n k => need b n k
noncomputable def check (g : Store) : Proof -> Bool
 | .step _ p q => check g p && check g q
 | .sum b n k => over (amount g b n k)
theorem no (a : known c g) (p : Proof) (h : holds c g (required p)) (ok : check g p) : False := by
 induction p with
 | sum b n k => exact excess (avail a b n k h) ok
 | step i p q hp hq =>
   rw [check, Bool.and_eq_true] at ok
   rw [required] at h
   obtain ⟨u,v⟩:=union h
   obtain ⟨l,r⟩:=union v
   exact (choose_one i (obtain_one a _ u)).elim
    (fun t => hp (restore l t) ok.1) (fun t => hq (restore r t) ok.2)
theorem sumFalse0 (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : check t.get p && Nat.beq (required p) 0) : False := by
 rw [Bool.and_eq_true] at cert
 apply no (load h) p _ cert.1
 have e : required p = 0 := by simpa using cert.2
 simp [e,holds]
end ProximityPrize.SubmissionBinaryLower.IntSum67.M71
namespace ProximityPrize.SubmissionBinaryLower.FastSum72
open Int.Internal.Linear
open Lean (RArray)
open IntSum67 (Code Formula Store Proof pick project follow uqs present)
namespace M
open IntSum67.M71 (get addr required)
def rowAtM (g : Store) (a : Nat) (s : Bool) : Acc := atN (fun j => rowS s (get g j)) a
def pickRowM (g : Store) (a : Nat) (s : Bool) : Acc :=
 bif s then rowAtM g a true else rowAtM g a false
theorem pickRowM_eq (g : Store) (a : Nat) (s : Bool) :
  pickRowM g a s = rowN (project s (get g a)) := by
 cases s <;> simp only [pickRowM, rowAtM, cond, atN_eq, rowS_eq]
def payM (g : Store) (b n k : Nat) : Acc :=
 Nat.rec (motive := fun _ => Acc) ⟨0,0,0⟩ (fun i acc =>
   let z := k >>> (i*b)
   addN acc ((z % (1 <<< b)) / 4096) (pickRowM g (addr z) (Nat.beq (z%2) 1))) n
theorem payM_eq (g : Store) (b n k : Nat) :
  toCode (payM g b n k) = IntSum67.M71.amount g b n k := by
 induction n with
 | zero => simp [payM, IntSum67.M71.amount, toCode, IntSum67.atom]
 | succ n ih =>
   change toCode (addN (payM g b n k) _ _) = IntSum67.inc (IntSum67.M71.item g b (k >>> (n*b))) (IntSum67.M71.amount g b n k)
   rw [addN_eq, ih, pickRowM_eq, rowN_eq]
   rfl
def checkM (g : Store) : Proof -> Bool
 | .step _ p q => checkM g p && checkM g q
 | .sum b n k => overN (payM g b n k)
theorem checkM_sound (g : Store) (p : Proof) (h : checkM g p = true) :
  IntSum67.M71.check g p = true := by
 induction p with
 | sum b n k =>
   simp only [checkM] at h
   simp only [IntSum67.M71.check, ← payM_eq]
   exact overN_sound _ h
 | step i p q ihp ihq =>
   simp only [checkM, Bool.and_eq_true] at h
   simp only [IntSum67.M71.check, Bool.and_eq_true]
   exact ⟨ihp h.1, ihq h.2⟩
theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : (checkM t.get p && Nat.beq (required p) 0) = true) : False := by
 rw [Bool.and_eq_true] at cert
 exact IntSum67.M71.sumFalse0 c t p h (by rw [Bool.and_eq_true]; exact ⟨checkM_sound _ _ cert.1, cert.2⟩)
end M
end ProximityPrize.SubmissionBinaryLower.FastSum72
namespace ProximityPrize.SubmissionBinaryLower.IntSum67.M71
theorem sumFalse (c : Int.Internal.Linear.Context) (t : Lean.RArray Formula) (p : Proof)
 (h : present c t) (cert : (FastSum72.M.checkM t.get p && Nat.beq (required p) 0) = true) : False :=
 FastSum72.M.sumFalse c t p h cert
end ProximityPrize.SubmissionBinaryLower.IntSum67.M71
