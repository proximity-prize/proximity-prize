import ProximityPrize.SubmissionLower.Books7049
import ProximityPrize.SubmissionLower.Ledger7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section


open Koala7000.Anchor25QCert

def VerifyTo (n : Nat) (d r h : Nat) (cap : Ceiling) (count : Nat) (book : Nat → Ticket d r h)
    (ivs : List AQInterval) : Bool :=
  Rated.checkIntervalListCore count (fun i => (book i).bank) 391 n hMaxHi
    true cap.1 cap.2.1 cap.2.2.1 cap.2.2.2
    (fun i => (book i).base.tables) (fun i => (book i).tail.tables)
    (fun i => (book i).base.stats) (fun i => (book i).tail.stats)
    d r h (lamStartExact d r 391 n) ivs

def Stamp (n d r h : Nat) (q : Ceiling) : Prop :=
  ∃ c b iset, VerifyTo n d r h q c b iset = true

variable {d r h : ℕ}

theorem checkedTo {n : Nat} (hn : n ≤ 3509) {m : ℕ} {cap : Ceiling} (hl : 391 ≤ m) (hu : m ≤ n) (count : ℕ)
    (book : ℕ → Ticket d r h) (ivs : List AQInterval)
    (hv : VerifyTo n d r h cap count book ivs = true) : Quote true m d r h cap := by
  apply quote_book (book := fun i => (book i).bank) (count := count) (ivs := ivs)
    (fun i => (book i).base.ha) hl hu hn
  refine Rated.checkProfileCanon_of_cache
    (yTbl := fun i => (book i).base.tables) (pTbl := fun i => (book i).tail.tables)
    (ySt := fun i => (book i).base.stats) (pSt := fun i => (book i).tail.stats)
    (mask := fun _ => true)
    (fun i _ => (book i).base.ht.symm) (fun i _ => (book i).base.hs.symm) ?_
    (fun i _ => (book i).tail.ht.symm) (fun i _ => (book i).tail.hs.symm) hv
  simp

lemma Stamp.quote {n m : ℕ} {cap : Ceiling} (t : Stamp n d r h cap)
    (hn : n ≤ 3509) (hl : 391 ≤ m) (hu : m ≤ n) : Quote true m d r h cap := by
  obtain ⟨c,b,is,hv⟩ := t
  exact checkedTo hn hl hu c b is hv

end
end Koala7049
