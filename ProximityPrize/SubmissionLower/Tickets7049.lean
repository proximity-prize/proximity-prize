import ProximityPrize.SubmissionLower.Rated7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
noncomputable section


open Koala7000.Anchor25QCert

structure Capacity (D w u : Nat) where
  tables : BTree Nat × BTree Nat
  stats : Nat × Nat × Nat × Nat
  ht : buildWUTables w u = tables
  hs : statsWU D w u = stats
  ha : D ≤ 2350000

structure Ticket (d r h : Nat) where
  D : Nat
  w : Nat
  u : Nat
  L : Nat
  base : Capacity D w u
  tail : Capacity (D-d) (w-r) (u-h)

variable {d r h : Nat}
def entry {D w u : Nat} (L : Nat) (y : Capacity D w u)
    (z : Capacity (D-d) (w-r) (u-h)) : Ticket d r h :=
  ⟨D,w,u,L,y,z⟩

def Ticket.bank (e : Ticket d r h) : BankSpec := ⟨e.D,e.w,e.u,2350000,e.L⟩

def Verify (d r h : Nat) (cap : Ceiling) (count : Nat) (book : Nat → Ticket d r h)
    (ivs : List AQInterval) : Bool :=
  Rated.checkIntervalListCore count (fun i => (book i).bank) 391 3516 hMaxHi
    true cap.1 cap.2.1 cap.2.2.1 cap.2.2.2
    (fun i => (book i).base.tables) (fun i => (book i).tail.tables)
    (fun i => (book i).base.stats) (fun i => (book i).tail.stats)
    d r h (lamStartExact d r 391 3516) ivs


def chosen (d r h : Nat) : Ceiling :=
  if d ≤ 16 ∧ r ≤ 5 ∧ h ≤ 2 then (570,190,95,2350000) else (450,144,69,2350000)

def Graded (d r h : Nat) : Prop :=
  ∃ n f xs, Verify d r h (chosen d r h) n f xs = true

def skipCase (d r h : Nat) : Prop :=
  (r = 2 ∧ h = 1 ∧ d ≤ 8) ∨ (r = 3 ∧ h = 1 ∧ 5 ≤ d ∧ d ≤ 11) ∨
  (r = 4 ∧ 9 ≤ d ∧ d ≤ 13 ∧ h ≤ 2)

end
end Koala7049
