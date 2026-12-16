import ProximityPrize.SubmissionLower.Cells2407
import ProximityPrize.SubmissionLower.Band78A1_CaseI2Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6980.Quick
open Koala6978.Band78A1.RescueTables
open Koala6978.Band78A1.CaseI2Data

def input (p : List Nat) (h d : Nat) : Input ProfId :=
  ⟨booksS2,p,profAllowedFor (nonaffMask p) (slotsMaskOf p h) (slotsMaskOf p d),
    mkFastProf (nonaffMask p),seed⟩

def domain (p : List Nat) (h d : Nat) : Domain :=
  (List.range p.length).map fun i =>
    band (atD p i 0) (if h.testBit i then if d.testBit i then 2 else 1 else 0)

abbrev Record := Nat × Nat × Tree ProfId

def runEntry (p : List Nat) (entries : List Record) (h d : Nat) : Bool :=
  if Nat.beq (Nat.land d h) d then
    match entries.find? (fun e => Nat.beq e.1 h && Nat.beq e.2.1 d) with
    | some e => check (input p h d) e.2.2 (domain p h d)
    | none => false
  else true

def runAll (p : List Nat) (entries : List Record) : Bool :=
  (List.range (2^p.length)).all fun h =>
    (List.range (2^p.length)).all (runEntry p entries h)

def Solved (p : List Nat) : Prop := ∃ entries, runAll p entries = true

theorem solve {p : List Nat} {h d : Nat} (cert : Solved p)
    (hh : h < 2^p.length) (hd : d < 2^p.length) (sub : d &&& h = d) :
    ∃ t, check (input p h d) t (domain p h d) = true := by
  obtain ⟨entries,hc⟩ := cert
  have ok := List.all_eq_true.mp (List.all_eq_true.mp hc h (List.mem_range.mpr hh))
    d (List.mem_range.mpr hd)
  unfold runEntry at ok
  rw [ite_eq_left (show Nat.beq (Nat.land d h) d = true from Nat.beq_eq.mpr sub)] at ok
  split at ok
  · exact ⟨_,ok⟩
  · contradiction

def allParts : List (List Nat) := ((List.range 31).map (fun k => [k+1])) ++ allPartitions

end Koala6980.Quick
