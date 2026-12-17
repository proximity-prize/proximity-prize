/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixMass93
import ProximityPrize.SubmissionLower.SuffixTickets93

/- All eight unconditional tier ledgers meet on the actual descending family.
   Codex GPT-6, from private q280 and gunjoh001 8991a39f (Apache-2.0). -/
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixHistory93
noncomputable section
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono RowCaps orderOn)
open Layer89.SuffixTier93.Dir.History93
open Layer89.SuffixTier93.Dir.History93.Top (cap22 cap23 cap24 ordinary_ok ledger22 ledger23 ledger24)
open SuffixTickets93 (history)
open scoped Classical

abbrev Kept := Fin 25 → Finset (Ideal Ambient)
variable {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {S : Kept}

def Early (S : Kept) (Crt : CRTLift D) (word : K1.I → L) (i : Fin 25)
    (u : Layer89.SuffixTier93.Bank) (q : ℕ) : Prop :=
  ∃ P H : Jet, Layer89.SuffixTier93.Dir.Holds (S i) P Crt word u q es H ∧
    RowCaps P (shape (.inl i)) ∧ ∀ J ∈ S i, orderOn J P (order (.inl i))

structure Evidence (S : Kept) (Crt : CRTLift D) (word : K1.I → L) : Prop where
  initial : ∀ k, mass (S 0) k ≤ history 0 k
  first : mass (S 1) 0 ≤ 15354
  second : mass (S 2) 0 ≤ 10979
  fifth : ∀ k : Fin 4, k ≠ 3 → mass (S 5) k ≤ history 5 k
  s6 : Early S Crt word 6 H1.u 2
  s8 : Early S Crt word 8 H2.u 5
  s11 : Early S Crt word 11 H2.u 5
  s20 : Early S Crt word 20 H3.u 18
  s21 : Early S Crt word 21 H3.u 18
  s22 : Early S Crt word 22 Top.u 59
  s23 : Early S Crt word 23 Top.u 59
  s24 : Early S Crt word 24 Top.u 59

private def stages : List (Fin 25) := [6,8,11,20,21,22,23,24]
private def price (i : Fin 25) : Fin 4 → ℕ :=
  match i.val with
  | 6 => H1.cap6.get
  | 8 => H2.cap8.get
  | 11 => H2.cap11.get
  | 20 => H3.cap20.get
  | 21 => H3.cap21.get
  | 22 => cap22.get
  | 23 => cap23.get
  | 24 => cap24.get
  | _ => fun _ => 0

private theorem tier (e : Evidence S Crt word) (i : Fin 25) (mem : i ∈ stages) (k : Fin 4) :
    mass (S i) k ≤ price i k := by
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_,_,t,c,p⟩ := e.s6
    exact t.limit c (by decide) p (by decide) (by decide) H1.ordinary_ok (H1.ledger6 k)
  · obtain ⟨_,_,t,c,p⟩ := e.s8
    exact t.limit c (by decide) p (by decide) (by decide) H2.ordinary_ok (H2.ledger8 k)
  · obtain ⟨_,_,t,c,p⟩ := e.s11
    exact t.limit c (by decide) p (by decide) (by decide) H2.ordinary_ok (H2.ledger11 k)
  · obtain ⟨_,_,t,c,p⟩ := e.s20
    exact t.limit c (by decide) p (by decide) (by decide) H3.ordinary_ok (H3.ledger20 k)
  · obtain ⟨_,_,t,c,p⟩ := e.s21
    exact t.limit c (by decide) p (by decide) (by decide) H3.ordinary_ok (H3.ledger21 k)
  · obtain ⟨_,_,t,c,p⟩ := e.s22
    exact t.limit c (by decide) p (by decide) (by decide) ordinary_ok (ledger22 k)
  · obtain ⟨_,_,t,c,p⟩ := e.s23
    exact t.limit c (by decide) p (by decide) (by decide) ordinary_ok (ledger23 k)
  · obtain ⟨_,_,t,c,p⟩ := e.s24
    exact t.limit c (by decide) p (by decide) (by decide) ordinary_ok (ledger24 k)

private def prev (i : Fin 25) : Fin 25 := ⟨i.val-1,(Nat.sub_le ..).trans_lt i.isLt⟩
private theorem check (i : Fin 25) (k : Fin 4) :
    history (prev i) k ≤ history i k ∨ (i ∈ stages ∧ price i k ≤ history i k) ∨
      (i = 1 ∧ k = 0) ∨ (i = 2 ∧ k = 0) ∨ (i = 5 ∧ k ≠ 3) := by
  fin_cases i <;> fin_cases k <;> decide +kernel

theorem history_bound (e : Evidence S Crt word) (sm : Antitone S) (i : Fin 25) (k : Fin 4) :
    mass (S i) k ≤ history i k := by
  obtain ⟨n,hn⟩ := i
  induction n with
  | zero => exact e.initial k
  | succ n ih =>
    let i : Fin 25 := ⟨n+1,hn⟩
    have step (j : Fin 25) (p : mass (S (prev j)) k ≤ history (prev j) k) :
        mass (S j) k ≤ history j k := by
      rcases check j k with le | ⟨mem,cap⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,nz⟩
      · exact ((mass_mono (sm (show prev j ≤ j from Nat.sub_le ..)) k).trans p).trans le
      · exact (tier e j mem k).trans cap
      · exact e.first
      · exact e.second
      · exact e.fifth k nz
    exact step i (ih (by omega))

#print axioms history_bound
end
end Koala6978.Band78A1.SuffixHistory93
