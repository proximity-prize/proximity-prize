/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixHelper93
import ProximityPrize.SubmissionLower.SuffixFour93
import ProximityPrize.SubmissionLower.WideFreeSuffix93
import ProximityPrize.SubmissionLower.SuffixTickets93

/- Conditional payments from q280 and gunjoh001 8991a39f Apache-2.0.
   Codex GPT-6 adapts all four rewards to the 2412 suffix. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978.Band78A1.SuffixCredits93
noncomputable section
open K1_14 (Jet L)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass RowCaps orderOn)
open K1_14_2_2_4 (pairCap)
open Layer89.SuffixTier93 (Bank Point Above grade)
open Layer89.SuffixTier93.Dir (Entry Four OrdinaryRow OrdinaryOK Basis Entries4 Guard4 Ledger Holds)
open SuffixTickets93 (history conditional raw flags)
open scoped Classical
private structure Tier where
  q : ℕ
  ordinaryA : OrdinaryRow
  ordinaryC : OrdinaryRow
  entries : List Entry

def slot : Fin 4 → Tier := ![
  ⟨0,⟨⟨0,0,0⟩,0,[]⟩,⟨⟨0,0,0⟩,0,[]⟩,[]⟩,
  ⟨15,⟨⟨47,0,1⟩,19279,[2669]⟩,⟨⟨1,0,1818⟩,19279,[2669]⟩,[
    ⟨⟨3,1,57⟩,⟨1,1,1⟩,1,19279,19279,[2423, 2479, 2669]⟩,
    ⟨⟨4,1,35⟩,⟨1,1,1⟩,1,19279,19279,[2451, 2639, 2669]⟩,
    ⟨⟨5,1,1⟩,⟨1,1,1⟩,1,19279,19279,[2457, 2669]⟩]⟩,
  ⟨13,⟨⟨70,0,1⟩,23812,[2669]⟩,⟨⟨1,0,2591⟩,23812,[2669]⟩,[
    ⟨⟨1,1,54⟩,⟨1,1,1⟩,1,23812,23812,[2435, 2541, 2669]⟩,
    ⟨⟨2,1,32⟩,⟨1,1,1⟩,1,23812,23812,[2446, 2601, 2669]⟩,
    ⟨⟨3,1,15⟩,⟨1,1,1⟩,1,23812,23812,[2482, 2669]⟩,
    ⟨⟨4,1,1⟩,⟨1,1,1⟩,1,23812,23812,[2537, 2669]⟩]⟩,
  ⟨38,⟨⟨49,0,1⟩,42497,[2669]⟩,⟨⟨1,0,1582⟩,42497,[2669]⟩,[
    ⟨⟨1,1,54⟩,⟨1,1,1⟩,1,42497,42497,[2423, 2472, 2669]⟩,
    ⟨⟨2,1,31⟩,⟨1,1,1⟩,1,42497,42497,[2418, 2446, 2559, 2669]⟩,
    ⟨⟨3,1,15⟩,⟨1,1,1⟩,1,42497,42497,[2447, 2593, 2669]⟩,
    ⟨⟨4,1,1⟩,⟨1,1,1⟩,1,42497,42497,[2490, 2669]⟩]⟩]
def cuts (j : Fin 4) : List Point := (slot j).entries.map Entry.cut

theorem point_slope (j : Fin 4) : ∀ point ∈ cuts j, point.j = 1 := by
  fin_cases j <;> decide +kernel

def charged : List (Fin 25) := [6,8,20,21]

abbrev owner (i : Fin 25) : Fin 4 :=
  if i.val = 6 then 1 else if i.val = 8 then 2 else 3
abbrev bank (j : Fin 4) : Bank := ⟨SuffixHelper93.bank j,Oct86.side (SuffixHelper93.bank j).shape.U⟩
private abbrev zeroFour : Four := ⟨0,0,0,0⟩
abbrev wm (i : Fin 25) := WideFreeSuffix93.reserve (.inl i) + 1
abbrev q0 (i : Fin 25) := SuffixHelper93.reserve (owner i) + 1
abbrev qm (i : Fin 25) := (slot (owner i)).q
abbrev main (i : Fin 25) := (WideFreeSuffix93.bank (.inl i)).shape
private theorem slot_fit (i : Fin 25) (h : i ∈ charged) :
    (bank (owner i)).Fit (qm i) ∧ q0 i ≤ qm i ∧
      OrdinaryOK (bank (owner i)) (qm i) (slot (owner i)).ordinaryA (slot (owner i)).ordinaryC ∧
      Entries4 (bank (owner i)) (qm i) (q0 i) (slot (owner i)).entries ∧
      ∀ e ∈ cuts (owner i), Guard4 (bank (owner i)) zeroFour 1 1 (slot (owner i)).entries e := by
  simp only [charged,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private abbrev rawCap (i : Fin 25) (k : Fin 4) :=
  pairCap (main i) (bank (owner i)).shape k / (wm i * qm i)

private def scale (i : Fin 25) : Layer89.Scale :=
  ⟨qm i,(qm i + q0 i - 1)/q0 i,[(qm i,1,0)]⟩

private theorem cost_check (i : Fin 25) (h : i ∈ charged) (k : Fin 4) :
    Layer89.Costed (wm i) (q0 i) (pairCap (main i) (bank (owner i)).shape k)
      (rawCap i k) (scale i) := by
  simp only [charged,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    fin_cases k <;> decide +kernel

private theorem ledger (i : Fin 25) (mem : i ∈ charged) (k : Fin 4) :
    Ledger (bank (owner i)) (q0 i) (qm i) (cuts (owner i)) k (wm i) (main i) (rawCap i k) := by
  obtain ⟨fit,le,_,entries,guard⟩ := slot_fit i mem
  refine ⟨scale i,cost_check i mem k,?_⟩
  intro t mt
  have h : t = (qm i,1,0) := List.mem_singleton.mp mt
  subst t
  exact ⟨by simp [scale],zeroFour,(slot (owner i)).entries,1,1,
    by fin_cases k <;> rfl,entries,guard,fit,le,le_rfl⟩

private theorem min_checked (i : Fin 25) (h : i ∈ charged) (k : Fin 4) :
    min (history i k) (rawCap i k) ≤ conditional i k := by
  simp only [charged,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> fin_cases k <;> decide +kernel
variable {ht : ℕ} {D : PoleData ht} {Crt : CRTLift D} {word : K1.I → L}
theorem discount {S : Finset (Ideal Ambient)} {P H : Jet} (i : Fin 25) (mem : i ∈ charged)
    (data : Holds S P Crt word (bank (owner i)) (q0 i) (cuts (owner i)) H)
    (cp : RowCaps P (main i)) (pass : ∀ J ∈ S, orderOn J P (wm i))
    (k : Fin 4) (hist : mass S k ≤ history i k) : mass S k ≤ conditional i k := by
  obtain ⟨fit,le,ordinary,_,_⟩ := slot_fit i mem
  have small : wm i < K1.p := by fin_cases i <;> decide
  have bound := data.limit cp small pass fit le ordinary (ledger i mem k)
  exact (le_min hist bound).trans (min_checked i mem k)

private theorem unchanged : ∀ i : Fin 25, i ∉ charged → ∀ k : Fin 4, history i k = conditional i k := by
  decide +kernel
theorem raw_bound {a b d : Bool} {S : Fin 25 → Finset (Ideal Ambient)}
    (hist : ∀ i k, mass (S i) k ≤ history i k)
    (boost : ∀ i ∈ charged, flags a b d (SuffixTickets93.owner i) = true →
      ∀ k, mass (S i) k ≤ conditional i k) (i : Fin 25) (k : Fin 4) :
    mass (S i) k ≤ raw a b d i k := by
  unfold raw
  split
  · rename_i h
    by_cases mem : i ∈ charged
    · exact boost i mem h k
    exact (hist i k).trans_eq (unchanged i mem k)
  · exact hist i k
#print axioms discount
#print axioms raw_bound
end
end Koala6978.Band78A1.SuffixCredits93
