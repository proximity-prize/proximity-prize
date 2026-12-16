import ProximityPrize.SubmissionLower.Retain6990
import ProximityPrize.SubmissionLower.Basis91
import ProximityPrize.SubmissionLower.Layer89Data

/-!
Joint grade bounds for products retained at the last four opening prices.
The physical rank test and split projection come from gunjoh001's
Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The sparse
new probes and price coefficients are in math_6_cert.txt.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.JointPrice6990
noncomputable section

open Finset Polynomial
open K1 (I p)
open K1_14 (Jet L Shape)
open K1_14_1 (CRTLift PoleData)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open P1_7_4_1 (own_J_le_B caps_iff)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2 (ordinaryBudget)
open Gate6990 (Check90 cover90 request90)
open Layer89 (Above Force Point Tail grade)
open Lower6960.HelperSource (WidthGuard cutoffCount)
open Research6969.PhysicalWindow (Cover)
open _root_.Band78A1.Early80 (Trip mul3)
open scoped Classical Polynomial

def stage (i : Fin 4) : Fin 5 := ⟨i.val + 1, by have := i.isLt; omega⟩
abbrev bank (i : Fin 4) := Retain6990.bank (stage i)
abbrev side (i : Fin 4) := Retain6990.side (stage i)
def cap : Fin 4 → Point :=
  ![⟨26,6,247⟩, ⟨17,4,137⟩, ⟨11,2,132⟩, ⟨9,2,132⟩]

def Probe (i : Fin 4) (q : Point) : Prop :=
  Tail (request90 (bank i) 0 q.b q.j q.u) ∧ ∃ ends,
    Cover (Check90 (request90 (bank i) 0 q.b q.j q.u) (side i) (side i)) 2619 2390 ends

def points : Fin 4 → List Point :=
  ![[⟨11,0,204⟩, ⟨15,0,177⟩, ⟨18,0,147⟩, ⟨21,0,104⟩, ⟨25,0,27⟩, ⟨3,3,193⟩, ⟨13,3,137⟩, ⟨18,3,82⟩, ⟨23,3,1⟩, ⟨4,4,160⟩, ⟨10,4,124⟩, ⟨14,4,90⟩, ⟨17,4,57⟩, ⟨19,4,29⟩, ⟨22,4,1⟩, ⟨5,5,106⟩, ⟨10,5,69⟩, ⟨13,5,42⟩, ⟨15,5,22⟩, ⟨17,5,1⟩, ⟨6,6,29⟩, ⟨11,6,1⟩],
    [⟨11,0,94⟩, ⟨14,0,62⟩, ⟨16,0,32⟩, ⟨10,2,69⟩, ⟨3,3,79⟩, ⟨9,3,43⟩, ⟨12,3,15⟩, ⟨14,3,1⟩, ⟨4,4,23⟩, ⟨7,4,2⟩, ⟨5,4,22⟩, ⟨8,4,1⟩, ⟨11,3,42⟩, ⟨13,0,93⟩],
    [⟨7,0,91⟩, ⟨9,0,57⟩, ⟨10,0,34⟩, ⟨11,0,7⟩, ⟨6,1,80⟩, ⟨2,2,70⟩, ⟨4,2,52⟩, ⟨6,2,30⟩, ⟨8,2,1⟩, ⟨3,2,69⟩],
    [⟨6,0,100⟩, ⟨7,0,76⟩, ⟨8,0,44⟩, ⟨9,0,6⟩, ⟨8,1,1⟩, ⟨2,2,28⟩, ⟨3,2,13⟩, ⟨5,2,1⟩, ⟨4,2,12⟩]]

private theorem checks (i : Fin 4) (q : Point) (mem : q ∈ points i) :
    Probe i q := by
  fin_cases i
  · change q ∈ [⟨11,0,204⟩,⟨15,0,177⟩,⟨18,0,147⟩,⟨21,0,104⟩,⟨25,0,27⟩,⟨3,3,193⟩,⟨13,3,137⟩,⟨18,3,82⟩,⟨23,3,1⟩,⟨4,4,160⟩,⟨10,4,124⟩,⟨14,4,90⟩,⟨17,4,57⟩,⟨19,4,29⟩,⟨22,4,1⟩,⟨5,5,106⟩,⟨10,5,69⟩,⟨13,5,42⟩,⟨15,5,22⟩,⟨17,5,1⟩,⟨6,6,29⟩,⟨11,6,1⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2404,2408,2450,2468,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2404,2408,2450,2468,2570,2619], cover90 (by decide +kernel)⟩
  · change q ∈ [⟨11,0,94⟩,⟨14,0,62⟩,⟨16,0,32⟩,⟨10,2,69⟩,⟨3,3,79⟩,⟨9,3,43⟩,⟨12,3,15⟩,⟨14,3,1⟩,⟨4,4,23⟩,⟨7,4,2⟩,⟨5,4,22⟩,⟨8,4,1⟩,⟨11,3,42⟩,⟨13,0,93⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2404,2408,2450,2468,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
  · change q ∈ [⟨7,0,91⟩,⟨9,0,57⟩,⟨10,0,34⟩,⟨11,0,7⟩,⟨6,1,80⟩,⟨2,2,70⟩,⟨4,2,52⟩,⟨6,2,30⟩,⟨8,2,1⟩,⟨3,2,69⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2404,2408,2450,2468,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
  · change q ∈ [⟨6,0,100⟩,⟨7,0,76⟩,⟨8,0,44⟩,⟨9,0,6⟩,⟨8,1,1⟩,⟨2,2,28⟩,⟨3,2,13⟩,⟨5,2,1⟩,⟨4,2,12⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2404,2408,2450,2468,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2450,2452,2570,2619], cover90 (by decide +kernel)⟩
    · exact ⟨by decide, [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩

def coeff : Fin 4 → Trip :=
  ![![183614788005136,955246584022496,15759354050139], ![112405394015446,724103708056832,9051147187452], ![142188231551222,1182552351116092,13233296576346], ![101951048139496,1069983542025590,8108834047451]]

def fee : Fin 4 → ℕ :=
  ![8181772766241739, 3779867493025934, 3750943985381940, 2650104876986602]

def seedLimit (i : Fin 4) (a b : ℕ) : ℕ :=
  (points i).foldr (fun q n => if q.b ≤ a ∧ q.j ≤ b then min n (q.u-1) else n) (cap i).u

private theorem sparse_le (i : Fin 4) (G : Jet)
    (bound : seedDegree G ≤ (cap i).u)
    (avoids : ∀ q ∈ points i, ¬ Above q (grade G)) :
    seedDegree G ≤ seedLimit i (jetDegree G) G.natDegree := by
  unfold seedLimit
  generalize points i = qs at avoids ⊢
  induction qs with
  | nil => exact bound
  | cons q qs ih =>
    simp only [List.foldr_cons]
    have next := ih (fun z hz => avoids z (List.mem_cons_of_mem q hz))
    split
    next fits =>
      refine le_min next ?_
      by_contra! large
      exact avoids q (List.mem_cons_self ..) ⟨fits.1,fits.2,by change q.u ≤ seedDegree G; omega⟩
    · exact next

def nextShape : Fin 4 → Shape :=
  ![⟨0,376,84,3680⟩, ⟨0,484,108,7350⟩, ⟨0,632,139,13776⟩, ⟨0,644,141,20734⟩]

def sectionCap : Fin 4 → Fin 4 → ℕ :=
  ![![2932,28108,129672,908960], ![2588,31776,140078,1006950],
    ![2022,37143,167088,1818432], ![1579,45407,195940,2754312]]

def ordinary (i : Fin 4) (k : Fin 4) : ℕ :=
  if i = 3 then ordinaryBudget 132 9 k else 0

private theorem price_check (i : Fin 4) :
    ∀ a : Fin ((cap i).b+1), ∀ b : Fin ((cap i).j+1),
      b.val ≤ a.val → 0 < seedLimit i a.val b.val →
      (coeff i 0)*a.val + (coeff i 1)*b.val +
        (coeff i 2)*seedLimit i a.val b.val ≤ fee i ∧
      ∀ k, pairCap ⟨0,a.val,b.val,seedLimit i a.val b.val⟩ (nextShape i) k +
        ordinary i k ≤ sectionCap i k := by
  fin_cases i <;> decide +kernel

/-- Tests that pass on the entire product yield a joint bound for the
nonnegative projection increment of the corresponding class. -/
theorem physical_fee2390 {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (i : Fin 4)
    {G : Jet} (nz : G ≠ 0) (positive : 0 < seedDegree G) (b : Above (grade G) (cap i))
    (force : Force Crt word (bank i).shape (cutoffCount (bank i).shape 179526 h 0) (side i) G) :
    mul3 (coeff i) ![jetDegree G,G.natDegree,seedDegree G] ≤ fee i ∧
    ∀ k, Layer89.fee (nextShape i) k G + ordinary i k ≤ sectionCap i k := by
  have declines (q : Point) (hq : q ∈ points i) : ¬ Above q (grade G) := by
    intro good
    obtain ⟨tail,ends,cert⟩ := checks i q hq
    exact Retain6990.excludeRectangle cert (Retain6990.bank_ok (stage i))
      le_rfl (by fin_cases i <;> decide) le_rfl (by fin_cases i <;> decide) (by simp)
      (by fin_cases i <;> unfold WidthGuard <;> decide +kernel) tail (by decide) (by decide)
      lo hi (by omega) Crt word nz force good
  have seed := sparse_le i G b.2.2 declines
  have bill := price_check i ⟨jetDegree G, Nat.lt_succ_of_le b.1⟩
    ⟨G.natDegree, Nat.lt_succ_of_le b.2.1⟩ (own_J_le_B nz) (positive.trans_le seed)
  constructor
  · simp only [mul3,Fin.sum_univ_three]
    change coeff i 0 * jetDegree G + coeff i 1 * G.natDegree + coeff i 2 * seedDegree G ≤ fee i
    simpa only [add_assoc] using (Nat.add_le_add_left (Nat.mul_le_mul_left (coeff i 2) seed)
      ((coeff i 0)*jetDegree G + (coeff i 1)*G.natDegree)).trans bill.1
  · intro k
    have geom : K1_14_2_2.RowCaps G
        ⟨0,jetDegree G,G.natDegree,seedLimit i (jetDegree G) G.natDegree⟩ :=
      (caps_iff ..).mpr (fun j => by fin_cases j <;> first | exact le_rfl | exact seed)
    exact (Nat.add_le_add_right (Layer89.fee_le (t := nextShape i) (k := k)
      (by fin_cases i <;> decide) geom) _).trans (bill.2 k)

theorem physical_fee {h : ℕ} (lo : 2391 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (i : Fin 4)
    {G : Jet} (nz : G ≠ 0) (positive : 0 < seedDegree G) (b : Above (grade G) (cap i))
    (force : Force Crt word (bank i).shape (cutoffCount (bank i).shape 179526 h 0) (side i) G) :
    mul3 (coeff i) ![jetDegree G,G.natDegree,seedDegree G] ≤ fee i ∧
    ∀ k, Layer89.fee (nextShape i) k G + ordinary i k ≤ sectionCap i k :=
  physical_fee2390 (by omega) hi Crt word i nz positive b force

#print axioms physical_fee2390
#print axioms physical_fee

end
end Koala6978.Band78A1.JointPrice6990
