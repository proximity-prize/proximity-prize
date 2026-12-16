import ProximityPrize.SubmissionLower.MiddleMass6990

/- Conditional improvements to the actual kept masses. The tier method
   comes from gunjoh001 8991a39f-a753-47cb-aeb3-6ecbe7f1583e (Apache-2.0);
   the new probes and cash ledger come from math_7_exception. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleCredits6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Seeds Equation)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass)
open K1_14_2_2_4 (pairCap)
open Lower6960.Far6978RescueGeometry (Model Family word)
open Lower6960.PrefixRows (Common)
open WideRows6990 (Rows Initial shape helperBank helperShape helperOrder helperIndex order shape_small copies_pos
  needExtra history)
open WideData (Ext)
open Layer89 (Stage)
open Layer89.Ninety (Bank Point Above grade)
open Layer89.Ninety.Dir (Entry Four OrdinaryRow OrdinaryOK Basis Entries4 Guard4 Ledger Holds)
open scoped Classical

private structure Tier where
  q : ℕ
  ordinaryA : OrdinaryRow
  ordinaryC : OrdinaryRow
  entries : List Entry

def slot : Fin 5 → Tier := ![
  ⟨0,⟨⟨0,0,0⟩,0,[]⟩,⟨⟨0,0,0⟩,0,[]⟩,[]⟩,
  ⟨16,⟨⟨44,0,1⟩,16331,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨⟨1,0,1444⟩,16331,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,[
    ⟨⟨3,1,57⟩,⟨1,1,1⟩,1,16331,16331,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨4,1,35⟩,⟨1,1,1⟩,1,16331,16331,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨5,1,1⟩,⟨1,1,1⟩,1,16331,16331,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩]⟩,
  ⟨15,⟨⟨61,0,1⟩,20265,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨⟨1,0,1911⟩,20265,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,[
    ⟨⟨1,1,54⟩,⟨1,1,1⟩,1,20265,20265,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨2,1,32⟩,⟨1,1,1⟩,1,20265,20265,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨3,1,15⟩,⟨1,1,1⟩,1,20265,20265,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨4,1,1⟩,⟨1,1,1⟩,1,20265,20265,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩]⟩,
  ⟨40,⟨⟨47,0,1⟩,45447,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨⟨1,0,1607⟩,45447,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,[
    ⟨⟨1,1,54⟩,⟨1,1,1⟩,1,45447,45447,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨2,1,31⟩,⟨1,1,1⟩,1,45447,45447,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨3,1,15⟩,⟨1,1,1⟩,1,45447,45447,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨4,1,1⟩,⟨1,1,1⟩,1,45447,45447,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩]⟩,
  ⟨110,⟨⟨47,0,1⟩,81298,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,⟨⟨1,0,1404⟩,81298,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,[
    ⟨⟨1,1,35⟩,⟨1,1,1⟩,1,81298,81298,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨2,1,17⟩,⟨1,1,1⟩,1,81298,81298,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩,
    ⟨⟨3,1,1⟩,⟨1,1,1⟩,1,81298,81298,[2390,2391,2392,2393,2396,2408,2450,2570,2619]⟩]⟩]

def cuts (j : Fin 5) : List Point := (slot j).entries.map Entry.cut

private theorem point_slope (j : Fin 5) : ∀ point ∈ cuts j, point.j = 1 := by
  fin_cases j <;> decide +kernel

def charged : List (Fin 25) := [6,8,20,21,22,23,24]

def newCap (i : Fin 25) : Fin 4 → ℕ :=
  match i.val with
  | 6 => ![570,13991,62459,486126]
  | 8 => ![558,14526,65440,650238]
  | 20 => ![362,9578,43071,387032]
  | 21 => ![280,11544,48774,486626]
  | 22 => ![262,11544,48774,486626]
  | 23 => ![312,8030,36299,354227]
  | 24 => ![256,9113,38666,392630]
  | _ => history i

private abbrev bank (j : Fin 5) : Bank := ⟨helperBank j,Oct86.side (helperShape j).U⟩
private abbrev zeroFour : Four := ⟨0,0,0,0⟩
private abbrev wm (i : Fin 25) := order (.inl i)
abbrev owner (i : Fin 25) := helperIndex (.inl i)
private abbrev q0 (i : Fin 25) := helperOrder (owner i)
private abbrev qm (i : Fin 25) := (slot (owner i)).q
private abbrev main (i : Fin 25) := shape (.inl i)

private theorem slot_fit (i : Fin 25) (h : i ∈ charged) :
    (bank (owner i)).Fit (qm i) ∧ q0 i ≤ qm i ∧
      OrdinaryOK (bank (owner i)) (qm i) (slot (owner i)).ordinaryA (slot (owner i)).ordinaryC ∧
      Entries4 (bank (owner i)) (qm i) (q0 i) (slot (owner i)).entries ∧
      ∀ e ∈ cuts (owner i), Guard4 (bank (owner i)) zeroFour 1 1 (slot (owner i)).entries e := by
  simp only [charged,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private abbrev rawCap (i : Fin 25) (k : Fin 4) :=
  pairCap (main i) (bank (owner i)).shape k / (wm i * qm i)

private def scale (i : Fin 25) : Layer89.Scale :=
  ⟨qm i,(qm i + q0 i - 1)/q0 i,[(qm i,1,0)]⟩

private theorem cost_check (i : Fin 25) (h : i ∈ charged) (k : Fin 4) :
    Layer89.Costed (wm i) (q0 i) (pairCap (main i) (bank (owner i)).shape k)
      (rawCap i k) (scale i) := by
  simp only [charged,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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

private theorem stage_info (i : Fin 25) (h : i ∈ charged) :
    0 < i.val ∧ needExtra i ∧ wm i < p ∧ (bank (owner i)).shape.J ≤ (bank (owner i)).shape.B := by
  simp only [charged,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold needExtra Layer89.boost <;> decide +kernel

private theorem min_checked (i : Fin 25) (h : i ∈ charged) (k : Fin 4) :
    min (history i k) (rawCap i k) ≤ newCap i k := by
  simp only [charged,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;> decide +kernel

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

def qualifies (R : Rows F Crt) (j : Fin 5) : Prop :=
  ∃ e ∈ cuts j, Above e (grade (R.exception j))

theorem conditional_bound (ini : Initial R) (i : Fin 25) (mem : i ∈ charged)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (boost : qualifies R (owner i)) (k : Fin 4) : mass (ini.kept i.val) k ≤ newCap i k := by
  let e : Ext := .inl i
  let j := owner i
  let prep := R.slot j
  let S := ini.kept i.val
  obtain ⟨pos,required,small,bankSmall⟩ := stage_info i mem
  have extra (J : Ideal Ambient) (hJ : J ∈ S) := (ini.kept_pass hJ i pos le_rfl).2.1 required
  have stage : Stage S (R.free e) (bank j).shape :=
    Layer89.makeStage (fun _ hJ => ⟨(ini.kept_geom hJ).1,(ini.kept_geom hJ).2.1⟩)
      bankSmall (prep.free_ne e) (prep.free_caps e) (shape_small e)
      (R.fixedFree e) (fun _ hJ => (ini.kept_geom hJ).2.2.2.1 e) (fun J hJ => (extra J hJ).2.1)
  obtain ⟨point,pointMem,above⟩ := boost
  have nonunit : R.exception j ≠ 1 := by
    intro h
    have pos : 0 < point.j := (show 0 < 1 by decide).trans_le (point_slope j point pointMem).symm.le
    have b := above.2.1
    rw [h] at b
    change point.j ≤ (1 : Jet).natDegree at b
    simp at b
    omega
  obtain ⟨ir,sl,us,div⟩ := prep.kind.resolve_left nonunit
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  have nc := Layer89.lower_moving (prep.no_moving e) (copies_pos e)
  have relativelyPrime : IsRelPrime (R.exception j) (R.free e) :=
    ir.isRelPrime_iff_not_dvd.mpr (fun dvd =>
      Layer89.avoid nc ir dvd us sl (div _ prep.helper_mem))
  have good := WideHelper6990.bank_ok j
  have seedSmall : (bank j).shape.U < p := by
    exact (show ∀ a : Fin 5, (bank a).shape.U < p from by intro a; fin_cases a <;> decide) j
  have basis : Basis (R.free e) Crt (word M) (bank j) (fun _ => (bank j).side) (q0 i) (cuts j) := by
    refine ⟨point,pointMem,R.exception j,good,lo,hi,Nat.succ_pos _,ir.ne_zero,relativelyPrime,above,
      Layer89.Ninety.Dir.forced (by omega) seedSmall ir us ?_⟩
    exact fun Q inside => div Q inside
  have all : Holds S (R.free e) Crt (word M) (bank j) (q0 i) (cuts j) (R.helper j) :=
    ⟨basis,stage,prep.free_ne e,R.helper_caps _ _ prep.helper_mem,nc,
      (fun J hJ => (extra J hJ).1),fun J hJ => (extra J hJ).2.2⟩
  obtain ⟨fit,le,ordinary,_,_⟩ := slot_fit i mem
  have bound := all.limit (prep.free_caps e) small
    (fun _ hJ => (ini.kept_pass hJ i pos le_rfl).1.1) fit le ordinary (ledger i mem k)
  exact (le_min (ini.history_bound lo hi i.val i.isLt k) bound).trans (min_checked i mem k)

#print axioms conditional_bound

end
end Koala6978.Band78A1.MiddleCredits6990
