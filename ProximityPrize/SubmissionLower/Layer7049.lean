import ProximityPrize.SubmissionLower.TailWalk7049
import ProximityPrize.SubmissionLower.CleanCount7024
import ProximityPrize.SubmissionLower.Rounded7039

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


variable {A B : Finset K} {J : Marks} {P p q : Poly4} {S T : Finset Poly4}
  {x y z : Class4} {σ : Share} {R : Pricing} {a : Lot} {xs : List Lot}
  {prop : Poly4 → Prop} {b : Boundary}

  {r : Rate} {c : ℕ}

def start (a : Lot) := trim (divClass a.cap a.num)

def valid (R : Pricing) (b : Boundary) (a : Lot) (xs : List Lot) : Prop :=
  1 ≤ a.m ∧ a.cap.1.1 < p7000 ∧ SelfOK R a.cap ∧ tailOK R b xs (start a)

instance (R : Pricing) (b : Boundary) (a : Lot) (xs : List Lot) :
    Decidable (valid R b a xs) := by unfold valid; infer_instance

def layerPrice (R : Pricing) (b : Boundary) (a : Lot) (xs : List Lot) (r : Rate) (c : ℕ) :=
  c + fee r a.cap + tailFee R b xs (fun i => a.num * r i) (start a)

def Supported (σ : Share) (R : Pricing) (A : Finset K) (J : Marks)
    (a : Lot) (P : Poly4) (r : Rate) : Prop :=
  ∀ p : Poly4, Irreducible p → p ∣ P → leClass4 (exactClass4 p) a.cap →
    (exactClass4 p).2 = 0 → 1 ≤ (exactClass4 p).1.2.2.1 → StaticBound A J R p →
      σ.bill (locus A J p) ≤ fee r (exactClass4 p)

lemma layer_part (W : WindowCert) (f : Factors P) (σ : Share) :
    σ.bill A ≤ (cheap f A J).card + σ.bill (loci A J (fixedPrimes f)) +
      σ.bill (loci A J (heavy W f)) + σ.bill (restMarks W A J f) := by
  let C := cheap f A J ∪ loci A J (fixedPrimes f) ∪ loci A J (heavy W f)
  have h : A ⊆ C ∪ restMarks W A J f := by
    intro γ hγ
    by_cases hm : γ ∈ C
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ,hm⟩)
  refine (σ.bill_mono h).trans ((σ.bill_union _ _).trans (Nat.add_le_add ?_ le_rfl))
  exact (σ.bill_union _ _).trans (Nat.add_le_add ((σ.bill_union _ _).trans
    (Nat.add_le_add (σ.bill_card _) le_rfl)) le_rfl)

lemma total_cap (f : Factors P) (h : Covers A J a P) :
    leClass4 (allocated f (setup a.m) ∅) a.cap := by
  refine of_coord_le fun i => ?_
  rw [allocated,Finset.sdiff_empty,coord_add,coord_add,coord_scale]
  exact (mass_coord f _ i).trans (coord_le (mass_le f h.ne h.cap) i)

lemma piece_cap (h : Covers A J a P) (hp : p ∣ P) : leClass4 (exactClass4 p) a.cap :=
  leClass4_trans (exactClass4_le_of_dvd h.ne hp) (leClass4_exactClass4_of_hasCap4 h.cap)

lemma layer_rest (e : AllOrders σ R A J) (f : Factors P) (h : Covers A J a P)
    (ok : valid R b a xs) (hr : ∀ i, moving R a.cap a.m i ≤ r i) :
    σ.bill (restMarks (setup a.m) A J f) ≤ fee r (mass (light f (setup a.m)) f.m) := by
  let W := setup a.m
  have hs : light f W ⊆ f.s := Finset.filter_subset _ _
  have hc := ok.2.2.1
  refine le_trans ?_ (fee_mono hr (leClass4_refl _))
  apply σ.bill_le.mpr
  refine moving_count (e a.m ok.1) f (light f W) hs (fun p hp => (Finset.mem_filter.mp hp).2.2.2)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1,
      lt_of_le_of_lt (piece_cap h (f.dvd (hs hp))).2 hc.2.1⟩) hc.1
    (allocation_le (total_cap f h)).1 hc.2.2.1 hc.2.2.2 Finset.sdiff_subset ?_ ?_
  · intro γ hγ i hi
    exact h.van γ (Finset.mem_sdiff.mp hγ).1 i hi
  · intro γ hγ
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hγ
    exact active_light (W := W) f ha
      (fun h' => hn (Finset.mem_union_left _ (Finset.mem_union_left _ h')))
      (fun h' => hn (Finset.mem_union_left _ (Finset.mem_union_right _ h')))
      (fun h' => hn (Finset.mem_union_right _ h'))

lemma layer_walk (e : AllOrders σ R A J) (sl : Slope A J)
    (f : Factors P) (h : Covers A J a P) (ok : valid R b a xs)
    (lots : Lots A J xs (fun p => p ^ a.num ∣ P → prop p)) (closed : Closure A J prop b)
    (r : Rate) :
    σ.bill (loci A J (heavy (setup a.m) f)) ≤ a.num * fee r (volume (heavy (setup a.m) f)) +
      tailFee R b xs (fun i => a.num * r i) (start a) := by
  let S := heavy (setup a.m) f
  have hs : S ⊆ f.s := Finset.filter_subset _ _
  have hh (p) (hp : p ∈ S) : p ^ a.num ∣ P :=
    (pow_dvd_pow _ (Finset.mem_filter.mp hp).2.2.2).trans (f.power (hs hp))
  have hc : leClass4 (volume S) (start a) := by
    refine trim_upper (vol_ch _) (of_coord_le fun i => ?_)
    rw [coord_div,coord_vol _ (fun p hp => (f.irr p (hs hp)).ne_zero),
      Nat.le_div_iff_mul_le (show 0 < a.num from Nat.succ_pos _),mul_comm]
    exact mass_dvd f hs h.ne h.cap a.num hh i
  have hz (p) (hp : p ∈ S) : proper p := by
    have hle := piece_cap h (f.dvd (hs hp))
    obtain ⟨_,hpz,hpt,_⟩ := Finset.mem_filter.mp hp
    exact ⟨hpz,lt_of_le_of_lt hle.2 ok.2.2.1.2.1,hpt,
      lt_of_le_of_lt ((chamber4_exactClass4 p).2.1.trans hle.1.1) ok.2.1⟩
  rw [← fee_scale]
  exact σ.bill_biUnion.trans (walk e sl f hs hz
    (lots.mono (Finset.Subset.refl _) (fun p h' hp => h' (hh p hp))) closed (trim_ch _) hc ok.2.2.2 _)


end
end Koala7049
