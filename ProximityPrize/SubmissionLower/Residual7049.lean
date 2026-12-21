import ProximityPrize.SubmissionLower.Roster7049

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


def firstBank : Class4 := ((450,144,69,144),2350000)
def finalBank : Class4 := ((570,190,95,190),2350000)
def secondBank : Class4 := ((60,19,9,19),800)

def otherBank : Class4 := ((60,19,9,19),2400)

lemma second_le_other : leClass4 secondBank otherBank := by
  exact ⟨⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,by decide⟩

def heldRoom (v : Class4) : Class4 :=
  ((16-v.1.1,5-v.1.2.2.2,2-v.1.2.2.1,5-v.1.2.2.2),800)

def boundAt (v : Class4) : Boundary := ⟨firstBank,finalBank,otherBank,heldRoom v⟩

def difficult (d r u : ℕ) : Prop :=
  (r = 2 ∧ u = 1 ∧ d ≤ 8) ∨ (r = 3 ∧ u = 1 ∧ 5 ≤ d ∧ d ≤ 11) ∨
  (r = 4 ∧ 9 ≤ d ∧ d ≤ 13 ∧ u ≤ 2)

instance (d r u : ℕ) : Decidable (difficult d r u) := by unfold difficult; infer_instance

def tough (x : Class4) := difficult x.1.1 x.1.2.2.2 x.1.2.2.1

def limited (x : Class4) := x.1.1 ≤ 16 ∧ x.1.2.2.2 ≤ 5 ∧ x.1.2.2.1 ≤ 2

structure Census (A : Finset K) (J : Marks) (prop : Poly4 → Prop) : Prop where
  bound : ∀ S, Roster prop S → leClass4 (volume S) secondBank
  wide : ∀ S, Roster prop S → S.Nonempty → ¬limited (volume S) →
    Split A J firstBank otherBank (product S)
  tight : ∀ S, Roster prop S → S.Nonempty → ¬tough (volume S) →
    Split A J firstBank otherBank (product S) ∨ Split A J finalBank otherBank (product S)

def Rare (A : Finset K) (J : Marks) (p : Poly4) : Prop :=
  ¬Split A J firstBank otherBank p ∧ ¬Split A J finalBank otherBank p

def isolate (A : Finset K) (J : Marks) (S : Finset Poly4) := A \ loci A J S

lemma isolate_sub : isolate A J S ⊆ A := Finset.sdiff_subset

lemma isolate_avoid (h : ∀ γ, (J γ).IsPrime) (γ) (hγ : γ ∈ isolate A J S) :
    product S ∉ J γ := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hγ
  intro he
  obtain ⟨p,hp,ht⟩ := ((h γ).prod_mem_iff_exists_mem S).mp he
  exact hb (in_loci hp ha ht)

lemma nonempty_hit (hp : Irreducible p) (hn : ¬Split A J x y p) :
    ∃ γ ∈ A, p ∈ J γ := by
  by_contra! h
  apply hn
  refine ⟨1,1,?_,?_,?_,fun γ hγ hg => False.elim (h γ hγ hg)⟩
  · rw [one_mul]
    exact fun h' => hp.not_isUnit (isUnit_of_dvd_one h')
  · simpa using hasCap4_C x 1
  · simpa using hasCap4_C y 1

lemma isolate_distinct (hp : Irreducible p)
    (hn : ¬Split (isolate A J S) J x y p) (hq : q ∈ S) : ¬Associated p q := by
  obtain ⟨γ,hγ,hm⟩ := nonempty_hit hp hn
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hγ
  exact fun ha' => hb (in_loci hq ha ((J γ).mem_of_dvd ha'.dvd hm))

lemma Census.limit (c : Census A J prop) (h : Roster prop S)
    (hs : ∀ p ∈ S, ¬Split A J firstBank otherBank p) : limited (volume S) := by
  by_cases hn : S.Nonempty
  · by_contra he
    obtain ⟨p,hp,hx⟩ := h.split (c.wide S h hn he)
    exact hs p hp hx
  have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hz (i : Fin 5) : coord5 (volume S) i = 0 := by
    rw [coord_vol S h.ne,he,Finset.sum_empty]
  exact ⟨(hz 0).le.trans (Nat.zero_le _),(hz 3).le.trans (Nat.zero_le _),(hz 2).le.trans (Nat.zero_le _)⟩

lemma Census.tough (c : Census A J prop) (h : Roster prop S) (hs : ∀ p ∈ S, Rare A J p)
    (hn : S.Nonempty) : tough (volume S) := by
  by_contra he
  rcases c.tight S h hn he with he|he
  · obtain ⟨p,hp,hx⟩ := h.split he
    exact (hs p hp).1 hx
  · obtain ⟨p,hp,hx⟩ := h.split he
    exact (hs p hp).2 hx

structure Selected (A : Finset K) (J : Marks) (prop : Poly4 → Prop) (S : Finset Poly4)
    : Prop extends Roster prop S where
  rare : ∀ p ∈ S, Rare A J p
  most : ∀ T, Roster prop T → (∀ p ∈ T, Rare A J p) → T.card ≤ S.card

lemma Census.choose (c : Census A J prop) : ∃ S, Selected A J prop S := by
  let picked (n : ℕ) := ∃ S, Roster prop S ∧ (∀ p ∈ S, Rare A J p) ∧ S.card = n
  have bound (T) (h : Roster prop T) (hs : ∀ p ∈ T, Rare A J p) : T.card ≤ 2 :=
    h.size.trans (c.limit h (fun p hp => (hs p hp).1)).2.2
  have he : picked 0 := by
    refine ⟨∅,?_,by simp, rfl⟩
    constructor <;> simp
  have hex : ∃ S, Roster prop S ∧ (∀ p ∈ S, Rare A J p) ∧
      ∀ n, picked n → n ≤ S.card := by
    by_cases h2 : picked 2
    · obtain ⟨S,h,hs,h2⟩ := h2
      refine ⟨S,h,hs,fun n hn => ?_⟩
      obtain ⟨T,h',hs',rfl⟩ := hn
      rw [h2]
      exact bound T h' hs'
    have b (n) (hn : picked n) : n ≤ 1 := by
      obtain ⟨T,h',hs',rfl⟩ := hn
      have hx := bound T h' hs'
      have ht : T.card ≠ 2 := fun ht => h2 ⟨T,h',hs',ht⟩
      omega
    by_cases h1 : picked 1
    · obtain ⟨S,h,hs,h1⟩ := h1
      exact ⟨S,h,hs,fun n hn => (b n hn).trans h1.ge⟩
    obtain ⟨S,h,hs,h0⟩ := he
    refine ⟨S,h,hs,fun n hn => ?_⟩
    have hn1 : n ≠ 1 := fun hh => h1 (hh ▸ hn)
    have hn' := b n hn
    omega
  obtain ⟨S,h,hs,hm⟩ := hex
  exact ⟨S,h,hs,fun T h' hs' => hm _ ⟨T,h',hs',rfl⟩⟩


end
end Koala7049
