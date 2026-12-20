import ProximityPrize.SubmissionLower.StaticCross7049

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

lemma advance (L : Poly4 → ℕ) (S T : Finset Poly4) (hT : T ⊆ S)
    (a b : Rate) (hc : ∀ p ∈ S \ T, L p ≤ fee b (exactClass4 p))
    (hs : ∀ p ∈ S, p ≠ 0) {c : Class4} (hb : leClass4 (volume S) c) :
    (∑ p ∈ S, L p) + fee (fun i => max (a i) (b i)) (volume T) ≤
      (∑ p ∈ T, L p) + fee a (volume S) + fee (diff a b) c := by
  let r : Rate := fun i => max (a i) (b i)
  have hta : fee r (volume T) = ∑ p ∈ T, fee r (exactClass4 p) :=
    fee_vol T (fun p hp => hs p (hT hp)) r
  have hsa : fee r (volume S) = ∑ p ∈ S, fee r (exactClass4 p) := fee_vol S hs r
  have hsd : (∑ p ∈ S \ T, L p) ≤ ∑ p ∈ S \ T, fee r (exactClass4 p) :=
    Finset.sum_le_sum fun p hp => (hc p hp).trans
      (fee_mono (fun i => le_max_right (a i) (b i)) (leClass4_refl _))
  have heq : r = fun i => a i + diff a b i := by
    funext i
    unfold r diff
    omega
  have hfee : fee r (volume S) ≤ fee a (volume S) + fee (diff a b) c := by
    rw [heq, fee_add]
    exact Nat.add_le_add_left (fee_mono (fun _ => le_rfl) hb) _
  have ha := Finset.sum_sdiff (f := L) hT
  have hf := Finset.sum_sdiff (f := fun p => fee r (exactClass4 p)) hT
  change (∑ p ∈ S, L p) + fee r (volume T) ≤ _
  omega

variable {A B : Finset K} {J : Marks} {P p q : Poly4} {S T : Finset Poly4}
  {x y z : Class4} {σ : Share} {R : Pricing} {a : Lot} {xs : List Lot}
  {prop : Poly4 → Prop}

def Slope (A : Finset K) (J : Marks) : Prop :=
  ∀ p, Irreducible p → 1 ≤ (exactClass4 p).1.2.1 →
    (exactClass4 p).1.2.1 < p7000 → (exactClass4 p).1.2.2.1 = 0 →
    ∃ q : Poly4, ¬p ∣ q ∧ HasCap4 q (slopeY (exactClass4 p)) ∧
      ∀ γ ∈ A, p ∈ J γ → q ∈ J γ

def Lots (A : Finset K) (J : Marks) : List Lot → (Poly4 → Prop) → Prop
  | [], h => ∀ p, h p
  | a :: xs, h => ∃ q, Covers A J a q ∧ Lots A J xs (fun p => p ^ a.num ∣ q → h p)

lemma Lots.mono (ha : Lots A J xs prop) {target : Poly4 → Prop} (hb : B ⊆ A)
    (h : ∀ p, prop p → target p) : Lots B J xs target := by
  induction xs generalizing prop target with
  | nil => rw [Lots] at ha ⊢; exact fun p => h p (ha p)
  | cons a xs ih =>
    rw [Lots] at ha ⊢
    obtain ⟨q,hq,ht⟩ := ha
    exact ⟨q,hq.restrict hb,ih ht (fun p hi hd => h p (hi hd))⟩

lemma Lots.prefix {ys : List Lot} (ha : Lots A J xs prop) (hy : Available A J ys) :
    Lots A J (ys ++ xs) prop := by
  induction ys with
  | nil => exact ha
  | cons b ys ih =>
    obtain ⟨q,hq⟩ := hy b List.mem_cons_self
    rw [List.cons_append,Lots]
    exact ⟨q,hq,(ih (fun a ht => hy a (List.mem_cons_of_mem _ ht))).mono
      (Finset.Subset.refl _) (fun _ hh _ => hh)⟩

def Split (A : Finset K) (J : Marks) (b c : Class4) (p : Poly4) : Prop :=
  ∃ q t : Poly4, ¬p ∣ q*t ∧ HasCap4 q b ∧ HasCap4 t c ∧
    ∀ γ ∈ A, p ∈ J γ → q*t ∈ J γ

structure Boundary where
  small : Class4
  large : Class4
  second : Class4
  room : Class4

structure Closure (A : Finset K) (J : Marks) (prop : Poly4 → Prop) (b : Boundary) : Prop where
  all : ∀ p, Irreducible p → prop p → 1 ≤ (exactClass4 p).1.2.2.1 → 1 ≤ p.degreeOf 3 →
    Split A J b.small b.second p ∨ Split A J b.large b.second p
  scarce : ∀ T : Finset Poly4, (∀ p ∈ T, Irreducible p) →
    (∀ p ∈ T, ∀ q ∈ T, Associated p q → p = q) →
    (∀ p ∈ T, prop p ∧ 1 ≤ (exactClass4 p).1.2.2.1 ∧ 1 ≤ p.degreeOf 3 ∧
      ¬Split A J b.small b.second p) → leClass4 (volume T) b.room

def proper (p : Poly4) : Prop :=
  1 ≤ p.degreeOf 3 ∧ p.degreeOf 3 < p7000 ∧ 1 ≤ (exactClass4 p).1.2.1 ∧
    (exactClass4 p).1.2.1 < p7000

def nextBox (x : Class4) (a : Lot) := trim (minClass x (divClass a.cap a.num))

lemma size_next (f : Factors P) (hs : S ⊆ f.s) (hb : leClass4 (volume S) x)
    (h : Covers A J a q) (ht : T ⊆ S) (hpow : ∀ p ∈ T, p ^ a.num ∣ q) :
    leClass4 (volume T) (nextBox x a) := by
  have he := leClass4_trans (vol_mono (fun p hp => (f.irr _ (hs hp)).ne_zero) ht) hb
  refine trim_upper (vol_ch _) (of_coord_le fun i => ?_)
  rw [coord_min]
  refine le_min (coord_le he i) ?_
  rw [coord_div,coord_vol _ (fun p hp => (f.irr p (hs (ht hp))).ne_zero),
    Nat.le_div_iff_mul_le (show 0 < a.num from Nat.succ_pos _),mul_comm]
  exact mass_dvd f (ht.trans hs) h.ne h.cap a.num hpow i

def toll (σ : Share) (A : Finset K) (J : Marks) (p : Poly4) := σ.bill (locus A J p)

lemma single_fee (e : AllOrders σ R A J) (hp : Irreducible p)
    (hc : Chamber4 x.1) (hd : Chamber4 y.1)
    (hx : leClass4 (exactClass4 p) x) (hy : HasCap4 q y) (hg : R.guards x y = true)
    (hn : ¬ p ∣ q) (hv : ∀ γ ∈ A, p ∈ J γ → q ∈ J γ) :
    toll σ A J p ≤ fee (R.rates x y) (exactClass4 p) := by
  apply σ.bill_le.mpr
  exact (e 1 le_rfl).simple hp hn hc hd hx hy hg (Finset.filter_subset _ _)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    (fun γ hγ => hv γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)

lemma row_fee (e : AllOrders σ R A J) (hp : Irreducible p) (hz : proper p)
    (hc : Chamber4 x.1) (hd : Chamber4 a.cap.1)
    (hx : leClass4 (exactClass4 p) x) (h : Covers A J a q) (hg : R.guards x a.cap = true)
    (hn : ¬p ^ a.num ∣ q) :
    toll σ A J p ≤ fee (R.rates x a.cap) (exactClass4 p) := by
  have hh := mt (pow_dvd_of_forall_hasseZ4_dvd hp hz.1 hz.2.1 a.m q) hn
  push Not at hh
  obtain ⟨r,hr,hn⟩ := hh
  have hder : HasCap4 (hasseZ4 r q) a.cap :=
    hasCap4_mono (c1 := (a.cap.1,a.cap.2 - r)) ⟨leCap4_refl _,Nat.sub_le _ _⟩ (hasCap4_hasseZ4 r h.cap)
  exact single_fee (x:=x) (y:=a.cap) e hp hc hd hx hder hg hn
    (fun γ hγ _ => h.van γ hγ r hr)


end
end Koala7049
