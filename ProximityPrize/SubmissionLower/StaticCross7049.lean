import ProximityPrize.SubmissionLower.Stock7049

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
open Koala7014.CascadePair (coord5 extraGuards)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section


variable {A B : Finset K} {p q P : Poly4} {J : Marks} {a : Lot}
  {x y : Class4} {σ : Share} {R : Pricing} {m : ℕ} {xs : List Lot}

def AllOrders (σ : Share) (R : Pricing) (A : Finset K) (J : Marks) : Prop :=
  ∀ d, 1 ≤ d → Estimates σ {R with depth := d} A J

lemma AllOrders.restrict (e : AllOrders σ R A J) (hb : B ⊆ A) : AllOrders σ R B J := fun d hd =>
  let h := e d hd
  ⟨h.depth_pos, h.c0, h.c1, h.prime,
    fun hp hn hX hY hy hpx hq hqy hg T ht => h.ordinary hp hn hX hY hy hpx hq hqy hg T (ht.trans hb),
    fun hp hpos hlt hQ hle hg he T ht => h.diagonal hp hpos hlt hQ hle hg he T (ht.trans hb),
    fun hp hn hQ hle hcap hlt hg he T ht => h.paired hp hn hQ hle hcap hlt hg he T (ht.trans hb),
    fun hp hn hQ hy hle hyle hcap hlt hg he T ht => h.paired2 hp hn hQ hy hle hyle hcap hlt hg he T (ht.trans hb)⟩

def Available (A : Finset K) (J : Marks) (xs : List Lot) : Prop :=
  ∀ a ∈ xs, ∃ q, Covers A J a q

def SelfOK (R : Pricing) (x : Class4) : Prop :=
  Chamber4 x.1 ∧ x.2 < p7000 ∧ R.guards x x = true ∧ extraGuards R.k x = true

instance (R : Pricing) (x : Class4) : Decidable (SelfOK R x) := by
  unfold SelfOK Chamber4; infer_instance

def moving (R : Pricing) (x : Class4) (m : ℕ) : Rate :=
  {R with depth := m}.moving x

def moving2 (R : Pricing) (x y : Class4) (m : ℕ) : Rate :=
  {R with depth := m}.moving2 x y

def crossFee (R : Pricing) (x : Class4) : List Lot → Rate
  | [] => R.static x
  | b :: bs => fun i => max (moving R x b.num i) (crossFee R b.cap bs i)

def crossOK (R : Pricing) (x : Class4) : List Lot → Prop
  | [] => Chamber4 x.1
  | b :: bs => SelfOK R x ∧ leClass4 b.cap x ∧ crossOK R b.cap bs

instance (R : Pricing) (x : Class4) (xs : List Lot) : Decidable (crossOK R x xs) := by
  induction xs generalizing x with
  | nil => rw [crossOK];unfold Chamber4;infer_instance
  | cons b bs ih =>
    haveI := ih b.cap
    rw [crossOK]
    unfold leClass4 leCap4
    infer_instance

lemma static_hasse (hz : (exactClass4 p).2 = 0) (i : ℕ) (hi : i ≠ 0) :
    hasseZ4 i p = 0 := by
  ext t
  rw [Koala7000.FloorBeforeFrob.coeff_hasseZ4,AddMonoidAlgebra.coeff_zero]
  have hx : p.coeff (t + Finsupp.single (3 : Fin 4) i) = 0 := by
    by_contra hn
    have h := (hasCap4_exactClass4 p _ (MvPolynomial.mem_support_iff.mpr hn)).1
    rw [hz,Finsupp.add_apply,Finsupp.single_eq_same] at h
    omega
  rw [hx,mul_zero]
  rfl

lemma paired_price (e : AllOrders σ R A J) (hp : Irreducible p)
    (hz : (exactClass4 p).2 = 0) (hx : leClass4 (exactClass4 p) x) (ok : SelfOK R x)
    (h : Covers A J a q) (hy : leClass4 a.cap x) (hn : ¬ p ∣ q) :
    σ.bill (locus A J p) ≤ fee (moving R x a.num) (exactClass4 p) := by
  apply σ.bill_le.mpr
  refine (e a.num (Nat.succ_pos _)).paired hp hn ok.1 hx (hasCap4_mono hy h.cap)
    ok.2.1 ok.2.2.1 ok.2.2.2 _ (Finset.filter_subset _ _) ⟨?_,fun i _ => static_hasse hz i⟩ ?_
  · intro γ hγ i _
    by_cases hi : i = 0
    · rw [hi,hasseZ4_zero]
      exact (Finset.mem_filter.mp hγ).2
    · rw [static_hasse hz i hi]
      exact (J γ).zero_mem
  · intro γ hγ i hi
    exact h.van γ (Finset.mem_filter.mp hγ).1 i (Nat.le_of_lt_succ hi)

lemma paired_price2 (e : AllOrders σ R A J) (hp : Irreducible p)
    (hz : (exactClass4 p).2 = 0) (hx : leClass4 (exactClass4 p) x) (ok : SelfOK R x)
    (h : Covers A J a q) (hch : Chamber4 a.cap.1) (hy : leClass4 a.cap x) (hn : ¬ p ∣ q) :
    σ.bill (locus A J p) ≤ fee (moving2 R x a.cap a.num) (exactClass4 p) := by
  apply σ.bill_le.mpr
  refine (e a.num (Nat.succ_pos _)).paired2 hp hn ok.1 hch hx hy h.cap
    ok.2.1 ok.2.2.1 ok.2.2.2 _ (Finset.filter_subset _ _) ⟨?_,fun i _ => static_hasse hz i⟩ ?_
  · intro γ hγ i _
    by_cases hi : i = 0
    · rw [hi,hasseZ4_zero]
      exact (Finset.mem_filter.mp hγ).2
    · rw [static_hasse hz i hi]
      exact (J γ).zero_mem
  · intro γ hγ i hi
    exact h.van γ (Finset.mem_filter.mp hγ).1 i (Nat.le_of_lt_succ hi)

def StaticBound (A : Finset K) (J : Marks) (R : Pricing) (p : Poly4) : Prop :=
  ∀ Q, Chamber4 Q.1 → leClass4 (exactClass4 p) Q →
    (locus A J p).card ≤ fee (R.static Q) (exactClass4 p)

lemma cross_price (e : AllOrders σ R A J) (hp : Irreducible p)
    (hz : (exactClass4 p).2 = 0) (hx : leClass4 (exactClass4 p) x)
    (hfix : StaticBound A J R p) (haveRows : Available A J xs) (ok : crossOK R x xs) :
    σ.bill (locus A J p) ≤ fee (crossFee R x xs) (exactClass4 p) := by
  induction xs generalizing x with
  | nil => exact (σ.bill_card _).trans (hfix x ok hx)
  | cons b bs ih =>
    rw [crossOK] at ok
    obtain ⟨Q,hQ⟩ := haveRows b List.mem_cons_self
    by_cases hd : p ∣ Q
    · have hl := leClass4_trans (exactClass4_le_of_dvd hQ.ne hd)
        (leClass4_exactClass4_of_hasCap4 hQ.cap)
      exact (ih hl (fun t ht => haveRows t (List.mem_cons_of_mem _ ht)) ok.2.2).trans
        (fee_mono (fun _ => le_max_right _ _) (leClass4_refl _))
    · exact (paired_price e hp hz hx ok.1 hQ ok.2.1 hd).trans
        (fee_mono (fun _ => le_max_left _ _) (leClass4_refl _))

def shared (R : Pricing) (a : Lot) (xs : List Lot) : Rate :=
  fun i => max (moving R a.cap a.m i) (crossFee R a.cap xs i)


end
end Koala7049
