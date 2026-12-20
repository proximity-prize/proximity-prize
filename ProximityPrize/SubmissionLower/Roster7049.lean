import ProximityPrize.SubmissionLower.Probe7049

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


structure Roster (prop : Poly4 → Prop) (S : Finset Poly4) : Prop where
  irr : ∀ p ∈ S, Irreducible p
  sep : ∀ p ∈ S, ∀ q ∈ S, Associated p q → p = q
  held : ∀ p ∈ S, prop p
  pos : ∀ p ∈ S, 1 ≤ (exactClass4 p).1.2.2.1
  seed : ∀ p ∈ S, 1 ≤ p.degreeOf 3

def product (S : Finset Poly4) : Poly4 := ∏ p ∈ S, p

lemma vol_id (S : Finset Poly4) : volume S = exactClass4 (product S) := by
  simp only [volume,mass,product,pow_one]

lemma Roster.ne (h : Roster prop S) (p) (hp : p ∈ S) : p ≠ 0 := (h.irr p hp).ne_zero

lemma Roster.product_ne (h : Roster prop S) : product S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr h.ne

lemma Roster.sep_dvd (h : Roster prop S) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) : ¬ p ∣ q :=
  fun hd => hne (h.sep _ hp _ hq ((h.irr _ hp).associated_of_dvd (h.irr _ hq) hd))

lemma Roster.cop (h : Roster prop S) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    IsRelPrime p q := (h.irr _ hp).isRelPrime_iff_not_dvd.mpr (h.sep_dvd hp hq hne)

lemma Roster.dvd (h : Roster prop S) (hd : ∀ p ∈ S, p ∣ q) : product S ∣ q :=
  Finset.prod_dvd_of_isRelPrime (fun _ hp _ hq hne => h.cop hp hq hne) hd

lemma Roster.pow (h : Roster prop S) (n : ℕ) (hd : ∀ p ∈ S, p ^ n ∣ q) :
    product S ^ n ∣ q := by
  rw [product,← Finset.prod_pow]
  exact Finset.prod_dvd_of_isRelPrime (fun _ hp _ hq hne => (h.cop hp hq hne).pow) hd

lemma Roster.seeds (h : Roster prop S) (hn : S.Nonempty) :
    1 ≤ (volume S).1.2.2.1 ∧ 1 ≤ (volume S).2 := by
  obtain ⟨p,hp⟩ := hn
  have hl := vol_single h.ne hp
  exact ⟨(h.pos _ hp).trans hl.1.2.2.1,(h.seed _ hp).trans hl.2⟩

lemma Roster.size (h : Roster prop S) : S.card ≤ (volume S).1.2.2.1 := by
  change S.card ≤ coord5 (volume S) 2
  rw [coord_vol S h.ne]
  exact (Finset.card_eq_sum_ones S).le.trans (Finset.sum_le_sum h.pos)

lemma Roster.cancel (h : Roster prop S) (hl : (volume S).2 < p7000) :
    CancelZ (product S) := by
  intro l hd
  apply h.dvd
  intro p hp
  have hi := h.irr p hp
  have hx : p ∣ product S := Finset.dvd_prod_of_mem _ hp
  refine (hi.prime.dvd_or_dvd (hx.trans hd)).resolve_right ?_
  have he : p * product (S.erase p) = product S := Finset.mul_prod_erase _ _ hp
  intro hv
  rw [← he,hasseZ4_mul_one] at hv
  have hn : p ∣ hasseZ4 1 p * product (S.erase p) := (dvd_add_right (dvd_mul_right _ _)).mp hv
  rw [mul_comm] at hn
  have ht := cancelZ_prime hi (h.seed p hp) (lt_of_le_of_lt (vol_single h.ne hp).2 hl) _ hn
  obtain ⟨q,hq,hdiv⟩ := (hi.prime.dvd_finsetProd_iff _).mp ht
  obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
  exact h.sep_dvd hp hq (Ne.symm hne) hdiv

lemma Roster.split (h : Roster prop S) (hs : Split A J x y (product S)) :
    ∃ p ∈ S, Split A J x y p := by
  obtain ⟨q,t,hn,hq,ht,hv⟩ := hs
  by_contra! hbad
  apply hn
  apply h.dvd
  intro p hp
  by_contra hd
  exact hbad p hp ⟨q,t,hd,hq,ht,fun γ hγ hm =>
    hv γ hγ ((J γ).mem_of_dvd (Finset.dvd_prod_of_mem _ hp) hm)⟩

lemma Roster.combine (h : Roster prop S) (g : Roster prop T)
    (hc : ∀ p ∈ S, ∀ q ∈ T, ¬ Associated p q) : Roster prop (S ∪ T) where
  irr p hp := (Finset.mem_union.mp hp).elim (h.irr p) (g.irr p)
  sep p hp q hq ha := by
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
    · exact h.sep p hp q hq ha
    · exact False.elim (hc _ hp _ hq ha)
    · exact False.elim (hc _ hq _ hp ha.symm)
    · exact g.sep p hp q hq ha
  held p hp := (Finset.mem_union.mp hp).elim (h.held p) (g.held p)
  pos p hp := (Finset.mem_union.mp hp).elim (h.pos p) (g.pos p)
  seed p hp := (Finset.mem_union.mp hp).elim (h.seed p) (g.seed p)


end
end Koala7049
