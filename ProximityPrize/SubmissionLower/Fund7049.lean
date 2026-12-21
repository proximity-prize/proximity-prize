import ProximityPrize.SubmissionLower.Menu7049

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

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

open Lift (roof Slab Regular)
open MvPolynomial
variable {d r i a k b₀ s lo hi : ℕ} {x : Class4} {p : Poly4}

open Appendix
variable {off top : ℕ} {G q : Poly4} {S : Finset Poly4}

theorem permit_bound
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516)
    (hl : W.lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ W.hi)
    (hA : A ⊆ Γ) (src : Supply M F A (fitWindow W 0 0 off))
    (inside₀ : let V := fitWindow W 0 0 off
               inside V V.h0 f)
    (x : Covers A (kernels M F) (lotOf (W.ones 3)) G)
    (c : Census A (kernels M F) prop)
    (s₀ : Answers A (kernels M F) prop M.overhead.toNat)
    (books : Later)
    (pass : ∀ d r i, difficult d r i → 1 ≤ i → r-i ≤ d → edge d r i < W.hi →
      Permit W off f top d r i)
    (hp : Irreducible p) (he : prop p) (hu : 1 ≤ (exactClass4 p).1.2.2.1)
    (hz : 1 ≤ p.degreeOf 3) (hr : Rare A (kernels M F) p) :
    ∃ v a, leClass4 v (exactClass4 p) ∧ Shuttle W v a ∧
      (locus A (kernels M F) p).card ≤ a ∧ ((exactClass4 p).1.2.2.2 = 2 → a ≤ top) := by
  obtain ⟨ht,hlow⟩ := uncaught books c s₀ (by omega) le_rfl hp he hu hz hr
  have hc := chamber4_exactClass4 p
  have hupp := c.bound {p} (lone hp he hu hz)
  rw [single_vol] at hupp
  obtain ⟨lo,hi,D,R,I,a,k,s,v,hlo',hhi',hd,hw,hiu,h800,hb,hv,h2,hx,hsl,hsh⟩ :=
    pass _ _ _ ht hu (chamber_index _ hc).2 (hlow.trans_le hh)
  have hmax : p.degreeOf 3 ≤ a := bonus_bound x hr hp hz
    (lt_of_le_of_lt hupp.2 (by change 800 < p7000; decide)) hb
  have hcap : leClass4 (exactClass4 p) (roof D R I a) :=
    ⟨⟨hd,((le_max_left _ _).trans hc.2.2.1).trans hw,hiu,hw⟩,hmax⟩
  have pr := src.prices A (Finset.Subset.refl _) unitShare f
    (lastLevel src.last (Finset.Subset.refl _) inside₀)
  refine ⟨v,k+s,leClass4_trans hv ⟨⟨le_rfl,Nat.zero_le _,le_rfl,le_rfl⟩,Nat.zero_le _⟩,hsh,?_,h2⟩
  exact charge_one hlo hhi hA pr hp hu hz hcap h800
    (hlo'.trans (max_le hl hlow)) (hh.trans hhi') hx hsl

lemma pair_vol (h : Roster prop {p,q}) (hne : p ≠ q) :
    volume {p,q} = addClass4 (exactClass4 p) (exactClass4 q) := by
  rw [vol_id]
  have he : product {p,q} = p*q := by simp [product,hne]
  rw [he,exactClass4_mul (h.ne p (by simp)) (h.ne q (by simp))]

lemma pair_shape (h : Selected A J prop {p,q}) (hne : p ≠ q) (c : Census A J prop)
    (r : Ranges A J prop W.hi) :
    2340 < W.hi ∧ leClass4 ((9,0,2,4),0) (volume {p,q}) ∧
      (exactClass4 p).1.2.2.2 = 2 ∧ (exactClass4 q).1.2.2.2 = 2 := by
  have ht := c.tough h.toRoster h.rare (Finset.insert_nonempty _ _)
  have hr := r _ h.toRoster (fun t he => (h.rare t he).1)
  have hp := h.pos p (by simp)
  have hq := h.pos q (by simp)
  have hp' := (chamber_index _ (chamber4_exactClass4 p)).1
  have hq' := (chamber_index _ (chamber4_exactClass4 q)).1
  rw [pair_vol h.toRoster hne] at ht hr ⊢
  simp only [tough,difficult,addClass4,addCap4,fitsRoom,roomU,leClass4,leCap4] at ht hr ⊢
  split at hr <;> omega

lemma bottom (x : Class4) : leClass4 emptyRoom x :=
  ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,Nat.zero_le _⟩

theorem settle
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516)
    (hl : W.lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ W.hi)
    (hA : A ⊆ Γ) (src : ∀ off, Supply M F A (fitWindow W 0 0 off))
    (x : Covers A (kernels M F) (lotOf (W.ones 3)) G)
    (c : Census A (kernels M F) prop)
    (s₀ : Answers A (kernels M F) prop M.overhead.toNat)
    (first : Early) (books : Later) (r : Ranges A (kernels M F) prop W.hi)
    (panel : Panel W) :
    ∃ S v a, Roster prop S ∧ (∀ p ∈ S, Rare A (kernels M F) p) ∧ leClass4 v (volume S) ∧ Shuttle W v a ∧
      (loci A (kernels M F) S).card ≤ a ∧
      Closure (isolate A (kernels M F) S) (kernels M F) prop (zone W.hi v) := by
  by_cases h0 : W.hi ≤ 1480
  · refine ⟨∅,emptyRoom,0,by constructor <;> simp,by simp,bottom _,panel.1,by simp [loci],?_⟩
    simpa only [isolate,loci,Finset.biUnion_empty,Finset.sdiff_empty,zone,ite_eq_left h0] using
      short_closure first c s₀ (by omega) (hh.trans h0)
  obtain ⟨off,f,top,hf,pass,both⟩ := panel.2 (by omega)
  obtain ⟨S,h⟩ := c.choose
  have hcard : S.card ≤ 2 :=
    h.size.trans (c.limit h.toRoster (fun p hp => (h.rare p hp).1)).2.2
  have cost (p) (hp : p ∈ S) :=
    permit_bound hlo hhi hl hh hA (src off) hf x c s₀ books pass
      (h.irr p hp) (h.held p hp) (h.pos p hp) (h.seed p hp) (h.rare p hp)
  have finish (v) (a : ℕ) (hv : leClass4 v (volume S)) (ha : Shuttle W v a)
      (hs : (loci A (kernels M F) S).card ≤ a) :
      ∃ S v a, Roster prop S ∧ (∀ p ∈ S, Rare A (kernels M F) p) ∧ leClass4 v (volume S) ∧ Shuttle W v a ∧
        (loci A (kernels M F) S).card ≤ a ∧
        Closure (isolate A (kernels M F) S) (kernels M F) prop (zone W.hi v) :=
    ⟨S,v,a,h.toRoster,h.rare,hv,ha,hs,by rw [zone,ite_eq_right h0];exact r.close c h hv⟩
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hem|hone|htwo
  · exact finish emptyRoom 0 (bottom _) panel.1 (by rw [Finset.card_eq_zero.mp hem];simp [loci])
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hone
    obtain ⟨v,a,hv,ha,hs,_⟩ := cost p (by simp)
    exact finish v a (by rwa [single_vol]) ha (by simpa [loci] using hs)
  · obtain ⟨p,q,hne,rfl⟩ := Finset.card_eq_two.mp htwo
    obtain ⟨ht,hv,hp,hq⟩ := pair_shape h hne c r
    obtain ⟨v,a,hv',ha,hs⟩ := both ht
    obtain ⟨_,_,_,_,hp₁,hp₂⟩ := cost p (by simp)
    obtain ⟨_,_,_,_,hq₁,hq₂⟩ := cost q (by simp)
    apply finish v a (leClass4_trans hv' hv) hs
    simp only [loci,Finset.biUnion_insert,Finset.singleton_biUnion]
    rw [two_mul] at ha
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (hp₁.trans (hp₂ hp))
      (hq₁.trans (hq₂ hq))).trans ha)


end
end Koala7049
