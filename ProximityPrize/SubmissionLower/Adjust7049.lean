import ProximityPrize.SubmissionLower.BankRows7049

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
variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

open Lift (roof Slab Regular)
open MvPolynomial
variable {d r i a k b₀ s lo hi : ℕ} {x : Class4} {p : Poly4}

open K1_14 (L)
open K1_14_1 (PoleData MarkResidues)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)
open Koala7000.MiddleBanks (MiddleBanksData windowCheck)
open Koala7000.Bezout3Cap (sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open Koala7000.StaticDiff (IsZFree zCoeff)
open Koala7000.StaticSurface (exactCap4 hasCap4_exactCap4 chamber4_exactCap4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 sourceToPoly5 sourceToPoly5_ne_zero
  sourceToPoly5_caps specFrob stripStaticContent5 cap4OfPoly5 chamber4_cap4OfPoly5
  hasseZ5_C_mul_of_isZFree sourceToPoly5_hasseZ sourceToPoly5_hasseV aeval_jetPoint_specFrob)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.Plucker (triWeightedAmbient_le_rect)

def reducedRow (z : BankRow) (d w : ℕ) :=
  trim (maxClass4 (subClass (rowClass4 z) (reserveCap d w)) ((5,4,2,4),0))

lemma row_fit (z : BankRow) (d w : ℕ) :
    (rowClass4 (fitRow z d w)).1 = (reducedRow z d w).1 := by
  let x := reducedRow z d w
  have h : Chamber4 x.1 := trim_ch _
  change (x.1.1,x.1.2.1,x.1.2.2.1,min x.1.2.2.2 (x.1.2.1+x.1.2.2.1)) = x.1
  rw [min_eq_left h.2.2.2]

lemma reduce_cap {P : Poly4} {H : Poly5} {z : BankRow} {d w : ℕ}
    (h : leCap4 (addCap4 (exactCap4 P) (cap4OfPoly5 H)) (rowClass4 z).1)
    (hd : d ≤ (exactClass4 P).1.1) (hw : w ≤ (exactClass4 P).1.2.2.2) :
    leCap4 (cap4OfPoly5 H) (rowClass4 (fitRow z d w)).1 := by
  rw [row_fit]
  have hsub : leClass4 (cap4OfPoly5 H,0) (subClass (rowClass4 z) (reserveCap d w)) := by
    change d ≤ (exactCap4 P).1 at hd
    change w ≤ (exactCap4 P).2.2.2 at hw
    simp only [subClass,reserveCap,leClass4,leCap4,addCap4] at h ⊢
    omega
  exact (trim_upper (chamber4_cap4OfPoly5 H)
    (leClass4_trans hsub (leClass4_max_left _ ((5,4,2,4),0)))).1

theorem make_supply {H : Poly5}
    (banks : MiddleBanksData M F W) (ok : Admissible W)
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3509)
    (h22J : IsolatedJet22JSpec7014) (hA : A ⊆ Γ)
    (hN : H ≠ 0)
    (hprime : ∀ p : Koala7000.FloorBeforeFrob.Poly3, Irreducible p →
      ¬ ∀ j i, Koala7000.FloorBeforeFrob.emb34 p ∣ zCoeff i (H.coeff j))
    (hdeg : H.natDegree ≤ W.h0.A)
    (hrow : ∀ j, HasCap4 (H.coeff j) (cap4OfPoly5 H, W.h0.A))
    (hvan : ∀ γ ∈ A, ∀ i ≤ W.h0.g, ∀ j ≤ W.h0.g, MvPolynomial.eval (jetPoint M F γ)
      (specFrob (Polynomial.hasseDeriv j (hasseZ5 i H))) = 0)
    {P : Poly4} (h : leCap4 (addCap4 (exactCap4 P) (cap4OfPoly5 H)) (rowClass4 W.h0).1)
    (d w off : ℕ) (hd : d ≤ (exactClass4 P).1.1) (hw : w ≤ (exactClass4 P).1.2.2.2) :
    Supply M F A (fitWindow W d w off) := by
  let V := fitWindow W d w off
  have hc : ∀ j, HasCap4 (H.coeff j) (rowClass4 V.h0) :=
    fun j => hasCap4_mono (c1:=(cap4OfPoly5 H,W.h0.A)) ⟨reduce_cap h hd hw,le_rfl⟩ (hrow j)
  have ch : Chamber4 (rowClass4 V.h0).1 := by
    change Chamber4 (rowClass4 (fitRow W.h0 d w)).1
    rw [row_fit]
    exact trim_ch _
  constructor
  · exact lastCut_of_symmetric (F:=F) hA ok.2.2.1 hN hprime hdeg hc hvan
  · intro t ht
    exact probe_of_tested (F:=F) (W:=V) hlo (by omega) banks.hlo banks.hhi
      banks.Dpole banks.hres hA banks.tests ht
  · intro B hb σ n hv depth hh
    exact estimates M F hlo (by omega) banks.Dpole banks.hres h22J
      (R := {tune V n with depth := depth}) hh (Nat.add_le_add_left banks.hhi _) ch
      ok.2.2.2.2.1 hN hprime hdeg hc (hb.trans hA) (fun γ hγ => hvan γ (hb hγ)) hv


end
end Koala7049
