import ProximityPrize.SubmissionLower.Layer7049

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

  {r : Rate} {c : ℕ} {ys : List Lot}

theorem cost_layer (e : AllOrders σ R A J) (sl : Slope A J) (h : Covers A J a P)
    (ho : Origin A J R.k c P) (ok : valid R b a xs)
    (lots : Lots A J xs (fun p => p ^ a.num ∣ P → prop p)) (closed : Closure A J prop b)
    (hr : ∀ i, moving R a.cap a.m i ≤ r i) (support : Supported σ R A J a P r) :
    σ.bill A ≤ layerPrice R b a xs r c := by
  obtain ⟨f⟩ := factors_exist h.ne
  let W := setup a.m
  obtain ⟨low,static⟩ := ho.bounds A (Finset.Subset.refl _) P h.ne (dvd_refl P) f
  have fixed : σ.bill (loci A J (fixedPrimes f)) ≤ fee r (volume (fixedPrimes f)) := by
    have hs : fixedPrimes f ⊆ f.s := Finset.filter_subset _ _
    rw [fee_vol _ (fun p hp => (f.irr p (hs hp)).ne_zero)]
    refine σ.bill_biUnion.trans (Finset.sum_le_sum fun p hp => ?_)
    obtain ⟨hfs,hz,hu⟩ := Finset.mem_filter.mp hp
    exact support p (f.irr p hfs) (f.dvd hfs) (piece_cap h (f.dvd hfs)) hz hu (static p hp)
  have hlt := layer_rest e f h ok hr
  have hhv := layer_walk e sl f h ok lots closed r
  have hshare := fee_mono (r := r) (fun _ => le_rfl) (total_cap f h)
  rw [fee_total,Finset.sdiff_empty] at hshare
  change fee r (mass (light f W) f.m) + fee r (volume (fixedPrimes f)) +
    a.num * fee r (volume (heavy W f)) ≤ fee r a.cap at hshare
  have hpart := layer_part (A := A) (J := J) W f σ
  dsimp only [W] at hshare hpart
  unfold layerPrice
  omega

theorem cross_layer (e : AllOrders σ R A J) (sl : Slope A J) (h : Covers A J a P)
    (ho : Origin A J R.k c P) (ok : valid R b a xs)
    (lots : Lots A J xs (fun p => p ^ a.num ∣ P → prop p)) (closed : Closure A J prop b)
    (alts : Available A J ys) (ck : crossOK R a.cap ys) :
    σ.bill A ≤ layerPrice R b a xs (shared R a ys) c := by
  refine cost_layer e sl h ho ok lots closed (fun i => le_max_left _ _) ?_
  intro p hp _ hl hz _ hfix
  exact (cross_price e hp hz hl hfix alts ck).trans (fee_mono (fun i => le_max_right _ _)
    (leClass4_refl _))


end
end Koala7049
