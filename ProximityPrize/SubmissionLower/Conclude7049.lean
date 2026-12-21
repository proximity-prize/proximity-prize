import ProximityPrize.SubmissionLower.StockRows7049
import ProximityPrize.SubmissionLower.Fund7049
import ProximityPrize.SubmissionLower.Content7049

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
variable {S : Finset Poly4} {v : Class4} {G : Fin 10 → Poly4}

lemma diff_add (A B : Finset K) : A.card ≤ (A \ B).card + B.card := by
  have h : A ⊆ (A \ B) ∪ B := by
    intro a ha
    by_cases hb : a ∈ B
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hb⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

lemma slope_for (h : A ⊆ Γ) : Slope A (kernels M F) := by
  intro p hi ht hlt hu
  obtain ⟨hc,hn,hv⟩ := D2_partner_of_slope_prime M F hi ht hlt hu
  exact ⟨Koala7000.StaticDiff.D2 p,hn,hc,fun γ hγ hp => RingHom.mem_ker.mpr (hv γ (h hγ) (RingHom.mem_ker.mp hp))⟩

lemma static_bound {P : Poly4} {dh wh : ℕ}
    (hj : ∀ γ, (J γ).IsPrime)
    (hn : P ≠ 0) (hz : P.degreeOf 3 = 0)
    (hv : leCap4 (exactClass4 P).1 (rowClass4 W.h0).1)
    (ho : Origin Γ J (b7000 + W.hi) (smallCost (b7000 + W.hi) (rowClass4 W.h0)) P)
    (hd : (exactClass4 P).1.1 ≤ dh) (hw : (exactClass4 P).1.2.2.2 ≤ wh) :
    (locus Γ J P).card ≤ staticBill W dh wh := by
  have ch := chamber4_exactClass4 P
  have hcap : leClass4 (exactClass4 P) (staticBox W dh wh) :=
    trim_upper ch ⟨⟨hd,(le_max_left _ _).trans (ch.2.2.1.trans hw),hv.2.2.1,hw⟩,hz.le⟩
  have hcap' : HasCap4 P ((staticBox W dh wh).1,0) :=
    hasCap4_mono ⟨hcap.1,hz.le⟩ (hasCap4_exactClass4 P)
  exact content_bound (x:=staticBox W dh wh) hj hn hcap' (trim_ch _) ho

theorem conclude {P : Poly4}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516)
    (hl : W.lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ W.hi)
    (hn : P ≠ 0) (hz : P.degreeOf 3 = 0)
    (hv : leCap4 (exactClass4 P).1 (rowClass4 W.h0).1)
    (ho : Origin Γ (kernels M F) (b7000 + W.hi) (smallCost (b7000 + W.hi) (rowClass4 W.h0)) P)
    (ha : A = Γ \ locus Γ (kernels M F) P)
    (src : ∀ d w off, d ≤ (exactClass4 P).1.1 → w ≤ (exactClass4 P).1.2.2.2 →
      Supply M F A (fitWindow W d w off))
    (cover : ∀ i, Covers A (kernels M F) (lotOf (W.ones i)) (G i))
    (base : ∀ i, Origin A (kernels M F) (b7000 + W.hi)
      (smallCost (b7000 + W.hi) (rowClass4 (W.ones i))) (G i))
    (c : Census A (kernels M F) (Powers W G))
    (s₀ : Answers A (kernels M F) (Powers W G) M.overhead.toNat)
    (first : Early) (books : Later) (r : Ranges A (kernels M F) (Powers W G) W.hi)
    (hsh : ∀ i : Fin 3, leClass4 (rowClass4 (W.ones ⟨i.1, by omega⟩)) finalBank)
    (panel : Panel W) : Γ.card ≤ 271328000000000000 := by
  have hA : A ⊆ Γ := by rw [ha];exact Finset.sdiff_subset
  have hj : ∀ γ, (kernels M F γ).IsPrime := fun _ => RingHom.ker_isPrime _
  obtain ⟨S,v,a,hs,hrare,hv',ht,hcost,hcl⟩ :=
    settle hlo hhi hl hh hA (fun off => src 0 0 off (Nat.zero_le _) (Nat.zero_le _)) (cover 3)
      c s₀ first books r panel
  have hW : (exactClass4 P).1.2.2.2 ≤ W.h0.w := hv.2.2.2.trans (min_le_left _ _)
  obtain ⟨d,w,dh,wh,hd,hw,he,hg,off,c₀,hprice,htotal⟩ :=
    ht _ _ (Nat.zero_le _) (Nat.zero_le _) hv.1 hW
  obtain ⟨q4,q5,hstock⟩ := stock_rows hs hrare c hsh hv' hj cover base
  have hsub : isolate A (kernels M F) S ⊆ A := isolate_sub
  have hpaid := hprice.use (src d w off hd hw) hsub (slope_for (hsub.trans hA)) hstock hcl
  have hp := static_bound hj hn hz hv ho he hg
  have h1 := diff_add Γ (locus Γ (kernels M F) P)
  rw [← ha] at h1
  have h2 : A.card ≤ (isolate A (kernels M F) S).card + (loci A (kernels M F) S).card :=
    diff_add _ _
  omega


end
end Koala7049
