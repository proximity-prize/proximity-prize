import ProximityPrize.SubmissionLower.Band88
import ProximityPrize.SubmissionLower.Tray89_0

/-! At order 392 the unconditional chart has sufficiently low price. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)

open Solve12.Packs Pivot87
private theorem finalChart {cap:ℕ} (P:D.Pressure J cap):
    Chart85 D.data tY146_59.root:=by
  by_contra hno
  have h:testCurve 435 3 (cost88 0 0 tY146_59.root 0 0 0 0 0 0 0 0) 429 36 1=true:=by
    decide +kernel
  refine test_badCurve (ranks_anti D.data J) ((ranks_zero D.data J).trans P.src.count)
    P.layerWide P.src.supply ?_ h
  intro i hi0
  have ha:2*K1.p ≤ i * mult86 i:=(Nat.lt_mul_div_succ _ hi0).le
  obtain ⟨cb,hc⟩:=box_ok86 tY146_59.root i
  have hnone:=none85 D.data (J:=J) D.height i _ ha _ tY146_59.root hc hno
  unfold cost88
  simp only [Nat.mul_zero,Nat.zero_add]
  split
  · rename_i h
    have hz:layer D.data J i = ⊥:=by
      apply eq_bot_iff.mpr
      intro W hW
      have hbox:=mem_box4Submodule_iff.mp (layer_box D.data P.src.box i hW)
      exact hnone W hW ⟨hbox.1.trans h.1,hbox.2.1.trans h.2.1,hbox.2.2.trans h.2.2⟩
    rw [ranks,hz,finrank_bot]
  have dvd:∀ W∈layer D.data J i,(1:GenJets)^1∣W:=by simp
  have z:InBox ⟨0,0,0⟩ (shape4 (1:GenJets)):=⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have tx:Trims88 (1:GenJets) 0 0 0 0:=⟨1,one_ne_zero,by simp⟩
  refine le_min ?_ ?_
  · simpa only [one_mul] using simplexRelax85 D.data P.src.box i 1 1 one_ne_zero dvd 0 z.1
  split
  · rename_i hfit
    have hc':InBox ⟨1*0,1*0,1*0⟩ (cut tY146_59.root i 0 0):=
      ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    simpa only [one_mul] using trimmed88 D.data D.height P.src.box i 1 hi0 hfit.1
      tY146_59.root hno 1 one_ne_zero dvd 0 0 0 0 tx hc'
  · exact multiples86 (cut:=⟨32160,13920,4320⟩) (x:=⟨0,0,0⟩)
       (layer_box D.data P.src.box i) one_ne_zero z dvd

theorem Pressure.finish {cap:ℕ} (P:D.Pressure J cap) (ready:Verified88 0 317):D.paid.card≤cap:=by
  by_contra bad
  exact bad (P.success (P.reach bad ready) (finalChart P) (stop:=392) (g:=tY146_59) (by decide +kernel))


end Retained
end
end Koala6979.Proof07

