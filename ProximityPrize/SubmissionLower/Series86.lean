import ProximityPrize.SubmissionLower.Passage86
import ProximityPrize.SubmissionLower.Rows86_296
import ProximityPrize.SubmissionLower.Rows86_315
import ProximityPrize.SubmissionLower.Rows86_327
import ProximityPrize.SubmissionLower.Rows86_335
import ProximityPrize.SubmissionLower.Rows86_341
import ProximityPrize.SubmissionLower.Rows86_346
import ProximityPrize.SubmissionLower.Rows86_350
import ProximityPrize.SubmissionLower.Rows86_353
import ProximityPrize.SubmissionLower.Rows86_356
import ProximityPrize.SubmissionLower.Rows86_359
import ProximityPrize.SubmissionLower.Rows86_362
import ProximityPrize.SubmissionLower.Rows86_365
import ProximityPrize.SubmissionLower.Rows86_368
import ProximityPrize.SubmissionLower.Rows86_371
import ProximityPrize.SubmissionLower.Rows86_375
import ProximityPrize.SubmissionLower.Rows86_381

/-! Advance the avoidance order until either a certified chart appears,
or every large factor can be avoided at order 387. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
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



theorem settle86 (src:D.Source86 J) {r cap:ℕ} (rt:D.Route86 J W r cap) :
    D.paid.card ≤ cap:=by
  by_contra h
  have esc296:D.Open86 J W 296:=by
    intro f hf hd hw
    have hp:(shape4 f).b<K1.p:=(Proof05.box_dvd rt.hn hd).1.trans_lt
      (rt.hw.1.trans_lt (by decide:bank.b<K1.p))
    have hl:=losses_of_prime_cases D.data src.down src.box D.height src.cases
      (show 398<766 by decide)
    exact escape_large_factor D.data (box_volume GenericField) src.down src.box src.count
      (by unfold Certified;decide:Certified 335 296 398) hl src.supply hf hp hw
  have esc315:D.Open86 J W 315:=
    (advance86 src rt esc296 (stop:=314) (by decide) ready296).resolve_left h
  have esc327:D.Open86 J W 327:=
    (advance86 src rt esc315 (stop:=326) (by decide) ready315).resolve_left h
  have esc335:D.Open86 J W 335:=
    (advance86 src rt esc327 (stop:=334) (by decide) ready327).resolve_left h
  have esc341:D.Open86 J W 341:=
    (advance86 src rt esc335 (stop:=340) (by decide) ready335).resolve_left h
  have esc346:D.Open86 J W 346:=
    (advance86 src rt esc341 (stop:=345) (by decide) ready341).resolve_left h
  have esc350:D.Open86 J W 350:=
    (advance86 src rt esc346 (stop:=349) (by decide) ready346).resolve_left h
  have esc353:D.Open86 J W 353:=
    (advance86 src rt esc350 (stop:=352) (by decide) ready350).resolve_left h
  have esc356:D.Open86 J W 356:=
    (advance86 src rt esc353 (stop:=355) (by decide) ready353).resolve_left h
  have esc359:D.Open86 J W 359:=
    (advance86 src rt esc356 (stop:=358) (by decide) ready356).resolve_left h
  have esc362:D.Open86 J W 362:=
    (advance86 src rt esc359 (stop:=361) (by decide) ready359).resolve_left h
  have esc365:D.Open86 J W 365:=
    (advance86 src rt esc362 (stop:=364) (by decide) ready362).resolve_left h
  have esc368:D.Open86 J W 368:=
    (advance86 src rt esc365 (stop:=367) (by decide) ready365).resolve_left h
  have esc371:D.Open86 J W 371:=
    (advance86 src rt esc368 (stop:=370) (by decide) ready368).resolve_left h
  have esc375:D.Open86 J W 375:=
    (advance86 src rt esc371 (stop:=374) (by decide) ready371).resolve_left h
  have esc381:D.Open86 J W 381:=
    (advance86 src rt esc375 (stop:=380) (by decide) ready375).resolve_left h
  have esc387:D.Open86 J W 387:=
    (advance86 src rt esc381 (stop:=386) (by decide) ready381).resolve_left h

  have hl:=losses_of_prime_cases D.data src.down src.box D.height src.cases
    (show 450<766 by decide)
  obtain ⟨V,hV,hn⟩:=has450_86 D.data src.count hl src.supply
  have hc:Chart85 D.data Tag.Y142_61.root:=by
    exact common_block D.data D.height (by decide:2*K1.p ≤ 450*mult86 450) hn
      ((mem_layer D.data).mp hV).2
      (mem_box4Submodule_iff.mp (layer_box D.data src.box 450 hV):
        InBox (shape4 V) bank)
  obtain ⟨hp,ht⟩:=Pass86.valid Tag.Y142_61
  have paid:=affine86 src rt.hn rt.ready esc387 hc hp ht (Pass86.pack Tag.Y142_61)
  have spent:spend 387 387 Tag.Y142_61 0 (shape4 (1:GenJets)) (shape4 (1:GenJets)) = true:=by
    have hu:shape4 (1:GenJets)=⟨0,0,0⟩:=by simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
    rw [hu]
    decide +kernel
  exact h (use_spend86 rt (f:=1) one_ne_zero rt.hn
    (show W=(1:GenJets)^0*W by simp) ⟨le_rfl,le_rfl,le_rfl⟩ (by simp) spent paid)

end Retained
end
end Koala6979.Proof07
