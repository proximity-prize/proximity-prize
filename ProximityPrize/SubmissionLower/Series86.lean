import ProximityPrize.SubmissionLower.Passage86
import ProximityPrize.SubmissionLower.Rows86_291
import ProximityPrize.SubmissionLower.Rows86_318
import ProximityPrize.SubmissionLower.Rows86_333
import ProximityPrize.SubmissionLower.Rows86_343
import ProximityPrize.SubmissionLower.Rows86_350
import ProximityPrize.SubmissionLower.Rows86_358
import ProximityPrize.SubmissionLower.Rows86_368
import ProximityPrize.SubmissionLower.Rows86_395

/-! Advance the avoidance order until either a certified chart appears,
or every large factor can be avoided at order 407. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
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
  have esc291:D.Open86 J W 291:=by
    intro f hf hd hw
    have hp:(shape4 f).b<K1.p:=(Proof05.box_dvd rt.hn hd).1.trans_lt
      (rt.hw.1.trans_lt (by decide:bank.b<K1.p))
    have hl:=losses_of_prime_cases D.data src.down src.box D.height src.cases
      (show 387<766 by decide)
    exact escape_large_factor D.data (box_volume GenericField) src.down src.box src.count
      (by unfold Certified;decide:Certified 335 291 387) hl src.supply hf hp hw
  have esc318:D.Open86 J W 318:=
    (advance86 src rt esc291 (stop:=317) (by decide) ready291).resolve_left h
  have esc333:D.Open86 J W 333:=
    (advance86 src rt esc318 (stop:=332) (by decide) ready318).resolve_left h
  have esc343:D.Open86 J W 343:=
    (advance86 src rt esc333 (stop:=342) (by decide) ready333).resolve_left h
  have esc350:D.Open86 J W 350:=
    (advance86 src rt esc343 (stop:=349) (by decide) ready343).resolve_left h
  have esc358:D.Open86 J W 358:=
    (advance86 src rt esc350 (stop:=357) (by decide) ready350).resolve_left h
  have esc368:D.Open86 J W 368:=
    (advance86 src rt esc358 (stop:=367) (by decide) ready358).resolve_left h
  have esc395:D.Open86 J W 395:=
    (advance86 src rt esc368 (stop:=394) (by decide) ready368).resolve_left h
  have esc407:D.Open86 J W 407:=
    (advance86 src rt esc395 (stop:=406) (by decide) ready395).resolve_left h

  have hl:=losses_of_prime_cases D.data src.down src.box D.height src.cases
    (show 444<766 by decide)
  obtain ⟨V,hV,hn⟩:=has450_86 D.data src.count hl src.supply
  have hc:Chart85 D.data Tag.Y144_62.root:=by
    exact common_block D.data D.height (by decide:2*K1.p ≤ 444*mult86 444) hn
      ((mem_layer D.data).mp hV).2
      (mem_box4Submodule_iff.mp (layer_box D.data src.box 444 hV):
        InBox (shape4 V) bank)
  obtain ⟨hp,ht⟩:=Pass86.valid Tag.Y144_62
  have paid:=affine86 src rt.hn rt.ready esc407 hc hp ht (Pass86.pack Tag.Y144_62)
  have spent:spend 407 407 Tag.Y144_62 0 (shape4 (1:GenJets)) (shape4 (1:GenJets)) = true:=by
    have hu: shape4 (1:GenJets) = ⟨0,0,0⟩:=by simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
    rw [hu]
    decide +kernel
  exact h (use_spend86 rt (f:=1) one_ne_zero rt.hn
    (show W=(1:GenJets)^0*W by simp) ⟨le_rfl,le_rfl,le_rfl⟩ (by simp) spent paid)

end Retained
end
end Koala6979.Proof07
