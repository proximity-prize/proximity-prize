import ProximityPrize.SubmissionLower.UltraFractionLocalSemi
import ProximityPrize.SubmissionLower.UltraPhysicalFinalSemi
import ProximityPrize.SubmissionLower.BookRectTowerFlow7054
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance ultraSemiRingCap : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {α β N ss tt : ℕ} {x y q : Jets5} {t₀ : Fin 5}
variable {T₀ : Tables} {γ : K}
structure RingCapSemi (R₀ : Ramp) (ss tt m n d b : ℕ) (T₀ : Tables) where
  small : m < 4000
  positive : 0 < tt
  ratio : tt ≤ ss
  four : d ≤ n
  three : b ≤ n
  step : n ≤ m
  flat : 10001*ss^2*tt*T₀.B.flat.w ≤ 10000*(semiGap ss tt n 0*semiGap ss tt n d*semiGap ss tt n b)
  v : ℕ
  vp : 0 < v
  last : 10001*ss^3*tt*v ≤ 10000*(semiGap ss tt m 0*semiGap ss tt m d*semiGap ss tt m b*semiGap ss tt m n)
  cost3 : 10001*ss*tt^2*T₀.B.surface.w ≤ 10000*(semiGap ss tt n 0*semiGap ss tt n d*semiGap ss tt n b)
  cost4 : 10001*ss^2*tt^2*T₀.endFee.w ≤ 10000*(semiGap ss tt m 0*semiGap ss tt m d*semiGap ss tt m b*semiGap ss tt m n)
  flow : StrongFrac R₀ ss tt m
  mixed : MixedFlowFrac R₀ ss tt m

lemma RingCapSemi.primary (h : RingCapSemi R₀ ss tt m n d b T₀)
    (hh : DeepFrac R₀ ss tt m) (hw : Port π m W)
    (ha : OpenAt R₀ 4 d W) (hb : OpenAt R₀ 3 b W) (hp : BelowPoint W) :
    strongAt T₀.B π W := by
  obtain ⟨a,k,f,r,s,_,_,hr,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha le_rfl
  have h2 := hr.second.le hb le_rfl
  have ht := h.step
  have hm := h.small
  constructor
  · intro hv
    apply hh.flatSemi h.mixed h.positive h.ratio ⟨hr.head,hr.mid,hr.tail⟩ h.step
      (h1.trans h.four) (h2.trans h.three) hw.here hL hv hw.dim (by omega)
    have hda : semiGap ss tt n d ≤ semiGap ss tt n a := semiGap_mono h.positive h.ratio (by omega)
    have hbk : semiGap ss tt n b ≤ semiGap ss tt n k := semiGap_mono h.positive h.ratio (by omega)
    exact h.flat.trans (by gcongr)
  · intro hv
    apply hh.bill3Semi h.positive h.ratio ⟨hr.head,hr.mid,hr.tail⟩ h.step
      (h1.trans h.four) (h2.trans h.three) hw.here hL hv (by omega)
    have hda : semiGap ss tt n d ≤ semiGap ss tt n a := semiGap_mono h.positive h.ratio (by omega)
    have hbk : semiGap ss tt n b ≤ semiGap ss tt n k := semiGap_mono h.positive h.ratio (by omega)
    exact h.cost3.trans (by gcongr)

lemma RingCapSemi.secondary (h : RingCapSemi R₀ ss tt m n d b T₀)
    (hh : DeepFrac R₀ ss tt m) (hw : Quay π m W)
    (ha : OpenAt R₀ 4 d W) (hb : OpenAt R₀ 3 b W) (hp : BelowPoint W)
    (hx : ∃ x y, Axes (liftIdeal W) x y) : T₀.endFee.w ≤ times4 π W := by
  obtain ⟨a,i,f,r,s,g,_,hr,hg,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha le_rfl
  have h2 := hr.second.le hb le_rfl
  apply hh.unconditionalSemi h.mixed h.positive h.ratio ⟨hr.head,hr.mid,hr.tail⟩ hg
    (h1.trans (h.four.trans h.step)) (h2.trans (h.three.trans h.step)) h.step hw.here hL hw.dim hx h.small
  have hda : semiGap ss tt m d ≤ semiGap ss tt m a := semiGap_mono h.positive h.ratio (by omega)
  have hbi : semiGap ss tt m b ≤ semiGap ss tt m i := semiGap_mono h.positive h.ratio (by omega)
  exact h.cost4.trans (by gcongr)
lemma RingCapSemi.at_mark (h : RingCapSemi R₀ ss tt m n d b T₀)
    (hh : DeepFrac R₀ ss tt m) (hA : A ⊆ Γ)
    (ha : OpenAt R₀ 4 d (mark M F γ)) (hb : OpenAt R₀ 3 b (mark M F γ))
    (ht : baseOf (R₀.floor m) (mark M F γ)) :
    CountsAt π m T₀ A M F γ := by
  refine ⟨⟨point_prime _ _,dim_point _ _,ht,ha.raise h.four le_rfl,
    hb.raise (h.three.trans h.step) le_rfl,h.step⟩,?_,?_⟩
  · exact fun W hw hl _ => h.primary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩
  exact fun W hw hl _ => h.secondary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩



lemma RingCapSemi.final_fee (h : RingCapSemi R₀ ss tt m n d b T₀) (hh : DeepFrac R₀ ss tt m)
    (hr : Harbor π m (mark M F γ))
    (ha : OpenAt R₀ 4 d (mark M F γ)) (hb : OpenAt R₀ 3 b (mark M F γ))
    (h₂ : OpenAt R₀ 2 n (mark M F γ)) (h₁ : OpenAt R₀ 1 m (mark M F γ)) :
    stopPaid (mark M F γ) (walk4 π ++ [π.move]) h.v := by
  refine ⟨hr.last h₂ h₁,?_⟩
  obtain ⟨i,hi,hI⟩ := ha.peak
  obtain ⟨k,hk,hK⟩ := hb.peak
  have hc : climb π (mark M F γ) [0,i,k,n,m] := by
    simp only [climb,hr.dim,List.length_cons,List.length_nil]
    exact ⟨(R₀.top _).arrive π (base_weaken hr.here (Nat.zero_le _)),
      hI.1.arrive π (base_weaken hr.here (hi.trans (h.four.trans hr.bound))),
      hK.1.arrive π (base_weaken hr.here (hk.trans (h.three.trans hr.bound))),
      h₂.arrive π (base_weaken hr.here hr.bound),h₁.arrive π hr.here,trivial⟩
  obtain ⟨l,hl,hm⟩ := hc.chosen hr.prime (by rw [hr.dim];rfl) ⟨_,_,le_rfl⟩
  obtain ⟨f,t,rfl,hf,ht⟩ := hl.split
  obtain ⟨r,t',rfl,hrr,ht'⟩ := ht.split
  obtain ⟨s,t'',rfl,hs,ht''⟩ := ht'.split
  obtain ⟨a,t₃,rfl,hu,ht₃⟩ := ht''.split
  obtain ⟨z,t₄,rfl,hz,ht₄⟩ := ht₃.split
  obtain rfl := ht₄.none
  have hx : RecordAt R₀ (mark M F γ) i k f r s :=
    ⟨hI.le hK.1 (by decide),hI,hK,hf,hrr,hs⟩
  apply hh.fiveSemi h.mixed h.positive h.ratio hx hu hz hr.here hm h.small
    (hi.trans (h.four.trans h.step)) (hk.trans (h.three.trans h.step)) h.step
  have hdi : semiGap ss tt m d ≤ semiGap ss tt m i := semiGap_mono h.positive h.ratio (by omega)
  have hbk : semiGap ss tt m b ≤ semiGap ss tt m k := semiGap_mono h.positive h.ratio (by omega)
  exact h.last.trans (by gcongr)


theorem RingCapSemi.count (h : RingCapSemi R₀ ss tt m n d b T₀) (hh : DeepFrac R₀ ss tt m)
    (book : DirectEdition R₀ M T₀)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hA : A ⊆ Γ) (hs : Δ ⊆ A)
    (hf : ∀ γ ∈ Δ, baseOf (R₀.floor m) (mark M F γ))
    (ha : ∀ γ ∈ Δ, OpenAt R₀ 4 d (mark M F γ))
    (hb : ∀ γ ∈ Δ, OpenAt R₀ 3 b (mark M F γ)) :
    (Δ.card:ℚ) ≤ paidTotal T₀ h.v := by
  obtain ⟨π⟩ := R₀.pilot n
  apply book.costV h.vp (π:=π) (m:=m) (F:=F) hA Δ hs
  intro γ hγ
  have hr := h.at_mark (π:=π) hh hA (ha γ hγ) (hb γ hγ) (hf γ hγ)
  rcases hr.safe.cases with ⟨W,hw,hq,hl⟩|⟨W,hw,hl⟩|⟨h₂,h₁⟩
  · exact .inl (book.first.enter rule hm hA hw ⟨hl,fun _ => hq⟩ (hr.surface _ hw hl))
  · exact book.curveV hm hA hw hl (hr.curve _ hw hl)
  exact .inr (.inr (.inr (h.final_fee hh hr.safe (ha γ hγ) (hb γ hγ) h₂ h₁)))



end Ladder
end Rect
end
end Koala7054
