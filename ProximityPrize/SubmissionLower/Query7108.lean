import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.LegacyPart115
import ProximityPrize.SubmissionLower.LegacyPart214
import ProximityPrize.SubmissionLower.PoleCore
import ProximityPrize.SubmissionLower.LegacyPart135
import ProximityPrize.SubmissionLower.LegacyPart151
import ProximityPrize.SubmissionLower.SummitRescue7101

set_option linter.all false
set_option Elab.async false

section UnitQuery7108
-- Query7109
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Koala7112
open ProximityPrize.Benchmark
open scoped NNReal
noncomputable section

def radius : ℝ≥0 := claimedRadius 417 1304

theorem admissible : claimedRadius 417 1304 ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance := by
  constructor <;> norm_num [claimedRadius, IRSProfile.minRelativeDistance]

theorem errors : ⌊radius * 262144⌋₊ = 83829 := by
  rw [Nat.floor_eq_iff zero_le]
  norm_num [radius, claimedRadius]
  rw [le_div_iff₀ (by positivity)]
  norm_num

theorem threshold {s : ℕ} (h : 262144 * (1 - (radius : ℝ)) ≤ s) : 178315 ≤ s := by
  have strict : (178314 : ℝ) < 262144 * (1 - (radius : ℝ)) := by
    norm_num [radius, claimedRadius]
  exact (show 178314 < s by exact_mod_cast strict.trans_le h)

theorem power : (887 : ℕ) ^ 12800 * 2 ^ 7116 ≤ 1304 ^ 12800 := by decide +kernel

theorem query_score : (1 - radius) ^ IRSProfile.repetitions ≤ claimedError 7116 := by
  have small : radius ≤ 1 := by
    unfold radius claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - radius = (887 : ℝ≥0) / 1304 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [radius, claimedRadius]
  have h : (0 : ℝ) < ((100 : ℕ) : ℝ) := by norm_num
  apply (NNReal.rpow_le_rpow_iff h).mp
  rw [claimedError, ← NNReal.rpow_mul, neg_mul, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div, diff]
  change (((887 : ℝ≥0) / 1304) ^ (128 : ℕ)) ^ (100 : ℝ) ≤ _
  rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, NNReal.rpow_natCast, ← pow_mul,
      div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hp := Nat.cast_le (α := ℝ≥0) |>.mpr power
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hp
  exact hp

theorem from_reduction
    (h : ToyProblem.Impl.IRS.certifiedGammaError IRSProfile.totalDimension
      IRSProfile.interleaving IRSProfile.domain radius ≤ reductionTarget) :
    ProtocolClaim 7116 417 1304 := ⟨admissible, h, query_score⟩
end
end Koala7112
end UnitQuery7108

section UnitFrontier7101
set_option linter.unusedSectionVars false

section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false
/- Adapted from the Koala71 projection in Estuary001 of 39db4b51. -/
namespace Koala7101.Protocol
open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal
noncomputable section
abbrev A : ℕ := 178315
abbrev I := P1.I
abbrev K := P1.K
abbrev Words := P1.Words
def queryRadius : ℝ≥0 := Koala7112.radius
def radius : ℝ := queryRadius
abbrev countBudget : ℕ := 274980728111395087
theorem threshold {s : ℕ} (h : (Fintype.card I : ℝ) * (1 - radius) ≤ s) : A ≤ s := by
  rw [IRSProfile.card_index] at h
  exact Koala7112.threshold h
theorem query_score : (1 - queryRadius) ^ IRSProfile.repetitions ≤ claimedError 7116 :=
  Koala7112.query_score
private theorem close_agreement_ge (f w : I → A16) (hd : (δᵣ(w, f) : ℝ) ≤ radius) :
    A ≤ agreementCard f w := by
  classical
  have hpos : 0 < Fintype.card I := by rw [IRSProfile.card_index]; decide
  have hposR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
  have hradius : radius = 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I := by
    rw [mul_comm, mul_div_cancel_right₀ _ hposR.ne']
    ring
  have hagree := (Code.relHammingDist_le_one_sub_div_iff hpos).mp
    (show (δᵣ(w, f) : ℝ) ≤ 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I by
      rwa [← hradius])
  have hcard : Code.agree f w ≤ agreementCard f w := by
    unfold Code.agree agreementCard
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  exact (threshold hagree).trans hcard
def nativeBadSlopes (U : Sol1.C64.NativePair) : Finset K := by
  classical
  exact Finset.univ.filter fun γ => IsMCA (AffineLineGenerator K) IRSProfile.code γ U radius
theorem bad_mark {u : Words} {γ : K}
    (hγ : IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius) :
    Nonempty (P1.BadMarkAt A u γ) := by
  let : NeZero P1.k := ⟨by decide⟩
  obtain ⟨S, hS, ⟨P, hP, he⟩, hn⟩ :=
    Principal.isMCA_implies_badSlope P1.node u P1.k A radius (fun _ h => threshold h) γ hγ
  exact ⟨⟨S, P, hS, hP, he, hn⟩⟩
def MarkBound (cap : ℕ) : Prop :=
  ∀ (u : Words) (Γ : Finset K), (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt A u γ)) → Γ.card ≤ cap
private theorem native_cap {cap : ℕ} (room : cap + 1 ≤ Fintype.card K)
    (bound : MarkBound cap) (U : Sol1.C64.NativePair) : (nativeBadSlopes U).card ≤ cap := by
  classical
  apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode (⊤ : ModuleCode I K K)
    radius cap room (fun u _ Γ hΓ => bound u Γ (fun γ hγ => bad_mark (hΓ γ hγ)))
    U (by simp) (nativeBadSlopes U)
  intro γ hγ
  change γ ∈ Finset.univ.filter (fun z => IsMCA (AffineLineGenerator K) IRSProfile.code z U radius) at hγ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rw [Sol1.C64.native_code_eq] at hγ
  exact hγ
private theorem mca_bound {cap : ℕ} (room : cap + 1 ≤ Fintype.card K)
    (bound : MarkBound cap) :
    mcaError (AffineLineGenerator K) IRSProfile.code radius ≤
      (cap : ENNReal) / (Fintype.card K : ENNReal) := by
  classical
  refine iSup_le fun U => ?_
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  change ENNReal.ofReal (((nativeBadSlopes U).card : ℝ) / Fintype.card K) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((cap : ℝ) / Fintype.card K) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (by exact_mod_cast native_cap room bound U) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem claim_of_list_and_marks {lCap mCap : ℕ}
    (budget : mCap + lCap ≤ countBudget)
    (hList : CJ0.ScalarList A lCap) (hMarks : MarkBound mCap) :
    ProtocolClaim 7116 417 1304 := by
  have scalarRoom : mCap + 1 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : mCap ≤ countBudget := by omega
    exact (Nat.add_le_add_right h 1).trans (by decide +kernel)
  have listRoom : (lCap + 1) ^ 2 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : lCap ≤ countBudget := by omega
    exact (pow_le_pow_left' (Nat.add_le_add_right h 1) 2).trans (by decide +kernel)
  have fieldBudget : (mCap + lCap) * 2 ^ 128 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    exact (Nat.mul_le_mul_right _ budget).trans (by decide +kernel)
  have hNat := ENat.toNat_le_of_le_natCast (CJ0.squared_lambda_le hList listRoom radius close_agreement_ge)
  have hL : ((Code.Lambda (squaredCode : Set (I → A16)) radius).toNat : ENNReal) /
      (Fintype.card K : ENNReal) ≤ (lCap : ENNReal) / Fintype.card K :=
    ENNReal.div_le_div_right (by exact_mod_cast hNat) _
  have hreal : ((mCap + lCap : ℕ) : ℝ) / Fintype.card K ≤ (1 : ℝ) / 2 ^ 128 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num only [one_mul]
    exact_mod_cast fieldBudget
  have hENN : ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K ≤ (1 : ENNReal) / 2 ^ 128 := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)] at h
    simpa using h
  refine ⟨?_, ?_, query_score⟩
  · exact Koala7112.admissible
  · change ToyProblem.certifiedGammaError IRSProfile.code queryRadius ≤ reductionTarget
    rw [← ENNReal.coe_le_coe, ToyProblem.coe_certifiedGammaError]
    calc
      _ ≤ (mCap : ENNReal) / Fintype.card K + (lCap : ENNReal) / Fintype.card K :=
        add_le_add (mca_bound scalarRoom hMarks) hL
      _ = ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K := by
        rw [← ENNReal.add_div, Nat.cast_add]
      _ ≤ (1 : ENNReal) / 2 ^ 128 := hENN
      _ = (reductionTarget : ENNReal) := by norm_num [reductionTarget, ProximityGap.prizeThreshold]

/-- The two remaining combinatorial estimates for the 71.11 profile. -/
theorem frontier
    (hl : CJ0.ScalarList 178315 9999999999999999)
    (hm : MarkBound 264980728111395088) :
    ProtocolClaim 7116 417 1304 :=
  claim_of_list_and_marks (by decide +kernel) hl hm

end
end Koala7101.Protocol
end
end UnitFrontier7101

section UnitSlope7101
set_option linter.unusedSectionVars false

/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- Slices71 -/
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala7101.Slices
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala7101.Protocol
noncomputable section
open scoped Classical
abbrev Decoders := K → Polynomial K
def err (u : Words) (f : Decoders) (a : K) (i : I) : K :=
  eval (P1.node i) (f a) - (u 0 i + a * u 1 i)
def zeros (u : Words) (f : Decoders) (a : K) : Finset I :=
  Finset.univ.filter fun i => err u f a i = 0
structure Family (u : Words) (f : Decoders) (s : Finset K) : Prop where
  deg : ∀ a ∈ s, (f a).degree < (P1.k : WithBot ℕ)
  mass : ∀ a ∈ s, A ≤ (zeros u f a).card
  bad : ∀ a ∈ s, ¬ (ExtendsOn P1.node (u 0) P1.k (zeros u f a) ∧
                      ExtendsOn P1.node (u 1) P1.k (zeros u f a))
variable {u : Words} {f : Decoders} {s t : Finset K}
theorem family_of_marks (u : Words) (s : Finset K)
    (h : ∀ a ∈ s, Nonempty (P1.BadMarkAt A u a)) :
    ∃ f, Family u f s := by
  let f : Decoders := fun a => if ha : a ∈ s then (h a ha).some.decoder else 0
  have hsub (a : K) (ha : a ∈ s) : (h a ha).some.support ⊆ zeros u f a := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_eq_zero.mpr (by
      dsimp [f]; rw [dite_eq_left ha]; exact (h a ha).some.hits i hi)⟩
  refine ⟨f, ?_, fun a ha => (h a ha).some.agreement.trans (Finset.card_le_card (hsub a ha)), ?_⟩
  · intro a ha
    dsimp [f]
    rw [dite_eq_left ha]
    exact (h a ha).some.degree
  · rintro a ha ⟨⟨p, hp, ep⟩, ⟨q,hq,eq⟩⟩
    exact (h a ha).some.nonjoint ⟨⟨p,hp,fun i hi => ep i (hsub a ha hi)⟩,
      ⟨q,hq,fun i hi => eq i (hsub a ha hi)⟩⟩
end
end Koala7101.Slices
end


section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem glen_second_cost7101 {m n : ℕ} (hs : 173500000000000000 ≤ m) (hj : n ≤ 83829) :
    8+p*8+n*(1+p*1) ≤ m-173316889118321015 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
      ((show 8+p*8+83829*(1+p*1) ≤ 173500000000000000-173316889118321015 by decide +kernel).trans
        (Nat.sub_le_sub_right hs 173316889118321015))
end Koala73.Slices.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem glen_twice7101 (h₀ : Koala7101.Slices.Family u f s) (hsize : 173500000000000000 ≤ s.card) :
    ∃ t ⊆ s, ∃ P Q R, 173316889118321015 ≤ t.card ∧ Marked u f t P Q R := by
  have h : Family u f s :=
    ⟨h₀.deg,fun z hz => (show 176547 ≤ 178315 by decide).trans (h₀.mass z hz),h₀.bad⟩
  obtain ⟨e,he,hcard⟩ := Finset.exists_subset_card_eq
    (show criticalSize ≤ s.card from le_trans (by decide) hsize)
  have hh : Critical u f e := critical_of_size (h.sub he) hcard
  obtain ⟨G,P,Q,R,hg,hg',hr,he⟩ := Twin.reduce71 hh h
  have hbase := transfer_cost71 (le_trans (by decide) hsize)
  obtain ⟨v,hvsub,hv,h₁⟩ := remark71 (b:=133021931750570104) (n:=8+p*8) h hg hg' hr he univ (fun i _ ↦ mem_univ i)
    hbase le_rfl (fun i ↦ hr.cost u i s)
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) hv)
  let J := univ \ zeros u f z
  have hj : J.card ≤ 83829 := by
    unfold J
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    have hv : 178315 ≤ (zeros u f z).card := h₀.mass z (hvsub hz)
    exact (Nat.sub_le_sub_left hv 262144).trans (by decide +kernel)
  have hs (i : I) (hi : defect u P Q R i ≠ 0) : i ∈ J :=
    mem_sdiff.mpr ⟨mem_univ _,fun hm ↦ hi (h₁.marked z hz i hm)⟩
  have hb := glen_second_cost7101 hsize hj
  obtain ⟨t,ht,hm,hm'⟩ := remark71 (b:=173316889118321015) (n:=1+p*1) h hg hg' hr he J hs hb (by decide)
    (fun i ↦ precise_cost h₁ i s)
  exact ⟨t,ht,P,Q,R,hm,hm'⟩
end Koala73.Slices.Orbit
end
end
/- HemlockLarge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock7101
open Geometry Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {g F : Decoders} {t : Finset K} {a : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K} {S : Finset I}
theorem restrict_works {P : Post K} {c : ℕ} {Y₀ : Finset K}
    (h : Works P c arena t g) (hy : Y₀ ⊆ arena) : Works P c Y₀ t g := by
  have hw : nodes Y₀ ∣ nodes arena := prod_dvd_prod_of_subset _ _ _ hy
  exact ⟨h.nonzero,h.free.of_isCoprime_of_dvd_right hw,h.first,h.second,h.clean,h.residue⟩
theorem on_grid (h : Chord r g t B V F a w)
    (hp : ∀ z ∈ t, 178315 ≤ (S ∩ marks r (g z)).card)
    {Y₀ L : Finset K} (hy : S.image (P1.node : I → K) ⊆ Y₀) (hl : L ⊆ t) :
    ∃ U : Polynomial K, Instance Y₀ U g L 178315 (131071+B.natDegree-a) := by
  let U := Lagrange.interpolate univ (P1.node : I → K) r
  refine ⟨U,h.inj.mono hl,fun z hz => h.degree z (hl hz),?_⟩
  intro z hz
  let T := S ∩ marks r (g z)
  refine ⟨T.image (P1.node : I → K),(image_mono _ (show T ⊆ S from inter_subset_left)).trans hy,?_,?_⟩
  · rw [card_image_of_injective _ P1.node.injective]
    exact hp z (hl hz)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (mem_inter.mp hj).2).2.trans
    (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem large_pole {e : ℕ} (h : Chord r g t B V F a w)
    (ht : 173268438984718289 ≤ t.card)
    (hp : ∀ z ∈ t, 178315 ≤ (S ∩ marks r (g z)).card)
    (hb : 4368 ≤ B.natDegree) (hb' : B.natDegree+a ≤ 15091)
    (hd : 127607 ≤ 131071+B.natDegree-a)
    (he : e = 0)
    (hs : S.card ≤ 247500+a+e) : False := by
  have hi : S.image (P1.node : I → K) ⊆ arena := image_mono _ (subset_univ S)
  have hn : 247500+a+e ≤ arena.card := by rw [size_arena]; omega
  obtain ⟨Y₀,hy,hy',hc⟩ := exists_subsuperset_card_eq hi (card_image_le.trans hs) hn
  obtain ⟨L,hl,hcard⟩ := exists_subset_card_eq ht
  obtain ⟨U,hU⟩ := on_grid h hp hy hl
  obtain ⟨H,q,hq⟩ := profile hb hb' hd he
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hD : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hT : L.Nonempty := card_pos.mp (by omega)
  have hq' : Pin71.Profile p (Fintype.card K) L.card Y₀.card
      (primary B V F w).D.natDegree 178315 (131071+B.natDegree-a)
      39 54 (39*178315+108*B.natDegree) H 600000000 q := by
    rw [hv,hcard,hc]
    exact hq
  have hI : Pin71.Impossible K p := Pin71.impossible
  exact hI hU (restrict_works (h.primary_works hl) hy')
    (restrict_works (h.secondary_works hl) hy') h.sep h.primary_fast h.secondary_fast
    hD (by decide : 0 < 54) hT hq'
end Koala73.Slices.Orbit.Hemlock7101
end
end

/- HemlockFinal71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Hemlock7101
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
theorem joint {r : I → K} {F : Decoders} {B V : Polynomial K} {a : ℕ}
    (h : Chord r g t B V F a w) (ht : 173268438984718289 ≤ t.card)
    (hm : ∀ z ∈ t, 178315 ≤ (zeros u f z).card)
    (hx : ∀ z ∈ t, zeros u f z ⊆ marks r (g z))
    (ho : ∀ z ∈ t, zeros u f z ⊆ univ \ J) :
    J.card + a ≤ 14643 ∧ B.natDegree + a ≤ 15091 := by
  have hb := h.scale_joint (by omega)
  have hd : 127607 ≤ 131071+B.natDegree-a := by have := h.price; omega
  have hp : Sail.ChallisGrid7101.Present r g t (univ \ J) := by
    intro z hz
    exact (hm z hz).trans (card_le_card (subset_inter (ho z hz) (hx z hz)))
  refine ⟨?_,hb⟩
  by_contra! hj
  have hlen : (univ \ J).card ≤ 247500+a+0 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    omega
  by_cases hbig : 4368 ≤ B.natDegree
  · exact large_pole (S:=univ \ J) h ht hp hbig hb hd rfl hlen
  have ht' := Sail.Hemlock7101.grid h.toPacket hp hd (by omega)
  omega
end Hemlock7101
end Koala73.Slices.Orbit
end
end
/- MereSlope71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Hemlock7101
local instance (priority := high) mereDecidableI : DecidableEq I := Classical.typeDecidableEq _
theorem mere_pass (hf : Koala7101.Slices.Family u f s)
    (hsize : 264980728111395089 ≤ s.card) :
    ∃ S ⊆ s, ∃ P Q R, Marked u f S P Q R ∧
      ∃ U ⊆ S, 264940000000000000 ≤ U.card ∧ ∀ z ∈ U, Clear P Q z := by
  obtain ⟨s',hs',P,Q,R,hm,h₁⟩ := glen_twice7101 hf (by omega)
  obtain ⟨t,ht,ht',hc⟩ := glen_clear_many71 h₁ hm
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht')
  let T : Tower u f s' t P Q R w :=
    ⟨h₁,ht,le_trans (by decide) ht',hc,hw,fun z hz =>
      (common_denom h₁ (ht hz) (hc z hz) (fun c => divide h₁ (ht hz) (hc z hz) c w)).some⟩
  obtain ⟨T'⟩ := descend T
  obtain ⟨C₁⟩ := conductor T'
  obtain ⟨G,H⟩ := Kernel.minimum C₁
  obtain ⟨D,hD⟩ := G.basis
  obtain ⟨r,g,hp,he,hh⟩ := G.fixed_list_full hD
  have hch := G.chord H hD hp he
  let J := univ.filter fun i : I => defect u P Q R i ≠ 0
  have hJ (i : I) (h : defect u P Q R i ≠ 0) : i ∈ J := mem_filter.mpr ⟨mem_univ _,h⟩
  have ho (z : K) (hz : z ∈ t) : zeros u f z ⊆ univ \ J := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2 (h₁.marked z (ht hz) i hi)⟩
  obtain ⟨hj,hb⟩ := joint hch ht' (fun z hz => hf.mass z (hs' (ht hz))) hh ho
  have hwidth := G.toll_floor D
  have hj' : J.card + widthPair P Q ≤ 33699 := by
    rw [width_eq h₁]
    omega
  have h : Family u f s :=
    ⟨hf.deg,fun z hz => (show 176547 ≤ 178315 by decide).trans (hf.mass z hz),hf.bad⟩
  obtain ⟨S,hS,hcard,hmark⟩ := Challis71.restore_marked h₁ h (by omega) hJ hj'
  obtain ⟨U,hU,hcost,hgood⟩ := Challis71.clear_cost G S
  refine ⟨S,hS,P,Q,R,hmark,U,hU,?_,hgood⟩
  have h₀ : J.card + (degreeOf 0 P-G.B.natDegree) ≤ 14643 := by omega
  rw [show 1+p*1 = 2130706434 by decide +kernel] at hcard hcost
  omega
end Hemlock7101
theorem mere_chord_large7101 (h : Koala7101.Slices.Family u f s)
    (hsize : 264980728111395089 ≤ s.card) :
    ∃ r g t B V F a w, Chord r g t B V F a w ∧ 264940000000000000 ≤ t.card ∧
      ∀ z ∈ t, 178315 ≤ (marks r (g z)).card := by
  obtain ⟨s',hs',P,Q,R,h₁,t,ht,ht',hc⟩ := Hemlock7101.mere_pass h hsize
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht')
  let T : Tower u f s' t P Q R w :=
    ⟨h₁,ht,le_trans (by decide) ht',hc,hw,fun z hz =>
      (common_denom h₁ (ht hz) (hc z hz) (fun c => divide h₁ (ht hz) (hc z hz) c w)).some⟩
  obtain ⟨T'⟩ := descend T
  obtain ⟨C₁⟩ := conductor T'
  obtain ⟨G,H⟩ := Kernel.minimum C₁
  obtain ⟨D,hD⟩ := G.basis
  obtain ⟨r,g,hp,he,hh⟩ := G.fixed_list_full hD
  refine ⟨_,_,_,_,_,_,_,_,G.chord H hD hp he,ht',fun z hz => ?_⟩
  exact (h.mass z (hs' (ht hz))).trans (card_le_card (hh z hz))
end Koala73.Slices.Orbit
end
end
end UnitSlope7101

section UnitUpper7101
set_option autoImplicit false

section Upper7101
/- Full grid version of the quota estimate from Estuary007. -/
namespace Koala73.Polar.Full7101
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open Finset
def scan (u q : ℕ) : Bool :=
  (List.range 45).all fun k => (List.range (45-k)).all fun j =>
    decide (k*(k*262144 + 2*u*k + 2*k*(30*178315-j*(131071-u))
      - k*k*(131071-u) - 262144*Quota71.loss k (30-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Pin71.Quota 44 30 262144 u 178315 (131071-u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem below {u q b a : ℕ} (hu : b+a ≤ u)
    (hc : Pin71.Quota 44 30 262144 u 178315 (131071-u) q) :
    Pin71.Quota 44 30 262144 b 178315 (131071+b-a-2*b) q := by
  have hb : b ≤ u := by omega
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j hk hkj
  refine le_trans ?_ (hc k j hk hkj)
  apply Nat.mul_le_mul_left
  have h₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have h₂ := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (30*178315))
  have h₃ := Nat.mul_le_mul_left (k*k) hd
  omega
theorem toll_c (n H : ℕ) : toll 44 H n 30 0 = 465*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 30, (30-i.val)) = 465 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 44*p ≤ H) :
    feeFast 44 H b 44 p = 990*b*(H+1)+15180*b*p :=
  fast_exact (t:=14190) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    45*E*(H+1) ≤ supply 44 E d H+990*d*(H+1) :=
  supply_floor (M:=44) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 44*2130706433 ≤ H)
    (hc : 465*262144*(H+1)+(990*b*(H+1)+15180*b*1+
       (990*b*(H+1)+15180*b*2130706433))+990*(131071+b-a)*(H+1) <
        45*(30*178315+2*44*b)*(H+1)) :
    fastSpace 44 (30*178315+2*44*b) (131071+b-a) H 262144 30 b 44 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem scan11300 : Pin71.Quota 44 30 262144 11358 178315 (131071-11358) 1672500000 :=
  of_scan (by decide +kernel)
theorem scan12500 : Pin71.Quota 44 30 262144 12500 178315 (131071-12500) 1742860119 :=
  of_scan (by decide +kernel)
theorem scan15091 : Pin71.Quota 44 30 262144 15091 178315 (131071-15091) 1904786216 :=
  of_scan (by decide +kernel)
theorem covers {b a : ℕ} (hl : 11325 ≤ b+a) (hu : b+a ≤ 15091) :
    ∃ H q, Pin71.Profile 2130706433 Box71.fieldSize73 264940000000000000 262144 b 178315
      (131071+b-a) 30 44 (30*178315+2*44*b) H 500000000 q := by
  by_cases case12501 : 12501 ≤ b+a
  · refine ⟨350000000000,1904786216,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case11320 : 11359 ≤ b+a
  · refine ⟨1295000000000,1742860119,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
        ?_,?_,by decide,?_,?_,below (by omega) scan12500,by decide,?_,?_,?_,?_⟩ <;>
        (try simp only [Box71.fieldSize73]) <;> omega
  refine ⟨1340000000000,1672500000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan11300,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
end Koala73.Polar.Full7101
end Upper7101

section Reduction7101
/- Reduction of the 71.11 target to a scalar estimate and the remaining chord range. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord

namespace Hemlock7101
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {g F : Decoders} {t : Finset K} {a : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K}

theorem upper (h : Chord r g t B V F a w)
    (ht : 264940000000000000 ≤ t.card)
    (hm : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card) :
    B.natDegree + a ≤ 11324 := by
  by_contra! hbig
  obtain ⟨H,q,hq⟩ := Full7101.covers hbig (h.scale_joint (by omega))
  obtain ⟨L,hl,hcard⟩ := exists_subset_card_eq ht
  have hp : ∀ z ∈ t, 178315 ≤ (univ ∩ marks r (g z)).card := by simpa using hm
  obtain ⟨U,hU⟩ := on_grid h hp (Y₀:=arena) (by exact Subset.rfl) hl
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hD : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hT : L.Nonempty := card_pos.mp (by omega)
  have hc : Pin71.Profile p (Fintype.card K) L.card arena.card
      (primary B V F w).D.natDegree 178315 (131071+B.natDegree-a)
      30 44 (30*178315+2*44*B.natDegree) H 500000000 q := by
    rw [hv,hcard,size_arena]
    exact hq
  have hI : Pin71.Impossible K p := Pin71.impossible
  exact hI hU (h.primary_works hl) (h.secondary_works hl) h.sep h.primary_fast h.secondary_fast
    hD (by decide : 0 < 44) hT hc

theorem positive (hl : CJ0.ScalarList 178315 9999999999999999)
    (h : Chord r g t B V F a w) (ht : 264940000000000000 ≤ t.card)
    (hm : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card) :
    a < B.natDegree := by
  by_contra! he
  obtain ⟨hf,hs⟩ := hl r
  have hi : t.image g ⊆ hf.toFinset := by
    intro f hmem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hmem
    refine hf.mem_toFinset.mpr ⟨?_, hm z hz⟩
    have hd : (g z).natDegree < 131072 := by have := h.degree z hz; omega
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
  have hc := card_le_card hi
  rw [card_image_of_injOn h.inj, ← Set.ncard_eq_toFinset_card _ hf] at hc
  omega

def Exclusion : Prop :=
  ∀ (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K) (F : Decoders)
    (a : ℕ) (w : K), Chord r g t B V F a w → 264940000000000000 ≤ t.card →
    (∀ z ∈ t, 178315 ≤ (marks r (g z)).card) →
    a < B.natDegree → B.natDegree + a ≤ 11324 → False

theorem reduction (hl : CJ0.ScalarList 178315 9999999999999999)
    (hc : Exclusion) : ProtocolClaim 7116 417 1304 := by
  apply Koala7101.Protocol.frontier hl
  intro u s hs
  by_contra! hcard
  obtain ⟨f,hf⟩ := Koala7101.Slices.family_of_marks u s hs
  obtain ⟨r,g,t,B,V,F,a,w,h,ht,hm⟩ := mere_chord_large7101 hf hcard
  exact hc r g t B V F a w h ht hm (positive hl h (by omega) hm) (upper h (by omega) hm)

end Hemlock7101
end Koala73.Slices.Orbit
end
end Reduction7101
end UnitUpper7101

section UnitPaired7101
/- Adapted from eylonyogev’s 71.00 proof for the 178315 agreement threshold. -/
set_option linter.unusedSectionVars false

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
theorem primitive (U W : Polynomial K) (hn : U ≠ 0) :
    ∃ R A D : Polynomial K, IsCoprime A D ∧ U = R*A ∧ W = R*D ∧
    R.natDegree + P0.amplitudeDegree A D = P0.amplitudeDegree U W := by
  obtain ⟨A,ha⟩ := gcd_dvd_left U W
  obtain ⟨D,hd⟩ := gcd_dvd_right U W
  have hr : gcd U W ≠ 0 := left_ne_zero_of_mul (ha ▸ hn : gcd U W * A ≠ 0)
  have hA : A ≠ 0 := right_ne_zero_of_mul (ha ▸ hn : gcd U W * A ≠ 0)
  obtain ⟨x,y,h⟩ := exists_gcd_eq_mul_add_mul U W
  refine ⟨gcd U W,A,D,⟨x,y,?_⟩,ha,hd,?_⟩
  · apply mul_left_cancel₀ hr
    calc
      _ = (gcd U W * A)*x + (gcd U W * D)*y := by ring
      _ = gcd U W * 1 := by rw [←ha,←hd,←h,mul_one]
  unfold P0.amplitudeDegree
  have he : U.natDegree = (gcd U W).natDegree + A.natDegree :=
    (congrArg natDegree ha).trans (natDegree_mul hr hA)
  by_cases hD : D = 0
  · have hW : W = 0 := hd.trans (by rw [hD,mul_zero])
    rw [he,hD,natDegree_zero,max_eq_left (Nat.zero_le _)]
    exact (max_eq_left (by rw [hW,natDegree_zero]; omega)).symm
  have he' : W.natDegree = (gcd U W).natDegree + D.natDegree :=
    (congrArg natDegree hd).trans (natDegree_mul hr hD)
  omega
variable (h : Chord r g t B V F a w)
include h
theorem amplitude :
    ∃ R A D : Polynomial K, IsCoprime A D ∧ F w = R*A ∧ F 1 - F 0 = R*D ∧
      R.natDegree + P0.amplitudeDegree A D = a := by
  have hn : F w ≠ 0 := fun he => h.safe _ h.anchor 0 (by rw [he,eval_zero])
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ t, z ≠ w := by
    by_contra! hh
    have ht := Finset.card_le_one.mpr (show ∀ x ∈ t, ∀ y ∈ t, x = y from
      fun x hx y hy => (hh _ hx).trans (hh _ hy).symm)
    have := h.large
    omega
  have he : C (z-w) * (F 1 - F 0) = F z - F w := by
    rw [h.affine z,h.affine w,map_sub]
    ring
  have hw := natDegree_sub_le (F z) (F w)
  rw [←he,natDegree_C_mul (sub_ne_zero.mpr hz'),h.height _ hz,h.height _ h.anchor,max_self] at hw
  have hq : P0.amplitudeDegree (F w) (F 1 - F 0) = a := by
    rw [P0.amplitudeDegree,h.height _ h.anchor,max_eq_left hw]
  rw [←hq]
  exact primitive _ _ hn
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualModel71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
structure Realizes (r : I → K) (B V : Polynomial K) (F : Decoders) (a : ℕ) (w : K)
    {u : Words} (M : P1.ModelAt 11324 u ∅) : Prop where
  start : M.shift = w
  plane₀ : M.pencil₀ = 0
  plane₁ : M.pencil₁ = 0
  word : M.word = r
  norm : M.E = normalize B
  residue : M.Q + M.E * (V / M.E) = V
  amplitude : ∀ z, M.factor * M.amplitude z = F z
  fee : M.factor.natDegree + P0.amplitudeDegree M.A₀ M.A₁ = a
theorem model (h : Chord r g t B V F a w) (hb : B.natDegree+a ≤ 11324) :
    ∃ (u : Words) (M : P1.ModelAt 11324 u ∅), Realizes r B V F a w M := by
  obtain ⟨R,A,D,hcop,hA,hD,hfee⟩ := amplitude h
  let E := normalize B
  let Q := V % E
  have hn : E.Monic := monic_normalize h.nonzero
  have hd : E ∣ B := normalize_dvd_iff.mpr (dvd_refl B)
  have he : NoSites E := fun i hi => h.sites i (eval_eq_zero_of_dvd_of_eval_eq_zero hd hi)
  have hR : R ∣ F w := ⟨A,hA⟩
  have hr : NoSites R := fun i hi => h.safe _ h.anchor i (eval_eq_zero_of_dvd_of_eval_eq_zero hR hi)
  have hf := (h.clean w h.anchor).of_isCoprime_of_dvd_left hd
  have hq : IsCoprime Q E := by
    have hv := h.slope.symm.of_isCoprime_of_dvd_right hd
    rw [← EuclideanDomain.mod_add_div V E] at hv
    exact hv.of_add_mul_left_left
  let u₁ (i : I) := (Q.eval (P1.node i) + R.eval (P1.node i) * D.eval (P1.node i) * r i) /
    E.eval (P1.node i)
  let u₀ (i : I) := (R.eval (P1.node i) * A.eval (P1.node i) * r i) / E.eval (P1.node i) - w * u₁ i
  let u : Words := ![u₀,u₁]
  have h₀ : ∀ i, E.eval (P1.node i) * (u 0 i + w * u 1 i - (0 : Polynomial K).eval (P1.node i)) =
      R.eval (P1.node i) * A.eval (P1.node i) * r i := by
    intro i
    change _ * (u₀ i + w*u₁ i - _) = _
    rw [eval_zero,sub_zero]
    unfold u₀
    rw [sub_add_cancel,mul_div_cancel₀ _ (he i)]
  have h₁ : ∀ i, E.eval (P1.node i) * (u 1 i - (0 : Polynomial K).eval (P1.node i)) =
      Q.eval (P1.node i) + R.eval (P1.node i) * D.eval (P1.node i) * r i := by
    intro i
    change _ * (u₁ i - _) = _
    rw [eval_zero,sub_zero]
    exact mul_div_cancel₀ _ (he i)
  have hE : E.natDegree = B.natDegree := natDegree_normalize
  let M : P1.ModelAt 11324 u ∅ := {
    shift := w, pencil₀ := 0, pencil₁ := 0
    pencil₀_degree := by rw [degree_zero]; exact WithBot.bot_lt_coe _
    pencil₁_degree := by rw [degree_zero]; exact WithBot.bot_lt_coe _
    E := E, factor := R, Q := Q, A₀ := A, A₁ := D, word := r
    word_fixed := h.prime
    word_deleted := fun i hi => (Finset.notMem_empty i hi).elim
    E_monic := hn, E_nodes := he, factor_nodes := fun i _ => hr i
    coprime_factor := hf.of_isCoprime_of_dvd_right hR
    offset_proper := degree_mod_lt _ hn.ne_zero, offset_reduced := hq
    adjacent_coprime := (h.sep.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (_root_.map_dvd turn hd)
    amplitudes_primitive := hcop
    first_amplitude_unit := hf.symm.of_isCoprime_of_dvd_left ⟨R,hA.trans (mul_comm ..)⟩
    height_bound := by omega
    first_word := fun i _ => h₀ i, second_word := fun i _ => h₁ i }
  refine ⟨u,M,rfl,rfl,rfl,rfl,rfl,EuclideanDomain.mod_add_div _ _,?_,hfee⟩
  intro z
  change R * (A + C (z-w) * D) = F z
  calc
    _ = F w + C (z-w) * (F 1 - F 0) := by rw [hA,hD]; ring
    _ = F z := by rw [h.affine z,h.affine w,map_sub]; ring
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualJoint71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol FrobeniusLocator
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
variable {u : Words} {M : P1.ModelAt 11324 u ∅}
theorem code_bound {P : Polynomial K} (hp : P.degree < P0.k) : P.natDegree ≤ 131071 := by
  by_cases he : P = 0
  · rw [he,natDegree_zero]; decide
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr hp)
theorem reduced_bound (M : P1.ModelAt 11324 u ∅) : M.Q.natDegree ≤ M.E.natDegree := by
  by_cases he : M.Q = 0
  · rw [he,natDegree_zero]; exact Nat.zero_le _
  exact (natDegree_lt_natDegree he M.offset_proper).le
theorem nojoint (H : Realizes r B V F a w M) (hb : 0 < B.natDegree)
    {S : Finset I} (hs : 178315 ≤ S.card) :
    ¬(ExtendsOn P1.node (u 0) P0.k S ∧ ExtendsOn P1.node (u 1) P0.k S) := by
  rintro ⟨⟨P,hp,hx⟩,⟨Q,hq,hy⟩⟩
  let W := M.A₀ * Q - M.A₁ * (P + C M.shift * Q)
  have hd : M.E * W = M.A₀ * M.Q := by
    apply sub_eq_zero.mp
    by_contra hn
    have hsz : S.card ≤ (M.E * W - M.A₀ * M.Q).natDegree := by
      apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
      intro i hi
      have h0 := M.first_word i (Finset.notMem_empty _)
      have h1 := M.second_word i (Finset.notMem_empty _)
      rw [H.plane₀,eval_zero,sub_zero] at h0
      rw [H.plane₁,eval_zero,sub_zero] at h1
      simp only [W,eval_sub,eval_add,eval_mul,eval_C,hx i hi,hy i hi]
      linear_combination M.A₀.eval (P1.node i) * h1 - M.A₁.eval (P1.node i) * h0
    have hmax := M.height_bound
    unfold P0.amplitudeDegree at hmax
    have hc : (P + C M.shift * Q).natDegree ≤ 131071 :=
      (natDegree_add_le ..).trans (max_le (code_bound hp) ((natDegree_C_mul_le ..).trans (code_bound hq)))
    have hW : W.natDegree ≤ 142395 := by
      apply (natDegree_sub_le ..).trans
      exact max_le (natDegree_mul_le.trans (by have := code_bound hq; omega))
        (natDegree_mul_le.trans (by omega))
    have hq' := reduced_bound M
    have hu : (M.E * W - M.A₀ * M.Q).natDegree ≤ 153719 := by
      apply (natDegree_sub_le ..).trans
      exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
    omega
  have he := (M.first_amplitude_unit.mul_left M.offset_reduced).symm.isUnit_of_dvd
    (show M.E ∣ M.A₀ * M.Q from ⟨W,hd.symm⟩)
  have hz := natDegree_eq_zero_of_isUnit he
  rw [H.norm,natDegree_normalize] at hz
  omega
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualMark71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w z : K}
variable {u : Words} {M : P1.ModelAt 11324 u ∅}
variable (h : Chord r g t B V F a w) (H : Realizes r B V F a w M)
include H in
theorem overhead : M.overhead = (B.natDegree : ℤ) - a := by
  have := H.fee
  rw [P1.ModelAt.overhead,H.norm,natDegree_normalize]
  omega
include h H
theorem quotient (hz : z ∈ t) :
    ∃ P : Polynomial K, M.E * P = C (M.label z) * M.Q + M.factor * M.amplitude z * g z ∧
      P.degree < P0.k := by
  have hd : M.E ∣ C (M.label z) * M.Q + M.factor * M.amplitude z * g z := by
    rw [H.amplitude,P1.ModelAt.label,H.start]
    have h₀ : M.E ∣ C (z-w) * V + F z * g z := by rw [H.norm]; exact normalize_dvd_iff.mpr (h.residue z hz)
    have h₁ : M.E ∣ C (z-w) * (M.E * (V / M.E)) :=
      dvd_mul_of_dvd_right (dvd_mul_right ..) _
    convert dvd_sub h₀ h₁ using 1
    linear_combination C (z-w) * H.residue
  obtain ⟨P,hP⟩ := hd
  refine ⟨P,hP.symm,?_⟩
  by_cases hn : P = 0
  · rw [hn,degree_zero]; exact WithBot.bot_lt_coe _
  have he : M.E.natDegree = B.natDegree := by rw [H.norm,natDegree_normalize]
  have hq := (natDegree_C_mul_le (M.label z) M.Q).trans (reduced_bound M)
  have h₀ : (M.factor * M.amplitude z * g z).natDegree ≤ 131071+B.natDegree := by
    rw [H.amplitude]
    apply natDegree_mul_le.trans
    rw [h.height z hz]
    have := h.price
    have := h.degree z hz
    omega
  have hm := natDegree_add_le (C (M.label z) * M.Q) (M.factor * M.amplitude z * g z)
  rw [hP,natDegree_mul M.E_monic.ne_zero hn] at hm
  apply (natDegree_lt_iff_degree_lt hn).mp
  change P.natDegree < 131072
  omega
theorem mark (hz : z ∈ t) (hm : 178315 ≤ (marks r (g z)).card) :
    Nonempty (P1.MarkAt (A:=178315) M z (g z)) := by
  obtain ⟨P,hP,hk⟩ := quotient h H hz
  have hh (i : I) (hi : i ∈ marks r (g z)) : (g z).eval (P1.node i) = M.word i := by
    rw [H.word]
    exact (Finset.mem_filter.mp hi).2
  have hh' (i : I) (hi : i ∈ marks r (g z)) : P.eval (P1.node i) = u 0 i + z * u 1 i := by
    apply mul_left_cancel₀ (M.E_nodes i)
    have he := congrArg (fun T : Polynomial K => T.eval (P1.node i)) hP
    simp only [P1.ModelAt.amplitude,P1.ModelAt.label,eval_mul,eval_add,eval_C,hh i hi] at he
    have h0 := M.first_word i (Finset.notMem_empty _)
    have h1 := M.second_word i (Finset.notMem_empty _)
    rw [H.plane₀,eval_zero,sub_zero] at h0
    rw [H.plane₁,eval_zero,sub_zero] at h1
    linear_combination he - h0 - (z-M.shift) * h1
  let bad : P1.BadMarkAt 178315 u z := ⟨marks r (g z),P,hm,hk,hh',nojoint H h.width hm⟩
  refine ⟨bad,by simp,h.fixed z hz,Or.inr ?_,hh,?_,?_⟩
  · rw [overhead H]
    change _ ≤ (131072 : ℤ) - 1 + _
    have := h.degree _ hz
    have := h.price
    omega
  · have he := (h.clean z hz).symm.of_isCoprime_of_dvd_right
      (show M.E ∣ B from H.norm.symm ▸ normalize_dvd_iff.mpr (dvd_refl B))
    rw [←H.amplitude] at he
    exact he.of_mul_left_right
  · rw [P1.ModelAt.decoder,H.plane₀,H.plane₁,mul_zero,sub_zero,sub_zero]
    change M.E * P - _ = _
    rw [hP,add_sub_cancel_left]
end Koala73.Slices.Orbit.Paired7101
end
end


noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem family (h : Chord r g t B V F a w) (hb : B.natDegree+a ≤ 11324)
    (hm : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card) :
    ∃ (u : Words) (M : P1.ModelAt 11324 u ∅) (U : P1.FamilyAt 178315 M t),
    Realizes r B V F a w M ∧ M.E.natDegree = B.natDegree ∧
    M.overhead = (B.natDegree : ℤ)-a ∧ U.scalar = g ∧ M.word = r := by
  obtain ⟨u,M,H⟩ := model h (by omega)
  let U : P1.FamilyAt 178315 M t :=
    ⟨g,fun z hz => (mark h H hz (hm z hz)).some,h.inj⟩
  exact ⟨u,M,U,H,by rw [H.norm,Polynomial.natDegree_normalize],overhead H,rfl,H.word⟩
end Koala73.Slices.Orbit.Paired7101
end
end UnitPaired7101

section UnitSummitChart7101
/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeChart71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
set_option autoImplicit true
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.SummitPoleChart
noncomputable section
open Polynomial
open P1 (K I node twist p)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open scoped Polynomial
private def AdjacentChart {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ} (F : P1.FamilyAt A M Γ)
    (H : Polynomial L) : Prop :=
  let σ := frobenius L p
  let H' := H.map σ
  H.Monic ∧ H.natDegree = M.E.natDegree ∧ H ∣ liftPoly M.E ∧
  H'.Monic ∧ H'.natDegree = M.E.natDegree ∧ H' ∣ liftPoly (M.E.map twist) ∧
  IsCoprime H H' ∧
  (∀ i, H.eval (algebraMap K L (node i)) ≠ 0 ∧ H'.eval (algebraMap K L (node i)) ≠ 0) ∧
  IsCoprime (liftPoly (M.Q * M.factor * M.A₀)) H ∧
  IsCoprime ((liftPoly (M.Q * M.factor * M.A₀)).map σ) H' ∧
  ∀ γ ∈ Γ,
    let z := algebraMap K L (M.label γ)
    let D := liftPoly (M.factor * M.amplitude γ)
    let S := liftPoly (F.scalar γ)
    IsCoprime D H ∧ IsCoprime (D.map σ) H' ∧
    H ∣ D * S + C z * liftPoly M.Q ∧
    H' ∣ D.map σ * S + C (z ^ p) * (liftPoly M.Q).map σ
private theorem adjacent_chart {h A : ℕ} {u del} (M : P1.ModelAt h u del)
    {Γ} (F : P1.FamilyAt A M Γ) : ∃ H, AdjacentChart M F H := by
  let φ := algebraMap K L
  let σ := frobenius L p
  have hsmall : M.E.natDegree ≤ (liftPoly M.E).natDegree := by
    rw [liftPoly, natDegree_map]
  obtain ⟨H, hm, hdeg, hd⟩ := K1_14.trim _ _ hsmall
  have hd' : H.map σ ∣ liftPoly (M.E.map twist) := by
    change H.map σ ∣ liftPoly (M.E.map K1.twist)
    rw [K1_14.twist_lift]
    exact Polynomial.map_dvd σ hd
  have hcop : IsCoprime H (H.map σ) := by
    have ha := M.adjacent_coprime.map (Polynomial.mapRingHom φ)
    exact (ha.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right hd'
  have hunit : IsCoprime (liftPoly (M.Q * M.factor * M.A₀)) H :=
    (((M.offset_reduced.mul_left M.coprime_factor.symm).mul_left M.first_amplitude_unit).map
      (Polynomial.mapRingHom φ)).of_isCoprime_of_dvd_right hd
  refine ⟨H, hm, hdeg, hd, hm.map σ, (natDegree_map σ).trans hdeg, hd', hcop, ?_,
    hunit, hunit.map (Polynomial.mapRingHom σ), ?_⟩
  · intro i
    have h₀ : H.eval (φ (node i)) ≠ 0 := by
      intro hz
      have hb : (liftPoly M.E).eval (φ (node i)) = 0 := by
        obtain ⟨J, hj⟩ := hd
        simp [hj, eval_mul, hz]
      exact M.E_nodes i (φ.injective (by simpa [liftPoly, φ] using hb))
    have hx : σ (φ (node i)) = φ (node i) := by
      change φ (node i) ^ p = _
      rw [← map_pow, FrobeniusLocator.Native.native_domain_fixed]
    refine ⟨h₀, ?_⟩
    rw [← hx, eval_map_apply]
    exact (map_ne_zero σ).mpr h₀
  · intro γ hγ
    let z := M.label γ
    let B := F.mark γ hγ
    have ha : IsCoprime (liftPoly (M.factor * M.amplitude γ)) H :=
      ((M.coprime_factor.symm.mul_left B.pole_unit).map
        (Polynomial.mapRingHom φ)).of_isCoprime_of_dvd_right hd
    have hid : M.E ∣ (M.factor * M.amplitude γ) * F.scalar γ + C z * M.Q :=
      ⟨M.decoder B.bad, by rw [← B.identity]; ring⟩
    have hres : H ∣ liftPoly (M.factor * M.amplitude γ) * liftPoly (F.scalar γ) +
        C (φ z) * liftPoly M.Q := by
      simpa only [liftPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
        using hd.trans (Polynomial.map_dvd φ hid)
    have hfix : (liftPoly (F.scalar γ)).map σ = liftPoly (F.scalar γ) := by
      rw [← K1_14.twist_lift]
      exact congrArg liftPoly B.scalar_fixed
    refine ⟨ha, ha.map (Polynomial.mapRingHom σ), hres, ?_⟩
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hfix,
      σ, frobenius_def] using (Polynomial.map_dvd σ hres)
private theorem chart_poles {h A : ℕ} {u del} (M : P1.ModelAt h u del)
    {Γ} (F : P1.FamilyAt A M Γ) (H : Polynomial L) (hH : AdjacentChart M F H) :
    ∃ D : PoleData M.E.natDegree,
      K1_14_1.poleProduct D = H * H.map (frobenius L p) ∧
      (∀ i k, (D.block i).eval (nodeL k) ≠ 0) ∧
      ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ) := by
  let σ := frobenius L p
  rcases hH with ⟨hm, hd, _, hm', hd', _, hcop, hnode, hdet, hdet', hmarks⟩
  let A₀ := liftPoly (M.factor * M.A₀)
  let B₀ := liftPoly (M.factor * M.A₁)
  let Q := liftPoly M.Q
  have hdet0 : IsCoprime (Q * A₀) H := by
    simpa [Q, A₀, liftPoly, mul_assoc] using hdet
  have hdet1 : IsCoprime (Q.map σ * A₀.map σ) (H.map σ) := by
    simpa [Q, A₀, liftPoly, mul_assoc, σ, Polynomial.map_mul] using hdet'
  let D : PoleData M.E.natDegree :=
    ⟨![H, H.map σ], ![Q, Q.map σ], ![A₀, A₀.map σ], ![B₀, B₀.map σ],
      Fin.forall_fin_two.mpr ⟨hm, hm'⟩,
      Fin.forall_fin_two.mpr ⟨hd, hd'⟩,
      hcop, Fin.forall_fin_two.mpr ⟨hdet0, hdet1⟩⟩
  refine ⟨D, rfl, ?_, ?_⟩
  · intro i k
    fin_cases i
    · exact (hnode k).1
    · exact (hnode k).2
  · intro γ hγ i
    let z := algebraMap K L (M.label γ)
    have hz : liftPoly (M.factor * M.amplitude γ) = A₀ + (@Polynomial.C L _) z * B₀ := by
      simp [A₀, B₀, z, P1.ModelAt.amplitude, liftPoly, mul_add, mul_left_comm]
    obtain ⟨h₀, h₁, hr₀, hr₁⟩ := hmarks γ hγ
    fin_cases i
    · change IsCoprime (A₀ + (@Polynomial.C L _) z * B₀) H ∧
        H ∣ (A₀ + (@Polynomial.C L _) z * B₀) * liftPoly (F.scalar γ) + (@Polynomial.C L _) z * Q
      rw [← hz]
      exact ⟨h₀, hr₀⟩
    · have hσ : (liftPoly (M.factor * M.amplitude γ)).map σ =
          A₀.map σ + (@Polynomial.C L _) (z^p) * B₀.map σ := by
        rw [hz, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
        rfl
      change IsCoprime (A₀.map σ + (@Polynomial.C L _) (z^p) * B₀.map σ) (H.map σ) ∧
        H.map σ ∣ (A₀.map σ + (@Polynomial.C L _) (z^p) * B₀.map σ) * liftPoly (F.scalar γ) +
          (@Polynomial.C L _) (z^p) * Q.map σ
      rw [← hσ]
      exact ⟨h₁, hr₁⟩
theorem of_family {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ} (F : P1.FamilyAt A M Γ) :
    ∃ D : PoleData M.E.natDegree, Nonempty (CRTLift D) ∧
      (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ) := by
  obtain ⟨H, chart⟩ := adjacent_chart M F
  obtain ⟨D, _, regular, residues⟩ := chart_poles M F H chart
  exact ⟨D, P0_10_1.crt_lift D, regular, residues⟩
end
end Lower6960.SummitPoleChart
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol K1_14 K1_14_1
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def twistAt (i : Fin 2) : Polynomial K →+* Polynomial K :=
  if i=0 then RingHom.id _ else turn
def extAt (i : Fin 2) : Polynomial K →+* Polynomial L :=
  (mapRingHom (algebraMap K L)).comp (twistAt i)
theorem extC (i : Fin 2) (z : K) : extAt i (C z) = C (seedPair z i) := by
  fin_cases i
  · exact map_C _
  · change ((C z).map σ).map (algebraMap K L) = C ((algebraMap K L z)^p)
    rw [map_C,map_C]
    change C (algebraMap K L (z^p)) = _
    rw [map_pow]
theorem extdeg (i : Fin 2) (Q : Polynomial K) : (extAt i Q).natDegree = Q.natDegree := by
  change ((twistAt i Q).map (algebraMap K L)).natDegree = _
  rw [natDegree_map_eq_of_injective (algebraMap K L).injective]
  unfold twistAt
  split
  · rfl
  exact turn_degree Q
variable (h : Chord r g t B V F a w)
include h in
theorem extfixed (i : Fin 2) {z : K} (hz : z ∈ t) : extAt i (g z) = liftPoly (g z) := by
  change (twistAt i (g z)).map _ = _
  have e : twistAt i (g z) = g z := by
    unfold twistAt
    split
    · rfl
    exact h.fixed z hz
  rw [e]
  rfl
def poles (h : Chord r g t B V F a w) : PoleData B.natDegree where
  block i := normalize (extAt i B)
  offset i := extAt i V
  constant i := extAt i (F w)
  slope i := extAt i (F 1 - F 0)
  monic i := monic_normalize (fun he => by
    have hx := extdeg i B
    have hy := h.width
    rw [he,natDegree_zero] at hx
    omega)
  degree i := natDegree_normalize.trans (extdeg i B)
  coprime := by
    have hc : IsCoprime (extAt 0 B) (extAt 1 B) :=
      h.sep.map (mapRingHom (algebraMap K L))
    exact (hc.of_isCoprime_of_dvd_left (normalize_dvd_iff.mpr (dvd_refl _))).of_isCoprime_of_dvd_right
      (normalize_dvd_iff.mpr (dvd_refl _))
  determinant i := by
    have he := (h.slope.symm.mul_left (h.clean w h.anchor).symm).map (extAt i)
    rw [map_mul] at he
    exact he.of_isCoprime_of_dvd_right (normalize_dvd_iff.mpr (dvd_refl _))
theorem lifted (i : Fin 2) (z : K) :
    residueAt (poles h) i (seedPair (z-w) i) = extAt i (F z) := by
  have he : F z = F w + C (z-w) * (F 1 - F 0) := by
    rw [h.affine z,h.affine w,map_sub]
    ring
  rw [he,map_add,map_mul,extC]
  rfl
theorem pair {z : K} (hz : z ∈ t) : MarkResidues (poles h) (z-w) (g z) := by
  intro i
  rw [lifted]
  refine ⟨((h.clean z hz).symm.map (extAt i)).of_isCoprime_of_dvd_right
    (normalize_dvd_iff.mpr (dvd_refl _)),?_⟩
  have he := map_dvd (extAt i) (h.residue z hz)
  rw [map_add,map_mul,extC,map_mul,extfixed h i hz,add_comm] at he
  exact normalize_dvd_iff.mpr he
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualChart71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol K1_14 K1_14_1
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
def Chart (b : ℕ) (w : K) (g : Decoders) (t : Finset K) : Prop :=
  ∃ D : PoleData b, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
    ∀ z ∈ t, MarkResidues D (z-w) (g z)
theorem restrict (D : PoleData b) (hc : c ≤ b)
    (hs : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hr : ∀ z ∈ t, MarkResidues D (z-w) (g z)) : Chart c w g t := by
  choose T hm hd hv using fun i => K1_14.trim (D.block i) c (hc.trans_eq (D.degree i).symm)
  let Q : PoleData c := {
    block := T, offset := D.offset, constant := D.constant, slope := D.slope
    monic := hm, degree := hd
    coprime := (D.coprime.of_isCoprime_of_dvd_left (hv 0)).of_isCoprime_of_dvd_right (hv 1)
    determinant := fun i => (D.determinant i).of_isCoprime_of_dvd_right (hv i) }
  refine ⟨Q,P0_10_1.crt_lift Q,?_,?_⟩
  · exact fun j i h => hs j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv j) h)
  intro z hz j
  obtain ⟨ha,hb⟩ := hr z hz j
  exact ⟨ha.of_isCoprime_of_dvd_right (hv j),(hv j).trans hb⟩
variable (h : Chord r g t B V F a w)
include h
theorem nodes (j : Fin 2) (i : I) : ((poles h).block j).eval (nodeL i) ≠ 0 := by
  have hn : (twistAt j B).eval (P1.node i) ≠ 0 := by
    unfold twistAt
    split
    · exact h.sites i
    rw [eval_turn]
    exact (map_ne_zero_iff _ σ.injective).mpr (h.sites i)
  have he : (extAt j B).eval (nodeL i) ≠ 0 := by
    change eval (algebraMap K L (P1.node i)) ((twistAt j B).map (algebraMap K L)) ≠ 0
    rw [eval_map_apply]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hn
  exact fun h0 => he (eval_eq_zero_of_dvd_of_eval_eq_zero
    (show (poles h).block j ∣ extAt j B from normalize_dvd_iff.mpr (dvd_refl _)) h0)
theorem charts (hc : c ≤ B.natDegree) : Chart c w g t :=
  restrict (poles h) hc (nodes h) (fun _ hz => pair h hz)
end Koala73.Slices.Orbit.Paired7101
end
end
end UnitSummitChart7101

section UnitSummit7101
/- Adapted from eylonyogev’s 71.00 proof for the 178315 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeGeometry71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
section Z7000FarGeo1
set_option autoImplicit true
section Merged_R6960MainGeometry
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitMainGeometry
open Finset Polynomial
open K1 (I K)
open K1_14 (L Shape Jet jetAt seedHasse)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart)
open K1_14_2_2R (chainCompatible)
open HelperPrefix (timesShape)
open FarSummitHelperSource (helperBank helperCutoff)
open MainPrefixSource (hasse_at_mark)
open FarSummitFreeSource (bank reserve cutoff)
open FarSummitRescueGeometry (Model Family word OnMark terminalShape contact_at_mark zero_of_contact free_reserve_small)
open DifferentialContact (Native)
open PrefixRows (Prepared)
open P1_7_4 (ODEGuard degreeVector introJump introWeight)
open scoped Classical
def freeShape (i : Fin 17) : Shape := (bank i).shape
def copies (i : Fin 17) : ℕ := (reserve i+11)/11
def movingShape (i : Fin 17) : Shape := timesShape (copies i) helperBank.shape
def stage (i : Fin 17) : P1_7.Stage := ⟨reserve i,bank i,⟨movingShape i,0,0⟩⟩
def cutShape (i : ℕ) : Shape :=
  if hi : i+1<17 then HighCore82258_3.envelope (stage ⟨i+1,hi⟩) else terminalShape
theorem cutShape_fit (i : ℕ) : (cutShape i).J≤(cutShape i).B := by
  unfold cutShape
  split
  · exact Nat.le_add_left _ _
  · decide
def introIndices : List (Fin 17) := [1, 2, 4, 5, 3, 6, 9, 8, 7, 10]
def introAccount (k : Fin 4) : List (Fin 17) → (Fin 3→ℕ) → (Fin 3→ℕ) → ℕ
  | [], cap, old =>
      introJump cap old (movingShape 0) k +
        K1_14_2_2_2.ordinaryBudget (cap 2) (cap 0) k
  | i::rest, cap, old =>
      let s := freeShape i
      introJump cap old s k + introAccount k rest
        (fun j=>min (cap j) (degreeVector s j/(reserve i+1)))
        (fun j=>max (old j) (introWeight s k j))
def initialCap (k : Fin 4) : ℕ :=
  introAccount k introIndices (degreeVector (freeShape 0)) (fun _=>0)
theorem initial_small (k : Fin 4) : initialCap k < K1.p := by
  fin_cases k <;> decide +kernel
theorem free_ode_guard (i : Fin 17) : ODEGuard (freeShape i).B (freeShape i).J := by
  fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
theorem moving_ode_guard (i : Fin 17) : ODEGuard (movingShape i).B (movingShape i).J := by
  fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
theorem free_seed_small (i : Fin 17) : (freeShape i).U<K1.p :=
  (FarSummitFreeSource.shape_guards i).2.2.2.1
theorem moving_seed_small (i : Fin 17) : (movingShape i).U<K1.p := by
  fin_cases i <;> decide +kernel
theorem reserve_pos {i : Fin 17} (hi : 0 < i.val) : 0<reserve i := by
  have checks (j : Fin 17) : (j.val=0) ∨ 0<reserve j := by
    fin_cases j <;> decide +kernel
  exact (checks i).resolve_left (by omega)
structure Rows {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D) where
  source : Fin 17→Jet
  out : Prepared source freeShape copies
    (evaluated Crt (word M) helperBank.shape (helperCutoff M.E.natDegree)) helperBank.shape
  contact : ∀ i γ, γ∈Γ → jetAt out.exception (M.label γ) (F.scalar γ)≠0 →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i+1) (out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i+1) (out.helper^copies i)
  fixedFree : ∀ i, FixedPart (out.free i) (freeShape i)
  fixedMoving : ∀ i, FixedPart (out.helper^copies i) (movingShape i)
theorem rows {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (lo : 5517≤M.E.natDegree) (hi : M.E.natDegree≤11324)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Rows F Crt) := by
  choose P inside nz using FarSummitFreeSource.free_rows Crt (word M) lo (by omega)
  obtain ⟨out⟩ := PrefixRows.prepare P freeShape copies _ _ nz
    (fun i => evaluated_shape Crt (word M) (inside i))
    (FarSummitHelperSource.helper_nonzero Crt (word M) lo (by omega))
    (fun Q hQ => evaluated_shape Crt (word M) hQ)
    (fun _ _ g h cop => FarSummitHelperSource.helper_not_two Crt (word M) lo (by omega)
      g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2)
  refine ⟨⟨P,out,?_,?_,?_⟩⟩
  · intro i γ mem regular
    have fit : reserve i+1 ≤ copies i*11 := by
      change reserve i+1≤((reserve i+11)/11)*11
      omega
    refine out.contacts i _ (RingHom.ker_isPrime _) ?_ (reserve i+1) 11 fit ?_ ?_
    · intro van
      apply regular
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
    · exact contact_at_mark F Crt noPole residues (inside i) (FarSummitFreeSource.cutoff_fit lo (by omega) i) γ mem
    · intro H hm
      have wh := FarSummitHelperSource.helper_width lo (by omega)
      have width : helperCutoff M.E.natDegree+2*M.E.natDegree*10 < helperBank.shape.m*178315 :=
        FreeSource.buffered_fit helperBank 178315 _ 10 wh
      exact contact_at_mark F Crt noPole residues hm width γ mem
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (out.free_ne i) (out.free_caps i))
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ out.helper_ne) (out.moving_caps i))
def Rows.marks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) : Finset K :=
  Γ.filter (fun γ=>jetAt R.out.exception (M.label γ) (F.scalar γ)≠0)
def Rows.family {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) : Family M R.marks :=
  ⟨F.scalar,fun γ hγ=>F.mark γ (mem_filter.mp hγ).1,F.distinct.mono (filter_subset _ _)⟩
theorem Rows.main_contact {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 17) (γ : K) (mem : γ∈R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.helper^copies i) :=
  R.contact i γ (mem_filter.mp mem).1 (mem_filter.mp mem).2
theorem Rows.intro_tests {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 17) (j : Fin 2) (a : ℕ) (ha : a≤reserve i) (γ : K) (mem : γ∈R.marks) :
    jetAt (seedHasse j a (R.out.free i)) (M.label γ) (R.family.scalar γ)=0 :=
  hasse_at_mark (R.main_contact i γ mem).1 j a ha (ha.trans_lt (free_reserve_small i))
def Rows.Passes {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 17) (J : Ideal Ambient) : Prop :=
  orderOn J (R.out.free i) (reserve i+1) ∧
  orderOn J (R.out.helper^copies i) (reserve i+1) ∧ chainCompatible (R.out.free i) (R.out.helper^copies i) J
theorem Rows.failed_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 17) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬R.Passes i J) :
    ∃ C : Jet,(RowCaps C (freeShape i) ∨ RowCaps C (movingShape i)) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  rcases PrefixStage.order_or_cut active dualJ (free_reserve_small i) (R.out.free_caps i) (R.out.moving_caps i)
    (pow_ne_zero _ R.out.helper_ne) (moving_ode_guard i).jpos with passes | ⟨C,cap,proper,zero⟩
  · exact (fail passes).elim
  · refine ⟨C,cap,proper,?_⟩
    intro γ hγ on
    obtain ⟨free,moving⟩ := R.main_contact i γ hγ
    exact zero _ _ on free moving
end Lower6960.FarSummitMainGeometry
end
end Merged_R6960MainGeometry
section Merged_R6960MainGeometryIntro
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitMainGeometry
open Finset Polynomial
open K1 (K)
open K1_14 (Shape Jet Seeds FX jetAt graphEval seedHasse atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual Fits FixedPart fixedOn mass sectionDegree sum_union_le ordinateIncl ODECaps)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points)
open P1_7_4 (degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B own_caps retained_mass
  Stripped initial_factors strip)
open FarSummitRescueGeometry (Model Family OnMark label_injective zero_of_contact)
open FarSummitFreeSource (reserve)
open P1_7_4_1 (irreducible_cut terminal_piece)
open P0_10R_1 (seed_projection)
open scoped Classical BigOperators
private theorem intro_components
    {P Q : Jet} (hQ : Q ≠ 0) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q (movingShape 0)) (later : Fin 17 → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i)) :
    ∀ (is : List (Fin 17)),
    ∀ (D : Finset Jet) (cap : Fin 3 → ℕ), IntroFactors P D → (∀ j, factorMass D j ≤ cap j) →
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      (∀ k old, mass S k ≤ introAccount k is cap old + weightedDegree old D) ∧
      ∀ z R, (∀ i ∈ is, ∀ j a, a ≤ reserve i →
        jetAt (seedHasse j a (later i)) z R = 0) →
        jetAt Q z R = 0 → (∃ f ∈ D, jetAt f z R = 0) → ∃ I ∈ S, OnJet I z R := by
  classical
  intro is
  induction is with
  | nil =>
    intro D cap hD hcap
    let t := movingShape 0
    have gt := moving_ode_guard 0
    obtain ⟨S, hG, hS, hC⟩ := collect D
      (fun f k => factorTariff t k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
      (fun f z R => jetAt f z R = 0 ∧ jetAt Q z R = 0)
      (terminal_piece hD hnc hQc gt.jb gt.small hQ)
    refine ⟨S, hG, ?_, ?_⟩
    · intro k old
      have hstep := tariff_step (Finset.empty_subset D) cap old t k hcap
      simp only [Finset.sdiff_empty, weightedDegree, factorMass, Finset.sum_empty,
        mul_zero, Finset.sum_const_zero, Nat.add_zero] at hstep
      have hsum := Nat.add_le_add hstep (ordinary_charge D cap hcap k)
      calc
        _ ≤ ∑ f ∈ D, (factorTariff t k f +
            ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) := hS k
        _ ≤ (weightedDegree old D + introJump cap old t k) +
            ordinaryBudget (cap 2) (cap 0) k := by
          rw [Finset.sum_add_distrib]
          exact hsum
        _ = _ := by
          simp only [introAccount]
          ac_rfl
    · intro z R _ hq ⟨f, hf, hz⟩
      exact hC f hf z R ⟨hz, hq⟩
  | cons i is ih =>
    intro D cap hD hcap
    let s := freeShape i
    let r := reserve i
    let T := D.filter fun f => ∀ j a, a ≤ r → f ∣ seedHasse j a (later i)
    have hT : T ⊆ D := Finset.filter_subset _ _
    have gt := free_ode_guard i
    obtain ⟨hrow, hc⟩ := rows i
    have hTcap (j : Fin 3) :
        factorMass T j ≤ min (cap j) (degreeVector s j / (r+1)) :=
      le_min ((factorMass_mono hT j).trans (hcap j))
        (retained_mass (hD.mono hT) hrow hc (free_seed_small i) r
          (fun f hf => (Finset.mem_filter.mp hf).2) j)
    obtain ⟨laterCover, hLaterGeom, hLaterCap, hLater⟩ :=
      ih T _ (hD.mono hT) hTcap
    obtain ⟨discard, hDiscardGeom, hDiscardCap, hDiscard⟩ :=
      collect (D \ T) (fun f k => factorTariff s k f)
        (fun f z R => jetAt f z R = 0 ∧
          ∀ j a, a ≤ r → jetAt (seedHasse j a (later i)) z R = 0) (by
        intro f hf
        obtain ⟨hfD, hfT⟩ := Finset.mem_sdiff.mp hf
        have hn : ¬ ∀ j a, a ≤ r → f ∣ seedHasse j a (later i) :=
          fun hall => hfT (Finset.mem_filter.mpr ⟨hfD, hall⟩)
        push Not at hn
        obtain ⟨j, a, ha, hd⟩ := hn
        have hirr := (hD.factors f hfD).1
        obtain ⟨S, hG, hF, hC⟩ := proper_cover (irreducible_cut hirr hd)
          (own_J_le_B hirr.ne_zero) gt.jb (own_caps f) (P1_7_4_1_2.proof s (later i) hc j a)
        exact ⟨S, hG, fun k => (hF k).trans_eq (residual_tariff f s gt.jb k),
          fun z R hr => hC z R hr.1 (hr.2 j a ha)⟩)
    refine ⟨discard ∪ laterCover, ?_, ?_, ?_⟩
    · intro I hI
      exact (Finset.mem_union.mp hI).elim (hDiscardGeom I) (hLaterGeom I)
    · intro k old
      let w := fun j => max (old j) (introWeight s k j)
      let newCap := fun j => min (cap j) (degreeVector s j / (r+1))
      have hstep := tariff_step hT cap old s k hcap
      calc
        _ ≤ mass discard k + mass laterCover k := sum_union_le (fun I => sectionDegree I k) _ _
        _ ≤ (∑ f ∈ D \ T, factorTariff s k f) +
            (introAccount k is newCap w + weightedDegree w T) :=
          Nat.add_le_add (hDiscardCap k) (hLaterCap k w)
        _ = introAccount k is newCap w +
            ((∑ f ∈ D \ T, factorTariff s k f) + weightedDegree w T) := by ac_rfl
        _ ≤ introAccount k is newCap w + (weightedDegree old D + introJump cap old s k) :=
          Nat.add_le_add_left hstep _
        _ = _ := by
          change _ = (introJump cap old s k + introAccount k is newCap w) + weightedDegree old D
          ac_rfl
    · intro z R hder hq ⟨f, hf, hz⟩
      by_cases h : f ∈ T
      · obtain ⟨I, hI, hMark⟩ := hLater z R
          (fun l hl => hder l (List.mem_cons_of_mem _ hl)) hq ⟨f, h, hz⟩
        exact ⟨I, Finset.mem_union_right _ hI, hMark⟩
      · obtain ⟨I, hI, hMark⟩ := hDiscard f (Finset.mem_sdiff.mpr ⟨hf, h⟩) z R
          ⟨hz, hder i (List.mem_cons_self ..)⟩
        exact ⟨I, Finset.mem_union_left _ hI, hMark⟩
def Rows.fixedMarksOf {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) (G : ODE) : Finset K :=
  R.marks.filter (fun γ=>fixedAt G (R.family.scalar γ)=0)
def Rows.fixedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) : Finset K :=
  (univ : Finset (Fin 17)).biUnion (fun i=>
    R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation)
theorem Rows.mem_fixed_free {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 17)
    (root : fixedAt (R.fixedFree i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)⟩
theorem Rows.mem_fixed_moving {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 17)
    (root : fixedAt (R.fixedMoving i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨mark,root⟩)⟩
def Rows.Clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) (J : Ideal Ambient) : Prop :=
  ∀ i, ¬ fixedOn (R.fixedFree i).equation J ∧ ¬ fixedOn (R.fixedMoving i).equation J
private theorem Rows.fixed_of_not_clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    {J : Ideal Ambient} {γ : K} (mark : γ∈R.marks) (on : OnMark R.family J γ)
    (bad : ¬R.Clean J) : γ∈R.fixedMarks := by
  by_contra absent
  apply bad
  intro i
  constructor
  · intro h
    apply absent (R.mem_fixed_free mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)
  · intro h
    apply absent (R.mem_fixed_moving mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)
private theorem Rows.sections {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) :
    ∃ S : Finset (Ideal Ambient),SectionGeometry S ∧ Fits S initialCap ∧
      ∃ content : Seeds, content≠0 ∧ content.totalDegree≤(freeShape 0).U ∧
      ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨ ∃ J∈S,OnMark R.family J γ := by
  obtain ⟨a⟩ := strip (R.out.free_ne 0) (R.out.free_caps 0) (R.fixedFree 0)
  obtain ⟨A,hA,hcap,hroot⟩ := initial_factors a
  obtain ⟨S,geom,fit,cover⟩ := intro_components (pow_ne_zero _ R.out.helper_ne)
    (R.out.no_moving 0) (R.out.moving_caps 0) R.out.free
    (fun i=>⟨R.out.free_ne i,R.out.free_caps i⟩) introIndices A _ hA hcap
  refine ⟨S,geom,?_,a.content,a.content_ne,a.content_le,?_⟩
  · intro k
    simpa only [initialCap,weightedDegree,zero_mul,Finset.sum_const_zero,Nat.add_zero] using fit k (fun _=>0)
  · intro γ hγ
    obtain ⟨p,q⟩ := R.main_contact 0 γ hγ
    rcases a.covers _ _ (zero_of_contact p) with hs | hf | hp
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (R.mem_fixed_free hγ 0 hf)
    · exact Or.inr (Or.inr (cover _ _ (fun i _ j r hr=>R.intro_tests i j r hr γ hγ)
        (zero_of_contact q) (hroot _ _ hp)))
structure Initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) where
  seed : SeedCover
  seed_cap : seed.curve.totalDegree ≤ initialCap 2
  seed_points : seed.points.card ≤ initialCap 3
  ordinates : Finset FX
  ordinate_cap : ordinates.card ≤ initialCap 0
  content : Seeds
  content_ne : content≠0
  content_cap : content.totalDegree≤(freeShape 0).U
  rankExit : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  fits : Fits (rankExit∪parents) initialCap
  disjoint : Disjoint rankExit parents
  rank_geom : ∀ J∈rankExit,Active J ∧ ¬dual J
  parent_geom : ∀ J∈parents,Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J
  covers : ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨
    seed.Covers (M.label γ) ∨ atX (R.family.scalar γ)∈ordinates ∨
      (∃ J∈rankExit,OnMark R.family J γ) ∨ ∃ J∈parents,OnMark R.family J γ
theorem Rows.initial_cover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) :
    Nonempty (Initial R) := by
  obtain ⟨S,geom,fit,content,cn,cc,cover⟩ := R.sections
  let noSeeds := S.filter (fun J=>sectionDegree J 0=0)
  let constY := S.filter (fun J=>0<sectionDegree J 0 ∧
    ¬Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := S.filter (fun J=>0<sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J=>R.Clean J ∧ ¬dual J)
  let parents := active.filter (fun J=>R.Clean J ∧ dual J)
  have geomActive (J : Ideal Ambient) (mem : J∈active) : Active J ∧ J.height=2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (initial_small k))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J∈noSeeds) :
      ∃ C : SeedCover,C.curve.totalDegree≤sectionDegree J 2 ∧ C.points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J∈noSeeds) :
      (seedImage J).curve.totalDegree≤sectionDegree J 2 ∧
        (seedImage J).points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) :=
    (R.marks.filter (OnMark R.family J)).image fun γ=>atX (R.family.scalar γ)
  have ordinate_bound (J : Ideal Ambient) (mem : J∈constY) : (onY J).card≤sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b:=1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
  refine ⟨⟨joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,content,cn,cc,
    rank,parents,?_,?_,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · apply K1_14_2_2.fits_mono _ fit
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2.2 (mem_filter.mp b).2.2
  · intro J mem
    exact ⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2.2⟩
  · intro J mem
    obtain ⟨hin,c,d⟩ := mem_filter.mp mem
    obtain ⟨act,ht⟩ := geomActive J hin
    exact ⟨act,d,ht,c⟩
  · intro γ hγ
    rcases cover γ hγ with fixed | seed | ⟨J,hin,on⟩
    · exact Or.inl fixed
    · exact Or.inr (Or.inl seed)
    · by_cases z : sectionDegree J 0=0
      · have mem : J∈noSeeds := mem_filter.mpr ⟨hin,z⟩
        exact Or.inr (Or.inr (Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))))
      · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
        · have mem : J∈active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          by_cases clean : R.Clean J
          · by_cases d : dual J
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
          · exact Or.inl (R.fixed_of_not_clean hγ on clean)
        · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
            mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))))
theorem Initial.rank_ode {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ∃ E : ODE, ODECaps E (mass ini.rankExit 2) (mass ini.rankExit 1) ∧
      ∀ γ∈R.marks,(∃ J∈ini.rankExit,OnMark R.family J γ) → fixedAt E (R.family.scalar γ)=0 := by
  obtain ⟨E,caps,roots⟩ := P1_7_4.rank_equation ini.rankExit ini.rank_geom le_rfl le_rfl
  refine ⟨E,caps,?_⟩
  rintro γ _ ⟨J,hJ,on⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on (roots J hJ))
end Lower6960.FarSummitMainGeometry
end
end Merged_R6960MainGeometryIntro
section Merged_R6960MainGeometryProcess
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitMainGeometry
open Finset Polynomial
open K1 (K)
open K1_14 (Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated evaluated_shape nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps Active dual mass mass_mono sectionDegree CutCover weight dot
  emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_4 (Mass massQ massQ_mono pairedCap)
open FarSummitRescueGeometry (Model Family OnMark OnSurface SurfacePass TerminalPass word terminalShape terminalCutoff
  contact_at_mark zero_of_contact free_reserve_small)
open FarSummitFreeSource (reserve)
open HighCore82258_3 (envelope_caps)
open Lower6960.FarSummitRescueGeometry (proper_cut)
open scoped Classical BigOperators
def Initial.kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) :=
  ini.parents.filter (fun J=>∀ i : Fin 17,0 < i.val → i.val≤n → R.Passes i J)
theorem Initial.kept_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ini.kept 0=ini.parents := by
  ext J
  constructor
  · exact fun h=>(mem_filter.mp h).1
  · intro h
    apply mem_filter.mpr
    refine ⟨h,fun i pos zero=>?_⟩
    omega
theorem Initial.kept_anti {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    Antitone ini.kept := by
  intro m n le J mem
  obtain ⟨p,pass⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨p,fun i hi hm=>pass i hi (hm.trans le)⟩
theorem Initial.kept_geom {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {n : ℕ} {J : Ideal Ambient} (mem : J∈ini.kept n) :
    Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp mem).1
def Initial.final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    Finset (Ideal Ambient) :=
  (ini.kept 16).filter (TerminalPass Crt (word M))
def Initial.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := if n<17 then ini.kept n else ini.final
def Initial.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := ini.live n \ ini.live (n+1)
theorem Initial.live_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ini.live 0=ini.parents := by
  rw [Initial.live,ite_eq_left (by decide : 0<17),ini.kept_zero]
theorem Initial.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<17) : ini.live (i+1)⊆ini.live i := by
  by_cases hn : i+1<17
  · simp only [Initial.live,ite_eq_left hi,ite_eq_left hn]
    exact ini.kept_anti (Nat.le_succ _)
  · have eq : i=16 := by omega
    subst i
    exact filter_subset _ _
theorem Initial.stage_mass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (i : Fin 17) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4) :
    massQ (ini.kept n) k≤pairedCap (freeShape i) (movingShape i) (reserve i) true k := by
  have s := free_ode_guard i
  have t := moving_ode_guard i
  apply P1_7_4_2.proof (freeShape i) (movingShape i) (reserve i) true (R.out.free i)
    (R.out.helper^copies i) (reserve_pos hi) (free_reserve_small i) s.small t.small
    (free_seed_small i) (moving_seed_small i) s.jb t.jb (R.out.free_ne i)
    (pow_ne_zero _ R.out.helper_ne) (R.out.free_caps i) (R.out.moving_caps i)
    (R.out.no_moving i) (R.fixedFree i) (R.fixedMoving i)
  · intro _ J mem
    exact (ini.kept_geom mem).2.1
  · intro J mem
    have geom := ini.kept_geom mem
    have pass := (mem_filter.mp mem).2 i hi step
    have clean := geom.2.2.2 i
    exact ⟨geom.1,pass.2.2,clean.1,clean.2,pass.1,pass.2.1⟩
theorem Initial.marked_cutter {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<17) (mem : J∈ini.lost i) :
    ∃ C : Jet,RowCaps C (cutShape i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Initial.live,ite_eq_left hi] at prev
  by_cases hn : i+1<17
  · let j : Fin 17 := ⟨i+1,hn⟩
    have hf : ¬R.Passes j J := by
      intro p
      apply lost
      rw [Initial.live,ite_eq_left hn]
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp prev).1,?_⟩
      intro z hz ht
      by_cases same : z.val=i+1
      · exact (Fin.ext same : z=j) ▸ p
      · exact (mem_filter.mp prev).2 z hz (by omega)
    have geom := ini.kept_geom prev
    obtain ⟨C,cap,proper,zero⟩ := R.failed_cut j geom.1 geom.2.1 hf
    refine ⟨C,?_,proper,zero⟩
    rw [cutShape,dite_eq_left hn]
    exact envelope_caps (s:=stage j) (free_ode_guard j).jb (moving_ode_guard j).jb cap
  · have eq : i=16 := by omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      lost (mem_filter.mpr ⟨prev,p⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := FarSummitRescueGeometry.terminal_failure Crt (word M) hf
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ _
    apply zero_of_contact (r:=0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<178315)) (by decide : 0<1)) γ hγ
theorem Initial.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<17) :
    ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
  have oneCut (J : Ideal Ambient) (mem : J∈ini.lost i) :
      ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    obtain ⟨P,cap,proper,zero⟩ := ini.marked_cutter noPole residues hi mem
    have prev := (mem_sdiff.mp mem).1
    rw [Initial.live,ite_eq_left hi] at prev
    let sub := R.marks.filter (OnMark R.family J)
    let G : Family M sub :=
      ⟨R.family.scalar,fun γ hγ=>R.family.mark γ (mem_filter.mp hγ).1,
        R.family.distinct.mono (filter_subset _ _)⟩
    obtain ⟨C,cost,cover⟩ := proper_cut G (cutShape i) (cutShape_fit i)
      (ini.kept_geom prev).1 cap proper
      (fun γ hγ=>zero γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
    exact ⟨C,cost,fun γ hγ on=>cover γ (mem_filter.mpr ⟨hγ,on⟩) on⟩
  let C (J : Ideal Ambient) : CutCover :=
    if mem : J∈ini.lost i then Classical.choose (oneCut J mem) else emptyCut
  have spec (J : Ideal Ambient) (mem : J∈ini.lost i) :
      (∀ fee,(C J).cost fee≤dot (weight (cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈(C J).direct ∨ ∃ Q∈(C J).curves,OnMark R.family Q γ := by
    simpa only [C,dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  refine ⟨joinCuts (ini.lost i) C,?_,?_⟩
  · intro fee
    exact (joinCuts_cost _ _ _).trans ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (sum_dot _ _))
  · rintro γ hγ ⟨J,mem,on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q,hQ,hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J,mem,point⟩)
    · exact Or.inr ⟨Q,mem_biUnion.mpr ⟨J,mem,hQ⟩,hmark⟩
theorem Initial.retained_or_lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {J : Ideal Ambient} (mem : J∈ini.parents) :
    J∈ini.final ∨ ∃ i<17,J∈ini.lost i := by
  by_cases h : ∃ i<17,J∈ini.lost i
  · exact Or.inr h
  · have alive : ∀ n≤17,J∈ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Initial.live] using alive 17 le_rfl)
theorem Initial.terminal_surfaces_with_origins {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S,∃ J∈ini.final,q.asIdeal=J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  let geom (J : ini.final) := ini.kept_geom (mem_filter.mp J.property).1
  let surface (J : ini.final) := surfaceOf J.val (geom J).1.prime
  let S := ini.final.attach.image surface
  refine ⟨S,?_,?_,?_⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩ := mem_image.mp hq
    have hJ := geom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩:=mem_image.mp hq
    exact ⟨J.val,J.property,rfl⟩
  · rintro γ _ ⟨J,hJ,on⟩
    let q : ini.final := ⟨J,hJ⟩
    refine ⟨surface q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
    intro P mem
    rw [←K1_14_2.eval_toJet]
    exact RingHom.mem_ker.mp (on mem)
theorem Initial.terminal_surfaces {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  obtain ⟨S,geom,_,marks⟩:=ini.terminal_surfaces_with_origins
  exact ⟨S,geom,marks⟩
end Lower6960.FarSummitMainGeometry
end
end Merged_R6960MainGeometryProcess
section Merged_R6960MainGeometryBills
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitMainGeometry
open Finset Polynomial
open K1 (K)
open K1_14 (Jet atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono weight dot CutCover emptyCut)
open P1_7_4 (Mass massQ massQ_mono dotQ pairedCap weightedBill bill_bound)
open FarSummitRescueGeometry (Model Family OnMark label_injective beforeCuts fixedFee fixed_count)
open FarSummitFreeSource (reserve)
open scoped Classical BigOperators
def initialMass : Mass := fun k=>initialCap k
private def historyTable : List Mass :=
  [![6256, 69615, 328497, 1663319],
  ![(8545 : ℚ) / 2, (253297 : ℚ) / 4, 282878, 1580308],
  ![(20057 : ℚ) / 9, 31897, 226250, 819025],
  ![(13715 : ℚ) / 32, (212323 : ℚ) / 32, (557968 : ℚ) / 9, (2990968 : ℚ) / 9],
  ![(13715 : ℚ) / 32, (212323 : ℚ) / 32, (557968 : ℚ) / 9, (2990968 : ℚ) / 9],
  ![(13715 : ℚ) / 32, (212323 : ℚ) / 32, (557968 : ℚ) / 9, (2990968 : ℚ) / 9],
  ![(34803 : ℚ) / 121, (518075 : ℚ) / 121, 48312, (849623 : ℚ) / 4],
  ![(34803 : ℚ) / 121, (518075 : ℚ) / 121, 48312, (849623 : ℚ) / 4],
  ![(34803 : ℚ) / 121, (518075 : ℚ) / 121, 48312, (849623 : ℚ) / 4],
  ![(34803 : ℚ) / 121, (518075 : ℚ) / 121, 48312, (849623 : ℚ) / 4],
  ![(167295 : ℚ) / 676, (518075 : ℚ) / 121, (1221268 : ℚ) / 27, (849623 : ℚ) / 4],
  ![(167295 : ℚ) / 676, (518075 : ℚ) / 121, (9779024 : ℚ) / 225, (1157571 : ℚ) / 8],
  ![(230982 : ℚ) / 961, (3560886 : ℚ) / 961, (3986412 : ℚ) / 121, (1157571 : ℚ) / 8],
  ![(105151 : ℚ) / 600, (3560886 : ℚ) / 961, (3986412 : ℚ) / 121, (1157571 : ℚ) / 8],
  ![(425180 : ℚ) / 2601, (3560886 : ℚ) / 961, (3986412 : ℚ) / 121, (1157571 : ℚ) / 8],
  ![(425180 : ℚ) / 2601, (3560886 : ℚ) / 961, (3986412 : ℚ) / 121, (1157571 : ℚ) / 8],
  ![(425180 : ℚ) / 2601, (17681495 : ℚ) / 5202, (39481020 : ℚ) / 1369, (1157571 : ℚ) / 8]]
def history (i : ℕ) : Mass := historyTable.getD i initialMass
theorem history_zero (k : Fin 4) : history 0 k=initialMass k := by
  fin_cases k <;> decide +kernel
theorem history_step (i : Fin 16) (k : Fin 4) :
    let j : Fin 17 := ⟨i.val+1,by have := i.isLt; omega⟩
    history (i.val+1) k =
      min (history i.val k) (pairedCap (freeShape j) (movingShape j) (reserve j) true k) := by
  fin_cases i <;> fin_cases k <;> decide +kernel
theorem Initial.cap_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) (k : Fin 4) : massQ (ini.kept n) k ≤ initialMass k := by
  exact (Nat.cast_le (α:=ℚ)).mpr ((mass_mono
    ((filter_subset _ _).trans subset_union_right) k).trans (ini.fits k))
theorem Initial.cap_kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<17) (k : Fin 4) : massQ (ini.kept i) k≤history i k := by
  induction i with
  | zero => rw [history_zero]; exact ini.cap_initial _ _
  | succ i ih =>
    have hl : i<16 := by omega
    have hstep := history_step ⟨i,hl⟩ k
    dsimp only at hstep
    rw [hstep]
    exact le_min ((massQ_mono (ini.kept_anti (Nat.le_succ i)) k).trans (ih (by omega)))
      (ini.stage_mass ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)
theorem Initial.cap_live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<17) (k : Fin 4) : massQ (ini.live i) k≤history i k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_kept hi k
theorem Initial.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<17) (k : Fin 4) : massQ (ini.live i) k ≤ initialMass k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_initial _ k
def cutWeight (fee : Fin 3) (i : ℕ) : Mass := fun k=>weight (cutShape i) fee k
def seedLimit : ℚ := weightedBill 17 (cutWeight 0) history
def pointLimit : ℚ := weightedBill 17 (cutWeight 2) (fun _=>initialMass)
def initialSeedLimit : ℕ := (K1.p+1)*initialCap 2+initialCap 3
def contentLimit : ℕ := (K1.p+1)*(freeShape 0).U
def fixedLimit : ℕ :=
  ∑ i : Fin 17, (fixedFee (freeShape i).B (freeShape i).J+fixedFee (movingShape i).B (movingShape i).J)
theorem seed_limit_small : seedLimit < (K1.p : ℚ) := by decide +kernel
theorem Initial.ordinary_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)).card ≤ initialCap 0 := by
  apply (card_le_card_of_injOn (fun γ=>atX (R.family.scalar γ))
    (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.ordinate_cap
  intro γ hγ δ hδ eq
  exact R.family.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1
    (K1_14_3.scalar_atX_injective eq)
theorem Initial.seed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))).card ≤ initialSeedLimit := by
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))) (label_injective M).injOn ini.seed
    (ini.seed_cap.trans_lt (initial_small 2)) (fun _ hγ=>(mem_filter.mp hγ).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_cap) ini.seed_points)
theorem Initial.content_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤contentLimit := by
  let C : K1_14_3.SeedCover := ⟨ini.content,ini.content_ne,∅⟩
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)) (label_injective M).injOn C
    (ini.content_cap.trans_lt (free_seed_small 0)) (fun _ hγ=>Or.inl (mem_filter.mp hγ).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤(K1.p+1)*ini.content.totalDegree)
    |>.trans (Nat.mul_le_mul_left _ ini.content_cap)
theorem Rows.fixed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt) (hi : M.E.natDegree≤11324) :
    R.fixedMarks.card≤fixedLimit := by
  calc
    _ ≤ ∑ i : Fin 17, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (FarSummitRescueGeometry.fixed_count R.family hi (free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (FarSummitRescueGeometry.fixed_count R.family hi (moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2)))
structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) where
  cover : ℕ→CutCover
  cost : ∀ i<17,∀ fee,(cover i).cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))
  covers : ∀ i<17,∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark R.family Q γ
theorem Initial.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks ini) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<17 →
      (∀ fee,C.cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    by_cases hi : i<17
    · obtain ⟨C,cap,cover⟩ := ini.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩
theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) {i : ℕ} (hi : i<17) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (cutWeight fee i) (massQ (ini.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound
theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : (∑ i∈range 17,((C.cover i).cost 0 : ℚ))≤seedLimit :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound 17 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.cap_live hi))
def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K := (range 17).biUnion fun i=>(C.cover i).direct
theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : (C.pointMarks.card : ℚ) ≤ pointLimit := by
  calc
    _ ≤ ∑ i∈range 17,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range 17,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range 17,dotQ (cutWeight 2 i) (massQ (ini.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound 17 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.live_initial hi)
private def Initial.jointLive {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit∪ini.parents
  | i+1 => ini.live i
private def Initial.jointLost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit
  | i+1 => ini.lost i
theorem Initial.joint_bill_with_final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range 17,dotQ (cut i) (massQ (ini.lost i))) +
      dotQ (P1_7_4.running (beforeCuts rank cut) 18) (massQ ini.final) ≤
      weightedBill 18 (beforeCuts rank cut) (beforeCuts (initialMass) (history)) := by
  have bill := P1_7_4.bill_bound_with_final 18 (beforeCuts rank cut) (beforeCuts (initialMass) (history))
    ini.jointLive ini.jointLost ?_ ?_ ?_
  · rw [show 18=17+1 by decide,sum_range_succ'] at bill
    have final : ini.jointLive 18 = ini.final := by simp [Initial.jointLive,Initial.live]
    simpa only [beforeCuts,Initial.jointLost,final,add_comm] using bill
  · intro i hi
    cases i with
    | zero => simpa only [Initial.jointLive,ini.live_zero] using
        (subset_union_right : ini.parents⊆ ini.rankExit∪ini.parents)
    | succ i => exact ini.next_sub (by omega)
  · intro i hi
    cases i with
    | zero =>
      intro J mem
      apply mem_sdiff.mpr
      refine ⟨mem_union_left _ mem,?_⟩
      rw [Initial.jointLive,ini.live_zero]
      exact fun h=>(disjoint_left.mp ini.disjoint) mem h
    | succ i => exact subset_rfl
  · intro i hi k
    cases i with
    | zero => exact (Nat.cast_le (α:=ℚ)).mpr (ini.fits k)
    | succ i => exact ini.cap_live (by omega) k
theorem Initial.joint_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range 17,dotQ (cut i) (massQ (ini.lost i))) ≤
      weightedBill 18 (beforeCuts rank cut) (beforeCuts initialMass history) :=
  (le_add_of_nonneg_right (P1_7_4.final_credit_nonneg 18 (beforeCuts rank cut) ini.final)).trans
    (ini.joint_bill_with_final rank cut)
end Lower6960.FarSummitMainGeometry
end
end Merged_R6960MainGeometryBills
section Merged_R6960MainGeometryInvoice
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitMainGeometry
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open FarSummitRescueGeometry (RateOK beforeCuts lambda mu tau)
open Lower6960.FarSummitRescueGeometry (heightCheckNat height_of_checkNat)
open scoped Classical BigOperators
def degreeRates : List ℕ :=
  [97587674, 76890538, 46749219, 26305018, 26305018, 26305018, 26305018, 26305018, 26305018, 26305018, 26305018, 26305018, 36927341, 88682628, 26305018, 53199150, 118330817]
def heightRates : List ℕ :=
  [4362632, 5593165, 9332863, 16747044, 16747044, 16747044, 16747044, 16747044, 16747044, 16747044, 16747044, 16747044, 11870225, 4820029, 16747044, 8174687, 3560006]
def degreeRate (i : ℕ) : ℕ := degreeRates.getD i 0
def heightRate (i : ℕ) : ℕ := heightRates.getD i 0
private theorem main_running_eq_table (v : ℕ → Mass) (T : List Mass)
    (h0 : ∀ k, T.getD 0 (fun _ => 0) k = 0)
    (hstep : ∀ i : ℕ, i + 1 < T.length → ∀ k,
      max (T.getD i (fun _ => 0) k) (v i k) = T.getD (i + 1) (fun _ => 0) k) :
    ∀ i < T.length, ∀ k, P1_7_4.running v i k = T.getD i (fun _ => 0) k := by
  intro i
  induction i with
  | zero => intro _ k; exact (h0 k).symm
  | succ i ih =>
    intro hi k
    change max (P1_7_4.running v i k) (v i k) = T.getD (i + 1) (fun _ => 0) k
    rw [ih (by omega) k]
    exact hstep i hi k
private theorem main_weightedBill_eq_of_tables (n : ℕ) (v hist : ℕ → Mass) (R : List Mass)
    (hR : ∀ i ≤ n, ∀ k, P1_7_4.running v i k = R.getD i (fun _ => 0) k) :
    weightedBill n v hist =
      ∑ i ∈ range n, dotQ (fun k => R.getD (i + 1) (fun _ => 0) k - R.getD i (fun _ => 0) k) (hist i) := by
  unfold weightedBill
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < n := mem_range.mp hi
  unfold dotQ
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  rw [hR (i + 1) (by omega) k, hR i (by omega) k]
private def mainSeedRunTable : List Mass := [![0, 0, 0, 0],
![7376, 319, 89, 0],
![7376, 319, 89, 0],
![7376, 319, 89, 0],
![7376, 319, 89, 0],
![7376, 319, 89, 0],
![7376, 319, 89, 0],
![14752, 638, 178, 0],
![14752, 638, 178, 0],
![14752, 638, 178, 0],
![22128, 957, 267, 0],
![22128, 957, 267, 0],
![22128, 957, 267, 0],
![50934, 1914, 534, 0],
![271272, 3190, 890, 0],
![271272, 3190, 890, 0],
![271272, 3190, 890, 0],
![550000, 3190, 890, 0]]
private theorem mainSeedRun_zero (k : Fin 4) : mainSeedRunTable.getD 0 (fun _ => 0) k = 0 := by
  fin_cases k <;> decide +kernel
private theorem mainSeedRun_step (i : Fin 17) (k : Fin 4) :
    max (mainSeedRunTable.getD i.val (fun _ => 0) k) (cutWeight 0 i.val k) =
      mainSeedRunTable.getD (i.val + 1) (fun _ => 0) k := by
  fin_cases i <;> fin_cases k <;> decide +kernel
private def mainSeedLimitVal : ℚ := (7048904777991778613 : ℚ) / 30244688100
private theorem main_seedLimit_eq : seedLimit = mainSeedLimitVal := by
  have hlen : mainSeedRunTable.length = 18 := rfl
  have hR : ∀ i ≤ 17, ∀ k, P1_7_4.running (cutWeight 0) i k = mainSeedRunTable.getD i (fun _ => 0) k :=
    fun i hi k => main_running_eq_table _ mainSeedRunTable mainSeedRun_zero
      (fun j hj => mainSeedRun_step ⟨j, by omega⟩) i (by omega) k
  change weightedBill 17 (cutWeight 0) history = mainSeedLimitVal
  rw [main_weightedBill_eq_of_tables 17 _ _ mainSeedRunTable hR]
  decide +kernel
private theorem checked_rates (i : Fin 17) :
    p + 1 ≤ 81 * degreeRate i.val ∧
      min seedLimit (dotQ (cutWeight 0 i.val) (history i.val)) ≤ (degreeRate i.val : ℚ) ∧
      heightCheckNat (degreeRate i.val) (heightRate i.val) = true := by
  rw [main_seedLimit_eq]
  fin_cases i <;> decide +kernel
theorem rate_spec {i : ℕ} (hi : i < 17) :
    RateOK (degreeRate i) (heightRate i) ∧
      min seedLimit (dotQ (cutWeight 0 i) (history i)) ≤ degreeRate i := by
  obtain ⟨base, degree, height⟩ := checked_rates ⟨i, hi⟩
  have hbase : ((p + 1 : ℕ) : ℚ) / 81 ≤ (degreeRate i : ℚ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 81)]
    have hq : ((p + 1 : ℕ) : ℚ) ≤ ((81 * degreeRate i : ℕ) : ℚ) := by exact_mod_cast base
    push_cast at hq ⊢; linarith
  exact ⟨⟨hbase, Nat.cast_nonneg _, fun g hp hg => height_of_checkNat _ _ height g hp hg⟩, degree⟩
def rankB : ℕ := initialCap 2+2
def rankJ : ℕ := initialCap 1+1
def pivot : ℚ := min 70000 (tau*rankB)
def rankWeight : Mass :=
  ![0,4*lambda*rankB*tau+mu-4*lambda*pivot,4*lambda*rankJ*(1-tau)+rankB,0]
def rankRound : ℚ := rankWeight 1+2*rankWeight 2+2*lambda*pivot^2+1
def lossWeight (i : ℕ) : Mass :=
  fun k=>(degreeRate i : ℚ)*cutWeight 0 i k+(heightRate i : ℚ)*cutWeight 1 i k
def lossLimit : ℚ :=
  weightedBill 18 (beforeCuts rankWeight lossWeight) (beforeCuts initialMass history)+seedLimit+rankRound
def mainFee : ℕ := lossLimit.ceil.toNat+pointLimit.ceil.toNat+initialSeedLimit+initialCap 0+
  fixedLimit+contentLimit
private def mainLossRunTable : List Mass := [![0, 0, 0, 0],
![0, (487868710687025763319 : ℚ) / 6405074800, (1395067101866839 : ℚ) / 46925, 0],
![719806683424, (487868710687025763319 : ℚ) / 6405074800, (1395067101866839 : ℚ) / 46925, 388274248],
![719806683424, (487868710687025763319 : ℚ) / 6405074800, (1395067101866839 : ℚ) / 46925, 497791685],
![719806683424, 83752198349, (1395067101866839 : ℚ) / 46925, 830624807],
![719806683424, 131917497286, (1395067101866839 : ℚ) / 46925, 1490486916],
![719806683424, 131917497286, (1395067101866839 : ℚ) / 46925, 1490486916],
![719806683424, 131917497286, (1395067101866839 : ℚ) / 46925, 1490486916],
![719806683424, 263834994572, (1395067101866839 : ℚ) / 46925, 2980973832],
![719806683424, 263834994572, (1395067101866839 : ℚ) / 46925, 2980973832],
![719806683424, 263834994572, (1395067101866839 : ℚ) / 46925, 2980973832],
![719806683424, 395752491858, (1395067101866839 : ℚ) / 46925, 4471460748],
![719806683424, 395752491858, (1395067101866839 : ℚ) / 46925, 4471460748],
![719806683424, 395752491858, (1395067101866839 : ℚ) / 46925, 4471460748],
![1880857186494, 675276970824, (1395067101866839 : ℚ) / 46925, 6338700150],
![24057113862816, 1590436490208, 78927538920, 6338700150],
![24057113862816, 1590436490208, 78927538920, 6338700150],
![24057113862816, 1590436490208, 78927538920, 7275471430],
![65081949350000, 2281874746129, 78927538920, 7275471430]]
private def mainPointRunTable : List Mass := [![0, 0, 0, 0],
![0, 0, 7376, 408],
![0, 0, 7376, 408],
![0, 0, 7376, 408],
![0, 0, 7376, 408],
![0, 0, 7376, 408],
![0, 0, 7376, 408],
![0, 0, 14752, 816],
![0, 0, 14752, 816],
![0, 0, 14752, 816],
![0, 0, 22128, 1224],
![0, 0, 22128, 1224],
![0, 0, 22128, 1224],
![0, 0, 50934, 2448],
![0, 0, 271272, 4080],
![0, 0, 271272, 4080],
![0, 0, 271272, 4080],
![0, 0, 550000, 4080]]
private theorem mainLossRun_zero (k : Fin 4) : mainLossRunTable.getD 0 (fun _ => 0) k = 0 := by
  fin_cases k <;> decide +kernel
private theorem mainLossRun_step (i : Fin 18) (k : Fin 4) :
    max (mainLossRunTable.getD i.val (fun _ => 0) k) (beforeCuts rankWeight lossWeight i.val k) =
      mainLossRunTable.getD (i.val + 1) (fun _ => 0) k := by
  fin_cases i <;> fin_cases k <;> decide +kernel
private theorem mainPointRun_zero (k : Fin 4) : mainPointRunTable.getD 0 (fun _ => 0) k = 0 := by
  fin_cases k <;> decide +kernel
private theorem mainPointRun_step (i : Fin 17) (k : Fin 4) :
    max (mainPointRunTable.getD i.val (fun _ => 0) k) (cutWeight 2 i.val k) =
      mainPointRunTable.getD (i.val + 1) (fun _ => 0) k := by
  fin_cases i <;> fin_cases k <;> decide +kernel
private theorem main_lossLimit_eq :
    lossLimit =
      (∑ i ∈ range 18,
        dotQ (fun k => mainLossRunTable.getD (i + 1) (fun _ => 0) k - mainLossRunTable.getD i (fun _ => 0) k)
          (beforeCuts initialMass history i)) + mainSeedLimitVal + rankRound := by
  unfold lossLimit
  have hlen : mainLossRunTable.length = 19 := rfl
  have hR : ∀ i ≤ 18, ∀ k,
      P1_7_4.running (beforeCuts rankWeight lossWeight) i k = mainLossRunTable.getD i (fun _ => 0) k :=
    fun i hi k => main_running_eq_table _ mainLossRunTable mainLossRun_zero
      (fun j hj => mainLossRun_step ⟨j, by omega⟩) i (by omega) k
  rw [main_weightedBill_eq_of_tables 18 _ _ mainLossRunTable hR, main_seedLimit_eq]
private theorem main_pointLimit_eq :
    pointLimit =
      ∑ i ∈ range 17,
        dotQ (fun k => mainPointRunTable.getD (i + 1) (fun _ => 0) k - mainPointRunTable.getD i (fun _ => 0) k)
          initialMass := by
  unfold pointLimit
  have hlen : mainPointRunTable.length = 18 := rfl
  have hR : ∀ i ≤ 17, ∀ k, P1_7_4.running (cutWeight 2) i k = mainPointRunTable.getD i (fun _ => 0) k :=
    fun i hi k => main_running_eq_table _ mainPointRunTable mainPointRun_zero
      (fun j hj => mainPointRun_step ⟨j, by omega⟩) i (by omega) k
  exact main_weightedBill_eq_of_tables 17 _ _ mainPointRunTable hR
theorem main_fee_bound : mainFee ≤ 46000000000000000 := by
  unfold mainFee
  rw [main_lossLimit_eq, main_pointLimit_eq]
  decide +kernel
theorem rank_guard : rankB<p ∧ 0≤rankWeight 1 ∧ 0≤rankWeight 2 := by decide +kernel
end Lower6960.FarSummitMainGeometry
end
end Merged_R6960MainGeometryInvoice
end Z7000FarGeo1
section Z6969Source2537
set_option autoImplicit true
section Merged_R6960MainGeometryFee
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitMainGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open HighCore82268JointRank (fixed_fee_linear)
open FarSummitRescueGeometry (Model Family OnMark OnSurface SurfacePass word curveMarks mem_curveMarks
  curve_tariff rated_curve_count fixedFee lambda mu tau)
open Lower6960.FarSummitRescueGeometry (fixedFee_eq)
open scoped Classical BigOperators
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>∃ J∈ini.rankExit,OnMark R.family J γ)
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) (hi : M.E.natDegree≤11324) :
    (ini.rankMarks.card : ℚ)≤dotQ rankWeight (massQ ini.rankExit)+rankRound := by
  let S := ini.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := ini.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ initialCap k :=
    (mass_mono (subset_union_left : S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
  have hBm : B≤mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J≤mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B≤rankB := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J≤rankJ := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hB2 : 2≤B := le_max_left _ _
  have hJ1 : 1≤J := le_max_left _ _
  have hJB : J≤B := max_le (by omega) (min_le_right _ _)
  have degree : E.natDegree≤B := by
    have top : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr top
    exact (Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
  have ocaps : ODECaps E B J := ⟨caps.1,(le_min caps.2.1 degree).trans (le_max_right _ _),
    fun j i hz => (caps.2.2 j i hz).trans (le_max_right _ _)⟩
  obtain ⟨small,cJ,cB⟩ := rank_guard
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤fixedFee B J :=
    FarSummitRescueGeometry.fixed_count R.family hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau pivot (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤
      rankWeight 1 * J + rankWeight 2 * B + 2*lambda*pivot^2+1 := by
    rw [fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ rankWeight (massQ ini.rankExit) =
      rankWeight 1 * (mass S 1 : ℚ)+rankWeight 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hiM : M.E.natDegree≤11324) {i : ℕ} (hi : i<17) :
    ((curveMarks R.family (C.cover i)).card : ℚ)≤
      dotQ (lossWeight i) (massQ (ini.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight 0 i) (history i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (ini.cap_live hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt seed_limit_small
  obtain ⟨ok,degree⟩ := rate_spec hi
  have count := rated_curve_count R.family (curve_tariff R.family hiM) ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (degreeRate i : ℚ)*((C.cover i).cost 0 : ℚ) +
          (heightRate i : ℚ)*((C.cover i).cost 1 : ℚ)+((C.cover i).cost 0 : ℚ) := count
    _ ≤ (degreeRate i : ℚ)*dotQ (cutWeight 0 i) (massQ (ini.lost i)) +
          (heightRate i : ℚ)*dotQ (cutWeight 1 i) (massQ (ini.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl
def CutBooks.lossMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R} (C : CutBooks ini) :
    Finset K := ini.rankMarks ∪ (range 17).biUnion (fun i=>curveMarks R.family (C.cover i))
theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.E.natDegree≤11324) : C.lossMarks.card ≤ (lossLimit).ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i∈range 17,((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i∈range 17,(curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count hi (mem_range.mp mem))
    (s:=range 17)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (ini.rank_count hi) sum_cuts
  have joint := ini.joint_bill rankWeight lossWeight
  have seed := C.seed_bill
  have total := cum.trans both
  unfold lossLimit
  linarith only [total,joint,seed]
def Initial.seedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))
def Initial.ordinateMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)
def Initial.contentMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  (C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks) ∪ (R.fixedMarks ∪ ini.contentMarks)
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.E.natDegree≤11324) : C.paid.card≤mainFee := by
  have combined := card_union_le
    ((C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks)) (R.fixedMarks ∪ ini.contentMarks)
  have left := card_union_le (C.lossMarks ∪ C.pointMarks) (ini.seedMarks ∪ ini.ordinateMarks)
  have cuts := card_union_le C.lossMarks C.pointMarks
  have low := card_union_le ini.seedMarks ini.ordinateMarks
  have fixed := card_union_le R.fixedMarks ini.contentMarks
  have loss := C.loss_count hi
  have points := card_round C.point_bill
  have seeds : ini.seedMarks.card ≤ initialSeedLimit := ini.seed_count
  have ordinates : ini.ordinateMarks.card ≤ initialCap 0 := ini.ordinary_count
  have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
  have fixedCard := R.fixed_count hi
  unfold mainFee CutBooks.paid
  omega
theorem Rows.main_prefix {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    (hi : M.E.natDegree≤11324) (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (paid : Finset K) (S : Finset Surface),
      paid.card≤46000000000000000 ∧ (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈R.marks,γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  obtain ⟨ini⟩ := R.initial_cover
  obtain ⟨C⟩ := ini.cutBooks noPole residues
  obtain ⟨S,geom,surface⟩ := ini.terminal_surfaces
  refine ⟨C.paid,S,(C.paid_count hi).trans main_fee_bound,geom,?_⟩
  intro γ hγ
  rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J,mem,on⟩
  · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,content⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ,seed⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,ord⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
  · rcases ini.retained_or_lost mem with final | ⟨i,hi,lost⟩
    · exact Or.inr (surface γ hγ ⟨J,final,on⟩)
    · rcases C.covers i hi γ hγ ⟨J,lost,on⟩ with point | ⟨Q,hQ,hmark⟩
      · have mark : γ∈C.pointMarks := mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ mark)))
      · have mark : γ∈(range 17).biUnion (fun i=>curveMarks R.family (C.cover i)) :=
          mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=R.family) hγ hQ hmark⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))
end Lower6960.FarSummitMainGeometry
end
end Merged_R6960MainGeometryFee
section Merged_R6960MainGeometryUnion
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitMainGeometry
open Finset
open K1 (K)
open K1_14 (jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_3 (Surface Parent ProjectedProduct)
open FarSummitRescueGeometry (Model Family OnSurface SurfacePass word exceptional_prefix)
open scoped Classical
def prefixCap : ℕ := 110500000000000000
theorem Rows.combined_prefix {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} (R : Rows F Crt)
    (lo : 5517≤M.E.natDegree) (hi : M.E.natDegree≤11324)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (paid : Finset K) (S : Finset Surface),paid.card≤prefixCap ∧
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈Γ,γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  obtain ⟨main,left,fee,passing,cover⟩ := R.main_prefix hi noPole residues
  rcases R.out.kind with unit | common
  · refine ⟨main,left,fee.trans (by decide +kernel),passing,?_⟩
    intro γ hγ
    apply cover
    exact mem_filter.mpr ⟨hγ,by simp [unit,jetAt]⟩
  · obtain ⟨rescue,right,cost,retains,rescue_cover⟩ :=
      exceptional_prefix F Crt lo hi noPole residues common
    refine ⟨main∪rescue,left∪right,
      (card_union_le _ _).trans ((Nat.add_le_add fee cost).trans (by decide +kernel)),?_,?_⟩
    · intro q hq
      exact (mem_union.mp hq).elim (passing q) (retains q)
    · intro γ hγ
      let lift (paid' : Finset K) (S' : Finset Surface)
          (hp : paid'⊆main∪rescue) (hs : S'⊆left∪right)
          (on : γ∈paid' ∨ ∃ q∈S',OnSurface F q γ) :
          γ∈main∪rescue ∨ ∃ q∈left∪right,OnSurface F q γ := by
        rcases on with mark | ⟨q,hq,hmark⟩
        · exact Or.inl (hp mark)
        · exact Or.inr ⟨q,hs hq,hmark⟩
      by_cases e : jetAt R.out.exception (M.label γ) (F.scalar γ)=0
      · exact lift rescue right subset_union_right subset_union_right (rescue_cover γ hγ e)
      · exact lift main left subset_union_left subset_union_left
          (cover γ (mem_filter.mpr ⟨hγ,e⟩))
theorem combined_prefix {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (lo : 5517≤M.E.natDegree) (hi : M.E.natDegree≤11324)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (paid : Finset K) (S : Finset Surface),paid.card≤prefixCap ∧
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      (S.Nonempty → ∃ f,ProjectedProduct S f) ∧
      ∀ γ∈Γ,γ∈paid ∨ ∃ q∈S,OnSurface F q γ := by
  obtain ⟨R⟩ := rows F Crt lo hi noPole residues
  obtain ⟨paid,S,fee,geom,cover⟩ := R.combined_prefix lo hi noPole residues
  exact ⟨paid,S,fee,geom,fun hs=>K1_14_3_7.proof S hs (fun q hq=>(geom q hq).1),cover⟩
end Lower6960.FarSummitMainGeometry
end
end Merged_R6960MainGeometryUnion
end Z6969Source2537
section Z7000FarGeo2
set_option autoImplicit true
namespace Research7000.FarSummitTerminalCount
open Polynomial Finset
open K1 (K)
open K1_14 (Equation L atMark jetAt)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_3 (Surface Parent ProjectedProduct)
open KoalaRect (axisDegree rectGain rectDebit rectSlots)
open KoalaRectAxes (swap)
open Lower6960
open FarSummitRescueGeometry (Model Family SurfacePass terminalShape word)
open FarSummitTerminal (terminalBank witness bank_checked positive)
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private theorem reject {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : K1.I→L)
    (lo : 5517≤h) (hi : h≤11324) {S : Finset Surface}
    (parents : ∀ q∈S, Parent q ∧ SurfacePass Crt w q)
    {f : Equation} (product : ProjectedProduct S f) (e : ℕ)
    (ep : 0<e) (en : e≤f.natDegree) (U d : Fin 2→ℕ)
    (box : U 0+U 1≤terminalShape.U)
    (gain : rectDebit h terminalBank.nodeRows terminalBank.poleMoment U <
      rectGain 178315 h terminalShape e U d)
    (slots : ∀ r,rectSlots U (axisDegree f) r≤rectSlots U d r) : False := by
  have width : terminalShape.B*(131071-h)≤terminalShape.m*178315 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo 131071)).trans (by decide +kernel)
  exact (not_le_of_gt gain) (KoalaRect.rectLoss (h:=h) (by omega) (by omega)
    (lt_of_le_of_lt hi (by decide)) Crt w 178315 terminalShape U d (by decide) (by decide)
    box bank_checked.moment.2 width bank_checked.nodes.le bank_checked.moment.1 ep
    (fun q hq=>(parents q hq).1) (fun q hq=>(parents q hq).2.original)
    product.primitive.ne_zero en product slots)
private theorem box_guard (i : Fin 75) : (witness i.val).U 0+(witness i.val).U 1≤terminalShape.U := by
  fin_cases i <;> decide +kernel
private theorem one_sided (i : Fin 75) : (witness i.val).order 0=0 := by
  fin_cases i <;> decide +kernel
theorem degrees {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : K1.I→L)
    (lo : 5517≤h) (hi : h≤11324) {S : Finset Surface}
    (parents : ∀ q∈S, Parent q ∧ SurfacePass Crt w q) {f : Equation} (product : ProjectedProduct S f) :
    f.natDegree<74 ∧ ∀ j : Fin 2, axisDegree f j<(witness f.natDegree).order 1 := by
  have rule (i : Fin 75) (ip : 0 < i.val) (e : i.val≤f.natDegree) :
      ¬(∀ r,rectSlots (witness i.val).U (axisDegree f) r≤
        rectSlots (witness i.val).U (witness i.val).order r) :=
    reject Crt w lo hi parents product i.val ip e _ _ (box_guard i) (positive lo (by omega) i ip)
  have rev (i : Fin 75) (ip : 0 < i.val) (e : i.val≤f.natDegree) :
      ¬(∀ r,rectSlots (swap (witness i.val).U) (axisDegree f) r≤
        rectSlots (swap (witness i.val).U) (swap (witness i.val).order) r) := by
    apply reject Crt w lo hi parents product i.val ip e
    · simpa [Nat.add_comm] using box_guard i
    · rw [KoalaRectAxes.debit_swap,KoalaRectAxes.gain_swap]
      exact positive lo (by omega) i ip
  have grade : f.natDegree<74 := by
    by_contra! big
    apply rule 74 (by decide) (by simpa using big)
    intro r
    change (_+1-r*axisDegree f 0)*(_+1-r*axisDegree f 1) ≤ (_+1-r*0)*(_+1-r*0)
    simp only [Nat.mul_zero,Nat.sub_zero]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  refine ⟨grade,?_⟩
  let i : Fin 75 := ⟨f.natDegree,by omega⟩
  let t:=witness f.natDegree
  have ip : 0 < i.val := product.positive
  have z0 : t.order 0=0 := one_sided i
  intro j
  by_contra! bad
  fin_cases j
  · apply rev i ip le_rfl
    intro r
    apply Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_left r bad) _)
    change _≤_+1-r*t.order 0
    rw [z0,Nat.mul_zero,Nat.sub_zero]; exact Nat.sub_le _ _
  · apply rule i ip le_rfl
    intro r
    apply Nat.mul_le_mul _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left r bad) _)
    change _≤_+1-r*t.order 0
    rw [z0,Nat.mul_zero,Nat.sub_zero]; exact Nat.sub_le _ _
theorem count {u deleted} (M : P1.ModelAt 11324 u deleted) {Γ : Finset K} (F : P1.FamilyAt 178315 M Γ)
    (lo : 5517≤M.E.natDegree) (hi : M.E.natDegree≤11324) :
    Γ.card≤264500000000000000 := by
  classical
  have hlo : 5517≤M.E.natDegree := by omega
  have hhi : M.E.natDegree≤11324 := by omega
  obtain ⟨D,⟨Crt⟩,regular,residues⟩ := SummitPoleChart.of_family M F
  obtain ⟨paid,S,fee,geom,prod,cover⟩ := FarSummitMainGeometry.combined_prefix F Crt hlo hhi regular residues
  by_cases surfaces : S.Nonempty
  · obtain ⟨f,project⟩ := prod surfaces
    obtain ⟨grade,axes⟩ := degrees Crt (word M) hlo hhi geom project
    let T := Γ\paid
    have sub : T⊆Γ := sdiff_subset
    have words : RetainedShortening.Word 178315 142395 M.word F.scalar T := by
      refine ⟨F.distinct.mono sub,?_,?_⟩
      · intro γ hγ
        rcases (F.mark γ (sub hγ)).scalar_degree with zero|degree
        · simp [zero]
        · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at degree
          unfold P1.ModelAt.overhead at degree
          omega
      · intro γ hγ
        let mark:=F.mark γ (sub hγ)
        exact ⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
    have remain := FarSummitRetained.count words M.label (FarSummitRescueGeometry.label_injective M) f
      project.positive grade project.separable axes (by
        intro γ hγ
        obtain ⟨mem,out⟩ := mem_sdiff.mp hγ
        obtain ⟨q,hq,on⟩ := (cover γ mem).resolve_left out
        simpa only [jetAt,eval₂_C,coe_eval₂RingHom,atMark] using on _ (project.vanishes q hq))
    have sizes := card_sdiff_add_card_inter Γ paid
    have left : (Γ∩paid).card≤paid.card := card_le_card inter_subset_right
    change T.card+(Γ∩paid).card=Γ.card at sizes
    have final := Nat.add_le_add remain (left.trans fee)
    rw [sizes] at final
    exact final.trans (by decide +kernel)
  · have contain : Γ⊆paid := by
      intro γ hγ
      exact (cover γ hγ).resolve_right (fun ⟨q,hq,_⟩=>surfaces ⟨q,hq⟩)
    exact (card_le_card contain).trans (fee.trans (by decide +kernel))
end Research7000.FarSummitTerminalCount
end Z7000FarGeo2
end

namespace Koala73.Slices.Orbit.Hemlock7101
open Koala73.Protocol
open scoped Classical
theorem pole_bound {r : I → K} {g F : Decoders} {t : Finset K}
    {B V : Polynomial K} {a : ℕ} {w : K} (h : Chord r g t B V F a w)
    (ht : 264500000000000001 ≤ t.card)
    (hm : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (hb : B.natDegree+a ≤ 11324) : B.natDegree ≤ 5516 := by
  obtain ⟨u,M,U,_,he,_⟩ := Paired7101.family h hb hm
  by_contra! hwide
  have hc := Research7000.FarSummitTerminalCount.count M U (by omega) (by omega)
  omega

end Koala73.Slices.Orbit.Hemlock7101
end UnitSummit7101
