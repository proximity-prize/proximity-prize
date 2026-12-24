-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart129

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
def site (t : I) : Unknown →ₗ[Generic] Generic :=
  (Polynomial.leval (pointAt t)).comp
    ((Polynomial.degreeLT Generic 131072).subtype.comp (LinearMap.fst Generic Vector Vector))
def expect (f : Decoders) (p : Series) (u : Words) (m : ℕ) (t : I) (z : K) :=
  factor p f z ^ m * baseK (u 0 t + z * u 1 t)
def rhs (h : Regular V p) (u : Words) (R : Form3) (J : Finset I) (m : ℕ) (z : K) :
    Assign J m :=
  Sum.elim
    (fun i => factor p f z ^ m * ((value z R).map baseK).coeff i.val)
    (Sum.elim (fun j => eval (atJet f z) (reader h m j.val))
      (fun i => expect f p u m i.val z))
abbrev Pay (f : Decoders) (H B m : ℕ) (d : K → Generic) :=
  Fits f (m*(2*H)+1) (m*(2*B)+2) d
theorem expect_fit (h : Regular V p) (u : Words) (m : ℕ) (t : I) :
    Pay f H B m (expect f p u m t) :=
  ⟨target u p m t,(target_cost h m u t).mono le_rfl (by omega) (by omega),
    fun z => target_apply p m u t z f⟩
theorem right_fit {S : Finset K} (h : Regular V p) (hu : Marked u f S P Q R) (i : Keys J m) :
    Pay f H B m (fun z => rhs h u R J m z i) := by
  rcases i with i | i | i
  · obtain ⟨_,_,_,_,ha,hb⟩ := Orbit.affine hu
    have hg : Fits f (m*(2*H)+1) (m*(2*B)) (fun z => factor p f z ^ m) :=
      ⟨gate p ^ m,((gate_cost h).pow m).mono (by omega) le_rfl le_rfl,fun _ => map_pow ..⟩
    exact hg.mul (coefficient (P := R) (n := 2) (by omega) i.val)
  · exact ⟨reader h m i.val,(reader_cost h i.isLt.le).mono le_rfl (by omega) (by omega),fun _ => rfl⟩
  · exact expect_fit h u m i.val
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
variable {S : Finset K}
structure Reliable (u : Words) (f : Decoders) (S s : Finset K) (P Q R : Form3) : Prop where
  law : Marked u f S P Q R
  sub : s ⊆ S
  ok : ∀ z ∈ s, Orbit.Clear P Q z
  high : 21101 ≤ degreeOf 0 Q
def depth (V : Cloud f s H B ℓ) (p : Series) (u : Words) := width (sharedHits V p u)
theorem match_rhs (h : Regular V p) (hs : Reliable u f S s P Q R) (hz : z ∈ V.labels) :
    observe P Q (sharedHits V p u) (depth V p u) z
      (factor p f z ^ depth V p u • actual hs.law (hs.sub (V.sub hz))) =
      rhs h u R (sharedHits V p u) (depth V p u) z := by
  let J := sharedHits V p u
  let m := depth V p u
  have hm : m < 2130706433 := by unfold m depth width;omega
  have hm' : m ≠ 0 := by unfold m depth width;omega
  have hx := hs.sub (V.sub hz)
  rw [map_smul]
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  rcases i with i | i | i
  · change factor p f z ^ m * (relation P Q z (actual hs.law hx)).coeff i.val =
      factor p f z ^ m * ((value z R).map baseK).coeff i.val
    rw [actual_row]
  · change factor p f z ^ m * Polynomial.eval center
        (Polynomial.hasseDeriv i.val (actual hs.law hx).1.val) =
      eval (atJet f z) (reader h m i.val)
    rw [actual_jet,reader_apply h i.isLt.le hm hz]
  · change factor p f z ^ m * Polynomial.eval (baseK (P1.node i.val)) ((f z).map baseK) =
      expect f p u m i.val z
    rw [expect,Polynomial.eval_map_apply]
    by_cases hn : factor p f z = 0
    · rw [hn,zero_pow hm',zero_mul,zero_mul]
    have ha : z ∈ V.live (gate p) := mem_filter.mpr ⟨hz,hn⟩
    have hi : err u f z i.val = 0 := (mem_filter.mp i.property).2 z ha
    rw [sub_eq_zero.mp hi]
def system (h : Regular V p) (u : Words) (P Q R : Form3) (t : I) (z : K) :=
  adjoin (observe P Q (sharedHits V p u) (depth V p u) z)
    (rhs h u R (sharedHits V p u) (depth V p u) z) (site t) (expect f p u (depth V p u) t z)
theorem test_exact (h : Regular V p) (hs : Reliable u f S s P Q R) (hz : z ∈ V.labels) :
    Function.Injective (system h u P Q R t z) ↔
      z ∈ V.live (gate p) ∧ err u f z t ≠ 0 := by
  erw [system,adjoin_spec (observe_inj hs.law (hs.ok z (V.sub hz)) hs.high) (match_rhs h hs hz)]
  let m := depth V p u
  have hm : m ≠ 0 := by unfold m depth width;omega
  rw [map_smul,smul_eq_mul]
  change factor p f z ^ m * Polynomial.eval (baseK (P1.node t)) ((f z).map baseK) ≠
    expect f p u m t z ↔ _
  rw [expect,Polynomial.eval_map_apply,←sub_ne_zero,←mul_sub,←map_sub,mul_ne_zero_iff,
    map_ne_zero_iff _ baseK.injective]
  unfold err
  rw [show factor p f z ^ m ≠ 0 ↔ factor p f z ≠ 0 from
    ⟨fun hh he => hh (by rw [he,zero_pow hm]),fun hh => pow_ne_zero _ hh⟩]
  simp only [Grid.live,mem_filter,hz,true_and,factor]
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
variable {S : Finset K}
theorem test (h : Regular V p) (hs : Reliable u f S s P Q R) (t : I)
    (ht : t ∉ sharedHits V p u) :
    ∃ q : JetRing, Limits (depth V p u*(2*H)+1) (depth V p u*(2*B)+262146)
      (depth V p u*(2*B)+262146) q ∧
      q ∉ V.locus ∧ ∀ z ∈ V.labels, t ∈ zeros u f z → eval (atJet f z) q = 0 := by
  have hw : ∃ w ∈ V.live (gate p), err u f w t ≠ 0 := by
    by_contra! hn
    exact ht (mem_filter.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨w,hw,he⟩ := hw
  have hw' := (mem_filter.mp hw).1
  have hi := (test_exact (t:=t) h hs hw').mpr ⟨hw,he⟩
  let J := sharedHits V p u
  let m := depth V p u
  obtain ⟨q,hq,hn,hv⟩ := criterion (observe P Q J m) (rhs h u R J m) (site t) (expect f p u m t)
    (observe_cost hs.law) (right_fit h hs.law) (expect_fit h u m t) (w := w) hi
  rw [dimension,add_assoc,show 2+262144=262146 by rfl] at hq
  refine ⟨q,hq,fun hh => hn (V.on hh hw'),fun z hz h₁ => ?_⟩
  by_contra hne
  exact ((test_exact h hs hz).mp (hv z hne)).2 (mem_filter.mp h₁).2
def meter' (m : ℕ) := (2*m+1748)*(16*150)
theorem proper {V : Cloud f s 16 150 ℓ} (h : Regular V p) (hs : Reliable u f S s P Q R)
    (t : I) (ht : t ∉ sharedHits V p u) :
    ∃ q : ProductRing, q.totalDegree ≤ meter' (depth V p u) ∧ q ∉ V.P ∧
      ∀ z ∈ V.labels, ∀ x : At, project (weights 16 150) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) q = 0 := by
  obtain ⟨q,hq,hn,hv⟩ := test h hs t ht
  obtain ⟨L,hL,he⟩ := lift_cost (H:=16) (B:=150) (e:=meter' (depth V p u)) hq
    (by unfold meter';omega) (by unfold meter';omega) V.c
  refine ⟨L,hL,?_,fun z hz x hx hi => ?_⟩
  · intro h'
    apply hn
    have hm := V.dense.graph_mod V.one_lt V.large L
    rw [he] at hm
    change lineLift group (pull (weights 16 150) V.c q) ∈ V.P
    simpa only [sub_sub_cancel] using V.P.sub_mem h' hm
  rw [seg_eval,he,eval_pull,hx,hv z hz hi]
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
variable {S : Finset K}
abbrev bill := 329997
theorem invoice (c : ℕ) (hc : c < 131072) :
    (262144-c) * meter' (max (109971-c) 1) < limit 16 150 bill * (A-c) := by
  have hh : (262144-c) * (2*max (109971-c) 1+1748) < 330000 * (A-c) := by
    unfold A
    by_cases he : c < 109971
    · rw [max_eq_left (by omega : 1 ≤ 109971-c)]
      have h₁ : c ≤ 262144 := by omega
      have h₂ : c ≤ 176547 := by omega
      zify [h₁,h₂,he.le]
      nlinarith [mul_nonneg (Int.natCast_nonneg c) (show 0 ≤ 109971 - (c : ℤ) by omega)]
    rw [max_eq_right (by omega : 109971-c ≤ 1)]
    omega
  rw [show limit 16 150 bill = 330000*(16*150) by decide,meter',←mul_assoc,mul_right_comm 330000]
  exact Nat.mul_lt_mul_of_pos_right hh (by decide)
theorem on_all_sites (V : Cloud f s H B ℓ) {d : ℕ} {J : Finset I} {Q : I → ProductRing}
    (hm : ∀ z ∈ s, d ≤ (zeros u f z).card)
    (hv : ∀ t ∉ J, ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) (Q t) = 0) :
    ∀ y ∈ V.sample, ∏ t ∈ univ \ J, Q t ∈ thick y (d-J.card) := by
  intro y hy
  obtain ⟨z,hz,x,rfl,he⟩ := V.labelled y hy
  exact contact (hm z (V.sub hz)) (fun t ht => hv t ht z hz x he)
theorem eliminate (V : Cloud f s H B ℓ) {d : ℕ} {J : Finset I} {Q : I → ProductRing}
    (hm : ∀ z ∈ s, d ≤ (zeros u f z).card)
    (ht : 0 < d-J.card)
    (hc : (∏ t ∈ univ \ J, Q t).totalDegree < limit H B ℓ * (d-J.card))
    (hn : ∀ t ∉ J, Q t ∉ V.P)
    (hv : ∀ t ∉ J, ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) (Q t) = 0) : False := by
  have hsites := on_all_sites (u := u) (d := d) (J := J) (Q := Q) V hm hv
  have he : ∏ t ∈ univ \ J, Q t ∈ V.P :=
    V.dense.impose V.pay_pos ht hsites (by exact_mod_cast hc)
  have := V.dense.prime
  obtain ⟨t,ht,hh⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact hn t (mem_sdiff.mp ht).2 hh
theorem exclude {V : Cloud f s 16 150 bill} (h : Regular V p)
    (hs : Reliable u f S s P Q R) : False := by
  let J := sharedHits V p u
  have hu := hs.law.family.sub hs.sub
  have hc : J.card < 131072 := sharedHits_lt h hu
  choose! q hq hn hv using proper h hs
  have ht : 0 < A-J.card := by unfold A; omega
  refine eliminate (u := u) (Q := q) V hu.mass ht ?_ hn hv
  refine (totalDegree_finsetProd _ _).trans_lt ?_
  refine (sum_le_sum fun t ht => hq t (mem_sdiff.mp ht).2).trans_lt ?_
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  exact invoice J.card hc
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
variable {S T : Finset K}
theorem Reliable.restrict (hs : Reliable u f S s P Q R) (ht : T ⊆ s) :
    Reliable u f S T P Q R :=
  ⟨hs.law,Subset.trans ht hs.sub,fun z hz => hs.ok z (ht hz),hs.high⟩
theorem count (hs : Reliable u f S s P Q R) {q : Series} (hn : q ≠ 0)
    (hp : Limits 16 150 150 q) (hz : ∀ z ∈ s, eval (jet f z) q = 0)
    (hv : visible f s q) : s.card ≤ charge 16 150 bill := by
  by_contra! hl
  have h : Scale 16 150 := ⟨by decide,by decide,by decide⟩
  have hne : gen q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn
  have he (z : K) (hh : z ∈ s) : eval (atJet f z) (gen q) = 0 := by
    rw [to_curve,hz z hh,map_zero]
  obtain ⟨V⟩ := h.choose hl hne (hp.mapped toGeneric) he
  obtain ⟨p,hh⟩ := V.regular hp hz hv
  exact exclude hh hs
theorem bound (hs : Reliable u f S s P Q R) {q : Series}
    (hn : q ≠ 0) (hp : Limits 16 150 150 q) (hz : ∀ z ∈ s, eval (jet f z) q = 0) :
    s.card ≤ charge 16 150 bill + (16+150) * 2130706434 := by
  have h : Scale 16 150 := ⟨by decide,by decide,by decide⟩
  have he : gen q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn
  obtain ⟨n,hr,hd,ha⟩ := constant_term he (hp.mapped toGeneric).total h.sum
  let r := gen ((pderiv none)^[n] q)
  let t := s.filter fun z => eval (atJet f z) r = 0
  have ht : t.card ≤ (16+150) * 2130706434 := by
    refine le_trans ?_ ((compress_degree r).trans (Nat.mul_le_mul_right _ hd))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (compress_ne ha (hd.trans_lt h.sum) hr) baseK.injective.injOn
    intro z hz'
    rw [compress_apply ha f]
    exact (mem_filter.mp hz').2
  have vis : visible f (s \ t) q := by
    intro z hs
    refine ⟨n,fun h₁ => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,?_⟩)⟩
    unfold r
    rw [to_curve,h₁,map_zero]
  have hsub : s \ t ⊆ s := sdiff_subset
  have hv := count (hs.restrict hsub) hn hp (fun z ht' => hz z (hsub ht')) vis
  have hl := le_card_sdiff t s
  omega
theorem stop (h : Marked u f s P Q R) (he : 21101 ≤ widthPair P Q) {q : Series}
    (hn : q ≠ 0) (hp : Limits 16 150 150 q) (hz : ∀ z ∈ s, eval (jet f z) q = 0) : False := by
  obtain ⟨t,ha,ht,hc⟩ := Orbit.clear h
  rw [widthPair,Orbit.equal_degree h,max_self] at he
  have hs : Reliable u f s t P Q R := ⟨h,ha,hc,he⟩
  have hb := bound hs hn hp (fun z hh => hz z (ha hh))
  exact (not_lt_of_ge (ht.trans hb)) (by decide +kernel)
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut.Further
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem small_seed (h : degreeOf 1 P + degreeOf 2 P ≤ n) : WeightCap seeds n P := by
  intro e he
  rw [seed_wt]
  exact (Nat.add_le_add (le_degreeOf_of_mem_support 1 he) (le_degreeOf_of_mem_support 2 he)).trans h
theorem joint_cap (h : Marked u f s P Q R) :
    weightedTotalDegree joint (row P Q R) ≤ 2 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := Orbit.affine h
  apply cap_iff.mp
  have hp := up_joint (small_seed (by omega : degreeOf 1 P + degreeOf 2 P ≤ 1))
  have hq := up_joint (small_seed (by omega : degreeOf 1 Q + degreeOf 2 Q ≤ 1))
  exact ((hp.mul (WeightCap.var 3)).add (hq.mul (WeightCap.var 4))).sub
    (up_joint (small_seed (by omega : degreeOf 1 R + degreeOf 2 R ≤ 2)))
def tally : ℕ := 12 * 176547
def budget (r : ℕ) := 166 - 16*r
def left (r : ℕ) := volume 131071 tally 16 (budget r)
def spent (r : ℕ) := volume 131071 (tally - (131071+21101)) 15 (budget r-r)
def localCost (r : ℕ) := volume 1 12 11 (budget r)
def localBack (r : ℕ) := volume 1 11 10 (budget r-r)
theorem amount (lo : 1 ≤ r) (hi : r ≤ 2) :
    262144 * localCost r + spent r < left r + 262144 * localBack r := by
  interval_cases r <;> decide +kernel
theorem lower_height (hw : 21101 ≤ widthPair P Q) :
    131071+21101 ≤ weightedTotalDegree (height 131071) (row P Q R) := by
  let h := weightedTotalDegree (height 131071) (row P Q R)
  have hc : WeightCap (height 131071) h (row P Q R) := cap_iff.mpr le_rfl
  have ha := lower_deg (hc.pd 3)
  have hb := lower_deg (hc.pd 4)
  rw [row_y,down_up] at ha
  rw [row_w,down_up] at hb
  have hl : 21101 ≤ h-131071 := hw.trans (max_le ha hb)
  change _ ≤ h
  omega
abbrev Source (r : ℕ) := box 131071 tally 16 (budget r)
abbrev Expense (r : ℕ) := box 131071 (tally-(131071+21101)) 15 (budget r-r)
abbrev Refund (r : ℕ) := box 1 11 10 (budget r-r)
theorem divide (h : Reduced P Q R) (hl : 21101 ≤ widthPair P Q)
    (hr : weightedTotalDegree joint (row P Q R) = r)
    (hf : F ∈ Source r) (he : F = row P Q R * G) : G ∈ Expense r := by
  by_cases hg : G = 0
  · rw [hg];exact Submodule.zero_mem _
  have hn := row_ne h.lp Q R
  obtain ⟨ha,hb,hc⟩ := (in_box (by decide : 0 < tally)).mp hf
  have h₁ := cap_iff.mp ha
  have h₂ := cap_iff.mp hb
  have h₃ := cap_iff.mp hc
  rw [he,cap_mul hn hg] at h₁ h₂ h₃
  rw [row_values h.lp] at h₂
  rw [hr] at h₃
  have hm := lower_height (R:=R) hl
  apply (in_box (by decide : 0 < tally-(131071+21101))).mpr
  exact ⟨cap_iff.mpr (by omega),cap_iff.mpr (by omega),cap_iff.mpr (by omega)⟩
def multiples (L : Form) (r : ℕ) : ↥(Expense r) →ₗ[K] Form where
  toFun x := L*x.val
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _
theorem select {M N : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N]
    (g : M →ₗ[K] N) (t : M →ₗ[K] Form)
    (hi : ∀ x ∈ LinearMap.ker g, t x = 0 → x = 0)
    (hl : finrank K N + finrank K (Expense r) < finrank K M) (L : Form) :
    ∃ x ∈ LinearMap.ker g, t x ∉ LinearMap.range (multiples L r) := by
  by_contra! hn
  let φ := t.comp (LinearMap.ker g).subtype
  have hh : Function.Injective φ := by
    intro a b he
    exact Subtype.ext (sub_eq_zero.mp (hi (a.val-b.val)
      (Submodule.sub_mem _ a.property b.property) ((map_sub ..).trans (sub_eq_zero.mpr he))))
  have hx : LinearMap.range φ ≤ LinearMap.range (multiples L r) := by
    rintro _ ⟨x,rfl⟩
    exact hn _ x.property
  have hker := (LinearMap.finrank_range_of_inj hh).symm.le.trans
    ((Submodule.finrank_mono hx).trans (LinearMap.finrank_range_le _))
  have hdim := g.finrank_range_add_finrank_ker
  have hi' := (LinearMap.range g).finrank_le
  omega
end Koala73.Slices.Cut.Further
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut.Further
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem local_inj (h : Reduced P Q R)
    (hg : G ∈ box 1 11 10 H)
    (hd : depth (height 1) 12 (center u i (row P Q R) * G)) : G = 0 := by
  obtain ⟨e,he,hw⟩ := shallow (u:=u) (i:=i) h
  have ho := depth_cancel (m:=11) he hw hd
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hl := ho x hx
  rw [ht] at hl
  exact (not_lt_of_ge hl) (((mem_restrictSupport_iff K).mp hg hx).1)
abbrev DataSet (r : ℕ) := ↥(Source r) × (I → ↥(Refund r))
abbrev Layer (r : ℕ) := ↥(slots 1 12 11 (budget r)) → K
abbrev Receipts (r : ℕ) := I → Layer r
theorem layer_size (r : ℕ) : finrank K (Layer r) = localCost r := by
  rw [finrank_pi]
  exact (finrank_eq_card_basis (basisRestrictSupport K (slots 1 12 11 (budget r)))).symm.trans
    (size 1 12 11 _)
theorem room (hl : 1 ≤ r) (hr : r ≤ 2) :
    finrank K (Receipts r) + finrank K (Expense r) < finrank K (DataSet r) := by
  have many (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M] :
      finrank K (I → M) = 262144 * finrank K M := by
    rw [finrank_pi_fintype,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
  rw [finrank_prod,many (Layer r),many ↥(Refund r)]
  simp only [layer_size,Expense,Refund,Source,size]
  exact amount hl hr
def demandAt (u : Words) (L : Form) (r : ℕ) (i : I) : DataSet r →ₗ[K] Form where
  toFun x := center u i x.1.val - center u i L * (x.2 i).val
  map_add' x y := by simp [mul_add];abel
  map_smul' c x := by simp [center_smul,smul_sub]
def coefficients (r : ℕ) : Form →ₗ[K] Layer r where
  toFun F e := F.coeff e.val
  map_add' F G := by funext e;exact map_add (coeffAddMonoidHom e.val) F G
  map_smul' c F := by funext e;exact coeff_smul _ _ _
def impose (u : Words) (L : Form) (r : ℕ) : DataSet r →ₗ[K] Receipts r :=
  LinearMap.pi fun i => (coefficients r).comp (demandAt u L r i)
def globalPart (r : ℕ) : DataSet r →ₗ[K] Form :=
  (Source r).subtype.comp (LinearMap.fst _ _ _)
theorem local_depth (hr : weightedTotalDegree joint L = r) (hle : r ≤ 2)
    {x : DataSet r} (hx : x ∈ LinearMap.ker (impose u L r)) (i : I) :
    depth (height 1) 12 (demandAt u L r i x) := by
  have h : r ≤ budget r := by unfold budget;omega
  have htot : ∀ e ∈ (demandAt u L r i x).support, Finsupp.weight joint e ≤ budget r := by
    have hf := ((in_box (by decide : 0 < tally)).mp x.1.property).2.2
    have hg := ((in_box (by decide : 0 < 11)).mp (x.2 i).property).2.2
    have hc : WeightCap joint r L := cap_iff.mpr hr.le
    exact (center_cost hf u i).sub (((center_cost hc u i).mul hg).mono (by omega))
  intro e he
  by_contra! hn'
  rw [ht,one_mul] at hn'
  have hh := htot e he
  rw [both] at hh
  have hs : e ∈ slots 1 12 11 (budget r) := ⟨by omega,by omega,hh⟩
  have hz := LinearMap.mem_ker.mp hx
  exact MvPolynomial.mem_support_iff.mp he (congrFun (congrFun hz i) ⟨e,hs⟩)
def repeats (u : Words) (L F : Form) := ∀ i : I, ∃ G : Form,
  depth (height 1) 12 (center u i F - center u i L * G)
theorem unique_global (h : Marked u f s P Q R) (hr : weightedTotalDegree joint (row P Q R) = r)
    (x : DataSet r) (hx : x ∈ LinearMap.ker (impose u (row P Q R) r))
    (hz : globalPart r x = 0) : x = 0 := by
  have h₀ : x.1.val = 0 := hz
  refine Prod.ext (Subtype.ext h₀) (funext fun i => Subtype.ext ?_)
  have hd := local_depth hr (hr ▸ joint_cap h) hx i
  change depth _ _ (center u i x.1.val - _ * (x.2 i).val) at hd
  rw [h₀,map_zero,zero_sub] at hd
  exact local_inj (u:=u) (i:=i) h.red (x.2 i).property
    (fun e he => hd e (by rwa [support_neg]))
theorem interpolate (h : Marked u f s P Q R) (hl : 21101 ≤ widthPair P Q) :
    ∃ F ∈ Source (weightedTotalDegree joint (row P Q R)),
      ¬ (row P Q R ∣ F) ∧ repeats u (row P Q R) F := by
  let r := weightedTotalDegree joint (row P Q R)
  have hp := joint_pos h.red.lp Q R
  have hh := joint_cap h
  obtain ⟨x,hx,hn⟩ := select (impose u (row P Q R) r) (globalPart r)
    (unique_global h rfl) (room hp hh) (row P Q R)
  refine ⟨x.1.val,x.1.property,?_,fun i => ⟨(x.2 i).val,local_depth rfl hh hx i⟩⟩
  rintro ⟨G,he⟩
  exact hn ⟨⟨G,divide h.red hl rfl x.1.property he⟩,he.symm⟩
end Koala73.Slices.Cut.Further
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut.Further
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def clearTerm (P Q R : Form3) (e : Powers) (a : K) : Series :=
  stem e a * (pack Q ^ (16-e 4) * top P R ^ e 4)
def clearRow (P Q R : Form3) (F : Form) : Series :=
  ∑ e ∈ F.support, clearTerm P Q R e (F.coeff e)
theorem term_cost (h : WeightCap joint r (row P Q R)) (a : K)
    (he : e 3+e 4 ≤ 16) (hj : e 1+e 2+(e 3+e 4) ≤ budget r) (hr : r ≤ 2) (hl : 1 ≤ r) :
    Limits 16 150 150 (clearTerm P Q R e a) := by
  have hq := pack_limits (row_cost h).2.1
  have hcost := (stem_cost e a).mul ((hq.pow (16-e 4)).mul ((top_cost h).pow (e 4)))
  have hh : (16-e 4)*(r-1)+e 4*r = 16*(r-1)+e 4 := by
    have h₀ : e 4 * r = e 4 * (r-1) + e 4 := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hl]
      simp [mul_add]
    rw [h₀,←add_assoc,←add_mul,Nat.sub_add_cancel (by omega)]
  unfold budget at hj
  exact hcost.mono (by simp;omega) (by omega) (by omega)
theorem congr_term (P Q R : Form3) (a : K) (he : e 4 ≤ 16) :
    row P Q R ∣ up Q^16*monomial e a - embed (clearTerm P Q R e a) := by
  rw [stem_embed,clearTerm,map_mul,map_mul,map_pow,map_pow,embed_pack]
  have hrow : row P Q R = up Q*MvPolynomial.X 4 - embed (top P R) := by
    rw [row,top_embed];ring
  have hq : up Q^16 = up Q^(16-e 4)*up Q^e 4 := by
    rw [←pow_add,Nat.sub_add_cancel he]
  have heq : up Q^16*(embed (stem e a)*MvPolynomial.X 4^e 4) -
      embed (stem e a) * (up Q^(16-e 4)*embed (top P R)^e 4) =
      embed (stem e a)*up Q^(16-e 4)*((up Q*MvPolynomial.X 4)^e 4-embed (top P R)^e 4) := by
    rw [mul_pow,hq];ring
  rw [heq,hrow]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _
theorem congr_row (P Q R : Form3) (h : WeightCap values 16 F) :
    row P Q R ∣ up Q^16*F-embed (clearRow P Q R F) := by
  conv_rhs => lhs;rhs;rw [F.as_sum]
  rw [mul_sum,clearRow,map_sum,←sum_sub_distrib]
  apply dvd_sum
  intro e he
  have hv := h e he
  rw [val_wt] at hv
  exact congr_term _ _ _ _ (by omega)
theorem clear_nonzero (h : Reduced P Q R) (hc : WeightCap values 16 F)
    (hn : ¬row P Q R ∣ F) : clearRow P Q R F ≠ 0 := by
  intro he
  have hd := congr_row P Q R hc
  rw [he,map_zero,sub_zero] at hd
  have hp := row_prime h
  rcases hp.dvd_or_dvd hd with hq|hf
  · exact row_not_dvd h (up_ne h.lq) (up_values Q) (hp.dvd_of_dvd_pow hq)
  exact hn hf
theorem clear_zero (h : Marked u f s P Q R) (hz : z ∈ s) (hc : WeightCap values 16 F)
    (he : run f z F = 0) : eval (jet f z) (clearRow P Q R F) = 0 := by
  have hd := map_dvd (run f z) (congr_row P Q R hc)
  rw [run_row h hz,zero_dvd_iff,map_sub,map_mul,he,mul_zero,zero_sub,neg_eq_zero,run_embed] at hd
  exact hd
theorem impossible (h : Marked u f s P Q R) (he : 21101 ≤ widthPair P Q) (hn : ¬row P Q R ∣ F)
    (hf : F ∈ box 131071 tally 16 (budget (weightedTotalDegree joint (row P Q R))))
    (hv : ∀ z ∈ s, run f z F = 0) : False := by
  have hs := (mem_restrictSupport_iff K).mp hf
  have hc : WeightCap values 16 F := by
    intro e he; rw [val_wt]; exact (hs he).2.1
  refine PairSeed.Recover.stop h he (clear_nonzero h.red hc hn) ?_
    (fun z hz => clear_zero h hz hc (hv z hz))
  unfold clearRow
  apply Limits.sum
  intro e he
  exact term_cost (cap_iff.mpr le_rfl) _ (hs he).2.1 (hs he).2.2 (joint_cap h) (joint_pos h.red.lp Q R)
end Koala73.Slices.Cut.Further
end
end
