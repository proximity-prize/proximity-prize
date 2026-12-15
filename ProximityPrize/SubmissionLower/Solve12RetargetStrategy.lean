import ProximityPrize.SubmissionLower.Solve12FullRows
import ProximityPrize.SubmissionLower.Solve12AuxiliaryRows1
import ProximityPrize.SubmissionLower.Solve12AuxiliaryRows2
import ProximityPrize.SubmissionLower.Solve12HighPack
import ProximityPrize.SubmissionLower.Solve12AuxPack

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

namespace Koala6979.Solve12.Retarget
noncomputable section

open Finset Join03
open P1 (K)
open K1_13 (Geom Shape InBox embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Koala6978.Jet4.Subcase2bCore
open Part41 (bank ch clip residual blockBox)
open Proof07 (dot Eligible Packing smallCost)
open scoped Classical BigOperators

local instance : Fact (Nat.Prime K1.p) := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
local instance : CharP (Polynomial Geom) K1.p :=
  charP_of_injective_ringHom Polynomial.C_injective K1.p
local instance : CharP GenericField K1.p :=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance : Infinite GenericField :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w : Word} {Γ : Finset K} {s : Messages} {hm : Part19.Messages6979 w Γ s}
variable {H : Head w} {f E : Jets}

abbrev combined : ℕ := 258887452339893021

private theorem retained_source (w : Word) : ∃ t,source ≤ Part41.prefixMass (dim w) t :=
  ⟨Part21.layers,(by decide : source ≤ Part41.sourceMass).trans (source_mass w)⟩

private theorem bank_residual (z : Shape) (r : ℕ) : InBox (residual z r) bank :=
  ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩

private theorem zeroBox (z : Shape) : InBox ⟨0,0,0⟩ z :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

private theorem pack_mono {r v v' : Shape} (h : Packing r v) (hv : InBox v v') : Packing r v' := by
  have mono (a : Shape) : dot v a ≤ dot v' a :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hv.1)
      (Nat.mul_le_mul_right _ hv.2.1)) (Nat.mul_le_mul_right _ hv.2.2)
  have step {a : Shape} (ha : Proof07.PairCheck r v a) : Proof07.PairCheck r v' a := by
    intro x hx
    obtain ⟨h1,h2⟩ := ha x hx
    exact ⟨h1.trans (mono a),fun y hy hb hj hle => (h2 y hy hb hj hle).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (mono a) _))⟩
  exact ⟨step h.first,step h.second,step h.third⟩

def restrict (D : Proof07.Retained hm) (S : Finset Surface) (hS : S ⊆ D.T) :
    Proof07.Retained hm where
  T := S
  bin := D.bin
  over := D.over
  back P hP := D.back P (hS hP)
  good P hP := D.good P (hS hP)
  many P hP := D.many P (hS hP)
  disj := D.disj

private theorem ordinary_delay (D : Proof07.Retained hm) (full : H.Full)
    (avoid : ∀ P ∈ D.T,H.product ∉ P) (hi : Irreducible f) (ht : 0 < (shape4 f).t)
    (meet : D.meets f) (q : Plan) (h : ordinary q (shape4 f))
    (hne : E ≠ 0) (havoid : ∀ P ∈ D.T,E ∉ P) {d : ℕ} (hdiv : DelayLE w E d)
    (hd : d ≤ q.delayCut) (hv : q.discount ≤ weight (shape4 E)) :
    ∃ e,11 ≤ e ∧ e ≤ delay w f ∧ Upper (shape4 f) q.cut q.p q.u e q.vector := by
  obtain ⟨P,hP,hf⟩ := meet
  have hmiss : ¬ f ∣ H.product := fun h => avoid P hP (P.mem_of_dvd h hf)
  have hmiss' : ¬ f ∣ E := fun h => havoid P hP (P.mem_of_dvd h hf)
  refine ⟨proposed (shape4 f) q.discount q.delayCut,le_max_left _ _,?_,h.2⟩
  exact delay_of_test (by decide) hi.ne_zero hne (hi.isRelPrime_iff_not_dvd.mpr hmiss')
    (fun he => hmiss' (by rw [he])) hdiv hd hv (delay_eleven full hi ht hmiss) h.1

theorem plain_small (D : Proof07.Retained hm) (full : H.Full)
    (avoid : ∀ P ∈ D.T,H.product ∉ P) (q : Plan)
    (rows : ∀ b j,1 ≤ b → 2 ≤ j → b+5*j < q.m → row q plainRule b j)
    (hc : InBox q.cut (shape4 H.product))
    (hne : E ≠ 0) (havoid : ∀ P ∈ D.T,E ∉ P) {d : ℕ} (hdiv : DelayLE w E d)
    (hd : d ≤ q.delayCut) (hv : q.discount ≤ weight (shape4 E))
    {f : Jets} (hi : Irreducible f) (hf : InBox (shape4 f) bank) (hw : weight (shape4 f) < q.m) :
    Small H D.T q.u f (smallCost q.p q.vector (shape4 f)) := by
  refine small_of_rate D hi hf hc ?_
  intro hmeet hel
  obtain ⟨h0,h1⟩ := forShape q plainRule rows hel hw
  refine ⟨h0,fun ht => ?_⟩
  have hpay : ordinary q (shape4 f) := (h1 ht).elim id id
  exact ordinary_delay D full avoid hi ht hmeet q hpay hne havoid hdiv hd hv

theorem escape_weight (D : Proof07.Retained hm) (hb : ∀ P ∈ D.T,Branch w P)
    {m u k : ℕ} (hc : Part41.Certified m u k) (hk : k < 766)
    (hi : Irreducible f) (hf : InBox (shape4 f) bank) (hg : m ≤ weight (shape4 f)) :
    ∃ Q ∈ Part41.layer (data (fun P => (D.bin P).card) hb) jetColumns24000 u, ¬ f ∣ Q := by
  let N := data (fun P => (D.bin P).card) hb
  exact Part41.escape_large_factor N (Part41.box_volume GenericField) columns_down columns_box columns_card
    hc (Part41.losses_of_prime_cases N columns_down columns_box (fun P hP => (hb P hP).height)
      (cases_on hb) hk) (retained_supply _ hb) hi (hf.1.trans_lt (by decide)) hg

private theorem escape_volume (D : Proof07.Retained hm) (hb : ∀ P ∈ D.T,Branch w P)
    {u k stop : ℕ} (hc : ShapeVolume.Test source u k stop (shape4 f)) (hk : k < 766)
    (hi : Irreducible f) (hf : InBox (shape4 f) bank) :
    ∃ Q ∈ Part41.layer (data (fun P => (D.bin P).card) hb) jetColumns24000 u, ¬ f ∣ Q := by
  let N := data (fun P => (D.bin P).card) hb
  by_contra! h
  have hs : ∃ t,source-Part41.supportSize*3 ≤ Part41.prefixMass (Part41.ranks N jetColumns24000) t := by
    obtain ⟨t,ht⟩ := retained_supply (fun P => (D.bin P).card) hb
    exact ⟨t,(by decide : source-Part41.supportSize*3 ≤ Part41.sourceMass-3*Part41.supportSize).trans ht⟩
  have hl := Part41.losses_of_prime_cases N columns_down columns_box (fun P hP => (hb P hP).height)
    (cases_on hb) hk
  have h0 := (Part41.ranks_zero N jetColumns24000).trans columns_card
  refine ShapeVolume.incompatible hc (Part41.ranks_anti N jetColumns24000) h0 hl
    (by simpa only [Nat.mul_comm Part41.supportSize 3] using hs) ?_
  intro i
  exact ShapeVolume.division_rank (Part41.layer_box N columns_box i)
    ((Part41.ranks_anti N jetColumns24000 (Nat.zero_le i)).trans h0.le) hi.ne_zero _
    (Part41.forced_power N columns_down columns_box hi (hf.1.trans_lt (by decide)) h i)

private def FullBig (x : Shape) : Prop :=
  fullPlan.m ≤ weight x ∨ ∃ k stop,ShapeVolume.Test source fullPlan.u k stop x ∧ k < 766

private def Exceptional (x : Shape) : Prop := x = ⟨31,6,2⟩ ∨ x = ⟨21,9,3⟩

private theorem exceptional_shape {x : Shape} (h : fullRule x = .exceptional) : Exceptional x := by
  unfold fullRule at h
  generalize fullRuleTable x = r at h
  by_contra hn
  unfold Exceptional at hn
  cases r <;> simp [guardFull,hn] at h

private theorem full_small (D : Proof07.Retained hm) (full : H.Full)
    (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (hex : ∀ f : Jets,Irreducible f → D.meets f → Exceptional (shape4 f) → 12 ≤ delay w f)
    (hi : Irreducible f) (hf : InBox (shape4 f) bank) (hbig : ¬ FullBig (shape4 f)) :
    Small H D.T fullPlan.u f (smallCost fullPlan.p fullPlan.vector (shape4 f)) := by
  refine small_of_rate (cut:=fullPlan.cut) D hi hf (zeroBox _) ?_
  intro hmeet hel
  have hw : weight (shape4 f) < fullPlan.m := lt_of_not_ge (fun h => hbig (Or.inl h))
  obtain ⟨h0,h1⟩ := forShape fullPlan fullRule fullPlanRows hel hw
  refine ⟨h0,fun ht => ?_⟩
  have tryOrdinary (h : ordinary fullPlan (shape4 f)) :=
    ordinary_delay D full avoid hi ht hmeet fullPlan h H.ne avoid H.early le_rfl (Nat.zero_le _)
  rcases h1 ht with h | h
  · exact tryOrdinary h
  cases hr : fullRule (shape4 f) with
  | plain => exact tryOrdinary (by simpa only [hr,ruleAt] using h)
  | volume k stop =>
    exact (hbig (Or.inr ⟨k,stop,by simpa only [hr,ruleAt] using h⟩)).elim
  | individual e stop =>
    have h' : 11 ≤ e ∧ ShapeVolume.EarlyTest source (e-1) stop (shape4 f) ∧
        Upper (shape4 f) fullPlan.cut fullPlan.p fullPlan.u e fullPlan.vector := by
      simpa only [hr,ruleAt] using h
    exact ⟨e,h'.1,individual_delay hi.ne_zero (retained_source w) h'.2.1,h'.2.2⟩
  | exceptional =>
    exact ⟨12,by decide,hex f hi hmeet (exceptional_shape hr),by simpa only [hr,ruleAt] using h⟩

private theorem full_price (D : Proof07.Retained hm) (full : H.Full)
    (hb : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (hex : ∀ f : Jets,Irreducible f → D.meets f → Exceptional (shape4 f) → 12 ≤ delay w f) :
    D.paid.card ≤ combined := by
  obtain ⟨W,G,hn,hw,ho,hg,hgb,hon⟩ := full_blocks (fun P => (D.bin P).card) hb
  have hpack : Packing ⟨135,58,18⟩ fullPlan.vector := by
    exact pack_mono full135Pack ⟨by decide,by decide,by decide⟩
  refine packedPayment D hb avoid FullBig hpack ?_ (fun _ hi hf hl => full_small D full avoid hex hi hf hl) ?_
    (Or.inr ⟨rfl,rfl⟩) ⟨le_rfl,le_rfl,le_rfl⟩ (by decide) (by decide) hn hw ho hg hgb hon
  · intro f hi hf h
    rcases h with hw | ⟨k,stop,hvol,hk⟩
    · exact escape_weight D hb Part41.full_cert (by decide) hi hf hw
    · exact escape_volume D hb hvol hk hi hf
  · decide

private theorem through_price (D : Proof07.Retained hm)
    (hb : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (hi : Irreducible f) (ht : 0 < (shape4 f).t) (hp : (shape4 f).t < K1.p)
    (hdelay : 11 ≤ delay w f) :
    (∑ P ∈ D.T with f ∈ P,(D.bin P).card) ≤ Proof08.fastPrice (shape4 f) bank/(1920*8) := by
  let fee := Proof08.fastPrice (shape4 f) bank
  have hbank : InBox (residual (shape4 H.product) (11-10)) bank := bank_residual _ _
  have hnum : 8 * B_A (Part41.chart (shape4 f)) (ch (shape4 f))
      (clip (residual (shape4 H.product) (11-10))) ≤ (11-3)*fee := by
    have hself : InBox (shape4 f) (shape4 f) := ⟨le_rfl,le_rfl,le_rfl⟩
    have hmono := enlarge ht (Proof07.index_range f).2 hself hself hbank
    rw [show clip bank = bank by rfl] at hmono
    change _ ≤ 8 * Proof08.fastPrice (shape4 f) bank
    rw [← Proof08.fastPrice_eq]
    exact Nat.mul_le_mul_left 8 hmono
  have hsmall : Small H D.T 8 f fee := Or.inr (Or.inr ⟨hi,ht,hp,11,by decide,hdelay,hnum⟩)
  have hc := Part41.direct_price (data (fun P => (D.bin P).card) hb) D.mixed hi.ne_zero
    (hsmall.input hb avoid)
  refine (D.incidence hi.ne_zero).trans ?_
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 1920*8)).2
    (by rw [Nat.mul_comm]; exact hc)

private theorem auxiliary_price (D : Proof07.Retained hm) (full : H.Full)
    (hb : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (hi : Irreducible f) (ht : 0 < (shape4 f).t) (hp : (shape4 f).t < K1.p) (hd : delay w f ≤ 11)
    (q : Plan) (hc : InBox q.cut (shape4 H.product))
    (hrows : ∀ b j,1 ≤ b → 2 ≤ j → b+5*j < q.m → row q plainRule b j)
    (hnum : Part41.Certified q.m q.u 387) (hdisc : q.discount ≤ weight (shape4 f))
    (hcut : 11 ≤ q.delayCut) (hgap : q.p = 13920) {cap : ℕ}
    (hpack : Packing (blockBox (residual (shape4 f) 463) 9203916) q.vector)
    (hrootB : (blockBox (residual (shape4 f) 463) 9203916).b < K1.p)
    (hrootT : (blockBox (residual (shape4 f) 463) 9203916).t < K1.p)
    (hbudget : dot q.vector (clip (residual (shape4 f) 463)) < 1920*q.u*463*(cap+1)) :
    (∑ P ∈ D.T with f ∉ P,(D.bin P).card) ≤ cap := by
  let A := restrict D (D.T.filter (fun P => f ∉ P)) (filter_subset _ _)
  have hs (P : Surface) (hP : P ∈ A.T) := (mem_filter.mp hP).1
  have hfavoid (P : Surface) (hP : P ∈ A.T) := (mem_filter.mp hP).2
  have hb' (P : Surface) (hP : P ∈ A.T) := hb P (hs P hP)
  have ha' (P : Surface) (hP : P ∈ A.T) := avoid P (hs P hP)
  have hdiv : DelayLE w f 11 := fun i W hW =>
    (pow_dvd_pow _ (Nat.sub_le_sub_left hd i)).trans (delay_spec w f i W hW)
  obtain ⟨R,G,hn,hw,ho,hg,hgb,hon⟩ := auxiliary_blocks_at (fun P => (A.bin P).card) hb'
    hi ht hp hfavoid (fun i W hW => hdiv.span i hW) (M:=source) (r:=463) (a:=9203916)
    (by decide) (by decide) (by decide) (retained_source w)
  have hpay : A.paid.card ≤ cap := by
    refine packedPayment A hb' ha' (fun x => q.m ≤ weight x) hpack ?_ ?_ hbudget
      (Or.inl hgap) (bank_residual _ _) hrootB hrootT hn hw ho hg hgb hon
    · exact fun g hg hgb hbig => escape_weight A hb' hnum (by decide) hg hgb hbig
    · exact fun g hg hgb hsmall => plain_small A full ha' q hrows hc hi.ne_zero hfavoid hdiv hcut hdisc
        hg hgb (lt_of_not_ge hsmall)
  rw [A.paid_card] at hpay
  exact hpay

/-- Full packing unless one of the two price exceptions has delay eleven.
The through and avoiding families then use their respective bills. -/
theorem empty_head_price (D : Proof07.Retained hm) (full : H.Full)
    (hb : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (_hempty : (shape4 H.product).t = 0) : D.paid.card ≤ combined := by
  by_cases h : ∀ f : Jets,Irreducible f → D.meets f → Exceptional (shape4 f) → 12 ≤ delay w f
  · exact full_price D full hb avoid h
  push Not at h
  obtain ⟨f,hi,hmeet,hshape,hd⟩ := h
  have ht : 0 < (shape4 f).t := by rcases hshape with he | he <;> rw [he] <;> decide
  have hp : (shape4 f).t < K1.p := by rcases hshape with he | he <;> rw [he] <;> decide
  obtain ⟨P,hP,hfP⟩ := hmeet
  have hdelay := delay_eleven full hi ht (fun h => avoid P hP (P.mem_of_dvd h hfP))
  have hthrough := through_price D hb avoid hi ht hp hdelay
  have hsum := sum_filter_add_sum_filter_not D.T (fun P => f ∈ P) (fun P => (D.bin P).card)
  rw [D.paid_card,← hsum]
  rcases hshape with hs | hs
  · have haux := auxiliary_price D full hb avoid hi ht hp (by omega : delay w f ≤ 11)
      auxiliary1 (zeroBox _) auxiliary1Rows (by unfold Part41.Certified; decide)
      (by rw [hs]; decide) (by decide) rfl (cap:=118490089481618050)
      (by rw [hs]; exact aux7648Pack) (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide)
    rw [hs] at hthrough
    exact (Nat.add_le_add hthrough haux).trans (by decide)
  · have haux := auxiliary_price D full hb avoid hi ht hp (by omega : delay w f ≤ 11)
      auxiliary2 (zeroBox _) auxiliary2Rows (by unfold Part41.Certified; decide)
      (by rw [hs]; decide) (by decide) rfl (cap:=110179857469607282)
      (by rw [hs]; exact aux9642Pack) (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide)
    rw [hs] at hthrough
    exact (Nat.add_le_add hthrough haux).trans (by decide)

end
end Koala6979.Solve12.Retarget
