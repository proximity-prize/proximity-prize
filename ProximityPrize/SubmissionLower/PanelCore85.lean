import ProximityPrize.SubmissionLower.Crowd85
import ProximityPrize.SubmissionLower.Proof07Companion
import ProximityPrize.SubmissionLower.Proof05

/-! Each successful escape either extends to the next order or
produces a common equation. Price all factors in one disjoint
assignment, with the appropriate multiplier for that order. -/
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

namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

/-- At retained branches the smooth-pair alternative is supplied directly. -/
structure Source85 (D:Retained hm) (J:Columns):Prop where
  down:Part41.Down J
  box:Part41.BankColumns J
  count:J.card = Part41.supportSize
  cases:∀ (P:Surface) (hP:P ∈ D.T),@Koala6977.HigherDetect.PrimeCases GenericField _ P (D.prime P hP)
  supply:∃ t,Part41.sourceMass - 3*Part41.supportSize ≤ Part41.prefixMass (Part41.ranks D.data J) t

def common85:Shape:= ⟨2045295675469287659,11084160280294010319,87068496218409684⟩

def Free85 (D:Retained hm) (J:Columns) (H:GenJets) (u:ℕ):Prop:=
  ∀ f:GenJets, Irreducible f → f∣H → ∃ W∈layer D.data J u, ¬f∣W

private theorem wbig85 (sp:Proof05.SplitAt 350 W H n a) (f:GenJets)
    (hf:Irreducible f) (dvd:f∣H) : 350 ≤ weight f:=by
  have:=sp.large f hf dvd
  unfold Dual84.Large at this
  unfold weight
  omega

theorem first85 (src:D.Source85 J) (hn:W≠0) (hw:InBox (shape4 W) bank)
    (sp:Proof05.SplitAt 350 W H n a) : Free85 D J H 306:=by
  have hl:=losses_of_prime_cases D.data src.down src.box D.height
    src.cases (show 405 < 766 by decide)
  intro f hf dvd
  have hd:f∣W:=by rw [sp.eq]; exact dvd.trans (dvd_mul_right _ _)
  have hp:(shape4 f).b < K1.p:=(Proof05.box_dvd hn hd).1.trans_lt
    (hw.1.trans_lt (by decide:bank.b < K1.p))
  exact escape_large_factor D.data (box_volume GenericField) src.down src.box src.count
    full_cert hl src.supply hf hp (wbig85 sp f hf dvd)

theorem more85 (src:D.Source85 J) (sp:Proof05.SplitAt 350 W H n a) {u:ℕ} {r:Shape}
    (plan:Plan85 350 u r) (hu:u≤379) : Chart85 D.data r ∨ Free85 D J H u:=by
  by_cases h:Free85 D J H u
  · exact Or.inr h
  left
  unfold Free85 at h
  push Not at h
  obtain ⟨f,hf,dvd,block⟩:=h
  have hl:=losses_of_prime_cases D.data src.down src.box D.height
    src.cases (show 456 < 766 by decide)
  exact chartCrowd85 D.data src.down src.box src.count D.height hl src.supply plan hu
    hf (wbig85 sp f hf dvd) block

theorem final85 (src:D.Source85 J) : Chart85 D.data ⟨141,61,18⟩:=by
  have hl:=losses_of_prime_cases D.data src.down src.box D.height
    src.cases (show 456 < 766 by decide)
  exact chart456_85 D.data src.box src.count D.height hl src.supply

theorem raw85 (src:D.Source85 J) {u:ℕ} {r v:Shape}
    (hn:H≠0) (esc:Free85 D J H u) (chart:Chart85 D.data r)
    (hp:r.b < K1.p) (ht:r.t < K1.p) (pack:Packing r v) :
    1920*u*mass D.data D.T H ≤ dot v (ch (shape4 H)):=by
  by_cases hunit:IsUnit H
  · have e:mass D.data D.T H=0:=mass_unit D.data hunit
    rw [e,mul_zero]
    exact Nat.zero_le _
  obtain ⟨G,hg,hbox,hon⟩:=chart
  obtain ⟨A,part,fit,he,dis,cover⟩:=D.charts hg hbox hp ht hon
  obtain ⟨Q,hQ,hQ0,hcop⟩:=avoid_product hn hunit esc
  have hbig:=price_on_charts D.data D.mixed A part (fun f => coverChart r (shape4 f))
    he dis cover hn hQ0 hcop (mem_box4Submodule_iff.mp (layer_box D.data src.box u hQ))
    ((mem_layer D.data).mp hQ).2
  exact hbig.trans (packing_sum A shape4 fit pack (ch (shape4 H))
    ⟨le_max_right _ _,(index_range H).2⟩)

theorem bill85 {p:ℕ} {B:Shape} (sp:Proof05.SplitAt 350 W H n a)
    (hn:W≠0) (hw:InBox (shape4 W) B)
    (gap:p=13920 ∨ (p=32160 ∧ 32160*B.j ≤ 13920*B.b)) (v:Shape) :
    dot v (ch (shape4 H)) + (∑ i ∈ range n,smallCost p v (shape4 (a i))) ≤
      dot v (clip B):=by
  obtain ⟨hb,hj,ht⟩:=sp.debit hn
  have hb' : (∑ i ∈ range n,debit p (shape4 (a i))) ≤ ∑ i ∈ range n,(shape4 (a i)).b:=
    sum_le_sum fun i _ => (debit_bound p (shape4 (a i))).1
  have hj' :13920*(∑ i ∈ range n,debit p (shape4 (a i))) ≤
      p*(∑ i ∈ range n,(shape4 (a i)).j):=by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i _ => (debit_bound p (shape4 (a i))).2
  have h₁:max (shape4 H).b (shape4 H).j +
      (∑ i ∈ range n,debit p (shape4 (a i))) ≤ max B.b B.j:=by
    unfold InBox at hw
    rcases gap with rfl | ⟨rfl,h⟩ <;> omega
  have h₂:=hj.ge.trans hw.2.1
  have h₃: (shape4 H).t ≤ min B.t (B.j/3):=by
    have:= (index_range H).2
    have:=hw.2.2
    omega
  have a₁:=Nat.mul_le_mul_left v.b h₁
  have a₂:=Nat.mul_le_mul_left v.j h₂
  have a₃:=Nat.mul_le_mul_left v.t h₃
  rw [mul_add] at a₁ a₂
  simp only [dot,ch,clip,smallCost,sum_add_distrib,← mul_sum]
  omega
end Retained
end
end Koala6979.Proof07

