import ProximityPrize.SubmissionLower.Solve12RetargetStrategy
import ProximityPrize.SubmissionLower.Solve12ModestRows1
import ProximityPrize.SubmissionLower.Solve12ModestRows3
import ProximityPrize.SubmissionLower.Solve12ModestPack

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
open Koala6978.Jet4.Subcase2bRoute (mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (sym_iff)
open Part41 (bank clip residual blockBox)
open Proof07 (dot Packing)
open scoped Classical BigOperators

local instance : Fact (Nat.Prime K1.p) := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
local instance : CharP (Polynomial Geom) K1.p :=
  charP_of_injective_ringHom Polynomial.C_injective K1.p
local instance : CharP GenericField K1.p :=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

variable {w : Word} {Γ : Finset K} {s : Messages} {hm : Part19.Messages6979 w Γ s}
variable {T : Finset Surface} {H : Head w}

private theorem modest_blocks_at (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P)
    (H:Head w) {cut:Shape} (hshape:InBox cut (shape4 H.product))
    (ha: ∀ P ∈ T,H.product ∉ P) {M r a:ℕ} (hr:r ≤ 484) (hpow:2*K1.p ≤ r*a)
    (hnum:3*r*Part41.supportSize < 3*(M-10*Part41.supportSize)+(r+2)*Part41.supportSize)
    (hmass: ∃ t,M ≤ Part41.prefixMass (dim w) t) :
    ∃ R G:Jets,R ≠ 0 ∧ InBox (shape4 R) (Part41.residual (shape4 H.product) r) ∧
      Part41.OnAll (data wt hb) r R ∧ G ≠ 0 ∧
      InBox (shape4 G) (Part41.blockBox (Part41.residual cut r) a) ∧
      ∀ P ∈ T,G ∈ P:=by
  let S:=T ∪ H.factors.image principal
  have hp (P:Surface) (hP:P ∈ S):P.IsPrime:=by
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).prime
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    exact principal_prime (H.irr f hf)
  have test (P:Surface) (hP:P ∈ S): @Testable P (hp P hP):=by
    letI:P.IsPrime:=hp P hP
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).smooth.testable
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    exact principal_test (H.irr f hf) (H.top f hf).1 (H.top f hf).2
  let D:=native S wt hp
  have input (i:ℕ) (W:Jets) (hW:W ∈ Part21.U w i) :
      W.support ⊆ jetColumns24000 ∧ Part41.OnAll D (i-10) W:=by
    refine ⟨Part21.support_spanAt (t:=Part21.limit i) hW,?_⟩
    intro P hP
    letI:P.IsPrime:=hp P hP
    rcases mem_union.mp hP with ht | hi
    · have hm:= (sym_iff (P:=P) (f:=W) (r:=i-3)).mpr
        ((hb P ht).retains.span (hb P ht).prime i hW)
      exact Ideal.pow_le_pow_right (by omega:i-10 ≤ i-3) hm
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hi
    have hdiv:f ∣ H.product:=dvd_prod_of_mem (fun x:Jets => x) hf
    exact (mem_maxPow_span_irred_iff (H.irr f hf) (i-10) W).mpr
      ((pow_dvd_pow_of_dvd hdiv _).trans (H.early.span i hW))
  have hs:=Part41.supply_from_rows_at D columns_card (Part21.U w) 10 input hmass
  have hl:Part41.Losses (Part41.ranks D jetColumns24000) r:=fun i hi =>
    mixed_losses (wt:=wt) S hp test i (hi.trans_le hr)
  obtain ⟨W,hn,hbox,hw⟩:=Part41.simultaneous_equation_at D columns_box columns_card hnum hl hs
  have hd:H.product ^ r ∣ W:=by
    refine prod_power_dvd H.factors H.rel ?_
    intro f hf
    have hP:principal f ∈ S:=mem_union_right _ (mem_image.mpr ⟨f,hf,rfl⟩)
    letI: (principal f).IsPrime:=hp _ hP
    exact (mem_maxPow_span_irred_iff (H.irr f hf) r W).mp (hw (principal f) hP)
  have hkeep:Part41.OnAll (data wt hb) r W:=
    fun P hP => hw P (mem_union_left _ hP)
  obtain ⟨R,G,_,hr,hrb,hro,hg,hgb,hgi⟩:=
    Part41.divided_equation_and_block_at (data wt hb) (fun P hP => (hb P hP).height)
      hpow hn hbox hkeep hshape hd ha
  exact ⟨R,G,hr,hrb,hro,hg,hgb,hgi⟩

/-- The common block uses the lower shape cut, while the ledger charges the
box left over after dividing by the actual head. -/
def Modest (z : Shape) (cap : ℕ) : Prop :=
  ∃ route : Bool, let q := if route then modest3 else modest1
    InBox q.cut z ∧ dot q.vector (clip (residual z 465)) < 1920*306*465*(cap+1)

private theorem modest_route (D : Proof07.Retained hm) (full : H.Full)
    (hb : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (q : Plan) (qCut : InBox q.cut (shape4 H.product))
    (qWeight : q.discount ≤ weight q.cut) (qGap : q.p = 13920) (qCutoff : 10 ≤ q.delayCut)
    (qRows : ∀ b j,1 ≤ b → 2 ≤ j → b+5*j < q.m → row q plainRule b j)
    (qCert : Part41.Certified q.m q.u 414)
    (qPack : Packing (blockBox (residual q.cut 465) 9164329) q.vector)
    (qb : (blockBox (residual q.cut 465) 9164329).b < K1.p)
    (qt : (blockBox (residual q.cut 465) 9164329).t < K1.p)
    {cap : ℕ} (budget : dot q.vector (clip (residual (shape4 H.product) 465)) < 1920*q.u*465*(cap+1)) :
    D.paid.card ≤ cap := by
  obtain ⟨W,G,hn,hw,ho,hg,hgb,hon⟩ := modest_blocks_at (fun P => (D.bin P).card) hb H qCut avoid
    (M:=source) (r:=465) (a:=9164329) (by decide) (by decide) (by decide)
    ⟨Part21.layers,(by decide : source ≤ Part41.sourceMass).trans (source_mass w)⟩
  have hWeight : q.discount ≤ weight (shape4 H.product) := qWeight.trans
    (Nat.add_le_add qCut.1 (Nat.mul_le_mul_left _ qCut.2.1))
  refine packedPayment D hb avoid (fun x => q.m ≤ weight x) qPack ?_ ?_ budget (Or.inl qGap)
    ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩ qb qt hn hw ho hg hgb hon
  · exact fun f hi hf hbig => escape_weight D hb qCert (by decide) hi hf hbig
  · exact fun f hi hf hsmall => plain_small D full avoid q qRows qCut H.ne avoid H.early
      qCutoff hWeight hi hf (lt_of_not_ge hsmall)

theorem modest_head_price (D : Proof07.Retained hm) (full : H.Full)
    (hb : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (_ht : 1 ≤ (shape4 H.product).t) {cap : ℕ} (test : Modest (shape4 H.product) cap) :
    D.paid.card ≤ cap := by
  obtain ⟨route,hcut,hbudget⟩ := test
  cases route
  · exact modest_route D full hb avoid modest1 hcut (by decide) rfl (by decide)
      modest1Rows (by unfold Part41.Certified; decide) modest131Pack (by decide) (by decide) hbudget
  · exact modest_route D full hb avoid modest3 hcut (by decide) rfl (by decide)
      modest3Rows (by unfold Part41.Certified; decide) modest361Pack (by decide) (by decide) hbudget

end
end Koala6979.Solve12.Retarget
