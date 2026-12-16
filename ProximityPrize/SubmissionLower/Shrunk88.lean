import ProximityPrize.SubmissionLower.SliceTest88

/-! A chart need not come from the final layer. On each order we project
the quotient by the forced head power onto all monomials outside a common
Frobenius target. If the total rank deficit is positive then the target
chart occurs on a nonzero quotient at some order. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41.Slices88
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast rect_eq)
variable {F ι:Type*} [Field F] {D E:Surfaces F ι} {J:Columns}

theorem powered88 {f:Jets F} (hf:f ≠ 0) (d:ℕ) :
    (shape4 (f ^ d)).b = d * (shape4 f).b ∧
    (shape4 (f ^ d)).j = d * (shape4 f).j ∧
    (shape4 (f ^ d)).t = d * (shape4 f).t:=by
  induction d with
  | zero => simp [shape4,weightedTotalDegree,support_one]
  | succ d ih =>
    rw [pow_succ]
    obtain ⟨hb,hj,ht⟩:=shape4_mul_eq (pow_ne_zero d hf) hf
    rw [hb,hj,ht,ih.1,ih.2.1,ih.2.2]
    simp [Nat.succ_mul]

def interior88 (x r:Shape) (k:ℕ) :Shape:=
  let q:=box86 r k
  ⟨min (32160-k*x.b) q.b, min (13920-k*x.j) q.j, min (4320-k*(x.j/3)) q.t⟩

def shrink88 (x r:Shape) (k:ℕ) :ℕ:=
  let c:=interior88 x r k
  narrow89 x k bank - lower89 c.b c.j c.t

theorem shrinkRank88 [CharP F K1.p]
    (hb:BankColumns J) (hht:∀ i ∈ D.T,(D.P i).height=2)
    (sub:∀ k,layer E J k ≤ layer D J k)
    {H:Jets F} (hn:H ≠ 0) (avoid:∀ i∈D.T,H ∉ D.P i)
    (pow:∀ k,∀ W ∈ layer E J k,H^k ∣ W)
    {x r:Shape} (hx:x.b ≤ (shape4 H).b) (hy:x.j = (shape4 H).j)
    (ht:x.t ≤ (shape4 H).t) (ht':3*(shape4 H).t ≤ x.j)
    (no:¬ Chart85 D r) (k:ℕ) (hk:0<k) :
    ranks E J k ≤ shrink88 x r k:=by
  by_cases e:layer E J k=⊥
  · rw [ranks,e,finrank_bot]; exact Nat.zero_le _
  obtain ⟨W,hW,hne⟩:∃ W∈layer E J k,W≠0:=by
    by_contra! h
    exact e (eq_bot_iff.mpr h)
  let c:=interior88 x r k
  let t:=(shape4 H).t
  let pad:Shape:=⟨k*x.b+c.b,k*x.j+c.j,k*t+c.t⟩
  have ha:=pow_ne_zero k hn
  obtain ⟨he,hj,hd⟩:=powered88 hn k
  have dx:=Nat.mul_le_mul_left k hx
  have dy:=congrArg (fun a=>k*a) hy
  have dz:=Nat.mul_le_mul_left k (show t ≤ x.j/3 by dsimp [t];omega)
  have cb:InBox pad bank:=by
    obtain ⟨R,hR⟩:=pow k W hW
    have hr:R≠0:=fun z=>hne (by rw [hR,z,mul_zero])
    have h:=mem_box4Submodule_iff.mp (layer_box E hb k hW)
    rw [hR] at h
    have hs:=shape4_mul_eq ha hr
    simp only [InBox,pad,c,interior88,t,bank] at *
    omega
  have null:(layer E J k ⊓ Box4Submodule F pad.b pad.j pad.t : Submodule F (Jets F))=⊥:=by
    apply eq_bot_iff.mpr
    intro V hV
    change V=0
    by_contra hv
    obtain ⟨R,hR⟩:=pow k V hV.1
    have hr:R≠0:=fun z=>hv (by rw [hR,z,mul_zero])
    have sq:=mem_box4Submodule_iff.mp hV.2
    have on:=((mem_layer D).mp (sub k hV.1)).2
    rw [hR] at sq on
    have htgt:InBox (shape4 R) (box86 r k):=by
      have hs:=shape4_mul_eq ha hr
      simp only [pad,c,interior88,t] at sq
      unfold InBox
      omega
    have hmul:2*K1.p ≤ k * mult86 k:=(Nat.lt_mul_div_succ _ hk).le
    obtain ⟨G,hG,hg,hp⟩:=common_block D hht hmul hr
      (onAll_cancel D avoid on) htgt
    have hc:=(box_ok86 r k).2
    exact no ⟨G,hG,⟨hg.1.trans hc.1,hg.2.1.trans hc.2.1,hg.2.2.trans hc.2.2⟩,hp⟩
  have bnd:=step88 (layer_box E hb k) k H hn (pow k) pad cb
    x.b x.j x.t t hx hy ht le_rfl
  have eq:low89 ⟨x.b,x.j,t⟩ k pad = lower89 c.b c.j c.t:=by
    simp [low89,pad]
  rw [null,finrank_bot,Nat.add_zero,eq] at bnd
  exact bnd

theorem shrinkChart88 [CharP F K1.p]
    (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2)
    (hl:Losses (ranks E J) 419)
    (hs:∃ t, SM86 - 14*supportSize ≤ prefixMass (ranks E J) t)
    (sub:∀ k,layer E J k ≤ layer D J k)
    {H:Jets F} (hn:H ≠ 0) (avoid:∀ i∈D.T,H ∉ D.P i)
    (pow:∀ k,∀ W ∈ layer E J k,H^k ∣ W)
    {x r:Shape} (hx:x.b ≤ (shape4 H).b) (hy:x.j = (shape4 H).j)
    (ht:x.t ≤ (shape4 H).t) (ht':3*(shape4 H).t ≤ x.j)
    {k s z:ℕ} (test:test88 419 14 (shrink88 x r) k s z=true) : Chart85 D r:=by
  by_contra no
  exact test_bad88 (ranks_anti E J) ((ranks_zero E J).trans hcard) hl hs
    (shrinkRank88 hb hht sub hn avoid pow hx hy ht ht' no) test

end
end Koala6979.Part41.Slices88

