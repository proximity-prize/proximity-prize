import ProximityPrize.SubmissionLower.Delay90
import ProximityPrize.SubmissionLower.Slice95Base
import ProximityPrize.SubmissionLower.LowMixed6979
/-! The retained family has order i−3 on its ordinary primes. At i=k+14 we keep the extra eleven orders on quotient charts while spending just k forced copies of the early product. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41.Slices88
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast rect_eq)
variable {F ι:Type*} [Field F] {D E:Surfaces F ι} {J:Columns}

theorem shrinkRank95 [Infinite F] [CharP F K1.p] (hsmooth:Fro95.Smooth D)
    (hb:BankColumns J) (hht:∀ i ∈ D.T,(D.P i).height=2)
    (U:ℕ → Submodule F (Jets F)) (sub:∀ k,U k ≤ layer D J (k+11))
    {H:Jets F} (hn:H ≠ 0) (avoid:∀ i∈D.T,H ∉ D.P i)
    (pow:∀ k,∀ W ∈ U k,H^k ∣ W)
    {x r:Shape} (hx:x.b ≤ (shape4 H).b) (hy:x.j = (shape4 H).j)
    (ht:x.t ≤ (shape4 H).t) (ht':3*(shape4 H).t ≤ x.j)
    (no:¬ Chart85 D r) (k:ℕ) (hk:0<k) :
    Module.finrank F (U k) ≤ shrink95 x r k:=by
  rw [shrink95]
  split
  · exact shrinkRank90 hb hht U sub hn avoid pow hx hy ht ht' no k hk
  have bound : Module.finrank F (U k) ≤ narrow89 x k bank:=
    multiples89 ((sub k).trans (layer_box D hb (k+11))) hn ⟨hx,hy.le,ht⟩ (pow k)
  dsimp only
  split
  swap
  · exact bound
  rename_i hfit
  apply le_min bound
  obtain ⟨hm,hp,hb',hj',ht''⟩:=hfit
  by_cases e:U k=⊥
  · rw [e,finrank_bot]; exact Nat.zero_le _
  obtain ⟨W,hW,hne⟩:∃ W∈U k,W≠0:=by
    by_contra! h
    exact e (eq_bot_iff.mpr h)
  let c:=interior95 x r k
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
    have h:=mem_box4Submodule_iff.mp (layer_box D hb (k+11) (sub k hW))
    rw [hR] at h
    have hs:=shape4_mul_eq ha hr
    simp only [InBox,pad,c,interior95,t,bank] at *
    omega
  let V:=U k ⊓ Box4Submodule F pad.b pad.j pad.t
  let L:=quotientSubmodule V (H^k)
  have cut : ∀ R∈L, InBox (shape4 R) c:=by
    intro R hR
    by_cases hr:R=0
    · simp [hr,InBox,shape4,MvPolynomial.weightedTotalDegree]
    change H^k * R ∈ V at hR
    have sq:=mem_box4Submodule_iff.mp hR.2
    have hs:=shape4_mul_eq ha hr
    simp only [InBox,pad,c,t] at *
    omega
  have on : ∀ R∈L, OnAll D (k+11) R:=by
    intro R hR
    change H^k * R ∈ V at hR
    exact onAll_cancel D avoid ((mem_layer D).mp (sub k hR.1)).2
  have part:=Fro95.limited D hsmooth L (k+11) (amp95 r k) hm cut on ⟨hb',hj',ht''⟩ no hp
  have eq':Module.finrank F L = Module.finrank F V:=
    finrank_quotientSubmodule V ha (fun _ h=>pow k _ h.1)
  rw [eq'] at part
  have bnd:=step88 ((sub k).trans (layer_box D hb (k+11))) k H hn (pow k) pad cb
    x.b x.j x.t t hx hy ht le_rfl
  have eq:low89 ⟨x.b,x.j,t⟩ k pad = lower89 c.b c.j c.t:=by
    simp [low89,pad]
  rw [eq] at bnd
  exact bnd.trans (Nat.add_le_add_left part _)

theorem bad95 {x r:Shape} {u:ℕ} (test:test95 x r u=true) (t:ℕ) :
    prefixMass (shrink95 x r) t + 14*supportSize < sourceMass:=by
  unfold test95 at test
  obtain ⟨htail,hl,hu⟩:=of_decide_eq_true test
  rw [←sum90] at hu
  apply lt_of_le_of_lt (Nat.add_le_add_right _ _) hu
  unfold prefixMass
  by_cases ht:t≤u
  · exact sum_le_sum_of_subset (range_mono ht)
  · apply le_of_eq
    symm
    refine sum_subset (range_mono (by omega:u≤t)) ?_
    intro i _ h
    have := Nat.mul_le_mul_right x.j (show u+1 ≤ i+1 by simp at h;omega)
    have hlt : bank.j < (i+1)*x.j := hl.trans_le this
    simp [shrink95,show 850 ≤ i+1 by simp at h;omega,shrink90,narrow89,hlt]
end
end Koala6979.Part41.Slices88

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w:Word} {Γ:Finset K} {s:Messages}


variable {T:Finset Surface}
open Part41.Slices88

theorem delayedChart95 (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P) (H:Head w)
    (avoid:∀ P ∈ T,H.product∉P)
    (hpos:1≤(shape4 H.product).t)
    (has:3*(shape4 H.product).t≤(shape4 H.product).j)
    {a:ℕ} (hxb:a≤(shape4 H.product).b)
    {r:Shape} {z:ℕ}
    (test:test95 ⟨a,(shape4 H.product).j,1⟩ r z=true) :
    Part41.Chart85 (data wt hb) r:=by
  by_contra no
  let D:=data wt hb
  let A:=Part21.U w
  let V:=fun k=>A (14+k)
  have sub (k:ℕ):V k ≤ Part41.layer D jetColumns24000 (k+11):=by
    intro W hW
    refine (Part41.mem_layer D).mpr ⟨Part21.support_spanAt (t:=Part21.limit (14+k)) hW,?_⟩
    intro P hP
    letI:P.IsPrime:= (hb P hP).prime
    rw [show k+11=14+k-3 by omega]
    exact (sym_iff (P:=P) (f:=W) (r:=14+k-3)).mpr
      ((hb P hP).retains.span (hb P hP).prime (14+k) hW)
  have pow (k:ℕ) (W:Jets) (h:W∈V k):H.product^k ∣ W:=by
    have hz:=H.early.span (14+k) h
    rw [show 14+k-14=k by omega] at hz
    exact hz
  have m (i:ℕ):dim w i ≤ Part41.supportSize:=by
    have h₀ : A i ≤ Part41.layer D jetColumns24000 0:=by
      intro W hW
      refine (Part41.mem_layer D).mpr ⟨Part21.support_spanAt (t:=Part21.limit i) hW,?_⟩
      intro P hP
      letI:=D.prime P hP
      simp [MemSymbolicPower,Ideal.one_eq_top]
    have _:=Part41.layer_finite D jetColumns24000 0
    exact (Submodule.finrank_mono h₀).trans (le_of_eq
      ((Part41.ranks_zero D jetColumns24000).trans columns_card))
  have start : (∑ i∈range 14, dim w (i+1)) ≤ 14*Part41.supportSize:=
    (sum_le_sum (s:=range 14) fun i _=>m (i+1)).trans (by simp)
  have h:=source_mass w
  have mono:Monotone (Part41.prefixMass (dim w)):=fun i j hij=>sum_le_sum_of_subset (range_mono hij)
  have big:=h.trans (mono (Nat.le_add_left Part21.layers 14))
  have rest : (∑ i∈range Part21.layers, dim w (14+i+1)) ≤
      Part41.prefixMass (shrink95 ⟨a,(shape4 H.product).j,1⟩ r) Part21.layers:=by
    refine Finset.sum_le_sum ?_
    intro i _
    rw [show 14+i+1=14+(i+1) by omega]
    exact shrinkRank95 (D:=D) (x:=⟨a,(shape4 H.product).j,1⟩) (fun P hP=>letI:P.IsPrime:=(hb P hP).prime; (hb P hP).smooth) columns_box (fun P hP=>(hb P hP).height)
      V sub H.ne avoid pow hxb rfl hpos has no (i+1) (by omega)
  unfold Part41.prefixMass at big
  rw [sum_range_add] at big
  have contra:=bad95 test Part21.layers
  exact (not_lt_of_ge ((big.trans (Nat.add_le_add start rest)).trans_eq (Nat.add_comm _ _))) contra
end
end Koala6979.Join03
