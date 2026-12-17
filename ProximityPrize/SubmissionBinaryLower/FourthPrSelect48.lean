import ProximityPrize.SubmissionBinaryLower.BlockInfNatPartition51
import ProximityPrize.SubmissionBinaryLower.FourthABLedger48
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
import ProximityPrize.SubmissionBinaryLower.FourthPrCost48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}

theorem gapBound52 {y:K} (hy:y∈u.V):
    (Motion48.gap u y).natDegree≤(p.r u.z).natDegree:=by
  rw [u.same y hy]
  exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ hy).rn

theorem pickG48 (price:LayerPrice48) (finance:LinearJet.Pencil.Funding48)
    (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) (ch:Chosen u g B)
    (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<64601)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (side:SideG x p B)
    (pa:Span47.Param47 S 84 f.a) (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z)):
    ∃E⊆W,FamilyPayment u₀ u₁ q E P Az (3130000000000000000*q) ∧
      ∃A⊆W\E,W.card≤ A.card+E.card+1350000000000000000 ∧
        (A.image u.tag47).card≤90000010000:=by
  obtain ⟨U,V,hu,ur,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have a:=all y hy
  obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
  obtain ⟨m,sp,bt⟩:=side.2 y a.good
  have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
  have c:IsCoprime (p.r u.z) (p.wj47 y m):=bt ▸ a.rb
  have flat:p.d y u.z=0:=by
    unfold LinearJet.Pencil.d
    rw [mul_comm]
    exact u.flat y a.mem
  have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have led:=finance b t u.hz sp flat c (u.pr_t x hq ch) ch.rt hu hc ur _ H
  have wh:g.WF≤5558700:=by
    have gg:=(t.1.bound).1
    rw [(x.d u.z u.hz.mem).weight] at gg
    norm_num [wY] at gg
    omega
  obtain ⟨E,subE,M,subM,ms,pay,fee⟩:=Motion48.slice51 u x led hq win wh
    (fun y h=>u.gapBound52 (all y h).mem) gap52 all pa rfl
  have sm:M⊆W:=subM.trans Finset.sdiff_subset
  have aw:∀z∈M,u.Admit B g z:=fun _ h=>all _ (sm h)
  have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤138000000000000000:=by
    intro Lw sub inj
    by_cases big:6≤ Lw.card
    · exact (u.g_small48 x hq ch pa (fun _ h=>aw _ (sub h)) big inj hu ur hc led.room (by have:=Tloss47_t (x.d u.z u.hz.mem).D (u.pr_t x hq ch).tn;have:=led.few;omega) (fun _ h=>fee _ (sub h))).trans (by decide)
    omega
  obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch M aw bad first
  exact ⟨E,subE,pay,A,sa.trans subM,by omega,im⟩

private theorem splitByGap52 {α β:Type} [DecidableEq α] [DecidableEq β]
    (W:Finset α) (tag:α→β) (gap:α→ℕ) (db:ℕ)
    (many:90000010000<(W.image tag).card) (cap:∀y∈W,gap y≤db):
    ∃L≤db,∃V⊆W,90000010000<(V.image tag).card ∧ (∀y∈V,L≤gap y) ∧
      ∃U⊆W,(∀y∈U,gap y≤L) ∧ ((W\U).image tag).card≤90000010000:=by
  let H (j:ℕ):=W.filter fun y=>j≤gap y
  let T:=(Finset.range (db+1)).filter fun j=>90000010000<((H j).image tag).card
  have ne:T.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨by simp,by simpa [H] using many⟩⟩
  let L:=T.max' ne
  obtain ⟨hb,sz⟩:=Finset.mem_filter.mp (T.max'_mem ne)
  have hl:L≤db:=Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  refine ⟨L,hl,H L,Finset.filter_subset _ _,sz,fun y h=>(Finset.mem_filter.mp h).2,
    W\H (L+1),Finset.sdiff_subset,?_,?_⟩
  · intro y h
    obtain ⟨a,b⟩:=Finset.mem_sdiff.mp h
    exact Nat.le_of_not_gt fun g=>b (Finset.mem_filter.mpr ⟨a,g⟩)
  · have sub:W\(W\H (L+1))⊆H (L+1):=by
      intro y hy
      simp only [Finset.mem_sdiff] at hy
      by_contra h
      exact hy.2 ⟨hy.1,h⟩
    apply le_trans (Finset.card_le_card (Finset.image_mono (f:=tag) sub))
    by_contra! hm
    have pos:0<(H (L+1)).card:=lt_of_lt_of_le (lt_trans (by decide) hm) Finset.card_image_le
    obtain ⟨y,hy⟩:=Finset.card_pos.mp pos
    obtain ⟨yw,gy⟩:=Finset.mem_filter.mp hy
    have bad:L+1∈T:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (gy.trans (cap y yw))),hm⟩
    exact (Nat.not_succ_le_self L) (Finset.le_max' T (L+1) bad)

private theorem addSmallTags52 {α β:Type} [DecidableEq α] [DecidableEq β]
    {M R:Finset α} {tag:α→β} (small:(R.image tag).card≤90000010000)
    (first:∀A⊆M,Set.InjOn tag A→A.card≤137900000000000000):
    ∀A⊆M∪R,Set.InjOn tag A→A.card≤138000000000000000:=by
  intro A sub inj
  have h:=first (A∩M) Finset.inter_subset_right
    (fun _ hx _ hy=>inj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
  have rs:A\M⊆R:=by
    intro y hy
    obtain ⟨ay,my⟩:=Finset.mem_sdiff.mp hy
    exact (Finset.mem_union.mp (sub ay)).resolve_left my
  have ir:Set.InjOn tag ↑(A\M):=fun _ hx _ hy=>inj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
  have b:(A\M).card≤90000010000:=by
    rw [←Finset.card_image_of_injOn ir]
    exact (Finset.card_le_card (Finset.image_mono tag rs)).trans small
  have:=Finset.card_inter_add_card_sdiff A M
  omega

private theorem joinByGap52 {α β:Type} [DecidableEq α] [DecidableEq β]
    {M E U W:Finset α} {tag:α→β} (incl:U⊆W) (inclE:E⊆U) (inclM:M⊆U\E)
    (size:U.card≤M.card+E.card+31000000)
    (small:((W\U).image tag).card≤90000010000)
    (first:∀A⊆M,Set.InjOn tag A→A.card≤137900000000000000):
    ∃joined⊆W\E,W.card≤joined.card+E.card+31000000 ∧
      ∀A⊆joined,Set.InjOn tag A→A.card≤138000000000000000:=by
  refine ⟨M∪(W\U),?_,?_,addSmallTags52 small first⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with a|a
    · obtain ⟨b,c⟩:=Finset.mem_sdiff.mp (inclM a)
      exact Finset.mem_sdiff.mpr ⟨incl b,c⟩
    · obtain ⟨b,c⟩:=Finset.mem_sdiff.mp a
      exact Finset.mem_sdiff.mpr ⟨b,fun e=>c (inclE e)⟩
  · have dis:Disjoint M (W\U):=Finset.disjoint_left.mpr fun _ a b=>
      (Finset.mem_sdiff.mp b).2 (Finset.mem_sdiff.mp (inclM a)).1
    rw [Finset.card_union_of_disjoint dis]
    have:=Finset.card_sdiff_add_card_eq_card incl
    omega

theorem pickA48 (price:LayerPrice48)
    (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) (ch:Chosen u g B)
    (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<64601)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (side:AbSide47 x p B)
    (pa:Span47.Param47 S 84 f.a) (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z)):
    ∃E⊆W,FamilyPayment u₀ u₁ q E P Az (3130000000000000000*q) ∧
      ∃A⊆W\E,W.card≤ A.card+E.card+1350000000000000000 ∧
        (A.image u.tag47).card≤90000010000:=by
  by_cases many:90000010000<(W.image u.tag47).card
  case neg=>
    refine ⟨∅,Finset.empty_subset _,?_,W,by simp,by omega,le_of_not_gt many⟩
    exact ⟨∅,0,fun _=>∅,fun _=>0,fun i=>Fin.elim0 i,Finset.empty_subset _,fun i=>Fin.elim0 i,by simp⟩
  obtain ⟨U,V,hu,ur,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
  have wh:g.WF≤5558700:=by
    obtain ⟨_,input⟩:=side.1 u.z u.hz.mem
    have gg:=(input.narrow).1
    rw [(x.d u.z u.hz.mem).weight] at gg
    omega
  obtain ⟨limit,lim,High,highSub,highMany,highCut,Low,lowSub,lowCut,small⟩:=
    splitByGap52 W u.tag47 (fun y=>(Motion48.gap u y).natDegree) (p.r u.z).natDegree
      many (fun y h=>u.gapBound52 (all y h).mem)
  have bigH:6≤High.card:=le_trans (by omega:6≤(High.image u.tag47).card) Finset.card_image_le
  obtain ⟨sm,lo,led⟩:=u.ab_ledger49 x hq ch (fun y h=>all y (highSub h)) bigH
    highMany limit lim highCut wh side pa hu ur hc
  obtain ⟨E,subE,M,subM,ms,pay,fee⟩:=Motion48.slice51 u x led hq win wh lowCut
    (fun y h=>gap52 y (lowSub h)) (fun y h=>all y (lowSub h)) pa rfl
  have mW:M⊆W:=subM.trans (Finset.sdiff_subset.trans lowSub)
  have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤137900000000000000:=by
    intro Lw sub inj
    by_cases big:6≤ Lw.card
    · exact u.g_small48 x hq ch pa (fun _ h=>all _ (mW (sub h))) big inj hu ur hc led.room lo (fun _ h=>fee _ (sub h))
    omega
  obtain ⟨joined,sy,ny,iy⟩:=joinByGap52 lowSub subE subM ms small first
  have yW:joined⊆W:=sy.trans Finset.sdiff_subset
  obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch joined (fun _ h=>all _ (yW h)) bad iy
  exact ⟨E,subE.trans lowSub,pay,A,sa.trans sy,by omega,im⟩

#print axioms pickA48
end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

