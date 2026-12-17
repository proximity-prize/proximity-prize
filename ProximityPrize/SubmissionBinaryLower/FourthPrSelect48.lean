import ProximityPrize.SubmissionBinaryLower.BlockInfNatPartition51
import ProximityPrize.SubmissionBinaryLower.FourthABLayer49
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

theorem pickG48 (price:LayerPrice48) (credits:CreditLaw48) (finance:LinearJet.Pencil.Funding48)
    (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (side:SideG x p B)
    (pa:Span47.Param47 S 84 f.a):
    ∃E⊆W,FamilyPayment u₀ u₁ q E P Az (1650000000000000000*q) ∧
      ∃A⊆W\E,W.card≤ A.card+E.card+1450000000000000000 ∧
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
  have wh:g.WF≤5552000:=by
    have gg:=(t.1.bound).1
    rw [(x.d u.z u.hz.mem).weight] at gg
    norm_num [wY] at gg
    omega
  obtain ⟨lo,hi,tot,_⟩:=credits t
  obtain ⟨E,subE,M,subM,ms,pay,fee⟩:=Motion48.slice u x led hq win wh all
  have sm:M⊆W:=subM.trans Finset.sdiff_subset
  have aw:∀z∈M,u.Admit B g z:=fun _ h=>all _ (sm h)
  have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤490000000000000000:=by
    intro Lw sub inj
    by_cases big:6≤ Lw.card
    · exact u.g_small48 x hq ch (fun _ h=>aw _ (sub h)) big inj hu ur hc led.room (by have:=Tloss47_t (x.d u.z u.hz.mem).D (u.pr_t x hq ch).tn;have:=led.few;omega) (fun _ h=>fee _ (sub h))
    omega
  have law (z:K) (h:z∈S):Credit48 (x.d z h).D:=by
    obtain ⟨r,val⟩:=side.1 z h
    exact credits val
  obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch M aw 3 8 7 490000000000000000
    1400000000000000000 (by decide) (by decide) first (fun z hz=>(law z hz).least)
    (fun z hz=>(law z hz).major) (by decide)
  exact ⟨E,subE,pay,A,sa.trans subM,by omega,im⟩

theorem pickA48 (price:LayerPrice48)
    (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (side:AbSide47 x p B)
    (pa:Span47.Param47 S 84 f.a):
    ∃E⊆W,FamilyPayment u₀ u₁ q E P Az (1650000000000000000*q) ∧
      ∃A⊆W\E,W.card≤ A.card+E.card+1450000000000000000 ∧
        (A.image u.tag47).card≤90000010000:=by
  by_cases many:90000010000<(W.image u.tag47).card
  case neg=>
    refine ⟨∅,Finset.empty_subset _,?_,W,by simp,by omega,le_of_not_gt many⟩
    exact ⟨∅,0,fun _=>∅,fun _=>0,fun i=>Fin.elim0 i,Finset.empty_subset _,fun i=>Fin.elim0 i,by simp⟩
  obtain ⟨U,V,hu,ur,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
  have wh:g.WF≤5552000:=by
    obtain ⟨_,input⟩:=side.1 u.z u.hz.mem
    have gg:=(input.narrow).1
    rw [(x.d u.z u.hz.mem).weight] at gg
    omega
  obtain ⟨sm,lo,led⟩:=u.ab_ledger49 x hq ch all sz many wh side pa hu ur hc
  obtain ⟨E,subE,M,subM,ms,pay,fee⟩:=Motion48.slice51 u x led hq win wh all pa rfl
  have mW:M⊆W:=subM.trans Finset.sdiff_subset
  have aw:∀z∈M,u.Admit B g z:=fun _ h=>all _ (mW h)
  have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤490000000000000000:=by
    intro Lw sub inj
    by_cases big:6≤ Lw.card
    · exact u.g_small48 x hq ch (fun _ h=>aw _ (sub h)) big inj hu ur hc led.room lo (fun _ h=>fee _ (sub h))
    omega
  have law (z:K) (h:z∈S) (l:ℕ) (hl:2*l≤(x.d z h).D.n0):LayerBudget47 (x.d z h).D 7 (l+240) (2*l):=by
    obtain ⟨r,val⟩:=side.1 z h
    exact AbForce48.half val l hl
  obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch M aw 2 3 7 490000000000000000
    1400000000000000000 (by decide) (by decide) first law
    (fun z hz l hl=>by obtain ⟨r,val⟩:=side.1 z hz;exact AbForce48.third val l hl) (by decide)
  exact ⟨E,subE,pay,A,sa.trans subM,by omega,im⟩

#print axioms pickA48
end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

