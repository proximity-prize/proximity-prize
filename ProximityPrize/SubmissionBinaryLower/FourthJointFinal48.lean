import ProximityPrize.SubmissionBinaryLower.FourthPrSelect48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47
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
open LinearJet.Pencil.Reduced

theorem close_side48 (price:Equiv.LayerPrice48) (finance:LinearJet.Pencil.Funding48)
    (hq:q=1∨q=2) (win:ResidualWindow g) (rate cap:ℕ)
    (W:Finset K) (large:10000000000000000≤ W.card)
    (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<64601)
    (bad:∀z∈W,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
    (stable49:∃nn:ℕ,∀ z∈W,∀ d:NativeAt g z (P z) (Az z),
      (B6407ScaledShearPullback.denominator (d.D.gj 2)).natDegree=nn)
    (side:((∀z∈W,Labels47 g P Az (@GTame47) z) ∧
        rate=1700000000000000000∧cap=5080000000000000000) ∨
      ((∀z∈W,Labels47 g P Az (@AbInput47) z)∧rate=280000000000000000∧cap=5080000000000000000)):
    FamilyPayment u₀ u₁ q W P Az (cap*q):=by
  obtain ⟨A,card,clean⟩:=N47.clean47 g win.lower win.weightCap
  let T:=W \ A
  have t:T⊆W:=Finset.sdiff_subset
  have tc:W.card≤ T.card+21000000000:=by
    have:=Finset.le_card_sdiff A W
    unfold T
    omega
  have lab:((∀z∈T,Labels47 g P Az (@GTame47) z)∧rate=1700000000000000000) ∨
      ((∀z∈T,Labels47 g P Az (@AbInput47) z)∧rate=280000000000000000):=
    side.imp (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩) (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩)
  obtain ⟨f,hard,wide,l,w,x,al⟩:=pinnedRate47 hq win (Finset.card_pos.mp (by omega:0< T.card))
    (fun z hz=>clean z (Finset.mem_sdiff.mp hz).2) rate lab
  obtain ⟨nn,stable⟩:=stable49
  have uni49: ∃den:ℕ,∀z∈T,(B6407ScaledShearPullback.denominator (f.a z)).natDegree=den:=by
    refine ⟨nn,?_⟩
    intro z hz
    rw [x.a z hz]
    exact stable z (t hz) (x.d z hz)
  have lin:=f.fullLinear47 hard wide l hq (by omega) uni49
  obtain ⟨U,sub,k,loss,⟨j⟩⟩:=f.linearJet hq (by omega) lin
  have hd:=hard.restrict sub
  have wd:=wide.restrict sub
  let a:=x.restrict sub
  obtain ⟨p⟩:=j.pencil hd (by omega)
  obtain ⟨u⟩:=p.flatFamily hd hq k
  obtain ⟨v⟩:=p.reduced
  obtain ⟨B,hb,hside⟩:=reserve a p rate
    (al.imp (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩) (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩))

  have pa:Span47.Param47 U 84 (f.restrict sub).a:=
    l.elim (fun h=>(h.restrict sub).1) (fun h=>(h.restrict sub).1)
  obtain ⟨r,ch⟩:=v.choose_anchor47 _ wd hq u a pa B hb
  obtain ⟨M,subm,d,ok⟩:=r.admit hq wd ch
  have wu:M⊆U:=fun z h=>(r.good z (subm h)).mem
  have ws:M⊆W:=(wu.trans sub).trans t
  have cut:W.card≤ M.card+30000000000000000:=by have:=r.loss;omega
  have pay {D F:Finset K} (sb:D⊆M) (df:D⊆F) (mid budget:ℕ)
      (pc:mid+600000000000000000≤ budget)
      (e:F.card≤ D.card+mid+30000000000000000)
      (pool:(D.image r.tag47).card≤90000010000):
      FamilyPayment u₀ u₁ q F P Az (budget*q):=by
    apply Pay47.pool_curve_cost47 hq df mid budget pc e r.tag47 pool
    intro y hy
    obtain ⟨R,H,J,n,c⟩:=r.cohort y (subm (sb hy))
    refine ⟨R,H,J,n,?_⟩
    intro z hz h
    rw [←a.eq z (wu (sb hz))]
    exact c z (subm (sb hz)) ((r.tags (subm (sb hz)) (subm (sb hy))).mp h)
  rcases hside with ⟨gs,rg⟩|⟨az,ra⟩
  · have bc:cap=5080000000000000000:=by rcases side with h|h <;> omega
    rw [bc,show 5080000000000000000*q=3130000000000000000*q+1950000000000000000*q by omega]
    by_cases sz:6≤ M.card
    case neg=>
      apply small_payment47
      rcases hq with rfl|rfl <;> omega
    obtain ⟨E,subE,pE,D,sb,skin,pool⟩:=r.pickG48 price finance a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz gs pa (fun z hz=>bad z (t (sub hz)))
    have ew:E⊆W:=subE.trans ws
    have df:D⊆W\E:=by
      intro z hz
      obtain ⟨s,t⟩:=Finset.mem_sdiff.mp (sb hz)
      exact Finset.mem_sdiff.mpr ⟨ws s,t⟩
    refine combine47 ew pE (pay (sb.trans Finset.sdiff_subset) df 1350000000000000000
      1950000000000000000 (by decide) ?_ pool)
    have:=Finset.card_sdiff_add_card_eq_card ew
    omega
  · have bc:cap=5080000000000000000:=by rcases side with h|h <;> omega
    rw [bc,show 5080000000000000000*q=3130000000000000000*q+1950000000000000000*q by omega]
    by_cases sz:6≤ M.card
    case neg=>
      apply small_payment47
      rcases hq with rfl|rfl <;> omega
    obtain ⟨E,subE,pE,D,sb,skin,pool⟩:=r.pickA48 price a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz az pa (fun z hz=>bad z (t (sub hz)))
    have ew:E⊆W:=subE.trans ws
    have df:D⊆W\E:=by
      intro z hz
      obtain ⟨s,t⟩:=Finset.mem_sdiff.mp (sb hz)
      exact Finset.mem_sdiff.mpr ⟨ws s,t⟩
    refine combine47 ew pE (pay (sb.trans Finset.sdiff_subset) df 1350000000000000000
      1950000000000000000 (by decide) ?_ pool)
    have:=Finset.card_sdiff_add_card_eq_card ew
    omega

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

