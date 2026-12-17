import ProximityPrize.SubmissionBinaryLower.BlockInfNatPartition51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEnable51
import ProximityPrize.SubmissionBinaryLower.FourthTJetRoot50
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeReady50
import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
import ProximityPrize.SubmissionBinaryLower.FourthABBill49
import ProximityPrize.SubmissionBinaryLower.FourthABMove48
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 14000000 in
theorem ab_ledger49 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card)
    (many:90000010000<(W.image u.tag47).card) (wh:g.WF≤5554181)
    (side:AbSide47 x p B) (pa:Span47.Param47 S 84 f.a)
    (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84573) (hc:IsCoprime (p.r u.z) V):
    let D:=(x.d u.z u.hz.mem).D
    D.n0+Tloss47 D v.t≤4000 ∧
    AlphaTerminalLog6430.Ledger51 D v.t (p.r u.z).natDegree U.natDegree (excess v u.z) (p.r u.z) U ∧
    ∃R⊆W,W.card≤R.card+494000000000000000 ∧ ∀y∈R,Motion48.keptGap51 u x U (excess v u.z) y:=by
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have a:=all y hy
  obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
  obtain ⟨s',_,bt⟩:=side.2 y a.good
  have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
  have b':Agree w y s':=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
  have cop:IsCoprime (p.r u.z) (delta s'*p.r y*v.t):=by
    rw [←bt]
    exact (a.rb.mul_right a.sr.symm).mul_right ch.rt

  have tp:=u.pr_t x hq ch
  let d:=x.d u.z u.hz.mem
  have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have cp:=u.hz.cop
  rw [x.high u.z u.hz.mem] at cp
  have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
  have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  obtain ⟨_,rfl,_,jG,_⟩:=AbForce48.g_factor50 tp (x.chart u.z u.hz.mem)
  have du:=natDegree_le_of_dvd (u.u_dvd50 x ch a hu ur) u.hz.rn
  have dsp (f:Twin s):p.r u.z^12*U^3∣f.E*f.C0^2:=
    u.op_special48 b a.mem b' f (x.high u.z u.hz.mem) cop hu ur
  have extra:=u.activate44 x hq ch all many wh hu ur hc pa s tp un du cp dsp
  have pole:=u.pr_pole_degree6451 x hq ch
  have witness:=t
  obtain ⟨f₀,fc₀,_⟩:=witness
  have lim:=AbForce48.nodeLimit51 f₀ fc₀ tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
    (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rn ch.rt cp (dsp f₀) H mir
  have led:=AbForce48.aledger49 t tp (p.r u.z) U (excess v u.z) du jG extra pole lim
  have jsmall:=Tloss47_t d.D tp.tn
  have lo:d.D.n0+Tloss47 d.D v.t≤4000:=(Nat.add_le_add_left jsmall _).trans led.few
  let keep:=Motion48.keptGap51 u x U (excess v u.z)
  let R:=W.filter keep
  let rejected:=W\R
  let fast:=Motion48.boostBill51 u x U (excess v u.z)
  let fastSet:=rejected.filter fast
  let doubleMiss:=rejected\fastSet
  have sx:rejected⊆W:=Finset.sdiff_subset
  have sy:fastSet⊆rejected:=Finset.filter_subset _ _
  have sz':doubleMiss⊆rejected:=Finset.sdiff_subset
  have bad (y:K) (hy:y∈rejected):
      (Motion48.gap u y).natDegree<(p.r u.z).natDegree ∧
      ¬AlphaTerminalLog6430.Pulse51 d.D v.t (5224*Motion48.mass g Az y+Motion48.gain u y) 1
          (p.r u.z).natDegree (excess v u.z) 0 ∧
      ¬Motion48.Bill u x U (excess v u.z) y:=by
    have n:¬keep y:=fun k=>(Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨sx hy,k⟩)
    unfold keep Motion48.keptGap51 at n
    exact ⟨(not_imp.mp n).1,(not_imp.mp (not_imp.mp n).2).1,(not_imp.mp (not_imp.mp n).2).2⟩
  have inj:=Motion48.partialInj51 u hq (W:=rejected) (fun y h=>(all y (sx h)).mem) (fun y h=>(bad y h).1)
  have small:fastSet.card≤490000000000000000:=by
    by_cases big:6≤fastSet.card
    · exact u.g_small48 true x hq ch (W:=fastSet) (fun _ h=>all _ (sx (sy h))) big
        (inj.mono (show (↑fastSet:Set K)⊆↑rejected from sy)) hu ur hc led.room lo
        (fun y h=>(Finset.mem_filter.mp h).2)
    omega
  have rate:d.D.n1≤16785:=by
    have r:=Graph47.Ledger.bad_cap (x.area u.z u.hz.mem)
    unfold Graph47.Ledger.bad at r
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans r)
  let h:=fun y=>misses51 d.D (u.numer y) (u.denom y) v.t
  have bZ:doubleMiss.card≤4000000000000000:=by
    apply Motion48.buckets51 doubleMiss (fun y=>(Motion48.gap u y).natDegree) h (Motion48.mass g Az)
    · intro y hy
      have b:=(bad y (sz' hy)).1
      have c:=led.small
      have r:=oneFits_count51 d.D (u.numer y) (u.denom y) v.t
      unfold h
      clear * - b c rate r
      omega
    intro A sa manyA y hy lm cm hm
    have sw:A⊆W:=sa.trans (sz'.trans sx)
    have tag:90000010000<(A.image u.tag47).card:=by
      rw [Finset.card_image_of_injOn (inj.mono (show (↑A:Set K)⊆↑rejected from sa.trans sz'))]
      exact manyA
    have re:=u.activateGap51 x hq ch (W:=A) (fun _ h=>all _ (sw h)) tag wh hu ur hc pa s tp un du cp dsp lm cm hm
    have m:Motion48.mass g Az y≤d.D.n0:=by
      have cp:=x.kcap u.z u.hz.mem
      have cap:∀i,g.k i≤3:=fun i=>by rw [←d.orders];exact cp i
      exact (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge
    obtain ⟨gb,gate,no⟩:=bad y (sz' (sa hy))
    have alt:¬fast y:=fun k=>(Finset.mem_sdiff.mp (sa hy)).2 (Finset.mem_filter.mpr ⟨sz' (sa hy),k⟩)
    exact AbForce48.gap_pay51 t tp (p.r u.z) U (excess v u.z) du jG pole lim _ _ _ _ m gb.le
      (oneFits_count51 d.D (u.numer y) (u.denom y) v.t) no gate alt re
  have sr:R⊆W:=Finset.filter_subset _ _
  have eq:rejected.card+R.card=W.card:=Finset.card_sdiff_add_card_eq_card sr
  have eq':doubleMiss.card+fastSet.card=rejected.card:=Finset.card_sdiff_add_card_eq_card sy
  exact ⟨lo,led,R,sr,by clear * - small bZ eq eq';omega,fun _ h=>(Finset.mem_filter.mp h).2⟩

#print axioms ab_ledger49
end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

