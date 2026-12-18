import ProximityPrize.SubmissionBinaryLower.FourthTJetRoot50
import ProximityPrize.SubmissionBinaryLower.InfLedger51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertProject51
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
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
theorem selectInitial51 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (pa:Span47.Param47 S 84 f.a)
  (lmass:∀y∈W,Motion48.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (wh:g.WF≤5561900) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V):
  let D:=(x.d u.z u.hz.mem).D
  ∃A:Finset K,A⊆u.V∧A⊆W∧60000000000≤ A.card∧Set.InjOn u.tag47 A ∧
   (∀n:Projective47.Normal D v.t,Power52 D v.t n.G) ∧
   Projective47 D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (480+D.n0+Tloss47 D v.t) ∧
   Projective47 D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (480+ℓ+Tloss47 D v.t) ∧
   (∀i∈A,∀l∈A,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i)) ∧
   (∀y∈A,IsCoprime (p.r y) D.ResY) ∧
   ∀y∈A,1478661≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
     (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨L,sl,inj,eq,_⟩:=Layer47.select u.tag47 W 0 (fun _=>0)
 simp [Layer47.hits] at eq
 obtain ⟨A,sa,sz,cl⟩:=p.clean hq L _ d.D.ResY_ne_zero
 have ub:=d.D.natDegree_ResY_le
 rw [d.weight] at ub
 norm_num [wY] at ub
 have big:60000000000≤ A.card:=by omega
 have ok:∀y∈A,u.Admit B g y:=fun y hy=>all y (sl (sa hy))
 have inj':Set.InjOn u.tag47 A:=inj.mono (by intro a ha;exact sa ha)
 have six:6≤ A.card:=by omega
 have ls (y:K) (hy:y∈A):
   (u.lost x y).card≤ Motion48.mass g Az y+Tloss47 d.D v.t:=by
  have:=u.lost_sharp x hq ch ok six y hy
  rw [Motion48.mass_eq (P:=P) (Az:=Az) (x.d y (ok y hy).good.mem)] at this
  exact this
 have lm (y:K):Motion48.mass g Az y≤ d.D.n0:=by
  have cp:=x.kcap u.z u.hz.mem
  have cap:∀i,g.k i≤3:=fun i=>by rw [←d.orders];exact cp i
  exact (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge
 have data:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=480+d.D.n0+Tloss47 d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have tight:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=480+ℓ+Tloss47 d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lmass y (sl (sa hy));lia)
 have pair:∀i∈A,∀l∈A,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
  fun _ _ _ _ ne=>u.pr_cop hq ch ne
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 refine ⟨A,fun _ hy=>(ok _ hy).mem,sa.trans sl,big,inj',fun n=>AbForce48.t_power52 σ n (u.jet50 x hq ch.rt)
  (u.pr_t x hq ch) (x.chart u.z u.hz.mem) (u.nodesReady50 x hq ch.rt pa (u.pr_t x hq ch)),data,tight,pair,cl,?_⟩
 intro y hy
 have hh:=u.clean_fit50 x hq ch ok six y hy
 have e:=(x.d u.z u.hz.mem).orders
 rw [e]
 exact le_trans hh (Nat.add_le_add_right (Nat.add_le_add_left (lmass y (sl (sa hy))) _) _)
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
open B6430Wall1R AbForce48 Roof47
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
set_option maxHeartbeats 1350000
def research44 {D:KerD45Data} (s:KerD45Syzygy D) (t r U:K[X]) (i limit ℓ:ℕ):Prop:=
  ∀f:Twin s,f.C0.derivative=0→
    Funds44 (cost D) r.natDegree t.natDegree i →
    615318684+4800*D.n3+336*(off s).card+26258*i+19860*r.natDegree+4514*U.natDegree+
     46806*t.natDegree+5234*(EuclideanDomain.gcd t (D.gj 0)).natDegree+17952*ℓ+18244*Tloss47 D t <
     2208*cost D+868*D.n1+13872*limit+3988*D.n0 →
    22*(ℓ+Tloss47 D t)+8*(U.natDegree+t.natDegree)+t.natDegree+5≤36800 →
    22*(ℓ+Tloss47 D t)+8*(U.natDegree+t.natDegree)+t.natDegree+5+cost D+
     4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+U.natDegree+35*t.natDegree ≤120000+241683 →
    Prices52 (cost D) D.n0 D.n1 (r.natDegree+t.natDegree-limit) i (Tloss47 D t) ℓ →
    92720*cost D+173479*D.n0+121444*D.n1+2000*(tags47 D).card+116070*Tloss47 D t <
     28161803400+80000*(EuclideanDomain.gcd t (D.gj 0)).natDegree+148000*D.n3+26333*r.natDegree+77333*t.natDegree+89726*i →
    99716*cost D+173479*D.n0+121444*D.n1+2000*(tags47 D).card+116070*Tloss47 D t <
     30257515300+80000*(EuclideanDomain.gcd t (D.gj 0)).natDegree+148000*D.n3+26333*r.natDegree+77333*t.natDegree+91725*i →
    False
theorem activate44 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (lmass:∀y∈W,Motion48.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (ltop:ℓ≤(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (cut:∀y∈W,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (wh:g.WF≤5561900) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:Span47.Param47 S 84 f.a)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (tp:TInput47 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree≤(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (nativeHighSites (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Twin s,p.r u.z^12*U^3∣t.E*t.C0^2):
  research44 s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  intro t fc fund reserve lim time price quota520 quota521
  obtain ⟨d,N⟩:=FifthJet.native_exists K
  obtain ⟨dL,NL⟩:=FifthJet.native_exists L
  obtain ⟨Z₀,sub,sw,sz,inj,res50,pr,tight,pair,clean,strong⟩:=u.selectInitial51 x hq ch pa lmass all many wh hu ur hc
  have ct:=x.chart u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have ok:Ready44 s (p.r u.z) v.t U (excess v u.z) limit ℓ:=⟨ltop,du,fund,reserve,lim,time⟩
  obtain ⟨Y₁,sv,num,A,a,recov,ad,bd⟩:=u.recover44 N NL x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>cut y (sw hy)) ok
  obtain ⟨t₀⟩:=u.mounted44 N NL x Z₀ sub inj U limit (fun y hy=>cut y (sw hy))
    pr strong Y₁ sv num A a recov hq ad bd fund price ct cap t
  have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'∧IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw [←x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact t₀.solve44 NL t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund price.small quota520 quota521
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
