import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCollisionMove47
import ProximityPrize.SubmissionBinaryLower.FourthTJetRoot50
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeReady50
import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
import ProximityPrize.SubmissionBinaryLower.InfLedger51
import ProximityPrize.SubmissionBinaryLower.FourthABMove48
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertProject51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushSignal51
set_option autoImplicit false
section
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
theorem selectInitial51 {lossB:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
    (wh:g.WF≤5554181) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84573) (hc:IsCoprime (p.r u.z) V):
    (∀y∈W,Motion48.mass g Az y≤lossB) →
    let D:=(x.d u.z u.hz.mem).D
    ∃A:Finset K,A⊆W∧A⊆u.V∧60000000000≤ A.card∧Set.InjOn u.tag47 A ∧
      (∀n:Projective47.Normal D v.t,v.t^19*n.G^6∣D.ResY) ∧
      Projective47 D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (320+lossB+Tloss47 D v.t) ∧
      (∀i∈A,∀l∈A,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i)) ∧
      ∀y∈A,IsCoprime (p.r y) D.ResY:=by
  intro charge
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
  have data:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=320+lossB+Tloss47 d.D v.t)
    (fun y hy=>by have:=ls y hy;have:=charge y (sl (sa hy));lia)
  have pair:∀i∈A,∀l∈A,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
    fun _ _ _ _ ne=>u.pr_cop hq ch ne
  obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
  exact ⟨A,sa.trans sl,fun _ hy=>(ok _ hy).mem,big,inj',fun n=>AbForce48.t_resultant50 σ n (u.jet50 x hq ch.rt),data,pair,cl⟩

end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
set_option maxHeartbeats 420000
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
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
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

def research44 {D:KerD45Data} (s:KerD45Syzygy D) (t r U:K[X]) (i:ℕ):Prop:=
    ∀f:Twin s,f.C0.derivative=0→
       PoleFunds44 (cost D) r.natDegree t.natDegree i →
       cost D+2*D.n0+D.n1≤362163 →
       2*(408*(22*(D.n0+Tloss47 D t)+8*(U.natDegree+(EuclideanDomain.gcd t (D.gj 0)).natDegree)+t.natDegree+5)+
          2400*D.n3+168*(off s).card+2400*i+100000)+poleDebit44 r.natDegree t.natDegree i ≤
          poleGain44 (cost D) t.natDegree+2*(2280*t.natDegree+720*(EuclideanDomain.gcd t (D.gj 0)).natDegree+600*U.natDegree+
          2286*D.n0+580*D.n1+3412*Tloss47 D t) →
       22*(D.n0+Tloss47 D t)+8*(U.natDegree+(EuclideanDomain.gcd t (D.gj 0)).natDegree)+t.natDegree+5≤39800 →
       22*(D.n0+Tloss47 D t)+8*(U.natDegree+(EuclideanDomain.gcd t (D.gj 0)).natDegree)+t.natDegree+5+cost D+
          4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+U.natDegree+t.natDegree ≤120000+242163 →
       2400*cost D+62400*D.n0+13320*D.n1+51042*r.natDegree+51042*t.natDegree+
          30281*i+36200*Tloss47 D t<805501425 →
       98000*cost D+217438*D.n0+155720*D.n1+2000*(tags47 D).card+16000*(off s).card <
         29668409600+148000*D.n3+94500*r.natDegree+148500*t.natDegree+120250*i+19000*U.natDegree+160000*Tloss47 D t →
       101385*cost D+246478*D.n0+165208*D.n1+2000*(tags47 D).card+16000*(off s).card <
         30707184400+148000*D.n3+66000*r.natDegree+120000*t.natDegree+113795*i+19000*U.natDegree+160000*Tloss47 D t →
       False

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4200000 in
theorem toll1506451 {s:KerD45Syzygy D} {t r U:K[X]} {i l gap:ℕ}
    (tn:t≠0) (lm:l≤ D.n0)
    (c:(cost D:ℤ)=(D.W_F:ℤ)-5242874)
    (short:1000*(cost D:ℤ)+1310*(2*(D.n0:ℤ)+D.n1)≤302400759+1195*(D.n3:ℤ))
    (wide:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+10*(D.n3:ℤ)+
       (off s).card+(middle6451 D).card+5*(Tloss47 D t:ℤ)+
       5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
    (bad:¬Graph47.Ledger.shade49 D r t U i (320+l+Tloss47 D t) gap 516):
    2072*(D.W_F-5242874+4*D.n0+2*D.n1)+8288*t.natDegree+7624*D.n0+6640*r.natDegree <
       2072*(242163+2*D.n3)+150000000:=by
  have gz:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tn
  have split1:=Graph47.thin_split6451 D t
  have h:=toll150 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i
    (Tloss47 D t) l gap (EuclideanDomain.gcd t (D.gj 0)).natDegree (off s).card (middle6451 D).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast lm) (by clear * - wide;omega) short (by
      clear * - gz split1 bad c
      unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad
      unfold middle6451
      omega)
  clear * - c h
  omega

/- The full-gap flat gate uses the gain 6640*b−5312*gap. Partial gaps are filtered before slicing. -/
set_option maxHeartbeats 6000000 in
theorem smallShade6451 {s:KerD45Syzygy D} {t r U:K[X]} {i l gap:ℕ}
    (offer:research44 s t r U i) (f:Twin s) (fc:f.C0.derivative=0)
    (tn:t≠0) (du:U.natDegree≤r.natDegree)
    (jg:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
    (pole:(denominator (D.gj 2)).natDegree+4*t.natDegree+4*i+5242874≤D.W_F)
    (tail:1000000*((D.W_F:ℤ)-5242874)+2417031*D.n0+1208394*D.n1-1109437*D.n3-
       74473*(denominator (D.gj 2)).natDegree+23848*(((tags47 D).card:ℤ)-D.n3)<280020000000)
    (lim:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+
       max (11*(D.n3:ℤ)) (10*(D.n3:ℤ)+(off s).card)+
       (Finset.univ.filter (fun j=>D.k j=1 ∧ (D.gj 1).eval (BinaryIRSProfile.domain j)≠0)).card+
       5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤
       7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
    (lm:l≤ D.n0)
    (gate:((¬AlphaTerminalLog6430.Pulse51 D t (5224*l) 0 0 i 0)∧r.natDegree≤36 ∨
      (¬AlphaTerminalLog6430.Pulse51 D t (5224*l) 0 0 i 1)∧gap=r.natDegree ∨
      (36≤r.natDegree ∧ gap=r.natDegree ∧ ¬AlphaTerminalLog6430.Pulse51 D t (5224*l+(6640*r.natDegree-5312*gap)) 1 r.natDegree i 0))):
    Graph47.Ledger.shade49 D r t U i (320+l+Tloss47 D t) gap 516:=by
  have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
    change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
    clear * - pole
    omega
  have gz:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tn
  have jn:=Tloss47_n D t
  have split1:=Graph47.thin_split6451 D t
  by_contra bad
  have h:=smallFold6451 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i
     (Tloss47 D t) l gap (EuclideanDomain.gcd t (D.gj 0)).natDegree (off s).card
     (denominator (D.gj 2)).natDegree
     (Finset.univ.filter (fun j=>D.k j=1 ∧ (D.gj 1).eval (BinaryIRSProfile.domain j)≠0)).card
     (tags47 D).card
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (by exact_mod_cast du) (by exact_mod_cast jg) (by exact_mod_cast gz)
     (by exact_mod_cast jn) (by exact_mod_cast lm)
     (by clear * - lim; omega) (by clear * - lim; omega)
     (by rw [c];exact tail.le) (by clear * - pole c; omega)
     (by
       clear * - gz split1 bad c
       unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad
       omega)
     (by
       clear * - c gate pole
       unfold AlphaTerminalLog6430.Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at gate
       norm_num at gate
       omega)
  obtain ⟨lo,hi,joint,ix,reserve,limit,time,price,q520,q521,cost0⟩:=h
  have funds:PoleFunds44 (cost D) r.natDegree t.natDegree i:=by
    clear * - lo hi joint ix
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> omega
  apply offer f fc funds
  · exact_mod_cast cost0
  · clear * - reserve
    unfold poleDebit44 poleGain44
    omega
  · exact_mod_cast limit
  · clear * - time
    omega
  · exact_mod_cast price
  · exact_mod_cast q520
  · exact_mod_cast q521
#print axioms smallShade6451

def researchGap51 {D:KerD45Data} (s:KerD45Syzygy D) (t r U:K[X]) (i ll cc hh:ℕ):Prop:=
    ∀f:Twin s,f.C0.derivative=0→Ready44 s r t U i ll cc →
       2400*cost D+62400*D.n0+13320*D.n1+51042*(r.natDegree-cc)+51042*t.natDegree+
          30281*i+36200*Tloss47 D t<805501425+36200*D.n0+21720*hh →
       98000*cost D+217438*D.n0+155720*D.n1+2000*(tags47 D).card <
         29668409600+148000*D.n3+94500*r.natDegree+148500*t.natDegree+120250*i+19000*U.natDegree+160000*Tloss47 D t+61700*hh →
       101385*cost D+246478*D.n0+165208*D.n1+2000*(tags47 D).card <
         30707184400+148000*D.n3+66000*r.natDegree+120000*t.natDegree+113795*i+19000*U.natDegree+160000*Tloss47 D t+81270*hh →
       False

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5200000 in
theorem activateGap51 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
    (wh:g.WF≤5554181) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84573) (hc:IsCoprime (p.r u.z) V)
    (pa:Span47.Param47 S 84 f.a)
    (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
    (tp:TInput47 (x.d u.z u.hz.mem).D v.t)
    (un:U≠0) (du:U.natDegree≤(p.r u.z).natDegree)
    (cp:IsCoprime (p.r u.z) (loc (nativeHighSites (x.d u.z u.hz.mem).D)))
    (dsp:∀t:Twin s,p.r u.z^12*U^3∣t.E*t.C0^2)
    {ll cc hh:ℕ} (lm:∀y∈W,Motion48.mass g Az y≤ll)
    (cm:∀y∈W,cc≤(Motion48.gap u y).natDegree)
    (hm:∀y∈W,hh≤ misses51 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t):
    researchGap51 s v.t (p.r u.z) U (excess v u.z) ll cc hh:=by
   intro t fc ok price quota520 quota521
   obtain ⟨d,N⟩:=FifthJet.native_exists K
   obtain ⟨dL,NL⟩:=FifthJet.native_exists L
   let d₀:=x.d u.z u.hz.mem
   obtain ⟨Z₀,sw,sub,sz,inj,res50,pr,pair,clean⟩:=u.selectInitial51 x hq ch all many wh hu ur hc lm
   have ct:=x.chart u.z u.hz.mem
   have cap:=x.kcap u.z u.hz.mem
   have marks:u.Marks51 d₀.D Z₀ cc hh:=by
     intro y hy
     refine ⟨cm _ (sw hy),hm _ (sw hy),?_⟩
     have fit:=u.clean_fit50 x hq ch (W:=Z₀) (fun z hz=>all z (sw hz)) (by omega) y hy
     rw [←d₀.orders] at fit
     exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_left ((lm y (sw hy)).trans ok.loss_le) _) _)
   have hi:hh≤d₀.D.n1:=by
     obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
     exact (hm y (sw hy)).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
   have size:d₀.D.n0+d₀.D.n1≤16785:=by
     have c:=Graph47.Ledger.bad_cap (x.area u.z u.hz.mem)
     exact (Nat.le_add_right _ _).trans c
   obtain ⟨Y₁,sv,num,A,a,recov,ad,bd⟩:=u.recover44 N NL x ch Z₀ sub sz inj U ct tp s cap
      res50 pr pair (fun y hy=>cm y (sw hy)) clean ok
   obtain ⟨t₀,eq⟩:=u.mounted44 N NL x Z₀ sub inj U marks pr Y₁ sv num A a recov hq ad bd ok.funds hi size price ct cap t
   have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
   have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
   have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'∧IsCoprime (p.r u.z) V':=by
      refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
      rw [←x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
   obtain ⟨_,rfl,_,jG,_⟩:=AbForce48.g_factor50 tp ct
   exact t₀.solve44 NL t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
       u.hz.rn un ur ch.rt cp (dsp t) H mir aux ok.funds size (eq.trans_le hi) jG
       (by rw [eq];exact quota520) (by rw [eq];exact quota521)

theorem activate44 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
    (wh:g.WF≤5554181) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84573) (hc:IsCoprime (p.r u.z) V)
    (pa:Span47.Param47 S 84 f.a)
    (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
    (tp:TInput47 (x.d u.z u.hz.mem).D v.t)
    (un:U≠0) (du:U.natDegree≤(p.r u.z).natDegree)
    (cp:IsCoprime (p.r u.z) (loc (nativeHighSites (x.d u.z u.hz.mem).D)))
    (dsp:∀t:Twin s,p.r u.z^12*U^3∣t.E*t.C0^2):
    research44 s v.t (p.r u.z) U (excess v u.z):=by
   intro t fc fund _ reserve lim time price quota520 quota521
   let d₀:=x.d u.z u.hz.mem
   have lm (y:K) (_:y∈W):Motion48.mass g Az y≤ d₀.D.n0:=by
     have cp:=x.kcap u.z u.hz.mem
     have cap:∀i,g.k i≤3:=fun i=>by rw [←d₀.orders];exact cp i
     exact (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d₀ cap).1.ge
   refine u.activateGap51 x hq ch all many wh hu ur hc pa s tp un du cp dsp
      (cc:=0) (hh:=0) lm (fun _ _=>Nat.zero_le _) (fun _ _=>Nat.zero_le _) t fc
      ⟨le_rfl,du,fund,by simpa only [mul_zero,add_zero] using reserve,lim,time⟩ ?_ ?_ ?_
   · clear * - price
     omega
   · clear * - quota520
     omega
   · clear * - quota521
     omega
#print axioms activate44
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
