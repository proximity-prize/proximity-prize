import ProximityPrize.SubmissionBinaryLower.PlainPrice60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
include N NL in
theorem field60 {loss:ℕ} (sloss:loss≤D.n0)
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+1521))
 (mass:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (strong:∀y∈U,1477540≤(fitsProjective47 D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+Tloss47 D 1)
 (many:59000000000≤U.card)
 (ok:Ready44 s 1 1 1 0 0 ℓ)
 (t:Twin s) (fc:t.C0.derivative=0)
 (pr:Criteria60 (cost D) (312821+2*D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0):
 ∃ (V:Finset RatK) (A a:BiPoly K) (_:Recovered d D.f1 D.f0 A a 1300 V)
    (k:Survey D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ)),
    Joined60 D 1 1 1 loss k.P k.Q:=by
 obtain ⟨V,sv,num,A,a,recov,ad,bd⟩:=recover60 N NL ct cap inj deg graph fits many ok
 obtain ⟨T,ts,n,tracked⟩:=recov.clean
 have taginj:=tagInj60 inj
 obtain ⟨Y₀,ys,cy,ys'⟩:=labels taginj (ts.trans sv)
 have large:72000000≤Y₀.card:=by omega
 let R:=fun i:↥Y₀=>μ (P i)
 let S:=fun _:↥Y₀=>μ (1*1:K[X])
 let y:=fun i:↥Y₀=>ψ (R i)/ψ (S i)
 have sn (i:↥Y₀):S i=1:=by simp[S]
 have up (i:↥Y₀):
    y i=liftRat K L (φ (P i)) ∧
    V(y i) (a.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   promote (p:=P i) (q:=1*1) N NL (by simp) (by simp) (slope60 N (graph i (ys i.property))).1
    (tracked _ (ys' i i.property))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 have tu:=ok.funds.thi
 obtain ⟨c⟩:=tier_of gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
   (show 1048575≤1048575+0 from le_rfl)
   (show cost D+2≤346002 from Nat.add_le_add_right tu 2)
 have qn (i:↥Y₀):S i≠0:=by rw[sn i];exact one_ne_zero
 have cp (i:↥Y₀):IsCoprime (R i) (S i):=by rw[sn i];exact isCoprime_one_right
 have pd (i:↥Y₀):(R i).natDegree≤1048575+0+(S i).natDegree:=
   ((natDegree_map_le (f:=ι)).trans (deg i (ys i.property))).trans (Nat.le_add_right _ _)
 have sep:Function.Injective y:=by
   intro i j e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (taginj (ys i.property) (ys j.property) ((liftRat K L).injective e))
 have sh:=c.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 have costs:=roofCost60 (r:=1) (U:=1) ct cap t fc tp jet (nodes60 D)
  one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have gr:=oneGraph60 inj deg graph fits
 obtain ⟨h,_⟩:=globalBound60 (limit:=0) (credit:=cost D) (fee:=312821+2*D.n3) (ℓ:=loss) NL gr ct s cap (fun _ _=>isCoprime_one_left)
    (fun _ _=>le_rfl) ys large (fun j hj=>by
      rw[one_mul]
      obtain ⟨A,sz,gap,inc⟩:=(mass j (ys hj)).2
      have paid:=income65 D A sz cap gap
      have part:(∑i∈A,unitFee60 D i)≤∑i∈fitsProjective47 D (P j) 1 1,unitFee60 D i:=by
       let good:=A.filter fun i=>D.k i≠0
       have eq:(∑i∈good,unitFee60 D i)=∑i∈A,unitFee60 D i:=by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi outside
        have k:D.k i=0:=by by_contra h;exact outside (Finset.mem_filter.mpr ⟨hi,h⟩)
        simp[unitFee60,k]
       rw[←eq]
       exact Finset.sum_le_sum_of_subset (fun i hi=>inc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      clear * - paid part
      omega) costs
    (by rw[natDegree_one,unitLoss60,unitGcd60];exact pr) ok.funds c sh (fun i=>(up i).2.2)
 have ad':=c.gd
 have bd':=c.bd.trans c.high
 rw[h] at ad' bd'
 obtain ⟨v⟩:=vert_of gn (Nat.eq_zero_of_le_zero ad') bd' (show 1048575≤1048575+0 from le_rfl)
    (show cost D≤346002 from tu.trans (by decide))
 have sh':=v.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 have e:A.natDegree≤v.e:=(natDegree_map_eq_of_injective mi A).symm.trans_le v.bd
 have rn:=hres44 t ct recov e
 have hc:=(capNative51 ct 0).2.2.1
 have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (R i) (S i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply form_nz (qn i) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←liftRat_eval]
   exact (_root_.map_ne_zero _).mpr (slope60 N (graph i (ys i.property))).2
 have splitT (i:↥Y₀):SplitT (D.f1.map μ) (a.map μ) (μ 1) (S i):=by
   rw[sn i]
   exact ⟨1,one_dvd _,one_ne_zero,isCoprime_one_left,isCoprime_one_left⟩
 have hits (i:↥Y₀):hasHits D 1 (R i) (S i):=by
   exact shrink (c:=1) (q:=1) (B:=1*1) (A:=P i) D (one_mul _).symm (one_mul _).symm
    isCoprime_one_left ((strong i (ys i.property)).trans (Nat.add_le_add_right (Nat.add_le_add_left sloss _) _))
 have j:Joined60 D 1 1 1 loss R S:=by
   have pole:∃G:L[X],G∣μ 1∧∀i,∃C₀ M:L[X],IsCoprime (μ 1) C₀∧IsCoprime (μ 1) M ∧
      C₀^4*Push.form (D.f1.map μ) 4 (R i) (S i)=(μ 1)^4*G*M:=by
     rw[map_one]
     exact ⟨1,one_dvd _,fun i=>⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩⟩
   refine ⟨?_,?_,?_,?_,isCoprime_one_left,fun i j=>by rw[map_one];exact one_dvd _,pole⟩
   ·intro i
    have sig:=signalOne60 (c:=1) (q:=1) (B:=1*1) (A:=P i) (one_mul _).symm (one_mul _).symm
      isCoprime_one_left (strong i (ys i.property))
    simp only[wage,target_eq,marksLow_eq]
    exact sig
   ·intro i;rw[map_one];exact isCoprime_one_left
   ·intro i j;rw[map_one];exact one_dvd _
   intro i
   rw[map_one]
   exact ⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩
 exact ⟨V,A,a,recov,⟨Y₀,by omega,R,S,v,⟨sh',ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,
    (fun i=>by rw[sn i,natDegree_one];exact Nat.zero_le _),fun i=>(up i).2.2,hits,splitT,
    one_ne_zero,ct,cap⟩,j⟩
