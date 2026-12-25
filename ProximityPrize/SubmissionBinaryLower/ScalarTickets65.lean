import ProximityPrize.SubmissionBinaryLower.ScalarJoint65
import ProximityPrize.SubmissionBinaryLower.Line60
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPrMain47
set_option linter.all false

/- Specialize the projection to no erased coordinates. In this case
   the diagonal and the fee can be priced together by jointQuote65. -/
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6407NativeLabelAssembly B6407NativePlace B6407NativePlace.Fourth47
open B6401QuotInterp B6402HardFactor B6407GradedShear
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:KerD45Data}
set_option maxHeartbeats 2000000
open Family47
private theorem scalarLayer65 (gprice:UnitPriceG60) {D:KerD45Data} (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (rt:Route47 D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+1521))
  (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
  (sm:C.card≤D.n0) (none:C.card=0) (nl:l=0):
  U.card≤6600000000000000:=by
 have buy:Credit54 0 l C.card:=by rw[none,nl];simp[Credit54]
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:Area D∧(Paid60 D ∨ PaidSubset64 D C.card):=by
  rcases side with t|t
  ·exact ⟨Area.g47 t.1 t.2,Or.inl (gprice t)⟩
  refine ⟨Area.ab47 t,Or.inr ?_⟩
  have qq:=buy.1
  have h:=buy.2.1
  have p:=Plain60.priceAB60 (ℓ:=l) ct cap t inj deg graph C loC (by omega) h sm (by omega) (by omega) fits signal many
  unfold PaidSubset64
  clear * - p
  split_ifs at * <;> omega

 have ex:=pair.1.exc
 have ht:=pair.1.ok.2
 have pay (s:ℤ) (ka:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 then 440000 else 430000):ℤ)-((D.n0:ℤ)+D.n1+D.n3)≤1000*s) :
     Graph47.Ledger.rate D 1 1 1 0 (l+1521) s 0:=by
   have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;exact min_eq_left (Nat.zero_le _)
   unfold Graph47.Ledger.rate
   simp only [hx,natDegree_one]
   rcases pair.2 with ps|ps
   ·unfold Paid60 at ps
    clear * - ps ka nl
    split_ifs at ps ka <;> omega
   unfold PaidSubset64 at ps
   clear * - ps ka none nl
   split_ifs at ps ka <;> omega
 obtain ⟨s',q,b⟩:=jointQuote65 (D:=D) (loss:=l+1521) (by omega) (by clear * - ex;omega) (by clear * - ht ex;omega) pay
 have b' : Graph47.Ledger.rate D 1 1 1 0 (l+1521) s' C.card:=by rw[none];exact b
 exact (scalarLayer66 ct cap U P inj deg graph _ C loC fits _ _ q b').trans (by decide)

open B6401FactorBound (G_val)
open B6407NativePlace in
def ScalarLaw65:Prop:=
 ∀ {u:I→ K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
  5242874≤f.WF → (∀z y,evalZContact f.F z=evalZContact f.F y) → 21000000000<U.card →
  (∀z∈U,G_val f.WF f.k (Az z)<74501) →
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:KerD45Syzygy d.D,
   (∀i,d.D.k i≤3)∧(GTame47 s∨AbInput47 s)) →
  (U.image P).card<6600000000000001
theorem scalar65 (gprice:UnitPriceG60):ScalarLaw65:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5649000:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.ab47 t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.clean47 g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.chart47 d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+1521:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold KerD45Data.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold KerD45Data.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.f1_eval_P_ne_zero⟩
   have h:=Projective47.at_real47 e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆fitsProjective47 d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1477540≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,FullSignal67 d.D (fitsProjective47 d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine gapSignal63 d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=scalarLayer65 gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) (by simp) rfl
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
theorem scalarLawBound65 : ScalarLaw65 :=
 scalar65 B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.priceG60
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
